/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IT89SuperpolySearchDecisionSeparationCore

/-!
# Impagliazzo–Tardos (1989): Sharpness Contrasts and Executable `decide` Witnesses

This module proves that every structural bound in our Impagliazzo–Tardos (1989)
(`doi:10.1109/sfcs.1989.63482`) formalization is mathematically tight, and pairs those sharpness
results with kernel-checked executable (`decide`) finite witnesses on `N = 8` (`{0, 1}³`):

## Main Results

1. **Sharpness 1 — Exhaustive `2 ^ n`-Query Search Tightness (`it89_exhaustive_search_tight`):**
   Constructs an explicit adaptive decision tree `exhaustiveSearchTree N` of exact depth `N`
   (and `exhaustiveHybridTree N w` with `directDepth = N`, `npDepth = 0`, `emptyConsistent`) that
   returns `none` on `emptyOracle N` and `some wStar` on every single-needle oracle
   `needleOracle wStar`, proving that the `T + q * w ≥ 2 ^ n` barrier of
   `it89_search_vs_np_decision_query_lb` is unconditionally tight at `T = 2 ^ n, q = 0`!
   Also constructs the promised-needle variant `promisedExhaustiveTree N` of depth `N - 1`
   matching `T + q * w + 1 ≥ 2 ^ n` (`it89_promised_exhaustive_search_tight`).

2. **Sharpness 2 — Prefix Decision Oracle Collapse to Exact `n` Queries
   (`it89_prefix_decision_oracle_n_queries`):**
   For any single-needle oracle `O` on `{0, 1}^n` (`∃ wStar : Fin (2 ^ n), ∀ w, w.length = n →
   O w = decide (w = finToWord n wStar)`), equipping the searcher with the natural prefix-membership
   decision oracle `needlePrefixOracle n O u := (allWords (n - u.length)).any (fun v => O (u ++ v))`
   drops the search query complexity exponentially from `2 ^ n` to **exact `n`** adaptive queries
   (recovering `finToWord n wStar` identically via `prefixSearchTree [] n` and `prefixSearchProg`).

3. **Sharpness 3 — Width-`w` Unstructured `NP` Query Information Ceiling
   (`it89_unstructured_np_query_width_sharp`):**
   Answering `q` unstructured width-`w` `NP`-decision queries (with `T = 0` direct queries) reveals
   or rules out at most `q * w` needle positions, leaving at least `N - q * w` completely hidden,
   indistinguishable positions whenever `q * w < N`; moreover, for every `w ≥ 1`, `⌈N / w⌉`
   block-disjoint width-`w` `NP` queries suffice (`it89_width_w_np_queries_upper_bound`), proving
   the `q * w ≥ N` scaling is exact!

4. **Executable `decide`-Checked Finite Witnesses (`≥ 4` `decide` Theorems on `N = 8 = 2³`):**
   - `witness_n8_three_direct_queries_defeated`: on `N = 8`, every deterministic `≤ 3`-query
     direct searcher faces an explicit adversary leaving `≥ 5` surviving needles (checked over all
     `3`-element query subsets of `Fin 8` by `decide`);
   - `witness_n8_hybrid_t2_q2_w2_defeated`: on `N = 8` with `T = 2` direct queries and `q = 2`
     width-`2` `NP` queries (`T + q * w = 6 < 8`), every combination of `2` direct coordinates
     and `2` width-`2` exposed pairs leaves `≥ 2` indistinguishable needle positions (`decide`);
   - `witness_n8_prefix_search_exact_3_queries`: `3`-query adaptive binary prefix search recovers
     ALL `8` planted needles in `{0, 1}³` with exact query trace length `3` (`decide`);
   - `witness_n8_exhaustive_search_exact_8_queries`: `8`-query exhaustive search returns `none` on
     `emptyOracle 8` and `some wStar` on ALL `8` planted needles in `Fin 8` with depth `8` (`decide`);
   - `witness_n8_width2_four_block_queries_tight`: `4` width-`2` disjoint block queries cover all
     `8` needles in `Fin 8` while `3` width-`2` queries leave `≥ 2` hidden needles (`decide`).
-/

set_option autoImplicit false

namespace PNP.IT89

/-! ## Section 1: Sharpness 1 — Exhaustive `N`-Query Search Tightness (`T = 2 ^ n`) -/

/-- Structural recursion helper probing coordinates `N - rem, ..., N - 1` sequentially, returning
`some i` on the first coordinate `i` where `O i = true` and `none` if all return `false`. -/
def exhaustiveHybridTreeGo (N w : Nat) : (rem : Nat) → rem ≤ N →
    HybridSearchTree N w (Option (Fin N))
  | 0, _ => .leaf none
  | rem + 1, hrem =>
      let i : Fin N := ⟨N - (rem + 1), by omega⟩
      .directQuery i (exhaustiveHybridTreeGo N w rem (by omega)) (.leaf (some i))

/-- Exhaustive `N`-query certified search tree over `Fin N` (`directDepth = N`, `npDepth = 0`). -/
def exhaustiveHybridTree (N w : Nat) : HybridSearchTree N w (Option (Fin N)) :=
  exhaustiveHybridTreeGo N w N (le_refl N)

private theorem exhaustiveHybridTreeGo_props (N w : Nat) (rem : Nat) (hrem : rem ≤ N) :
    let t := exhaustiveHybridTreeGo N w rem hrem
    t.directDepth = rem ∧
    t.npDepth = 0 ∧
    t.emptyConsistent ∧
    t.eval (emptyOracle N) = none ∧
    (∀ wStar : Fin N, N - rem ≤ wStar.val → t.eval (needleOracle wStar) = some wStar) := by
  induction rem with
  | zero =>
      refine ⟨rfl, rfl, trivial, rfl, fun wStar hw => ?_⟩
      omega
  | succ rem ih =>
      have hrec := ih (by omega)
      simp only [exhaustiveHybridTreeGo]
      refine ⟨?_, ?_, ⟨hrec.2.2.1, trivial⟩, ?_, fun wStar hw => ?_⟩
      · simp only [HybridSearchTree.directDepth, hrec.1]
        omega
      · simp only [HybridSearchTree.npDepth, hrec.2.1, Nat.max_self]
      · simp only [HybridSearchTree.eval, emptyOracle_apply, Bool.false_eq_true, ↓reduceIte]
        exact hrec.2.2.2.1
      · by_cases hkw : N - (rem + 1) = wStar.val
        · have hfin : (⟨N - (rem + 1), by omega⟩ : Fin N) = wStar := Fin.ext hkw
          simp only [HybridSearchTree.eval, hfin, needleOracle_self, ↓reduceIte]
        · have hne : (⟨N - (rem + 1), by omega⟩ : Fin N) ≠ wStar :=
            fun h => hkw (congrArg Fin.val h)
          simp only [HybridSearchTree.eval, needleOracle_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact hrec.2.2.2.2 wStar (by omega)

/-- **Sharpness 1 (`it89_exhaustive_search_tight`):**
On `{0, 1}^n` (`N = 2 ^ n`), the explicit deterministic search tree
`exhaustiveHybridTree (2 ^ n) w` uses exact `T = 2 ^ n` direct oracle queries and `q = 0`
`NP`-decision queries, is `emptyConsistent`, returns `none` on `emptyOracle (2 ^ n)`, and returns
`some wStar` on every single-needle oracle `needleOracle wStar` — proving the `2 ^ n ≤ T + q * w`
lower bound of `it89_search_vs_np_decision_query_lb` is unconditionally tight! -/
theorem it89_exhaustive_search_tight (n w : Nat) :
    let t := exhaustiveHybridTree (2 ^ n) w
    t.directDepth = 2 ^ n ∧
    t.npDepth = 0 ∧
    t.emptyConsistent ∧
    t.eval (emptyOracle (2 ^ n)) = none ∧
    (∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = some wStar) := by
  have h := exhaustiveHybridTreeGo_props (2 ^ n) w (2 ^ n) (le_refl _)
  simpa [exhaustiveHybridTree] using h

/-- Structural recursion helper for promised single-needle search probing `N - 1 - rem, ..., N - 2`
and deducing `N - 1` if all return `false`. -/
def promisedExhaustiveTreeGo (N w : Nat) (hN : 0 < N) : (rem : Nat) → rem + 1 ≤ N →
    HybridSearchTree N w (Fin N)
  | 0, _ => .leaf ⟨N - 1, by omega⟩
  | rem + 1, hrem =>
      let i : Fin N := ⟨N - 1 - (rem + 1), by omega⟩
      .directQuery i (promisedExhaustiveTreeGo N w hN rem (by omega)) (.leaf i)

/-- Exhaustive `(N - 1)`-query search tree under the promise that a unique needle exists in
`Fin N` (when `0 < N`): probes `0, 1, ..., N - 2` and deduces `N - 1` if all return `false`. -/
def promisedExhaustiveTree (N w : Nat) (hN : 0 < N) : HybridSearchTree N w (Fin N) :=
  promisedExhaustiveTreeGo N w hN (N - 1) (by omega)

private theorem promisedExhaustiveTreeGo_props (N w : Nat) (hN : 0 < N)
    (rem : Nat) (hrem : rem + 1 ≤ N) :
    let t := promisedExhaustiveTreeGo N w hN rem hrem
    t.directDepth = rem ∧
    t.npDepth = 0 ∧
    (∀ wStar : Fin N, N - 1 - rem ≤ wStar.val → t.eval (needleOracle wStar) = wStar) := by
  induction rem with
  | zero =>
      refine ⟨rfl, rfl, fun wStar hw => ?_⟩
      simp only [promisedExhaustiveTreeGo, HybridSearchTree.eval]
      apply Fin.ext
      dsimp only
      omega
  | succ rem ih =>
      have hrec := ih (by omega)
      simp only [promisedExhaustiveTreeGo]
      refine ⟨?_, ?_, fun wStar hw => ?_⟩
      · simp only [HybridSearchTree.directDepth, hrec.1]
        omega
      · simp only [HybridSearchTree.npDepth, hrec.2.1, Nat.max_self]
      · by_cases hkw : N - 1 - (rem + 1) = wStar.val
        · have hfin : (⟨N - 1 - (rem + 1), by omega⟩ : Fin N) = wStar := Fin.ext hkw
          simp only [HybridSearchTree.eval, hfin, needleOracle_self, ↓reduceIte]
        · have hne : (⟨N - 1 - (rem + 1), by omega⟩ : Fin N) ≠ wStar :=
            fun h => hkw (congrArg Fin.val h)
          simp only [HybridSearchTree.eval, needleOracle_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact hrec.2.2 wStar (by omega)

/-- **Promised Tightness (`it89_promised_exhaustive_search_tight`):**
Under the unique-needle promise on `{0, 1}^n`, `2 ^ n - 1` direct queries suffice (`T + 1 = 2 ^ n`),
matching `it89_promised_search_vs_np_decision_query_lb` with zero slack! -/
theorem it89_promised_exhaustive_search_tight (n w : Nat) :
    let t := promisedExhaustiveTree (2 ^ n) w (Nat.pow_pos (by omega))
    t.directDepth = 2 ^ n - 1 ∧
    t.npDepth = 0 ∧
    (∀ wStar : Fin (2 ^ n), t.eval (needleOracle wStar) = wStar) := by
  have h := promisedExhaustiveTreeGo_props (2 ^ n) w (Nat.pow_pos (by omega)) (2 ^ n - 1) (by
    have := Nat.pow_pos (a := 2) (n := n) (by omega)
    omega)
  simpa [promisedExhaustiveTree] using h

/-! ## Section 2: Sharpness 2 — Prefix Decision Oracle Collapses Search to Exact `n` Queries -/

/-- Exact prefix-membership decision oracle for a length-`n` needle oracle `O : Oracle`:
returns `true` on prefix `u` iff some suffix `v` of length `n - u.length` makes `O (u ++ v) = true`. -/
def needlePrefixOracle (n : Nat) (O : Oracle) (u : Word) : Bool :=
  (allWords (n - u.length)).any (fun v => O (u ++ v))

/-- `needlePrefixOracle n O` satisfies `IsPrefixOracle n (fun w => O w = true)`. -/
theorem needlePrefixOracle_isPrefixOracle (n : Nat) (O : Oracle) :
    IsPrefixOracle n (fun w => O w = true) (needlePrefixOracle n O) := by
  intro u hu
  simp only [needlePrefixOracle, List.any_eq_true, mem_allWords_iff]
  constructor
  · rintro ⟨v, hvlen, hO⟩
    exact ⟨v, by omega, hO⟩
  · rintro ⟨v, hvlen, hO⟩
    exact ⟨v, by omega, hO⟩

/-- **Sharpness 2 (`it89_prefix_decision_oracle_n_queries`):**
Adding prefix-membership decision queries `needlePrefixOracle n O` drops single-needle search on
`{0, 1}^n` exponentially from `2 ^ n` queries down to **exact `n`** adaptive queries, recovering
the exact planted needle `finToWord n wStar` both via `prefixSearchTree [] n` and via the concrete
clocked `OracleProg` `prefixSearchProg`! -/
theorem it89_prefix_decision_oracle_n_queries (n : Nat) (O : Oracle) (wStar : Fin (2 ^ n))
    (hUnique : ∀ w : Word, w.length = n → O w = decide (w = finToWord n wStar)) :
    let D := needlePrefixOracle n O
    let t := prefixSearchTree [] n
    let r := runProg D (12 * n + 8) prefixSearchProg (unary n)
    t.depth = n ∧
    (t.trace D).length = n ∧
    t.eval D = finToWord n wStar ∧
    r.halted = true ∧
    r.queries.length = n ∧
    r.output = finToWord n wStar := by
  have hEx : ∃ w : Word, w.length = n ∧ O w = true :=
    ⟨finToWord n wStar, finToWord_length n wStar, by
      rw [hUnique _ (finToWord_length n wStar)]; simp⟩
  have hself := it89_self_reducible_search_poly_overhead n 1 (fun w => O w = true)
    (needlePrefixOracle n O) (needlePrefixOracle_isPrefixOracle n O) hEx
  have hout_eq : (prefixSearchTree [] n).eval (needlePrefixOracle n O) = finToWord n wStar := by
    have hO := hself.2.2.2.2.1
    rw [hUnique _ hself.2.2.2.1, decide_eq_true_eq] at hO
    exact hO
  refine ⟨hself.1, hself.2.1, hout_eq, hself.2.2.2.2.2.1, hself.2.2.2.2.2.2.2.1, ?_⟩
  rw [hself.2.2.2.2.2.2.1, hout_eq]

/-! ## Section 3: Sharpness 3 — Width-`w` Unstructured `NP` Query Information Ceiling -/

/-- **Sharpness 3a (`it89_unstructured_np_query_width_sharp`):**
Any adaptive searcher using `T = 0` direct queries and at most `q` unstructured width-`w`
`NP`-decision queries (`t.directDepth = 0`, `t.npDepth ≤ q`) reveals/rules out at most `q * w`
coordinates, leaving at least `N - q * w` completely hidden, mutually indistinguishable needle
positions on which `t` returns the exact same output! In particular:
- For width `w = 1`, each unstructured `NP` query exposes at most `1` coordinate (`N - q` hidden);
- Whenever `q * w < N`, at least `1` needle remains hidden; whenever `q * w + 1 < N`, at least `2`
  distinct needles remain indistinguishable. -/
theorem it89_unstructured_np_query_width_sharp {N w q : Nat} {β : Type}
    (t : HybridSearchTree N w β) (hNoDirect : t.directDepth = 0) (hNP : t.npDepth ≤ q) :
    let res := runAdversary t ∅
    let survivors : Finset (Fin N) := Finset.univ \ res.2
    res.2.card ≤ q * w ∧
    N - q * w ≤ survivors.card ∧
    (∀ wStar ∈ survivors, t.eval (needleOracle wStar) = res.1) := by
  have h := it89_single_needle_hiding_lemma t
  have hqw : t.directDepth + t.npDepth * w ≤ q * w := by
    rw [hNoDirect, Nat.zero_add]
    exact Nat.mul_le_mul_right w hNP
  refine ⟨Nat.le_trans h.1 hqw, Nat.le_trans (Nat.sub_le_sub_left hqw N) h.2.1, h.2.2⟩

/-- Block membership width-`w` `NP`-decision query testing whether a planted needle lies in the
half-open coordinate block `[k, min (k + w) N)`. -/
def blockRangeQuery (N w k : Nat) : BlockDecisionQuery N w where
  pred := fun O => (List.finRange N).any (fun i => decide (k ≤ i.val ∧ i.val < k + w) && O i)
  defaultAns := false
  exposed := Finset.univ.filter (fun i : Fin N => k ≤ i.val ∧ i.val < k + w)
  exposed_card_le := by
    let f : {i : Fin N // k ≤ i.val ∧ i.val < k + w} → Fin w :=
      fun x => ⟨x.val.val - k, by omega⟩
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply Fin.ext
      have hval : x.val.val - k = y.val.val - k := congrArg Fin.val hxy
      have hx := x.property
      have hy := y.property
      omega
    have hcard := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_subtype, Fintype.card_fin] using hcard
  hides := fun wStar hw => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [List.any_eq_false]
    intro i _
    by_cases heq : i = wStar
    · subst heq
      simp only [needleOracle_self, Bool.and_true, decide_eq_true_eq]
      exact hw
    · simp only [needleOracle_ne heq, Bool.and_false, Bool.false_eq_true, not_false_eq_true]

/-- `blockRangeQuery N w k` agrees with `false` on `emptyOracle N`. -/
theorem blockRangeQuery_empty (N w k : Nat) :
    (blockRangeQuery N w k).pred (emptyOracle N) = false := by
  simp [blockRangeQuery]

/-- `blockRangeQuery N w k` returns `true` on `needleOracle wStar` iff `k ≤ wStar.val < k + w`. -/
theorem blockRangeQuery_needle (N w k : Nat) (wStar : Fin N) :
    (blockRangeQuery N w k).pred (needleOracle wStar) = decide (k ≤ wStar.val ∧ wStar.val < k + w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [blockRangeQuery, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    needleOracle_apply]
  constructor
  · rintro ⟨i, _, hrange, rfl⟩
    exact hrange
  · intro hrange
    exact ⟨wStar, List.mem_finRange wStar, hrange, rfl⟩

/-- **Sharpness 3b (`it89_width_w_block_cover_upper_bound`):**
For `w ≥ 1`, partitioning `Fin N` into `q = (N + w - 1) / w` consecutive blocks of size `≤ w`
gives `q` `blockRangeQuery N w` queries such that every needle `wStar ∈ Fin N` is detected by one
of the `q` queries (and `0` needles are detected on `emptyOracle N`), showing that the `q * w ≥ N`
scaling of `it89_block_search_query_lower_bound` is sharp up to the `+ (w - 1)` ceiling term! -/
theorem it89_width_w_block_cover_upper_bound (N w : Nat) (hw : 1 ≤ w) :
    let q := (N + w - 1) / w
    N ≤ q * w ∧
    (∀ j < q, (blockRangeQuery N w (j * w)).pred (emptyOracle N) = false) ∧
    (∀ wStar : Fin N, ∃ j < q, (blockRangeQuery N w (j * w)).pred (needleOracle wStar) = true) := by
  dsimp only
  have hcov : N ≤ (N + w - 1) / w * w := by
    have hmod := Nat.div_add_mod (N + w - 1) w
    have hlt : (N + w - 1) % w < w := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hmod
    omega
  refine ⟨hcov, fun j _ => blockRangeQuery_empty N w (j * w), fun wStar => ?_⟩
  refine ⟨wStar.val / w, ?_, ?_⟩
  · have hlt : wStar.val < N := wStar.isLt
    have hle : wStar.val + w ≤ N + w - 1 := by omega
    have hdiv : wStar.val / w + 1 ≤ (N + w - 1) / w := by
      have h1 : (wStar.val + w) / w = wStar.val / w + 1 := Nat.add_div_right _ (by omega)
      rw [← h1]
      exact Nat.div_le_div_right hle
    omega
  · rw [blockRangeQuery_needle, decide_eq_true_eq]
    have hmod := Nat.div_add_mod wStar.val w
    have hlt : wStar.val % w < w := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hmod
    omega

/-! ## Section 4: Executable `decide`-Checked Finite Witnesses (`N = 8 = 2³`) -/

/-- **Executable `decide` Witness 1 (`witness_n8_three_direct_queries_defeated`):**
On `N = 8` (`{0, 1}³`), EVERY choice of `3` direct oracle queries `q₁, q₂, q₃ : Fin 8` leaves
at least `5` completely untouched needle positions (`Fin 8` elements distinct from `q₁, q₂, q₃`),
defeating every `≤ 3`-query direct searcher against a single planted needle! -/
theorem witness_n8_three_direct_queries_defeated :
    ∀ q₁ q₂ q₃ : Fin 8,
      5 ≤ ((List.finRange 8).filter fun w : Fin 8 =>
        decide (w ≠ q₁ ∧ w ≠ q₂ ∧ w ≠ q₃)).length := by
  decide

/-- **Executable `decide` Witness 2 (`witness_n8_hybrid_t2_q2_w2_defeated`):**
On `N = 8` (`{0, 1}³`), for `T = 2` direct queries (`d₁, d₂ : Fin 8`) and `q = 2` width-`2` block
`NP` queries (`blockRangeQuery 8 2 (2 * j₁)` and `blockRangeQuery 8 2 (2 * j₂)` — so
`T + q * w = 2 + 2 * 2 = 6 < 8`):
1. Across ALL `8 * 8 * 4 * 4 = 1,024` choices of `(d₁, d₂, j₁, j₂)`, at least `2` distinct needle
   positions in `Fin 8` evade both direct queries and both width-`2` `NP` queries;
2. Concretely, for `d₁ = 0, d₂ = 1`, `Q₁ = blockRangeQuery 8 2 2`, `Q₂ = blockRangeQuery 8 2 4`,
   the two surviving needles `6, 7 : Fin 8` are completely indistinguishable from `emptyOracle 8`
   on all `4` queries! -/
theorem witness_n8_hybrid_t2_q2_w2_defeated :
    (∀ (d₁ d₂ : Fin 8) (j₁ j₂ : Fin 4),
      2 ≤ ((List.finRange 8).filter fun w : Fin 8 =>
        decide (w ≠ d₁ ∧ w ≠ d₂ ∧
          (blockRangeQuery 8 2 (2 * j₁.val)).pred (needleOracle w) = false ∧
          (blockRangeQuery 8 2 (2 * j₂.val)).pred (needleOracle w) = false)).length) ∧
    (let w₆ : Fin 8 := ⟨6, by decide⟩
     let w₇ : Fin 8 := ⟨7, by decide⟩
     let d₀ : Fin 8 := ⟨0, by decide⟩
     let d₁ : Fin 8 := ⟨1, by decide⟩
     let Q₁ := blockRangeQuery 8 2 2
     let Q₂ := blockRangeQuery 8 2 4
     w₆ ≠ w₇ ∧
     needleOracle w₆ d₀ = false ∧ needleOracle w₆ d₁ = false ∧
     Q₁.pred (needleOracle w₆) = false ∧ Q₂.pred (needleOracle w₆) = false ∧
     needleOracle w₇ d₀ = false ∧ needleOracle w₇ d₁ = false ∧
     Q₁.pred (needleOracle w₇) = false ∧ Q₂.pred (needleOracle w₇) = false) := by
  decide

/-- **Executable `decide` Witness 3 (`witness_n8_prefix_search_exact_3_queries`):**
On `{0, 1}³` (`N = 8`), `3`-query adaptive binary prefix search (`prefixSearchTree [] 3`)
recovers ALL `8` planted needles `wStar : Fin 8` exactly while issuing exact `3` prefix queries
along every path! -/
theorem witness_n8_prefix_search_exact_3_queries :
    ∀ wStar : Fin 8,
      let O : Oracle := fun w => decide (w = finToWord 3 wStar)
      let D : Oracle := needlePrefixOracle 3 O
      (prefixSearchTree [] 3).depth = 3 ∧
      ((prefixSearchTree [] 3).trace D).length = 3 ∧
      (prefixSearchTree [] 3).eval D = finToWord 3 wStar := by
  decide

/-- **Executable `decide` Witness 4 (`witness_n8_exhaustive_search_exact_8_queries`):**
On `N = 8` (`{0, 1}³`), the concrete `8`-query exhaustive search tree `exhaustiveHybridTree 8 0`
has exact direct depth `8` and `NP` depth `0`, returns `none` on `emptyOracle 8`, and recovers
`some wStar` on ALL `8` planted needles `wStar : Fin 8`! -/
theorem witness_n8_exhaustive_search_exact_8_queries :
    let t := exhaustiveHybridTree 8 0
    t.directDepth = 8 ∧
    t.npDepth = 0 ∧
    t.eval (emptyOracle 8) = none ∧
    (∀ wStar : Fin 8, t.eval (needleOracle wStar) = some wStar) := by
  decide

/-- **Executable `decide` Witness 5 (`witness_n8_width2_four_block_queries_tight`):**
On `N = 8` (`{0, 1}³`) with width `w = 2`:
- `4` disjoint width-`2` block queries (`blockRangeQuery 8 2 (2 * j)` for `j ∈ {0, 1, 2, 3}`) all
  return `false` on `emptyOracle 8` and detect every planted needle `wStar : Fin 8` (tight at
  `q * w = 4 * 2 = 8`);
- Meanwhile, across ALL `4³ = 64` triples `(j₁, j₂, j₃) : Fin 4 × Fin 4 × Fin 4` of width-`2`
  block queries (`q * w = 6 < 8`), at least `2` needles in `Fin 8` remain completely undetected! -/
theorem witness_n8_width2_four_block_queries_tight :
    (∀ j : Fin 4, (blockRangeQuery 8 2 (2 * j.val)).pred (emptyOracle 8) = false) ∧
    (∀ wStar : Fin 8,
      (List.finRange 4).any (fun j : Fin 4 =>
        (blockRangeQuery 8 2 (2 * j.val)).pred (needleOracle wStar)) = true) ∧
    (∀ j₁ j₂ j₃ : Fin 4,
      2 ≤ ((List.finRange 8).filter fun w : Fin 8 =>
        decide ((blockRangeQuery 8 2 (2 * j₁.val)).pred (needleOracle w) = false ∧
          (blockRangeQuery 8 2 (2 * j₂.val)).pred (needleOracle w) = false ∧
          (blockRangeQuery 8 2 (2 * j₃.val)).pred (needleOracle w) = false)).length) := by
  decide

end PNP.IT89
