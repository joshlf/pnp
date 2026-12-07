/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Beig89OracleHierarchySeparationCore
import Mathlib.Data.Fintype.Prod

/-!
# Beigel (1989) Sharpness Contrasts & Kernel-Checked Executable Witnesses

This module establishes the structural sharpness boundaries of Richard Beigel's 1989 bounded-path
relativized separations (*"On the relativized power of additional accepting paths"*, *4th IEEE
SCT '89*, pp. 216–224, `doi:10.1109/sct.1989.41827`), together with five executable
kernel-checked (`decide`) witnesses:

1. **Collapse Under `P^O = NP^O` (`beig89_p_eq_np_collapses_upk_fewp`):**
   Whenever `P^O = NP^O`, the entire hierarchy `P^O = UP_1^O = UP_2^O = ... = FewP^O = NP^O`
   collapses, so no unconditional separation of `UP_k` from `UP_{k+1}` or `FewP` from `NP` can be
   established without resolving `P vs NP`.
2. **Exact Sharpness of the Mutual Non-Interference Threshold (`beig89_small_domain_breaks_independent_set`):**
   - *Graph-theoretic tightness to the exact vertex (`± 0`):* `m - 1` disjoint copies of the
     regular cyclic tournament `T_{2t+1}` form an `N = (m - 1) * (2 * t + 1)`-vertex directed
     graph of out-degree `= t` in which EVERY independent set has size `≤ m - 1 < m`.
   - *Query-budget collapse when `t = N`:* On any finite domain `Fin N`, a canonical
     lexicographically-first scanner querying all `N` indices decides `(∃ w, O w = true)` with at
     most `1` accepting path regardless of how many witnesses `O` contains, demonstrating why
     `t(n) ≪ 2^n` is essential.
3. **Necessity of the Accepting-Path Promise (`beig89_promise_violation_sharpness`):**
   Every clocked nondeterministic machine deciding `bandLang (k + 2) unifiedOracle` must exceed
   `k` accepting paths on some input (violating the `UP_k` promise), whereas dropping the `≤ k`
   promise immediately admits `bandProg (k + 2)` in `NP^{unifiedOracle}` (with `≤ k + 1` paths).
4. **Five Kernel-Checked `decide` Witnesses:**
   - `beig89_witness_greedy_indep_10`: `3` mutually non-interfering vertices in a `10`-vertex
     out-degree-`≤ 1` directed graph;
   - `beig89_witness_up1_vs_up2_promise_break`: concrete `1`-query `NondetOracleProg` on `{0, 1}³`
     whose two mutually non-interfering singleton paths fire simultaneously on `{w₁, w₂}`, yielding
     `accPaths = 2 > 1`;
   - `beig89_witness_up2_union_inter_closure`: concrete `UP_2` `unionProg` (`2 + 2 = 4`) and
     `interProg` (`2 * 2 = 4`) path-count verification;
   - `beig89_witness_lex_first_collapse_fin4`: exhaustive `16`-subset verification that `4`-query
     canonicalization on `Fin 4` achieves `≤ 1` accepting path on every subset;
   - `beig89_witness_tournament_sharp_6`: exhaustive `6³`-triple verification that `2` disjoint
     directed `3`-cycles (`N = 6 = (3 - 1) * (2 * 1 + 1)`, out-degree `1`) have no `3`-element
     independent set.
-/

set_option autoImplicit false

namespace PNP.Beig89

/-! ## Section 1: Sharpness Contrast 1 — `P^O = NP^O` Collapses the Entire Hierarchy -/

/-- **Sharpness Contrast 1 (`beig89_p_eq_np_collapses_upk_fewp`):**
If `P^O = NP^O` relative to an oracle `O`, then for every `k ≥ 1` and every language `L`,
`P^O = UP^O = UP_k^O = FewP^O = NP^O` (and `UP_k^O = co-UP_k^O`, `FewP^O = co-FewP^O`). -/
theorem beig89_p_eq_np_collapses_upk_fewp (O : Word → Bool)
    (hEq : ∀ L : Word → Bool, InNPRel O L → InPRel O L) :
    (∀ L : Word → Bool,
      (InPRel O L ↔ InUPRel O L) ∧
      (∀ k : Nat, 1 ≤ k → (InUPRel O L ↔ InUPkRel k O L)) ∧
      (∀ k : Nat, 1 ≤ k → (InUPkRel k O L ↔ InFewPRel O L)) ∧
      (InFewPRel O L ↔ InNPRel O L)) ∧
    (∀ k : Nat, 1 ≤ k → ∀ L : Word → Bool, InUPkRel k O L → InUPkRel k O (fun x => !L x)) ∧
    (∀ L : Word → Bool, InFewPRel O L → InFewPRel O (fun x => !L x)) := by
  have hNP_to_P : ∀ L, InNPRel O L → InPRel O L := hEq
  have hP_to_UPk : ∀ k, 1 ≤ k → ∀ L, InPRel O L → InUPkRel k O L := fun k hk L hP =>
    inUPkRel_mono hk (inPRel_subset_inUPRel hP)
  refine ⟨fun L => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨inPRel_subset_inUPRel,
           fun h => hNP_to_P L (inFewPRel_subset_inNPRel (inUPkRel_subset_inFewPRel h))⟩
  · intro k hk
    exact ⟨inUPkRel_mono hk,
           fun h => inPRel_subset_inUPRel
             (hNP_to_P L (inFewPRel_subset_inNPRel (inUPkRel_subset_inFewPRel h)))⟩
  · intro k hk
    exact ⟨inUPkRel_subset_inFewPRel,
           fun h => hP_to_UPk k hk L (hNP_to_P L (inFewPRel_subset_inNPRel h))⟩
  · exact ⟨inFewPRel_subset_inNPRel,
           fun h => inUPkRel_subset_inFewPRel (inPRel_subset_inUPRel (hNP_to_P L h))⟩
  · intro k hk L hL
    have hP : InPRel O L :=
      hNP_to_P L (inFewPRel_subset_inNPRel (inUPkRel_subset_inFewPRel hL))
    exact hP_to_UPk k hk _ (inPRel_compl hP)
  · intro L hL
    have hP : InPRel O L := hNP_to_P L (inFewPRel_subset_inNPRel hL)
    exact inUPkRel_subset_inFewPRel (inPRel_subset_inUPRel (inPRel_compl hP))

/-- Immediate barrier corollary: separating ANY adjacent pair in `P^O ⊆ UP_1^O ⊆ UP_k^O ⊆ FewP^O ⊆ NP^O`
forces `P^O ≠ NP^O`. -/
theorem beig89_any_upk_separation_implies_p_ne_np (O : Word → Bool)
    (hSep : (∃ k ≥ 1, ∃ L, InUPkRel (k + 1) O L ∧ ¬ InUPkRel k O L) ∨
            (∃ L, InNPRel O L ∧ ¬ InFewPRel O L)) :
    ¬ (∀ L : Word → Bool, InNPRel O L → InPRel O L) := by
  intro hEq
  have hcol := (beig89_p_eq_np_collapses_upk_fewp O hEq).1
  rcases hSep with ⟨k, hk, L, h1, h0⟩ | ⟨L, h1, h0⟩
  · have hFew : InFewPRel O L := inUPkRel_subset_inFewPRel h1
    exact h0 (((hcol L).2.2.1 k hk).mpr hFew)
  · exact h0 (((hcol L).2.2.2).mpr h1)

/-! ## Section 2: Sharpness Contrast 2 — Tightness of `N > (m - 1)(2t + 1)` & Full-Query Collapse -/

/-- Disjoint union of `b` copies of the regular cyclic tournament `T_{2t+1}` on
`Fin b × Fin (2 * t + 1)`: vertex `(c, i)` has directed edges to
`(c, (i + d) mod (2 * t + 1))` for `1 ≤ d ≤ t`. -/
def cyclicTournamentAdj (b t : Nat) (v : Fin b × Fin (2 * t + 1)) :
    Finset (Fin b × Fin (2 * t + 1)) :=
  (Finset.range t).image fun d =>
    (v.1, ⟨(v.2.val + d + 1) % (2 * t + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/-- Every vertex in `cyclicTournamentAdj b t` has out-degree at most `t` (in fact exactly `t`). -/
theorem cyclicTournamentAdj_card_le (b t : Nat) (v : Fin b × Fin (2 * t + 1)) :
    (cyclicTournamentAdj b t v).card ≤ t := by
  unfold cyclicTournamentAdj
  exact le_trans Finset.card_image_le (by simp)

/-- Within any single tournament block `c`, any two distinct vertices have a directed edge in
at least one direction. -/
theorem cyclicTournamentAdj_complete_in_block (b t : Nat) (c : Fin b)
    (i j : Fin (2 * t + 1)) (hij : i ≠ j) :
    (c, j) ∈ cyclicTournamentAdj b t (c, i) ∨
    (c, i) ∈ cyclicTournamentAdj b t (c, j) := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · by_cases hd : j.val - i.val ≤ t
    · left
      unfold cyclicTournamentAdj
      rw [Finset.mem_image]
      refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · rfl
      · dsimp only
        have hsum : i.val + (j.val - i.val - 1) + 1 = j.val := by omega
        rw [hsum, Nat.mod_eq_of_lt j.isLt]
    · right
      unfold cyclicTournamentAdj
      rw [Finset.mem_image]
      refine ⟨(2 * t + 1) - (j.val - i.val) - 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · rfl
      · dsimp only
        have hsum : j.val + (2 * t + 1 - (j.val - i.val) - 1) + 1 = i.val + (2 * t + 1) := by
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hgt : j.val < i.val := by omega
    by_cases hd : i.val - j.val ≤ t
    · right
      unfold cyclicTournamentAdj
      rw [Finset.mem_image]
      refine ⟨i.val - j.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · rfl
      · dsimp only
        have hsum : j.val + (i.val - j.val - 1) + 1 = i.val := by omega
        rw [hsum, Nat.mod_eq_of_lt i.isLt]
    · left
      unfold cyclicTournamentAdj
      rw [Finset.mem_image]
      refine ⟨(2 * t + 1) - (i.val - j.val) - 1, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · rfl
      · dsimp only
        have hsum : i.val + (2 * t + 1 - (i.val - j.val) - 1) + 1 = j.val + (2 * t + 1) := by
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Every independent set in the `b`-block cyclic tournament of `b * (2 * t + 1)` vertices has
cardinality at most `b` (proving `N > (m - 1) * (2 * t + 1)` is sharp to the single vertex!). -/
theorem cyclicTournament_indep_card_le (b t : Nat) (S : Finset (Fin b × Fin (2 * t + 1)))
    (hind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → v ∉ cyclicTournamentAdj b t u) :
    S.card ≤ b := by
  have hinj : Set.InjOn Prod.fst (S : Set (Fin b × Fin (2 * t + 1))) := by
    intro u hu v hv hfst
    by_contra hne
    rcases u with ⟨c₁, i⟩
    rcases v with ⟨c₂, j⟩
    dsimp only at hfst
    subst hfst
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    rcases cyclicTournamentAdj_complete_in_block b t c₁ i j hij with h1 | h2
    · exact hind (c₁, i) hu (c₁, j) hv hne h1
    · exact hind (c₁, j) hv (c₁, i) hu (Ne.symm hne) h2
  calc S.card
      = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = b := by simp

/-- Canonical lexicographically-first witness acceptor on a finite domain `Fin N` with query
budget `t = N`: accepts witness `w` iff `O w = true` and `O v = false` for all `v < w`. -/
def lexFirstAccept {N : Nat} (O : Fin N → Bool) (w : Fin N) : Bool :=
  O w && (List.finRange N).all (fun v => !(decide (v.val < w.val)) || !(O v))

/-- Unambiguity of `lexFirstAccept`: at most `1` witness in `Fin N` is accepted for EVERY oracle
`O : Fin N → Bool` (even when `|O| = N`). -/
theorem lexFirstAccept_card_le_one {N : Nat} (O : Fin N → Bool) :
    ((List.finRange N).filter (lexFirstAccept O)).length ≤ 1 := by
  have huniq : ∀ w₁ w₂ : Fin N,
      lexFirstAccept O w₁ = true → lexFirstAccept O w₂ = true → w₁ = w₂ := by
    intro w₁ w₂ h1 h2
    simp only [lexFirstAccept, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h1 h2
    have hle1 : w₁.val ≤ w₂.val := by
      rcases h1.2 w₂ (List.mem_finRange w₂) with hle | hf
      · exact hle
      · rw [h2.1] at hf; cases hf
    have hle2 : w₂.val ≤ w₁.val := by
      rcases h2.2 w₁ (List.mem_finRange w₁) with hle | hf
      · exact hle
      · rw [h1.1] at hf; cases hf
    exact Fin.ext (le_antisymm hle1 hle2)
  have hnd : ((List.finRange N).filter (lexFirstAccept O)).Nodup :=
    (List.nodup_finRange N).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [List.mem_toFinset, List.mem_filter] at ha hb
  exact huniq a b ha.2 hb.2

/-- Exact correctness of `lexFirstAccept`: `O` has at least one witness in `Fin N` iff
`lexFirstAccept O` accepts a (unique!) witness in `Fin N`. -/
theorem lexFirstAccept_correct {N : Nat} (O : Fin N → Bool) :
    (∃ w : Fin N, O w = true) ↔
      0 < ((List.finRange N).filter (lexFirstAccept O)).length := by
  rw [List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨w₀, hw₀⟩
    let P : Nat → Prop := fun k => ∃ h : k < N, O ⟨k, h⟩ = true
    have hex : ∃ k, P k := ⟨w₀.val, w₀.isLt, hw₀⟩
    classical
    let kmin := Nat.find hex
    have hkmin_spec : P kmin := Nat.find_spec hex
    obtain ⟨hklt, hOk⟩ := hkmin_spec
    refine ⟨⟨kmin, hklt⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩⟩
    simp only [lexFirstAccept, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine ⟨hOk, fun v _ => ?_⟩
    by_cases hlt : v.val < kmin
    · right
      apply Bool.eq_false_iff.mpr
      intro hOv
      exact Nat.find_min hex hlt ⟨v.isLt, hOv⟩
    · left; omega
  · rintro ⟨w, hw⟩
    simp only [List.mem_filter, lexFirstAccept, Bool.and_eq_true] at hw
    exact ⟨w, hw.2.1⟩

/-- **Sharpness Contrast 2 (`beig89_small_domain_breaks_independent_set`):**
Joint sharpness of the Beigel (1989) adversary threshold and query-budget gap:
1. For every `m ≥ 1` and `t : Nat`, on `N = (m - 1) * (2 * t + 1)` vertices (exactly one vertex
   below `beig89_greedy_independent_set`'s threshold), `cyclicTournamentAdj (m - 1) t` has
   out-degree `≤ t` everywhere yet admits NO independent set of size `m`;
2. On every finite domain `Fin N`, querying all `N` elements via `lexFirstAccept` collapses
   arbitrary multi-witness acceptance (`≤ N` witnesses) down to `≤ 1` accepting path (`UP_1`). -/
theorem beig89_small_domain_breaks_independent_set :
    (∀ (m t : Nat), 1 ≤ m →
      (Finset.univ : Finset (Fin (m - 1) × Fin (2 * t + 1))).card = (m - 1) * (2 * t + 1) ∧
      (∀ v : Fin (m - 1) × Fin (2 * t + 1), (cyclicTournamentAdj (m - 1) t v).card ≤ t) ∧
      ∀ S : Finset (Fin (m - 1) × Fin (2 * t + 1)),
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → v ∉ cyclicTournamentAdj (m - 1) t u) → S.card < m) ∧
    (∀ (N : Nat) (O : Fin N → Bool),
      ((∃ w : Fin N, O w = true) ↔ 0 < ((List.finRange N).filter (lexFirstAccept O)).length) ∧
      ((List.finRange N).filter (lexFirstAccept O)).length ≤ 1) := by
  refine ⟨fun m t hm => ⟨by simp, cyclicTournamentAdj_card_le (m - 1) t, fun S hS => ?_⟩,
          fun N O => ⟨lexFirstAccept_correct O, lexFirstAccept_card_le_one O⟩⟩
  have hle := cyclicTournament_indep_card_le (m - 1) t S hS
  omega

/-! ## Section 3: Sharpness Contrast 3 — Necessity of the `≤ k` Accepting-Path Promise -/

/-- **Sharpness Contrast 3 (`beig89_promise_violation_sharpness`):**
For every `k ≥ 1`, dropping the `≤ k` accepting-path promise makes `bandLang (k + 2) unifiedOracle`
trivially decidable in `NP^{unifiedOracle}` (specifically by `bandProg (k + 2)` with `≤ k + 1`
paths), whereas EVERY clocked nondeterministic machine `M` deciding `bandLang (k + 2) unifiedOracle`
is forced to violate the `≤ k` promise on some input `x` (`k + 1 ≤ accPaths M unifiedOracle x`). -/
theorem beig89_promise_violation_sharpness (k : Nat) (hk : 1 ≤ k) :
    InNPRel unifiedOracle (bandLang (k + 2) unifiedOracle) ∧
    InUPkRel (k + 1) unifiedOracle (bandLang (k + 2) unifiedOracle) ∧
    ∀ M : NondetOracleProg,
      M.decides unifiedOracle (bandLang (k + 2) unifiedOracle) →
      ∃ x : Word, k + 1 ≤ accPaths M unifiedOracle x := by
  refine ⟨bandLang_inNPRel (k + 2) unifiedOracle, bandUpk_inUPkRel hk, fun M hdec => ?_⟩
  by_contra h
  push Not at h
  have hle : ∀ x : Word, accPaths M unifiedOracle x ≤ k := fun x => Nat.lt_succ_iff.mp (h x)
  exact bandUpk_not_inUPkRel hk ⟨M, hdec, hle⟩

/-! ## Section 4: Five Kernel-Checked Executable (`decide`) Witnesses -/

/-- Concrete `10`-vertex directed cycle graph on `Fin 10` (out-degree `1`; `10 > 2 * (2 * 1 + 1)`). -/
def cycle10Adj (v : Fin 10) : List (Fin 10) :=
  [⟨(v.val + 1) % 10, Nat.mod_lt _ (by omega)⟩]

/-- **Kernel-Checked Witness 1 (`beig89_witness_greedy_indep_10`):**
In the `10`-vertex out-degree-`1` directed graph `cycle10Adj` (`10 > (3 - 1) * (2 * 1 + 1) = 6`),
the concrete `3`-element set `{0, 3, 6}` has size `3`, out-degree `≤ 1` everywhere, and pairwise
non-interference (`u ≠ v → v ∉ cycle10Adj u`). -/
theorem beig89_witness_greedy_indep_10 :
    let S : List (Fin 10) := [⟨0, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩]
    S.length = 3 ∧
    S.Nodup ∧
    ((List.finRange 10).all fun v => decide ((cycle10Adj v).length ≤ 1)) = true ∧
    (S.all fun u => S.all fun v => decide (u = v ∨ v ∉ cycle10Adj u)) = true := by
  decide

/-- Concrete `1`-query nondeterministic verifier on `3`-bit witnesses: directly queries the
oracle at witness `w` (register `1`) and accepts iff `O w = true`. -/
def queryWitness3Prog : NondetOracleProg :=
  ⟨.query 0 1, PolyBound.const 4, PolyBound.const 3⟩

/-- **Kernel-Checked Witness 2 (`beig89_witness_up1_vs_up2_promise_break`):**
On `{0, 1}³` with `w₁ = [false, false, false]` and `w₂ = [true, true, true]`, the `1`-query
nondeterministic machine `queryWitness3Prog`:
1. rejects on the empty oracle (`accPaths = 0`),
2. accepts uniquely (`accPaths = 1`) on `{w₁}` without querying `w₂`,
3. accepts uniquely (`accPaths = 1`) on `{w₂}` without querying `w₁`, and
4. exhibits **2 simultaneous accepting paths** (`accPaths = 2 > 1`) on `{w₁, w₂}`, breaking the
   `UP_1` promise! -/
theorem beig89_witness_up1_vs_up2_promise_break :
    let O0 : Word → Bool := fun _ => false
    let w1 : Word := [false, false, false]
    let w2 : Word := [true, true, true]
    let x : Word := [true, true, true]
    let O12 : Word → Bool := fun z => decide (z = w1 ∨ z = w2)
    accPaths queryWitness3Prog O0 x = 0 ∧
    accPaths queryWitness3Prog (oracleInsert O0 w1) x = 1 ∧
    w2 ∉ queryWitness3Prog.queriesOn (oracleInsert O0 w1) x w1 ∧
    accPaths queryWitness3Prog (oracleInsert O0 w2) x = 1 ∧
    w1 ∉ queryWitness3Prog.queriesOn (oracleInsert O0 w2) x w2 ∧
    accPaths queryWitness3Prog O12 x = 2 := by
  decide

/-- Concrete `UP_2` machine accepting both `1`-bit witnesses `[false]` and `[true]` (`accPaths = 2`). -/
def twoPathProg : NondetOracleProg :=
  ⟨.setConst 0 [true], PolyBound.const 4, PolyBound.const 1⟩

/-- **Kernel-Checked Witness 3 (`beig89_witness_up2_union_inter_closure`):**
Exact executable `UP_2` closure check on concrete `NondetOracleProg` instances:
`accPaths twoPathProg = 2`, `accPaths (unionProg twoPathProg twoPathProg) = 4` (`2 + 2 = 4`),
and `accPaths (interProg twoPathProg twoPathProg) = 4` (`2 * 2 = 4`). -/
theorem beig89_witness_up2_union_inter_closure :
    let O0 : Word → Bool := fun _ => false
    accPaths twoPathProg O0 [] = 2 ∧
    accPaths (unionProg twoPathProg twoPathProg) O0 [] = 4 ∧
    accPaths (interProg twoPathProg twoPathProg) O0 [] = 4 := by
  decide

/-- Decodes a `4`-bit mask `mask : Fin 16` into a predicate `Fin 4 → Bool`. -/
def maskToOracle4 (mask : Fin 16) (i : Fin 4) : Bool :=
  (mask.val / (2 ^ i.val)) % 2 == 1

/-- **Kernel-Checked Witness 4 (`beig89_witness_lex_first_collapse_fin4`):**
Exhaustively verifies across all `2^4 = 16` subsets of `Fin 4` that the `4`-query
lexicographically-first scanner `lexFirstAccept` both correctly detects non-emptiness and emits
at most `1` accepting path (`UP_1` collapse when `t = N = 4`). -/
theorem beig89_witness_lex_first_collapse_fin4 :
    ((List.finRange 16).all fun mask =>
      let O := maskToOracle4 mask
      let cnt := ((List.finRange 4).filter (lexFirstAccept O)).length
      let hasWit := (List.finRange 4).any O
      decide (cnt ≤ 1 ∧ (hasWit = true ↔ 0 < cnt))) = true := by
  decide

/-- Concrete `6`-vertex graph (`2` disjoint directed `3`-cycles, out-degree `= 1`,
`N = 6 = (3 - 1) * (2 * 1 + 1)`). -/
def twoTriangles6Adj (v : Fin 6) : List (Fin 6) :=
  if v.val < 3 then
    [⟨(v.val + 1) % 3, by omega⟩]
  else
    [⟨3 + ((v.val - 3 + 1) % 3), by omega⟩]

/-- **Kernel-Checked Witness 5 (`beig89_witness_tournament_sharp_6`):**
Exhaustively verifies over all `6 × 6 × 6 = 216` vertex triples that the `6`-vertex
out-degree-`1` graph `twoTriangles6Adj` (`N = (3 - 1) * (2 * 1 + 1)`) admits NO `3`-element
independent set, witnessing exact sharpness of Beigel's greedy threshold. -/
theorem beig89_witness_tournament_sharp_6 :
    ((List.finRange 6).all fun v => decide ((twoTriangles6Adj v).length = 1)) = true ∧
    ((List.finRange 6).all fun a =>
      (List.finRange 6).all fun b =>
        (List.finRange 6).all fun c =>
          decide (a = b ∨ a = c ∨ b = c ∨
            b ∈ twoTriangles6Adj a ∨ a ∈ twoTriangles6Adj b ∨
            c ∈ twoTriangles6Adj a ∨ a ∈ twoTriangles6Adj c ∨
            c ∈ twoTriangles6Adj b ∨ b ∈ twoTriangles6Adj c)) = true := by
  decide

end PNP.Beig89
