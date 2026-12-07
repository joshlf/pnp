/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KNP23SubstringComplexityDeltaCore
import PNP.SS82BidirectionalMacroAndKP18UniversalityCore
import PNP.KP18StringAttractorNPCompleteAndAccessTheorem
import PNP.GM07SuccinctRedundancyLBTheorem
import PNP.FW65ThueMorseAndAvoidabilityTheorem
import PNP.McM56EntropyOptimalityTheorem
import PNP.KolmogorovRandomStringsCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Repetitiveness Measures Hierarchy, BWT Runs Bridge, and Complexity Atlas

This capstone atlas synthesizes the complete four-module formalization of dictionary-compression
repetitiveness measures—combining Kempa–Prezza (2018), Kociumaka–Navarro–Prezza (2023),
Storer–Szymanski (1982), Navarro–Ochoa–Prezza (2021), and Navarro (2021 Parts I–II)—with a
self-contained sentinel-terminated Burrows–Wheeler Transform (BWT) runs bridge (`γ(T) ≤ 2 · r_$(T)`)
and live cross-module bridges across the repository:

1. **Sentinel-Terminated BWT Runs & Kempa–Prezza Theorem 3.4 (`Section 1`):**
   - Defines a self-contained computable sentinel-terminated suffix array `saDollar T`,
     Burrows–Wheeler transform `bwtDollar T`, and BWT run count `bwtDollarRuns T` (`r_$(T)`) for
     arbitrary linearly ordered alphabets.
   - Proves **Kempa–Prezza (2018) Theorem 3.4** (`kp18_gamma_le_two_bwt_runs`): the BWT run-boundary
     set `bwtRunBoundaryAttractor T` is a valid string attractor of size at most `2 · r_$(T)`,
     establishing `γ(T) ≤ 2 · r_$(T)` unconditionally for every finite string `T`.
   - Proves **bidirectional incomparability between `r_$` and `z_self`**
     (`bwtRuns_vs_lz77Self_bidirectional_incomparability`):
     * `bwtDollarRuns (fibWord 7) = 4 < 6 = lz77SelfSize (fibWord 7)` (length `13`), and
     * `lz77SelfSize db4 ≤ 8 < 16 = bwtDollarRuns db4` on the length-`19` linearized de Bruijn
       word `db4`.
2. **Unified Repetitiveness Measures Hierarchy & Complexity Synthesis (`Section 2`):**
   - Synthesizes `δ(T) ≤ γ(T) ≤ b(T) ≤ z_self(T) ≤ g_rl(T) ≤ g(T)` together with `γ(T) ≤ 2 · r_$(T)`,
     the non-self-overlapping counterexample `z_no(a^{1024}) = 11 > g_rl(a^{1024}) = 3`, the
     `γ/δ = Ω(log n)` separation on `wmWord m` with the Thue–Morse guard `γ(T_4) = γ(T_5) = 4`,
     the Fibonacci `z_self/b = Ω(log n)` separation, `O(γ log(n/γ))`-space `O(log(n/γ))`-time
     attractor block-tree random access, and end-to-end `NP`-completeness of `k`-ATTRACTOR (`k ≥ 2`),
     `MINIMUM STRING ATTRACTOR`, `EMDCP` ([SR22]), and `IMDCP` ([SR23]).
3. **Peano-Free Cross-Trunk Bridges (`Section 3`):**
   - **Succinct Data Structures (`PNP.GM07SuccinctRedundancyLBTheorem`):** Contrasts Kempa–Prezza
     compressed random access over repetitive texts (`O(γ log(n/γ))` space) against Gál–Miltersen
     cell-probe redundancy lower bounds (`r · t = Ω(n)`) for systematic/non-systematic worst-case
     succinct structures.
   - **Combinatorics on Words & Coding (`PNP.FW65ThueMorseAndAvoidabilityTheorem`,
     `PNP.McM56EntropyOptimalityTheorem`):** Unites the Thue–Morse attractor guard
     `γ(T_4) = γ(T_5) = 4` with overlap-freeness, ternary square-freeness, and Kraft–McMillan
     code optimality.
   - **Meta-Complexity & Complexity Barriers (`PNP.KolmogorovRandomStringsCore`,
     `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`,
     `PNP.PichVTC0AndVNC1Unprovability`):** Contrasts dictionary-compression measures (`δ, γ, b,
     z_self, g_rl, g, r_$`) and `NP`-complete optimal compression (`MINIMUM STRING ATTRACTOR`,
     `EMDCP`, `IMDCP`) against Kolmogorov incompressibility (`RK`, `RKt`, `RKS`), relativization /
     natural proofs / algebrization, and bounded-arithmetic witnessing separations.
4. **Isolated Optional Peano Capstone (`Section 4`):**
   - One optional theorem (`repetitiveness_hierarchy_grand_barrier_peano_capstone`) explicitly
     parameterized by `[Entailment.Consistent Peano]`, bridging the unified repetitiveness hierarchy
     to `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Art, Credits & Honest Scope Disclosure

- **Prior Mechanizations & Open Benchmarks:** In Lean 4, string attractors (`StringAttractor`,
  `CircularAttractor`) and LZ77 compression (`LZ77Code`) have prior formalizations in
  https://github.com/google-deepmind/formal-papers , and LZ77 utilities (`LZ77*`) appear in
  https://github.com/cslib-community/cslib-frontier . The `NP`-completeness reductions in
  `PNP.KP18StringAttractorNPCompleteAndAccessTheorem` discharge the three open specifications
  `WantedExt/MinimumStringAttractorWanted.lean`, `WantedExt/ExternalMacroDataCompressionWanted.lean`,
  and `WantedExt/InternalMacroDataCompressionWanted.lean` from
  https://github.com/facebookresearch/atlas-lean .
- **Scope Notes:** `bwtDollarRuns T` counts equal-character runs in the sentinel-terminated BWT
  of `T$ = T ++ [$]` with `$` strictly below all symbols of `T`. The bound `γ(T) ≤ 2 · r_$(T)`
  holds for every string `T` over any linearly ordered alphabet, and our `z_self` vs. `r_$`
  separation exhibits concrete finite witnesses (`fibWord 7` and `db4`). Throughout the hierarchy,
  LZ77 is the self-overlapping variant `z_self` (because non-self-overlapping `z_no` violates
  `z_no ≤ g_rl` on `a^{1024}`), and RLSLP size `g_rl` uses Navarro's (2021) sum-of-RHS-lengths
  measure (`|A → B^k| = 2`).

## References

- D. Kempa and N. Prezza, *At the roots of dictionary compression: string attractors*, Proc. 50th
  Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), pp. 827–838,
  `doi:10.1145/3188745.3188814`.
- T. Kociumaka, G. Navarro, and N. Prezza, *Toward a definitive compressibility measure for
  repetitive sequences*, IEEE Trans. Inf. Theory 69(4):2074–2092, 2023,
  `doi:10.1109/TIT.2022.3224382`.
- J. A. Storer and T. G. Szymanski, *Data compression via textual substitution*, J. ACM
  29(4):928–951, 1982, `doi:10.1145/322344.322346`.
- G. Navarro, C. Ochoa, and N. Prezza, *On the approximation ratio of ordered parsings*, IEEE
  Trans. Inf. Theory 67(2):1008–1026, 2021, `doi:10.1109/TIT.2020.3042746`.
- G. Navarro, *Indexing highly repetitive string collections, Part I: Repetitiveness measures*,
  ACM Comput. Surv. 54(2):29:1–29:31, 2021, `doi:10.1145/3434399`.
- G. Navarro, *Indexing highly repetitive string collections, Part II: Compressed indexes*,
  ACM Comput. Surv. 54(2):26:1–26:31, 2021, `doi:10.1145/3432999`.
-/

namespace PNP.RepetitivenessMeasuresHierarchyAtlas

open PNP.KNP23SubstringComplexityDeltaCore
open PNP.SS82BidirectionalMacroAndKP18UniversalityCore
open PNP.KP18StringAttractorNPCompleteAndAccessTheorem
open PNP.GJ78StrongNP
open PNP.GM07SuccinctCellProbeCore PNP.GM07CodeRedundancyTradeoffCore PNP.GM07SuccinctRedundancyLBTheorem
open PNP.FW65WordPeriodicityCore PNP.FW65LyndonFactorizationCore PNP.FW65ThueMorseAndAvoidabilityTheorem
open PNP.McM56UniqueDecodabilityCore PNP.McM56McMillanAndSardinasCore PNP.McM56EntropyOptimalityTheorem
open PNP.UniversalMachineNKt (Word UnivProg runBMOutput encodeNatBits bitWidth)
open PNP.KolmogorovRandomStringsCore
open PNP.BinaryMachine hiding Word
open PNP.OracleCircuit hiding Word
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.OracleComplexityClasses PNP.CircuitClosureOracle
open PNP.NaturalProofsBarrier hiding Word
open PNP.AlgebrizationBarrier
open PNP.SecondOrderBoundedArith PNP.VTC0AndVNC1KPTWitnessing PNP.PichVTC0AndVNC1Unprovability
open PNP.GrandBarrierSynthesis hiding Word

/-! ## Section 1: Sentinel-Terminated BWT Runs (`r_$`) and Kempa–Prezza Theorem 3.4 (`γ ≤ 2 · r_$`) -/

/-- Decidable total order on `Option α` placing the end-of-string sentinel `none` (`$`) strictly
below every ordinary character `some a`. -/
def optLe {α : Type*} [LinearOrder α] : Option α → Option α → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a ≤ b)

/-- Lexicographic comparison on `List (Option α)` induced by `optLe`. -/
def optListLe {α : Type*} [LinearOrder α] : List (Option α) → List (Option α) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a = b then optListLe u v else optLe a b

/-- `optLe` is reflexive. -/
theorem optLe_refl {α : Type*} [LinearOrder α] (x : Option α) : optLe x x = true := by
  cases x with
  | none => rfl
  | some a => simp [optLe]

/-- `optLe` is total. -/
theorem optLe_total {α : Type*} [LinearOrder α] (x y : Option α) :
    optLe x y = true ∨ optLe y x = true := by
  cases x <;> cases y
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp only [optLe, decide_eq_true_eq]; exact le_total _ _

/-- `optLe` is antisymmetric. -/
theorem optLe_antisymm {α : Type*} [LinearOrder α] {x y : Option α}
    (h1 : optLe x y = true) (h2 : optLe y x = true) : x = y := by
  cases x <;> cases y
  · rfl
  · cases h2
  · cases h1
  · simp only [optLe, decide_eq_true_eq] at h1 h2; exact congrArg some (le_antisymm h1 h2)

/-- `optLe` is transitive. -/
theorem optLe_trans {α : Type*} [LinearOrder α] {x y z : Option α}
    (h1 : optLe x y = true) (h2 : optLe y z = true) : optLe x z = true := by
  cases x <;> cases y <;> cases z
  · rfl
  · rfl
  · cases h2
  · rfl
  · cases h1
  · cases h1
  · cases h2
  · simp only [optLe, decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2

/-- `optListLe` is reflexive. -/
theorem optListLe_refl {α : Type*} [LinearOrder α] : ∀ u : List (Option α), optListLe u u = true
  | [] => rfl
  | a :: u => by simp [optListLe, optListLe_refl u]

/-- `optListLe` is total. -/
theorem optListLe_total {α : Type*} [LinearOrder α] :
    ∀ u v : List (Option α), optListLe u v = true ∨ optListLe v u = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: u, b :: v => by
      by_cases hab : a = b
      · subst hab; simpa [optListLe] using optListLe_total u v
      · have hba : b ≠ a := Ne.symm hab
        simp only [optListLe, hab, hba, ↓reduceIte]; exact optLe_total a b

/-- `optListLe` is transitive. -/
theorem optListLe_trans {α : Type*} [LinearOrder α] :
    ∀ {u v w : List (Option α)},
      optListLe u v = true → optListLe v w = true → optListLe u w = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: u, b :: v, c :: w, h1, h2 => by
      simp only [optListLe] at h1 h2 ⊢
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte] at h1
        by_cases hbc : a = c
        · subst hbc; simp only [↓reduceIte] at h2 ⊢; exact optListLe_trans h1 h2
        · simp only [hbc, ↓reduceIte] at h2 ⊢; exact h2
      · simp only [hab, ↓reduceIte] at h1
        by_cases hbc : b = c
        · subst hbc; simp only [hab, ↓reduceIte]; exact h1
        · simp only [hbc, ↓reduceIte] at h2
          by_cases hac : a = c
          · subst hac; exact absurd (optLe_antisymm h1 h2) hab
          · simp only [hac, ↓reduceIte]; exact optLe_trans h1 h2

/-- **Prefix Sandwich Lemma (`prefix_of_optListLe_sandwich`):** if `v` lies lexicographically between
two lists `u` and `w` sharing common prefix `P`, then `P` is also a prefix of `v`. -/
theorem prefix_of_optListLe_sandwich {α : Type*} [LinearOrder α] :
    ∀ {P u v w : List (Option α)},
      P <+: u → P <+: w → optListLe u v = true → optListLe v w = true → P <+: v
  | [], _, _, _, _, _, _, _ => List.nil_prefix
  | x :: P', u, v, w, hPu, hPw, huv, hvw => by
      rcases hPu with ⟨u', rfl⟩; rcases hPw with ⟨w', rfl⟩
      cases v with
      | nil => simp [optListLe] at huv
      | cons y v' =>
        simp only [List.cons_append, optListLe] at huv hvw
        have hxy : y = x := by
          by_cases h1 : x = y
          · exact h1.symm
          · simp only [h1, Ne.symm h1, ↓reduceIte] at huv hvw
            exact (optLe_antisymm huv hvw).symm
        subst hxy
        simp only [↓reduceIte] at huv hvw
        rcases prefix_of_optListLe_sandwich ⟨u', rfl⟩ ⟨w', rfl⟩ huv hvw with ⟨rest, hrest⟩
        exact ⟨rest, by simp [hrest]⟩

/-- Insert an element into a `le`-sorted list. -/
def insertBy {β : Type*} (le : β → β → Bool) (x : β) : List β → List β
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

/-- Computable insertion sort by boolean preorder `le`. -/
def sortBy {β : Type*} (le : β → β → Bool) : List β → List β
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

/-- `insertBy le x xs` is a permutation of `x :: xs`. -/
theorem perm_insertBy {β : Type*} (le : β → β → Bool) (x : β) :
    ∀ xs : List β, (insertBy le x xs).Perm (x :: xs)
  | [] => List.Perm.refl _
  | y :: ys => by
      simp only [insertBy]; split_ifs
      · exact List.Perm.refl _
      · exact ((perm_insertBy le x ys).cons y).trans (List.Perm.swap x y ys)

/-- `sortBy le xs` is a permutation of `xs`. -/
theorem perm_sortBy {β : Type*} (le : β → β → Bool) : ∀ xs : List β, (sortBy le xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (perm_insertBy le x (sortBy le xs)).trans ((perm_sortBy le xs).cons x)

/-- `insertBy` preserves `List.Pairwise` for any transitive total boolean relation `le`. -/
theorem pairwise_insertBy {β : Type*} {le : β → β → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) (x : β) :
    ∀ {xs : List β}, xs.Pairwise (fun a b => le a b = true) →
      (insertBy le x xs).Pairwise (fun a b => le a b = true)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
      simp only [insertBy]; split_ifs with hxy
      · rw [List.pairwise_cons] at h ⊢
        exact ⟨fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hys
          · exact hxy
          · exact htrans x y z hxy (h.1 z hys), List.pairwise_cons.mpr h⟩
      · rw [List.pairwise_cons] at h ⊢
        have hyx : le y x = true := (htotal x y).resolve_left hxy
        refine ⟨fun z hz => ?_, pairwise_insertBy htrans htotal x h.2⟩
        rcases List.mem_cons.mp ((perm_insertBy le x ys).subset hz) with rfl | hys
        · exact hyx
        · exact h.1 z hys

/-- `sortBy` outputs a `List.Pairwise`-sorted list for any transitive total boolean relation `le`. -/
theorem pairwise_sortBy {β : Type*} {le : β → β → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ xs : List β, (sortBy le xs).Pairwise (fun a b => le a b = true)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertBy htrans htotal x (pairwise_sortBy htrans htotal xs)

/-- Sentinel-terminated suffix starting at position `p` in `T$ = T.map some ++ [none]`. -/
def sufDollar {α : Type*} (T : List α) (p : ℕ) : List (Option α) :=
  (T.map some ++ [none]).drop p

/-- Sentinel-terminated suffix array `saDollar T`: permutation of `0, …, T.length` sorting the
suffixes `sufDollar T p` in lexicographic order (`none < some a`). -/
def saDollar {α : Type*} [LinearOrder α] (T : List α) : List ℕ :=
  sortBy (fun p q => optListLe (sufDollar T p) (sufDollar T q)) (List.range (T.length + 1))

/-- Character preceding suffix position `p` in the cyclic rotation of `T$` (`none` when `p = 0`,
`T[p - 1]?` when `p > 0`). -/
def bwtDollarChar {α : Type*} (T : List α) (p : ℕ) : Option α :=
  if p = 0 then none else T[p - 1]?

/-- Sentinel-terminated Burrows–Wheeler transform `BWT(T$)`. -/
def bwtDollar {α : Type*} [LinearOrder α] (T : List α) : List (Option α) :=
  (saDollar T).map (bwtDollarChar T)

/-- Number of maximal equal-character runs in a list. -/
def countRuns {β : Type*} [DecidableEq β] : List β → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a = b then 0 else 1) + countRuns (b :: rest)

/-- Number of equal-character runs `r_$(T)` in the sentinel-terminated BWT `bwtDollar T`. -/
def bwtDollarRuns {α : Type*} [LinearOrder α] (T : List α) : ℕ :=
  countRuns (bwtDollar T)

/-- `saDollar T` is a permutation of `List.range (T.length + 1)`. -/
theorem saDollar_perm {α : Type*} [LinearOrder α] (T : List α) :
    (saDollar T).Perm (List.range (T.length + 1)) :=
  perm_sortBy _ _

/-- Exact length `(saDollar T).length = T.length + 1`. -/
theorem length_saDollar {α : Type*} [LinearOrder α] (T : List α) :
    (saDollar T).length = T.length + 1 := by
  rw [(saDollar_perm T).length_eq, List.length_range]

/-- Exact length `(bwtDollar T).length = T.length + 1`. -/
theorem length_bwtDollar {α : Type*} [LinearOrder α] (T : List α) :
    (bwtDollar T).length = T.length + 1 := by
  simp [bwtDollar, length_saDollar]

/-- Every suffix-array entry `saDollar T` lies in `0 .. T.length`, and every `p ≤ T.length`
appears at some index `k < T.length + 1`. -/
theorem saDollar_bijection {α : Type*} [LinearOrder α] (T : List α) :
    (∀ k (hk : k < (saDollar T).length), getElem (saDollar T) k hk ≤ T.length) ∧
    (∀ p ≤ T.length, ∃ k, ∃ hk : k < (saDollar T).length, getElem (saDollar T) k hk = p) := by
  have hperm := saDollar_perm T; let sa := saDollar T
  constructor
  · intro k hk
    have hmem : sa[k]'hk ∈ List.range (T.length + 1) := hperm.subset (List.getElem_mem hk)
    have := List.mem_range.mp hmem
    change sa[k]'hk ≤ T.length
    omega
  · intro p hp
    have hmem : p ∈ sa := hperm.symm.subset (List.mem_range.mpr (by omega))
    rcases List.getElem_of_mem hmem with ⟨k, hk, hEq⟩
    exact ⟨k, hk, hEq⟩

/-- `saDollar T` is pairwise sorted by `optListLe (sufDollar T ·)`. -/
theorem saDollar_sorted {α : Type*} [LinearOrder α] (T : List α) :
    ∀ {k₁ k₂ : ℕ} (h₁ : k₁ < (saDollar T).length) (h₂ : k₂ < (saDollar T).length),
      k₁ ≤ k₂ → optListLe (sufDollar T (getElem (saDollar T) k₁ h₁))
        (sufDollar T (getElem (saDollar T) k₂ h₂)) = true := by
  have hpw := pairwise_sortBy (le := fun p q => optListLe (sufDollar T p) (sufDollar T q))
    (fun _ _ _ h1 h2 => optListLe_trans h1 h2)
    (fun _ _ => optListLe_total _ _) (List.range (T.length + 1))
  intro k₁ k₂ h₁ h₂ hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact optListLe_refl _
  · exact (List.pairwise_iff_getElem.mp hpw) k₁ k₂ h₁ h₂ hlt

/-- Exact prefix characterization of `sufDollar T p`: for `p ≤ T.length`, `W.map some <+: sufDollar T p`
if and only if `p + W.length ≤ T.length` and `subslice T p W.length = W`. -/
theorem map_some_prefix_sufDollar_iff {α : Type*} (T W : List α) {p : ℕ} (hp : p ≤ T.length) :
    W.map some <+: sufDollar T p ↔ p + W.length ≤ T.length ∧ subslice T p W.length = W := by
  constructor
  · rintro ⟨rest, hEq⟩
    let lhs := W.map some ++ rest; let sd := sufDollar T p
    have hEq' : lhs = sd := hEq
    have hlen : p + W.length ≤ T.length := by
      by_contra hgt
      have hidx : T.length - p < W.length := by omega
      have hget := congrArg (fun L => L[T.length - p]?) hEq'
      have hR : sd[T.length - p]? = some none := by
        simp only [sd, sufDollar, List.getElem?_drop, show p + (T.length - p) = T.length by omega,
          List.getElem?_append_right (by simp : (T.map some).length ≤ T.length),
          List.length_map, Nat.sub_self, List.getElem?_cons_zero]
      have hL : lhs[T.length - p]? = some (some (W[T.length - p]'hidx)) := by
        dsimp only [lhs]
        rw [List.getElem?_append_left (by simp [hidx]), List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some]
      rw [hL, hR] at hget; cases hget
    refine ⟨hlen, List.ext_getElem (by simp [subslice]; omega) fun t ht1 ht2 => ?_⟩
    have hget := congrArg (fun L => L[t]?) hEq'
    have hL : lhs[t]? = some (some (W[t]'ht2)) := by
      dsimp only [lhs]
      rw [List.getElem?_append_left (by simp [ht2]), List.getElem?_map,
        List.getElem?_eq_getElem ht2, Option.map_some]
    have hR : sd[t]? = some (some (T[p + t]'(by omega))) := by
      simp only [sd, sufDollar, List.getElem?_drop,
        List.getElem?_append_left (by simp; omega : p + t < (T.map some).length),
        List.getElem?_map, List.getElem?_eq_getElem (by omega : p + t < T.length), Option.map_some]
    rw [hL, hR] at hget; simp only [Option.some.injEq] at hget
    simp only [subslice, List.getElem_take, List.getElem_drop]; exact hget.symm
  · rintro ⟨hlen, hsub⟩
    refine ⟨(T.drop (p + W.length)).map some ++ [none], ?_⟩
    have hdrop : T.drop p = subslice T p W.length ++ T.drop (p + W.length) := by
      rw [subslice, ← List.drop_drop, List.take_append_drop]
    have hle : p ≤ (T.map some).length := by simp [hp]
    have h1 : sufDollar T p = (T.drop p).map some ++ [none] := by
      rw [sufDollar, List.drop_append_of_le_length hle, List.map_drop]
    rw [h1, hdrop, hsub, List.map_append, List.append_assoc]

/-- Exact run-boundary formula: for any nonempty list `L`, `countRuns L` equals `1` plus the number
of adjacent mismatches `k < L.length - 1` with `L[k]? ≠ L[k + 1]?`. -/
theorem countRuns_eq_one_add_card_boundaries {β : Type*} [DecidableEq β] :
    ∀ (L : List β), 0 < L.length →
      countRuns L = 1 + ((Finset.range (L.length - 1)).filter fun k => L[k]? ≠ L[k + 1]?).card
  | [], h => by cases h
  | [_], _ => by simp [countRuns]
  | a :: b :: rest, _ => by
      let ab := a :: b :: rest; let br := b :: rest
      have ih := countRuns_eq_one_add_card_boundaries br (by simp [br])
      set S := (Finset.range (ab.length - 1)).filter fun k => ab[k]? ≠ ab[k + 1]?
      set T := (Finset.range (br.length - 1)).filter fun k => br[k]? ≠ br[k + 1]?
      have hShift : S.filter (fun k => 0 < k) = T.image (· + 1) := by
        ext k; simp only [S, T, ab, br, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
          List.length_cons, Nat.add_sub_cancel]
        constructor
        · rintro ⟨⟨hklt, hne⟩, hpos⟩
          refine ⟨k - 1, ⟨by omega, ?_⟩, by omega⟩
          rw [show k = k - 1 + 1 by omega] at hne
          simpa [List.getElem?_cons_succ] using hne
        · rintro ⟨j, ⟨hjlt, hne⟩, rfl⟩
          exact ⟨⟨by omega, by simpa using hne⟩, by omega⟩
      have h0mem : 0 ∈ S ↔ a ≠ b := by simp [S, ab]
      have hSplit : S = (if a = b then ∅ else {0}) ∪ S.filter (fun k => 0 < k) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter]; split_ifs with hab
        · simp only [Finset.notMem_empty, false_or]
          constructor
          · intro hkS
            refine ⟨hkS, ?_⟩
            by_contra h0
            exact (h0mem.mp ((show k = 0 by omega) ▸ hkS)) hab
          · exact And.left
        · simp only [Finset.mem_singleton]
          constructor
          · intro hkS
            by_cases hk0 : k = 0
            · exact Or.inl hk0
            · exact Or.inr ⟨hkS, by omega⟩
          · rintro (rfl | ⟨hkS, _⟩)
            · exact h0mem.mpr hab
            · exact hkS
      have hDisj : Disjoint (if a = b then (∅ : Finset ℕ) else {0}) (S.filter fun k => 0 < k) := by
        split_ifs
        · exact Finset.disjoint_empty_left _
        · rw [Finset.disjoint_singleton_left]; simp
      have hCard : S.card = (if a = b then 0 else 1) + T.card := by
        rw [hSplit, Finset.card_union_of_disjoint hDisj, hShift,
          Finset.card_image_of_injective _ (fun _ _ h => by omega)]
        split_ifs <;> simp
      simp only [countRuns]; rw [ih, hCard]; omega

/-- Discrete intermediate-value helper: if predicate `P` holds at `k₁` and fails at `k₂` inside
`[lo, hi]`, then some adjacent pair in `[lo, hi]` witnesses a `P`/`¬P` boundary. -/
private theorem exists_adj_pred_change {P : ℕ → Prop} [DecidablePred P] {lo hi k₁ k₂ : ℕ}
    (hk1 : lo ≤ k₁ ∧ k₁ ≤ hi) (hk2 : lo ≤ k₂ ∧ k₂ ≤ hi) (hP1 : P k₁) (hP2 : ¬ P k₂) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ ((lo < k ∧ ¬ P (k - 1)) ∨ (k < hi ∧ ¬ P (k + 1))) := by
  have hup : ∀ d (a : ℕ), lo ≤ a → a + d ≤ hi → P a → ¬ P (a + d) →
      ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ k < hi ∧ ¬ P (k + 1) := by
    intro d; induction d with
    | zero => intro a _ _ h1 h2; exact absurd h1 h2
    | succ d ih =>
      intro a hlo hhi h1 h2
      by_cases hnext : P (a + 1)
      · exact ih (a + 1) (by omega) (by omega) hnext (by rwa [show a + 1 + d = a + (d + 1) by omega])
      · exact ⟨a, hlo, by omega, h1, by omega, hnext⟩
  have hdn : ∀ d (a : ℕ), lo ≤ a → a + d ≤ hi → ¬ P a → P (a + d) →
      ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ lo < k ∧ ¬ P (k - 1) := by
    intro d; induction d with
    | zero => intro a _ _ h1 h2; exact absurd h2 h1
    | succ d ih =>
      intro a hlo hhi h1 h2
      by_cases hnext : P (a + 1)
      · exact ⟨a + 1, by omega, by omega, hnext, by omega, by simpa using h1⟩
      · exact ih (a + 1) (by omega) (by omega) hnext (by rwa [show a + 1 + d = a + (d + 1) by omega])
  rcases Nat.lt_or_gt_of_ne (show k₁ ≠ k₂ from fun h => hP2 (h ▸ hP1)) with hlt | hgt
  · rcases hup (k₂ - k₁) k₁ hk1.1 (by omega) hP1 (by rwa [show k₁ + (k₂ - k₁) = k₂ by omega]) with
      ⟨k, h1, h2, h3, h4, h5⟩
    exact ⟨k, h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · rcases hdn (k₁ - k₂) k₂ hk2.1 (by omega) hP2 (by rwa [show k₂ + (k₁ - k₂) = k₁ by omega]) with
      ⟨k, h1, h2, h3, h4, h5⟩
    exact ⟨k, h1, h2, h3, Or.inl ⟨h4, h5⟩⟩

/-- BWT run-boundary string attractor `Γ_bwt(T)` of Kempa–Prezza (2018) Theorem 3.4: collects
`saDollar[k] - 1` for every suffix-array index `k` with `saDollar[k] > 0` that lies at the start
or end of a run in `bwtDollar T`. -/
def bwtRunBoundaryAttractor {α : Type*} [LinearOrder α] (T : List α) : Finset ℕ :=
  let bw := bwtDollar T
  ((Finset.range (T.length + 1)).filter fun k =>
    0 < (saDollar T).getD k 0 ∧
    ((0 < k ∧ bw[k - 1]? ≠ bw[k]?) ∨ (k < T.length ∧ bw[k]? ≠ bw[k + 1]?))).image
  fun k => (saDollar T).getD k 0 - 1

/-- Cardinality bound `(bwtRunBoundaryAttractor T).card ≤ 2 * bwtDollarRuns T`. -/
theorem card_bwtRunBoundaryAttractor_le {α : Type*} [LinearOrder α] (T : List α) :
    (bwtRunBoundaryAttractor T).card ≤ 2 * bwtDollarRuns T := by
  let bw := bwtDollar T
  set B := (Finset.range (bw.length - 1)).filter fun k => bw[k]? ≠ bw[k + 1]?
  have hlen : bw.length = T.length + 1 := length_bwtDollar T
  have hRuns : bwtDollarRuns T = 1 + B.card :=
    countRuns_eq_one_add_card_boundaries bw (by rw [hlen]; omega)
  set F := (Finset.range (T.length + 1)).filter fun k =>
    0 < (saDollar T).getD k 0 ∧
    ((0 < k ∧ bw[k - 1]? ≠ bw[k]?) ∨ (k < T.length ∧ bw[k]? ≠ bw[k + 1]?))
  have hSub : F ⊆ B.image (· + 1) ∪ B := fun k hk => by
    rcases Finset.mem_filter.mp hk with ⟨hkR, _, hL | hR⟩
    · have hklt := Finset.mem_range.mp hkR
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k - 1, ?_, by omega⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hlen]; omega), by
        simpa only [show k - 1 + 1 = k by omega] using hL.2⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [hlen]; omega), hR.2⟩)
  calc (bwtRunBoundaryAttractor T).card
      ≤ F.card := Finset.card_image_le
    _ ≤ (B.image (· + 1) ∪ B).card := Finset.card_le_card hSub
    _ ≤ (B.image (· + 1)).card + B.card := Finset.card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add_right Finset.card_image_le _
    _ ≤ 2 * bwtDollarRuns T := by omega

/-- **Kempa–Prezza (2018) Theorem 3.4 (`isStringAttractor_bwtRunBoundaryAttractor`):**
For every finite string `T` over any linearly ordered alphabet, `bwtRunBoundaryAttractor T` is a
valid string attractor of `T`. -/
theorem isStringAttractor_bwtRunBoundaryAttractor {α : Type*} [LinearOrder α] (T : List α) :
    IsStringAttractor T (bwtRunBoundaryAttractor T) := by
  classical
  let sa := saDollar T; let bw := bwtDollar T
  have hsaLen : sa.length = T.length + 1 := length_saDollar T
  have hBij := saDollar_bijection T
  constructor
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hkR, hpos, _⟩
    have hklt : k < sa.length := by rw [hsaLen]; exact Finset.mem_range.mp hkR
    have hval : (saDollar T).getD k 0 = sa[k]'hklt := by
      change sa.getD k 0 = sa[k]'hklt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
    have hle : sa[k]'hklt ≤ T.length := hBij.1 k hklt
    change (saDollar T).getD k 0 - 1 < T.length
    omega
  · have hMain : ∀ (L : ℕ), 1 ≤ L → ∀ (W : List α), W.length = L →
        (∃ p, p + L ≤ T.length ∧ subslice T p L = W) →
        ∃ p, p + L ≤ T.length ∧ subslice T p L = W ∧
          ∃ x ∈ bwtRunBoundaryAttractor T, p ≤ x ∧ x < p + L := by
      intro L; induction L using Nat.strong_induction_on with
      | _ L ih =>
        intro hL1 W hWlen ⟨p0, hp0len, hp0sub⟩
        cases W with
        | nil => simp at hWlen; omega
        | cons a W' =>
          have hW'len : W'.length = L - 1 := by simp at hWlen; omega
          have hget_p0 : T[p0]'(by omega) = a := by
            have h0 := congrArg (fun L => L[0]?) hp0sub
            simp only [subslice, List.getElem?_take_of_lt (by omega : 0 < L), List.getElem?_drop,
              Nat.add_zero, List.getElem?_eq_getElem (by omega : p0 < T.length), List.getElem?_cons_zero,
              Option.some.injEq] at h0
            exact h0
          have hsub_W' : subslice T (p0 + 1) W'.length = W' := by
            apply List.ext_getElem (by simp [subslice]; omega)
            intro t ht1 ht2
            have htL : t + 1 < L := by omega
            have h1 := congrArg (fun L => L[t + 1]?) hp0sub
            simp only [subslice, List.getElem?_take_of_lt htL, List.getElem?_drop,
              List.getElem?_eq_getElem (by omega : p0 + (t + 1) < T.length),
              List.getElem?_cons_succ, List.getElem?_eq_getElem ht2, Option.some.injEq] at h1
            simp only [subslice, List.getElem_take, List.getElem_drop,
              show p0 + 1 + t = p0 + (t + 1) by omega]
            exact h1
          have hPref_p0 : W'.map some <+: sufDollar T (p0 + 1) :=
            (map_some_prefix_sufDollar_iff T W' (by omega)).mpr ⟨by omega, hsub_W'⟩
          set SW := (Finset.range (T.length + 1)).filter fun k =>
            W'.map some <+: sufDollar T (sa.getD k 0)
          rcases hBij.2 (p0 + 1) (by omega) with ⟨kp, hkpLen, hkpEq⟩
          have hkpGet : sa.getD kp 0 = p0 + 1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkpLen, Option.getD_some, hkpEq]
          have hkpMem : kp ∈ SW := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [← hsaLen]; exact hkpLen), by rw [hkpGet]; exact hPref_p0⟩
          have hSWne : SW.Nonempty := ⟨kp, hkpMem⟩
          set kMin := SW.min' hSWne
          set kMax := SW.max' hSWne
          have hkMin_mem : kMin ∈ SW := Finset.min'_mem SW hSWne
          have hkMax_mem : kMax ∈ SW := Finset.max'_mem SW hSWne
          have hkMax_le : kMax ≤ T.length := by
            have := Finset.mem_range.mp (Finset.mem_filter.mp hkMax_mem).1; omega
          have hIntv : ∀ k, kMin ≤ k → k ≤ kMax → k ∈ SW := fun k hlo hhi => by
            have hkLen : k < sa.length := by rw [hsaLen]; omega
            have hMinLen : kMin < sa.length := by
              rw [hsaLen]; exact Finset.mem_range.mp (Finset.mem_filter.mp hkMin_mem).1
            have hMaxLen : kMax < sa.length := by rw [hsaLen]; omega
            have hgetK : sa.getD k 0 = sa[k]'hkLen := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLen, Option.getD_some]
            have hgetMin : sa.getD kMin 0 = sa[kMin]'hMinLen := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hMinLen, Option.getD_some]
            have hgetMax : sa.getD kMax 0 = sa[kMax]'hMaxLen := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hMaxLen, Option.getD_some]
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            rw [hgetK]
            exact prefix_of_optListLe_sandwich
              (by rw [← hgetMin]; exact (Finset.mem_filter.mp hkMin_mem).2)
              (by rw [← hgetMax]; exact (Finset.mem_filter.mp hkMax_mem).2)
              (saDollar_sorted T hMinLen hkLen hlo) (saDollar_sorted T hkLen hMaxLen hhi)
          have hbwt_eq : ∀ k (hk : k < sa.length),
              bw[k]? = some (bwtDollarChar T (sa[k]'hk)) := fun k hk => by
            simp only [bw, bwtDollar, sa, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]
          have hkpBwt : bw[kp]? = some (some a) := by
            rw [hbwt_eq kp hkpLen, hkpEq]
            simp [bwtDollarChar, List.getElem?_eq_getElem (by omega : p0 < T.length), hget_p0]
          have hExtend : ∀ k, k ∈ SW → bw[k]? = some (some a) →
              ∃ q, q + 1 = sa.getD k 0 ∧ q + L ≤ T.length ∧ subslice T q L = a :: W' := by
            intro k hkSW hkbwt
            have hkLen : k < sa.length := by
              rw [hsaLen]; exact Finset.mem_range.mp (Finset.mem_filter.mp hkSW).1
            have hgetK : sa.getD k 0 = sa[k]'hkLen := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLen, Option.getD_some]
            set p := sa[k]'hkLen
            have hple : p ≤ T.length := hBij.1 k hkLen
            rw [hbwt_eq k hkLen, Option.some.injEq] at hkbwt
            change bwtDollarChar T p = some a at hkbwt
            have hpPos : 0 < p := by
              by_contra h0; have hp0 : p = 0 := by omega
              simp [bwtDollarChar, hp0] at hkbwt
            have hTa : T[p - 1]? = some a := by
              simpa [bwtDollarChar, show p ≠ 0 by omega] using hkbwt
            have hPref := (Finset.mem_filter.mp hkSW).2; rw [hgetK] at hPref
            rcases (map_some_prefix_sufDollar_iff T W' hple).mp hPref with ⟨hpLen, hpSub⟩
            refine ⟨p - 1, by rw [hgetK]; omega, by omega, ?_⟩
            have hTget : T[p - 1]'(by omega) = a := by
              rw [List.getElem?_eq_getElem (by omega : p - 1 < T.length), Option.some.injEq] at hTa; exact hTa
            rw [show L = W'.length + 1 by omega, subslice,
              List.drop_eq_getElem_cons (by omega : p - 1 < T.length), List.take_succ_cons, hTget,
              show p - 1 + 1 = p by omega]
            exact congrArg (a :: ·) hpSub
          by_cases hAll : ∀ k, kMin ≤ k → k ≤ kMax → bw[k]? = some (some a)
          · have hW'ne : 1 ≤ W'.length := by
              by_contra h0
              have hW'nil : W' = [] := List.eq_nil_of_length_eq_zero (by omega)
              rcases hBij.2 0 (Nat.zero_le _) with ⟨k0, hk0Len, hk0Eq⟩
              have hk0SW : k0 ∈ SW := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by rw [← hsaLen]; exact hk0Len), by simp [hW'nil]⟩
              have hk0Bwt := hAll k0 (Finset.min'_le SW k0 hk0SW) (Finset.le_max' SW k0 hk0SW)
              rw [hbwt_eq k0 hk0Len, hk0Eq] at hk0Bwt; simp [bwtDollarChar] at hk0Bwt
            rcases ih W'.length (by omega) hW'ne W' rfl ⟨p0 + 1, by omega, hsub_W'⟩ with
              ⟨p', hp'len, hp'sub, x, hxΓ, hpx1, hpx2⟩
            rcases hBij.2 p' (by omega) with ⟨k', hk'Len, hk'Eq⟩
            have hk'Get : sa.getD k' 0 = p' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'Len, Option.getD_some, hk'Eq]
            have hk'SW : k' ∈ SW := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by rw [← hsaLen]; exact hk'Len),
               by rw [hk'Get]; exact (map_some_prefix_sufDollar_iff T W' (by omega)).mpr ⟨hp'len, hp'sub⟩⟩
            have hk'Bwt := hAll k' (Finset.min'_le SW k' hk'SW) (Finset.le_max' SW k' hk'SW)
            rcases hExtend k' hk'SW hk'Bwt with ⟨q, hqEq, hqLen, hqSub⟩
            rw [hk'Get] at hqEq
            exact ⟨q, hqLen, hqSub, x, hxΓ, by omega, by omega⟩
          · push Not at hAll
            rcases hAll with ⟨k2, hk2lo, hk2hi, hk2ne⟩
            rcases exists_adj_pred_change (P := fun k => bw[k]? = some (some a))
                ⟨Finset.min'_le SW kp hkpMem, Finset.le_max' SW kp hkpMem⟩
                ⟨hk2lo, hk2hi⟩ hkpBwt hk2ne with ⟨k, hklo, hkhi, hkEq, hBdry⟩
            have hkSW : k ∈ SW := hIntv k hklo hkhi
            rcases hExtend k hkSW hkEq with ⟨q, hqEq, hqLen, hqSub⟩
            have hqMem : q ∈ bwtRunBoundaryAttractor T := by
              refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩, ?_⟩
              · change 0 < sa.getD k 0; omega
              · rcases hBdry with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by omega, fun heq => h2 (heq.trans hkEq)⟩
                · exact Or.inr ⟨by omega, fun heq => h2 (heq.symm.trans hkEq)⟩
              · change sa.getD k 0 - 1 = q; omega
            exact ⟨q, hqLen, hqSub, q, hqMem, le_refl _, by omega⟩
    intro i j hij hj
    have hL1 : 1 ≤ j + 1 - i := by omega
    rcases hMain (j + 1 - i) hL1 (substringInclusive T i j)
        (length_substringInclusive hij hj) ⟨i, by omega, rfl⟩ with
      ⟨p, hplen, hpsub, x, hxΓ, hpx1, hpx2⟩
    refine ⟨p, p + (j + 1 - i) - 1, by omega, by omega, ?_, x, hxΓ, hpx1, by omega⟩
    rw [substringInclusive_eq_subslice, show p + (j + 1 - i) - 1 + 1 - p = j + 1 - i by omega]
    exact hpsub

/-- **Kempa–Prezza (2018) Theorem 3.4 (`kp18_gamma_le_two_bwt_runs`):**
The smallest string attractor `γ(T)` is always at most twice the number of runs `r_$(T)` in the
sentinel-terminated Burrows–Wheeler transform: `minAttractorSize T ≤ 2 * bwtDollarRuns T`. -/
theorem kp18_gamma_le_two_bwt_runs {α : Type*} [LinearOrder α] (T : List α) :
    minAttractorSize T ≤ 2 * bwtDollarRuns T :=
  (minAttractorSize_le_of_isStringAttractor (isStringAttractor_bwtRunBoundaryAttractor T)).trans
    (card_bwtRunBoundaryAttractor_le T)

/-- Length-`19` linearized order-`4` binary de Bruijn word `db4`, witnessing `z_self(db4) ≤ 8 < 16 =
r_$(db4)` (the reverse direction of the `r_$` vs. `z_self` incomparability). -/
def db4Word : List Bool :=
  [false, false, false, false, true, false, false, true, true, false,
   true, false, true, true, true, true, false, false, false]

/-- Explicit `8`-phrase self-overlapping LZ77 parsing of `db4Word`. -/
def db4LZ77Parsing : List (MacroPhrase Bool) :=
  [.lit false, .copy 0 3, .lit true, .copy 2 3, .copy 4 2, .copy 8 3, .copy 12 3, .copy 0 3]

/-- `db4LZ77Parsing` is a valid self-overlapping LZ77 parsing of `db4Word`, hence `z_self(db4) ≤ 8`. -/
theorem db4Word_lz77Self_le_eight : lz77SelfSize db4Word ≤ 8 := by
  have hv : ValidLZ77Self db4Word db4LZ77Parsing := by
    simp only [ValidLZ77Self, ValidLZ77SelfPartial, db4Word, db4LZ77Parsing]
    decide
  exact lz77SelfSize_le_of_valid hv

/-- Exact BWT run count `bwtDollarRuns (fibWord 7) = 4`. -/
theorem fibWord7_bwtDollarRuns : bwtDollarRuns (fibWord 7) = 4 := by decide

/-- Exact BWT run count `bwtDollarRuns db4Word = 16`. -/
theorem db4Word_bwtDollarRuns : bwtDollarRuns db4Word = 16 := by decide

/-- **Bidirectional `r_$` vs. `z_self` Incomparability (`bwtRuns_vs_lz77Self_bidirectional_incomparability`):**
Neither `r_$(T) ≤ z_self(T)` nor `z_self(T) ≤ r_$(T)` holds universally:
- On `fibWord 7` (length `13`), `r_$(fibWord 7) = 4 < 6 = z_self(fibWord 7)`;
- On `db4Word` (length `19`), `z_self(db4Word) ≤ 8 < 16 = r_$(db4Word)`. -/
theorem bwtRuns_vs_lz77Self_bidirectional_incomparability :
    (bwtDollarRuns (fibWord 7) = 4 ∧ lz77SelfSize (fibWord 7) = 6 ∧
      bwtDollarRuns (fibWord 7) < lz77SelfSize (fibWord 7)) ∧
    (bwtDollarRuns db4Word = 16 ∧ lz77SelfSize db4Word ≤ 8 ∧
      lz77SelfSize db4Word < bwtDollarRuns db4Word) := by
  have hfib : lz77SelfSize (fibWord 7) = 6 := (nop21_fibWord_lz77Self_eq (by decide : 3 ≤ 7)).1
  have hfr := fibWord7_bwtDollarRuns
  have hdbr := db4Word_bwtDollarRuns
  have hdbz := db4Word_lz77Self_le_eight
  exact ⟨⟨hfr, hfib, by omega⟩, ⟨hdbr, hdbz, by omega⟩⟩

/-! ## Section 2: Unified Repetitiveness Measures Hierarchy, Separations & `NP`-Completeness -/

/-- **Unified Repetitiveness Measures Hierarchy (`repetitiveness_measures_complete_atlas`):**
Unites the entire measure hierarchy, sharp separations, counterexample, attractor random access,
and `NP`-completeness results across Modules 1–4:
1. Full inequality chain `δ(T) ≤ γ(T) ≤ b(T) ≤ z_self(T) ≤ g_rl(T) ≤ g(T)` and `γ(T) ≤ 2 · r_$(T)`
   for every string `T` over any linearly ordered alphabet.
2. Bidirectional `r_$` vs. `z_self` incomparability (`fibWord 7` and `db4Word`).
3. Non-self-overlapping LZ77 counterexample `z_no(a^{1024}) = 11 > 3 = g_rl(a^{1024}) > 2 = z_self(a^{1024})`.
4. Strict `γ(W_m) / δ(W_m) = Ω(log n)` separation (`wmWord m`) together with the Thue–Morse guard
   `γ(T_4) = γ(T_5) = 4`.
5. Strict `z_self(F_k) / b(F_k) = Ω(log n)` separation on Fibonacci words (`fibWord k`).
6. `O(γ log(n/γ))`-space `O(log(n/γ))`-time attractor block-tree random access (Kempa–Prezza
   Theorem 3.14).
7. End-to-end `NP`-completeness (`3-SAT ≤_p`) for `k`-ATTRACTOR (`k ≥ 2`), `MINIMUM STRING ATTRACTOR`,
   `EMDCP` ([SR22]), and `IMDCP` ([SR23]). -/
theorem repetitiveness_measures_complete_atlas :
    (∀ {α : Type*} [LinearOrder α] (T : List α),
      deltaRat T ≤ (minAttractorSize T : ℚ) ∧
      minAttractorSize T ≤ bmsSize T ∧
      bmsSize T ≤ lz77SelfSize T ∧
      lz77SelfSize T ≤ rlslpSize T ∧
      rlslpSize T ≤ slpSize T ∧
      minAttractorSize T ≤ 2 * bwtDollarRuns T) ∧
    ((bwtDollarRuns (fibWord 7) < lz77SelfSize (fibWord 7)) ∧
      (lz77SelfSize db4Word < bwtDollarRuns db4Word)) ∧
    (lz77NoSize (List.replicate 1024 true) = 11 ∧
      rlslpSize (List.replicate 1024 true) = 3 ∧
      lz77SelfSize (List.replicate 1024 true) = 2 ∧
      rlslpSize (List.replicate 1024 true) < lz77NoSize (List.replicate 1024 true)) ∧
    ((∀ m, 1 ≤ m →
        1 ≤ deltaRat (wmWord m) ∧ deltaRat (wmWord m) ≤ 5 ∧
        m ≤ minAttractorSize (wmWord m) ∧ (wmWord m).length < 2 ^ (m + 2) ∧
        (m : ℚ) / 5 ≤ (minAttractorSize (wmWord m) : ℚ) / deltaRat (wmWord m)) ∧
      (minAttractorSize (tmWord 4) = 4 ∧
        minAttractorSize (tmWord 5) = 4)) ∧
    (∀ k, 5 ≤ k →
      1 ≤ bmsSize (fibWord k) ∧ bmsSize (fibWord k) ≤ 4 ∧
      lz77SelfSize (fibWord k) = k - 1 ∧ 2 ^ ((k - 2) / 2) ≤ (fibWord k).length ∧
      ((k - 1 : ℕ) : ℚ) / 4 ≤ (lz77SelfSize (fibWord k) : ℚ) / (bmsSize (fibWord k) : ℚ)) ∧
    (∀ {α : Type*} {T : List α} {Γ : Finset ℕ} (_hT : T ≠ []) (hΓ : IsStringAttractor T Γ),
      let bt := buildAttractorBlockTree T Γ hΓ
      blockTreeTotalNodes T.length Γ ≤ Γ.card + 6 * Γ.card * blockTreeHeight T.length Γ.card ∧
      blockTreeAccessSteps bt = 2 * blockTreeHeight T.length Γ.card + 1 ∧
      ∀ q < T.length, blockTreeAccess bt q = T[q]?) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔
        MinimumStringAttractorFeasible (reduce3SATToMinimumStringAttractor φ)) ∧
      (∀ k ≥ 2, Satisfiable3SAT φ ↔
        KStringAttractorFeasible k (reduce3SATToMinimumStringAttractor φ)) ∧
      WellFormed (reduce3SATToEMDCP φ) ∧
      WellFormed (reduce3SATToIMDCP φ) ∧
      (Satisfiable3SAT φ ↔ ExternalMacroDataCompressionFeasible (reduce3SATToEMDCP φ)) ∧
      (Satisfiable3SAT φ ↔ InternalMacroDataCompressionFeasible (reduce3SATToIMDCP φ))) := by
  refine ⟨fun T => ?_, ?_, lz77No_vs_rlslp_a1024_counterexample, ?_, ?_, ?_, ?_⟩
  · rcases kp18_navarro21_repetitiveness_hierarchy T with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, kp18_gamma_le_two_bwt_runs T⟩
  · exact ⟨bwtRuns_vs_lz77Self_bidirectional_incomparability.1.2.2,
      bwtRuns_vs_lz77Self_bidirectional_incomparability.2.2.2⟩
  · exact ⟨fun m hm => knp23_wm_gamma_over_delta_log_separation hm,
      thue_morse_gamma_four_guard.1, thue_morse_gamma_four_guard.2.1⟩
  · exact fun k hk => nop21_fibonacci_z_over_b_log_separation hk
  · intro α T Γ hT hΓ
    exact kp18_attractor_block_tree_random_access hT hΓ
  · intro φ
    rcases kp18_3sat_to_k_attractor_and_minimum_attractor φ with ⟨h1, h2, _, _⟩
    rcases ss82_3sat_to_emdcp_and_imdcp φ with ⟨h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Section 3: Peano-Free Live Cross-Trunk Bridges -/

/-- **Bridge 1 — Compressed Attractor Indexing vs. Succinct Redundancy Lower Bounds (`GM07`):**
Pairs Kempa–Prezza attractor block-tree random access (`O(γ log(n/γ))` space, `O(log(n/γ))` query
steps on repetitive texts) with Gál–Miltersen's cell-probe redundancy lower bounds (`r · t = Ω(n)`)
for systematic `PrefixParity`/`Rank` and non-systematic `PolyEval` over arbitrary worst-case inputs,
plus the systematic vs. non-systematic succinct separation. -/
theorem bridge_gm07_compressed_indexing_vs_succinct_redundancy :
    (∀ {α : Type*} {T : List α} {Γ : Finset ℕ} (_hT : T ≠ []) (hΓ : IsStringAttractor T Γ),
      let bt := buildAttractorBlockTree T Γ hΓ
      blockTreeTotalNodes T.length Γ ≤ Γ.card + 6 * Γ.card * blockTreeHeight T.length Γ.card ∧
      blockTreeAccessSteps bt = 2 * blockTreeHeight T.length Γ.card + 1 ∧
      ∀ q < T.length, blockTreeAccess bt q = T[q]?) ∧
    (∀ n t : Nat, 1 ≤ t →
      (∀ r : Nat, SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) t (prefixParityTarget n) →
        n ≤ 16 * t * (r + 2) ∧ (8 * t ≤ n → n ≤ 24 * t * (r + 1))) ∧
      (∀ r : Nat, SystematicDS n Bool (Fin n) Nat (Fin (2 ^ r)) t (bitRankTarget n) →
        n ≤ 16 * t * (r + 2) ∧ (8 * t ≤ n → n ≤ 24 * t * (r + 1)))) ∧
    (∀ (n p s w r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
      SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t (polyEvalTarget n p) →
      HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
    (∀ n : Nat,
      HasRedundancyBits (Fin n → Bool) n Bool 0 ∧
      Nonempty (SuccinctDS (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1 (prefixParityTarget n))) := by
  refine ⟨fun _hT hΓ => kp18_attractor_block_tree_random_access _hT hΓ, fun n t ht => ?_, ?_, ?_⟩
  · rcases gm07_systematic_prefix_sum_and_rank_tradeoff n t ht with ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · exact gm07_nonsystematic_succinct_barrier.1
  · exact gm07_systematic_vs_nonsystematic_separation.1

/-- **Bridge 2 — Combinatorics on Words (`FW65`) and Kraft–McMillan Coding (`McM56`):**
Connects the Thue–Morse attractor guard (`γ(T_4) = γ(T_5) = 4`, `δ(T_4) = 5/2`, `δ(T_5) = 20/7`)
and the `γ/δ` / `z_self/b` repetitiveness separations to Fine–Wilf periodicity sharpness,
ternary square-freeness vs. binary length-4 square inevitability, and Kraft–McMillan prefix vs.
uniquely decodable code optimality. -/
theorem bridge_fw65_and_mcm56_words_and_coding :
    (minAttractorSize (tmWord 4) = 4 ∧
      minAttractorSize (tmWord 5) = 4 ∧
      deltaRat (tmWord 4) = 5 / 2 ∧
      deltaRat (tmWord 5) = 20 / 7) ∧
    ((∀ n : ℕ, ¬ HasSquare (thueTernary n)) ∧
      (∀ w : List Bool, 4 ≤ w.length → HasSquare w)) ∧
    ((fineWilfExtremal 5 8).length = 11 ∧
      HasPeriod (fineWilfExtremal 5 8) 5 ∧ HasPeriod (fineWilfExtremal 5 8) 8 ∧
      ¬ HasPeriod (fineWilfExtremal 5 8) 1) ∧
    (IsPrefixFree prefixCode01011 ∧
      (IsUniquelyDecodable suffixCode01 ∧ ¬ IsPrefixFree suffixCode01) ∧
      (kraftSum overKraftCode = 9 / 8 ∧ ¬ IsUniquelyDecodable overKraftCode)) := by
  rcases thue_morse_gamma_four_guard with ⟨h1, h2, h3, h4, _, _⟩
  rcases fw65_sharpness_and_concrete_witnesses with ⟨⟨_, hfw1, hfw2, hfw3, hfw4⟩, _⟩
  rcases mcm56_sharpness_and_concrete_witnesses with ⟨⟨hm1, hm2, _⟩, ⟨hm3, _⟩, _⟩
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨fw65_ternary_square_free, fw65_binary_len4_has_square⟩,
    ⟨hfw1, hfw2, hfw3, hfw4⟩, ⟨hm1, hm2, hm3⟩⟩

/-- **Bridge 3 — Meta-Complexity (`RK`/`RKt`/`RKS`) and Complexity Barriers (Peano-Free):**
Unites optimal repetitiveness compression `NP`-completeness (`MINIMUM STRING ATTRACTOR`, `EMDCP`,
`IMDCP`) and the `δ ≤ γ ≤ b ≤ z_self ≤ g_rl ≤ g` hierarchy with Kolmogorov incompressibility
(`meta_complexity_incompressibility_quad_bridge`, `rk_is_immune`), natural-proofs circuit
switching, algebrization/relativization, and bounded-arithmetic (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`)
witnessing separations—without any Peano consistency assumption. -/
theorem bridge_meta_complexity_and_barriers_peano_free :
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔
        MinimumStringAttractorFeasible (reduce3SATToMinimumStringAttractor φ)) ∧
      (Satisfiable3SAT φ ↔ ExternalMacroDataCompressionFeasible (reduce3SATToEMDCP φ)) ∧
      (Satisfiable3SAT φ ↔ InternalMacroDataCompressionFeasible (reduce3SATToIMDCP φ))) ∧
    (∀ n : Nat, 2 ≤ n →
      (∃ x : Word, x.length = n ∧ InRK x) ∧
      (∃ x : Word, x.length = n ∧ InRKt x) ∧
      (∃ x : Word, x.length = n ∧ InRKS x)) ∧
    (∀ (c : Nat) (M : BinaryMachine.Program),
      ¬ (∀ k : Nat, ∃ (t : Nat) (x : Word),
        runBMOutput M (encodeNatBits (bitWidth k) k) t = some x ∧
        k ≤ x.length ∧ InRK_c c x)) ∧
    (∀ n : Nat, 4 ≤ n →
      (HasCircuitOfBitSize (evalTable n (switchedHardTable n (2 ^ n - 1))) n (2 ^ n - 1) ↔
        switchedCollapseTrigger n = true)) ∧
    (∀ L : List Bool → Bool, InNPA bstar L → InPA bstar L) ∧
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ))) := by
  refine ⟨fun φ => ?_, fun n hn => ?_, rk_is_immune, switchedHardTable_collapses_iff,
    three_barriers_p_vs_np_synthesis.1.1, ?_⟩
  · exact ⟨(kp18_3sat_to_k_attractor_and_minimum_attractor φ).1,
      (ss82_3sat_to_emdcp_and_imdcp φ).2.2.1, (ss82_3sat_to_emdcp_and_imdcp φ).2.2.2⟩
  · rcases meta_complexity_incompressibility_quad_bridge n hn with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩
  · rcases v0_vtc0_vnc1_unconditional_witnessing_contrast.1 with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩

/-! ## Section 4: Optional Peano Grand-Barrier Capstone (Strictly Isolated) -/

/-- **Optional Peano Grand-Barrier Capstone (`repetitiveness_hierarchy_grand_barrier_peano_capstone`):**
Isolated optional synthesis pairing the complete repetitiveness-measures hierarchy (`δ ≤ γ ≤ b ≤
z_self ≤ g_rl ≤ g`, `γ ≤ 2 · r_$`, separations, attractor random access, and `NP`-completeness)
and the `GM07`/`FW65`/`McM56`/meta-complexity bridges with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem repetitiveness_hierarchy_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {α : Type*} [LinearOrder α] (T : List α),
      deltaRat T ≤ (minAttractorSize T : ℚ) ∧
      minAttractorSize T ≤ bmsSize T ∧
      bmsSize T ≤ lz77SelfSize T ∧
      lz77SelfSize T ≤ rlslpSize T ∧
      rlslpSize T ≤ slpSize T ∧
      minAttractorSize T ≤ 2 * bwtDollarRuns T) ∧
    (bwtDollarRuns (fibWord 7) < lz77SelfSize (fibWord 7) ∧
      lz77SelfSize db4Word < bwtDollarRuns db4Word) ∧
    (∀ φ : Formula3SAT,
      (Satisfiable3SAT φ ↔
        MinimumStringAttractorFeasible (reduce3SATToMinimumStringAttractor φ)) ∧
      (Satisfiable3SAT φ ↔ ExternalMacroDataCompressionFeasible (reduce3SATToEMDCP φ)) ∧
      (Satisfiable3SAT φ ↔ InternalMacroDataCompressionFeasible (reduce3SATToIMDCP φ))) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  refine ⟨?_, ?_, bridge_meta_complexity_and_barriers_peano_free.1, ?_⟩
  · intro α _ T
    rcases kp18_navarro21_repetitiveness_hierarchy T with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, kp18_gamma_le_two_bwt_runs T⟩
  · exact ⟨bwtRuns_vs_lz77Self_bidirectional_incomparability.1.2.2,
      bwtRuns_vs_lz77Self_bidirectional_incomparability.2.2.2⟩
  · rcases four_barrier_and_escape_route_synthesis.1.1 with ⟨h1, h2, h3, h4, h5, _, _⟩
    exact ⟨h1, h2, h3, h4, h5⟩

end PNP.RepetitivenessMeasuresHierarchyAtlas
