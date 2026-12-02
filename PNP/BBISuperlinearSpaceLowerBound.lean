/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBIKWaySubspaceAndTotalSpaceCore
import PNP.PebblingSubstitutionTimeSpace

/-!
# Explicit Length–Space Trade-Offs for XOR-Substituted Pebbling Formulas

This module instantiates the trade-off programme of Beame, Beck, and Impagliazzo
(SIAM J. Comput. 45(4), 2016) and Ben-Sasson and Nordström (ICS 2011) on an explicit family of
XOR-substituted pebbling formulas, and records exact exponents.

**The family.** For `n ≥ 2` and `c ≥ 1`, `bbiDAG n c` is the chain-and-spine trade-off graph
`csTradeoffDAG n (n ^ c) (n ^ c)` of `PNP.PebblingSubstitutionTimeSpace`: `n` chains of length
`n ^ c + 1` feeding `n ^ c` spine blocks of size `n`. It has `V = 2 n ^ (c + 1) + n + 1` vertices,
and the formula `bbiFormula n c = pebXorCNF (bbiDAG n c)` is an unsatisfiable `6`-CNF on
`N = 2 V` variables, so `4 n ^ (c + 1) ≤ N ≤ 8 n ^ (c + 1)` (`bbiFormula_numVars_bounds`).

**Results (all unconditional).**
1. Short proofs exist: a refutation of length `≤ 26 V + 5 = O(N)` and width `≤ 6`
   (`bbiFormula_poly_length_ub`).
2. Small-space proofs exist: a refutation of clause space `≤ 34` and width `≤ 6`
   (`bbiFormula_const_space_ub`).
3. They cannot be combined: every refutation of clause space `s` with `4 s ≤ n` has length
   `L` with `n ^ (2 c + 1) < 16 s L` (`bbi_res_length_space_tradeoff`). In terms of `N`, clause
   space `s ≤ n / 4 ≈ (N / 4) ^ (1 / (c + 1)) / 4` forces `L > n ^ (2 c + 1) / (16 s)`, which is
   `Ω(N ^ (2 - 1 / (c + 1)) / s)`, against the linear `O(N)` length available without the space
   restriction. The same holds with `s` replaced by `ts + 1` for total literal space `ts`
   (`bbi_res_length_totalSpace_tradeoff`). Stated purely in `N`: if `8 (4 s) ^ (c + 1) ≤ N` then
   `N ^ (2 c + 1) < 8 ^ (2 c + 1) (16 s L) ^ (c + 1)` (`bbi_tradeoff_in_numVars`).
4. Slice progress: under the narrow-slice-chain decomposition of
   `PNP.BBIKWaySubspaceAndTotalSpaceCore`, every refutation in the trade-off regime yields `T + 1`
   restricted-narrow snapshots whose `i`-th member is implied by at most `i · ⌈L / T⌉` axioms
   (`bbi_slice_progress_ub`).

**Scope (honest).** The trade-off proved here is *polynomial* (a superlinear length blowup) and
holds for *sublinear* clause space `s ≤ n / 4`. The superpolynomial length lower bounds of
Beame–Beck–Impagliazzo in the *superlinear* space regime (for Tseitin formulas on grid-like
graphs, via their formula-specific narrow-progress analysis) are not formalized; see
`PNP.BBIClauseVsTotalSpaceHierarchy` for the precise boundary.
-/

namespace PNP.BBISuperlinearSpaceLowerBound

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BBIKWaySubspaceAndTotalSpaceCore

/-! ## Section 1: The Formula Family -/

/-- `1 ≤ n ^ c` for `n ≥ 2`. -/
theorem one_le_pow_of_two_le {n : Nat} (c : Nat) (hn : 2 ≤ n) : 1 ≤ n ^ c :=
  Nat.pow_pos (by omega)

/-- The trade-off DAG with `n` chains of length `n ^ c + 1` and `n ^ c` spine blocks. -/
def bbiDAG (n c : Nat) (hn : 2 ≤ n) : PNP.PebDAG :=
  PNP.csTradeoffDAG n (n ^ c) (n ^ c) hn (one_le_pow_of_two_le c hn) (one_le_pow_of_two_le c hn)

/-- Number of variables of `bbiFormula n c`. -/
def bbiNumVars (n c : Nat) (hn : 2 ≤ n) : Nat :=
  2 * (bbiDAG n c hn).numVerts

/-- The XOR-substituted pebbling formula on `bbiDAG n c`. -/
def bbiFormula (n c : Nat) (hn : 2 ≤ n) : CNF (bbiNumVars n c hn) :=
  PNP.pebXorCNF (bbiDAG n c hn)

/-- Vertex count of `bbiDAG n c`: `2 n ^ (c + 1) + n + 1`. -/
theorem bbiDAG_numVerts (n c : Nat) (hn : 2 ≤ n) :
    (bbiDAG n c hn).numVerts = 2 * n ^ (c + 1) + n + 1 := by
  simp only [bbiDAG, PNP.csTradeoffDAG, pow_succ]
  ring

/-- Variable count bounds: `4 n ^ (c + 1) ≤ N ≤ 8 n ^ (c + 1)`. -/
theorem bbiFormula_numVars_bounds (n c : Nat) (hn : 2 ≤ n) :
    4 * n ^ (c + 1) ≤ bbiNumVars n c hn ∧ bbiNumVars n c hn ≤ 8 * n ^ (c + 1) := by
  have hv := bbiDAG_numVerts n c hn
  have hp : n ≤ n ^ (c + 1) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [bbiNumVars, hv]
  omega

/-- `bbiFormula n c` is unsatisfiable. -/
theorem bbiFormula_unsat (n c : Nat) (hn : 2 ≤ n) : CNF.Unsatisfiable (bbiFormula n c hn) :=
  PNP.pebXorCNF_unsat _

/-- `bbiFormula n c` is a `6`-CNF. -/
theorem bbiFormula_width_le (n c : Nat) (hn : 2 ≤ n) : cnfWidth (bbiFormula n c hn) ≤ 6 :=
  PNP.cnfWidth_pebXorCNF_le_6 _

/-! ## Section 2: Upper Bounds -/

/-- **Short proofs (`bbiFormula_poly_length_ub`).** `bbiFormula n c` has a refutation of length
`≤ 26 (2 n ^ (c + 1) + n + 1) + 5` (linear in the number of variables) and width `≤ 6`. -/
theorem bbiFormula_poly_length_ub (n c : Nat) (hn : 2 ≤ n) :
    ∃ π : ResConfigProof (bbiFormula n c hn),
      π.length ≤ 26 * (2 * n ^ (c + 1) + n + 1) + 5 ∧ π.maxWidth ≤ 6 ∧
      π.length ≤ 13 * bbiNumVars n c hn + 5 := by
  obtain ⟨π, hlen, hw⟩ : ∃ π : ResConfigProof (bbiFormula n c hn),
      π.length ≤ 26 * (bbiDAG n c hn).numVerts + 5 ∧ π.maxWidth ≤ 6 :=
    PNP.pebXorCNF_linear_length_const_width (bbiDAG n c hn)
  have hv := bbiDAG_numVerts n c hn
  refine ⟨π, by rw [← hv]; exact hlen, hw, ?_⟩
  calc π.length ≤ 26 * (bbiDAG n c hn).numVerts + 5 := hlen
    _ = 13 * bbiNumVars n c hn + 5 := by simp only [bbiNumVars]; ring

/-- **Small-space proofs (`bbiFormula_const_space_ub`).** `bbiFormula n c` has a refutation of
clause space `≤ 34` and width `≤ 6`. -/
theorem bbiFormula_const_space_ub (n c : Nat) (hn : 2 ≤ n) :
    ∃ π : ResConfigProof (bbiFormula n c hn), π.clauseSpace ≤ 34 ∧ π.maxWidth ≤ 6 :=
  PNP.csTradeoff_const_space n (n ^ c) (n ^ c) hn _ _

/-! ## Section 3: The Length–Space Trade-Off -/

/-- Arithmetic core of the trade-off: with `M = n ^ c ≥ n ≥ 4 s`, `q = (M - 1) / (2 s)`, and
`X = (n - 2 s) M - 1`, we have `n ^ (2 c + 1) ≤ 16 s q X`. -/
private theorem tradeoff_arith {n c s : Nat} (hc : 1 ≤ c) (hn : 2 ≤ n) (hs : 1 ≤ s)
    (h4s : 4 * s ≤ n) :
    n ^ (2 * c + 1) ≤
      16 * s * (((n ^ c - 1) / (2 * s)) * ((n - 2 * s) * n ^ c - 1)) := by
  set M := n ^ c with hM
  have hnM : n ≤ M := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ c := Nat.pow_le_pow_right (by omega) hc
  set q := (M - 1) / (2 * s) with hq
  have hdiv : 2 * s * q + (M - 1) % (2 * s) = M - 1 := Nat.div_add_mod (M - 1) (2 * s)
  have hmod := Nat.mod_lt (M - 1) (show 0 < 2 * s by omega)
  have hA : M ≤ 4 * s * q := by
    have h4 : 4 * s * q = 2 * (2 * s * q) := by ring
    omega
  set X := (n - 2 * s) * M - 1 with hX
  have hX2 : n * M ≤ 4 * X := by
    have h1 : n ≤ 2 * (n - 2 * s) := by omega
    have h2 : n * M ≤ 2 * (n - 2 * s) * M := Nat.mul_le_mul_right M h1
    have h3 : 4 ≤ n * M := by nlinarith
    have h4 : 2 * (n - 2 * s) * M = 2 * ((n - 2 * s) * M) := by ring
    omega
  have hprod : M * (n * M) ≤ (4 * s * q) * (4 * X) := Nat.mul_le_mul hA hX2
  have hpow : n ^ (2 * c + 1) = M * (n * M) := by
    rw [hM, pow_succ, two_mul, pow_add]; ring
  rw [hpow]
  calc M * (n * M) ≤ (4 * s * q) * (4 * X) := hprod
    _ = 16 * s * (q * X) := by ring

/-- **Main trade-off (`bbi_res_length_space_tradeoff`).** For `c ≥ 1` and `n ≥ 2`, every refutation
`π` of `bbiFormula n c` with `4 · π.clauseSpace ≤ n` satisfies
`n ^ (2 c + 1) < 16 · π.clauseSpace · π.length`. -/
theorem bbi_res_length_space_tradeoff (n c : Nat) (hc : 1 ≤ c) (hn : 2 ≤ n)
    (π : ResConfigProof (bbiFormula n c hn)) (hs : 4 * π.clauseSpace ≤ n) :
    n ^ (2 * c + 1) < 16 * π.clauseSpace * π.length := by
  set s := π.clauseSpace with hsdef
  have hs1 : 1 ≤ s := one_le_resConfig_clauseSpace π
  have ht := PNP.pebbling_resolution_time_space_tradeoff n (n ^ c) (n ^ c) hn
    (one_le_pow_of_two_le c hn) (one_le_pow_of_two_le c hn)
  obtain ⟨-, -, -, -, hlb⟩ := ht
  have hq : (n ^ c - 1) / (2 * s) * (2 * s) < n ^ c := by
    have h1 := Nat.div_mul_le_self (n ^ c - 1) (2 * s)
    have h2 := one_le_pow_of_two_le c hn
    omega
  have hmain := hlb π ((n ^ c - 1) / (2 * s)) hq
  have harith := tradeoff_arith hc hn hs1 hs
  calc n ^ (2 * c + 1)
      ≤ 16 * s * (((n ^ c - 1) / (2 * s)) * ((n - 2 * s) * n ^ c - 1)) := harith
    _ < 16 * s * π.length := Nat.mul_lt_mul_of_pos_left hmain (by omega)

/-- **Total-space form (`bbi_res_length_totalSpace_tradeoff`).** Every refutation `π` of
`bbiFormula n c` with `4 · (π.totalSpace + 1) ≤ n` satisfies
`n ^ (2 c + 1) < 16 · (π.totalSpace + 1) · π.length`. -/
theorem bbi_res_length_totalSpace_tradeoff (n c : Nat) (hc : 1 ≤ c) (hn : 2 ≤ n)
    (π : ResConfigProof (bbiFormula n c hn)) (hts : 4 * (π.totalSpace + 1) ≤ n) :
    n ^ (2 * c + 1) < 16 * (π.totalSpace + 1) * π.length := by
  have hle := resConfig_clauseSpace_le_total_add_one π
  have h := bbi_res_length_space_tradeoff n c hc hn π (by omega)
  exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle))

/-- Corollary: refutations of clause space `s ≤ n / 4` are longer than `n ^ (2 c + 1) / (16 s)`. -/
theorem bbi_res_length_lb_div (n c : Nat) (hc : 1 ≤ c) (hn : 2 ≤ n)
    (π : ResConfigProof (bbiFormula n c hn)) (hs : 4 * π.clauseSpace ≤ n) :
    n ^ (2 * c + 1) / (16 * π.clauseSpace) < π.length := by
  have h := bbi_res_length_space_tradeoff n c hc hn π hs
  have hs1 := one_le_resConfig_clauseSpace π
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  calc n ^ (2 * c + 1) < 16 * π.clauseSpace * π.length := h
    _ = π.length * (16 * π.clauseSpace) := by ring

/-- **Superlinear blowup.** For `c ≥ 1`, `n ≥ 2`, and `s ≤ n / 4`, the space-`s` length lower
bound exceeds the unrestricted length upper bound by the factor `n ^ c / (1664 s)`: precisely,
`n ^ c · (26 (2 n ^ (c + 1) + n + 1) + 5) ≤ 1664 · n ^ (2 c + 1)`, so every space-`s` refutation
is longer than `(n ^ c / (26624 s)) ·` (the length of the short proof). -/
theorem bbi_superlinear_blowup_factor (n c : Nat) (hn : 2 ≤ n) :
    n ^ c * (26 * (2 * n ^ (c + 1) + n + 1) + 5) ≤ 1664 * n ^ (2 * c + 1) := by
  have hp : n ≤ n ^ (c + 1) := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp1 : 1 ≤ n ^ (c + 1) := le_trans (by omega) hp
  have hb : 26 * (2 * n ^ (c + 1) + n + 1) + 5 ≤ 109 * n ^ (c + 1) := by omega
  have he : n ^ c * n ^ (c + 1) = n ^ (2 * c + 1) := by
    rw [← pow_add]; congr 1; ring
  calc n ^ c * (26 * (2 * n ^ (c + 1) + n + 1) + 5)
      ≤ n ^ c * (109 * n ^ (c + 1)) := Nat.mul_le_mul_left _ hb
    _ = 109 * (n ^ c * n ^ (c + 1)) := by ring
    _ = 109 * n ^ (2 * c + 1) := by rw [he]
    _ ≤ 1664 * n ^ (2 * c + 1) := Nat.mul_le_mul_right _ (by omega)

/-- **Trade-off in terms of the variable count (`bbi_tradeoff_in_numVars`).** Let
`N = bbiNumVars n c` and let `π` be a refutation of clause space `s` with `8 (4 s) ^ (c + 1) ≤ N`.
Then `4 s ≤ n`, and the length `L` of `π` satisfies `N ^ (2 c + 1) < 8 ^ (2 c + 1) (16 s L) ^ (c + 1)`,
i.e. `L > (N / 8) ^ ((2 c + 1) / (c + 1)) / (16 s)`. -/
theorem bbi_tradeoff_in_numVars (n c : Nat) (hc : 1 ≤ c) (hn : 2 ≤ n)
    (π : ResConfigProof (bbiFormula n c hn))
    (hs : 8 * (4 * π.clauseSpace) ^ (c + 1) ≤ bbiNumVars n c hn) :
    4 * π.clauseSpace ≤ n ∧
    bbiNumVars n c hn ^ (2 * c + 1) <
      8 ^ (2 * c + 1) * (16 * π.clauseSpace * π.length) ^ (c + 1) := by
  obtain ⟨-, hN⟩ := bbiFormula_numVars_bounds n c hn
  have h4s : 4 * π.clauseSpace ≤ n := by
    have h1 : (4 * π.clauseSpace) ^ (c + 1) ≤ n ^ (c + 1) := by omega
    exact (Nat.pow_le_pow_iff_left (by omega)).mp h1
  refine ⟨h4s, ?_⟩
  have ht := bbi_res_length_space_tradeoff n c hc hn π h4s
  have h1 : (n ^ (2 * c + 1)) ^ (c + 1) < (16 * π.clauseSpace * π.length) ^ (c + 1) :=
    Nat.pow_lt_pow_left ht (by omega)
  have h2 : bbiNumVars n c hn ^ (2 * c + 1) ≤ (8 * n ^ (c + 1)) ^ (2 * c + 1) :=
    Nat.pow_le_pow_left hN _
  have h3 : (8 * n ^ (c + 1)) ^ (2 * c + 1) = 8 ^ (2 * c + 1) * (n ^ (2 * c + 1)) ^ (c + 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (c + 1) (2 * c + 1)]
  calc bbiNumVars n c hn ^ (2 * c + 1) ≤ (8 * n ^ (c + 1)) ^ (2 * c + 1) := h2
    _ = 8 ^ (2 * c + 1) * (n ^ (2 * c + 1)) ^ (c + 1) := h3
    _ < 8 ^ (2 * c + 1) * (16 * π.clauseSpace * π.length) ^ (c + 1) :=
        Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by norm_num))

/-! ## Section 4: Slice Progress in the Trade-Off Regime -/

/-- **Slice progress (`bbi_slice_progress_ub`).** For every refutation `π` of `bbiFormula n c`,
every `T ≥ 1`, and every `W` with `(T + 1) · s · 2 ^ W < 3 ^ W`, there is a three-valued restriction
`ρ` and a narrow slice chain `M_0 = ∅, …, M_T ∋ ⊥` (every clause satisfied by `ρ` or of width `< W`,
at most `s` clauses each) such that each `M_i` is implied by at most `i · ⌈L / T⌉` axioms: the
axiom potential advances by at most `⌈L / T⌉` per slice. -/
theorem bbi_slice_progress_ub (n c : Nat) (hn : 2 ≤ n) (π : ResConfigProof (bbiFormula n c hn))
    {T : Nat} (hT : 1 ≤ T) (W : Nat) (hcount : (T + 1) * π.clauseSpace * 2 ^ W < 3 ^ W) :
    ∃ (ρ : Fin (bbiNumVars n c hn) → Option Bool)
      (C : NarrowSliceChain stdDec (bbiFormula n c hn) ρ T (sliceLen π.length T)
        π.clauseSpace W),
      ∀ i ≤ T, ∃ D : List (Clause (bbiNumVars n c hn)),
        D.length ≤ i * sliceLen π.length T ∧ (∀ d ∈ D, d ∈ bbiFormula n c hn) ∧
        ∀ a : Assignment (bbiNumVars n c hn), (∀ d ∈ D, d.eval a = true) →
          ∀ d ∈ C.M i, d.eval a = true := by
  obtain ⟨ρ, ⟨C⟩⟩ := bbi_narrow_slice_chain stdDec π hT 1 W one_le_symbolsFor_stdDec
    (by simp) (by simp) (by simpa using hcount)
  exact ⟨ρ, C, narrowSliceChain_cumulative stdDec C⟩

/-! ## Section 5: Combined Statement -/

/-- **Explicit trade-off package (`bbi_explicit_tradeoff_package`).** For `c ≥ 1`, `n ≥ 2`, the
unsatisfiable `6`-CNF `bbiFormula n c` on `N ∈ [4 n ^ (c + 1), 8 n ^ (c + 1)]` variables has
a linear-length refutation and a constant-space refutation, yet every refutation of clause space
`s ≤ n / 4` (or total space `ts` with `ts + 1 ≤ n / 4`) has length `> n ^ (2 c + 1) / (16 s)`. -/
theorem bbi_explicit_tradeoff_package (n c : Nat) (hc : 1 ≤ c) (hn : 2 ≤ n) :
    CNF.Unsatisfiable (bbiFormula n c hn) ∧ cnfWidth (bbiFormula n c hn) ≤ 6 ∧
    (4 * n ^ (c + 1) ≤ bbiNumVars n c hn ∧ bbiNumVars n c hn ≤ 8 * n ^ (c + 1)) ∧
    (∃ π : ResConfigProof (bbiFormula n c hn),
      π.length ≤ 26 * (2 * n ^ (c + 1) + n + 1) + 5 ∧ π.maxWidth ≤ 6) ∧
    (∃ π : ResConfigProof (bbiFormula n c hn), π.clauseSpace ≤ 34 ∧ π.maxWidth ≤ 6) ∧
    (∀ π : ResConfigProof (bbiFormula n c hn), 4 * π.clauseSpace ≤ n →
      n ^ (2 * c + 1) < 16 * π.clauseSpace * π.length) ∧
    (∀ π : ResConfigProof (bbiFormula n c hn), 4 * (π.totalSpace + 1) ≤ n →
      n ^ (2 * c + 1) < 16 * (π.totalSpace + 1) * π.length) := by
  obtain ⟨p₁, h₁, hw₁, -⟩ := bbiFormula_poly_length_ub n c hn
  exact ⟨bbiFormula_unsat n c hn, bbiFormula_width_le n c hn, bbiFormula_numVars_bounds n c hn,
    ⟨p₁, h₁, hw₁⟩, bbiFormula_const_space_ub n c hn,
    fun π hs => bbi_res_length_space_tradeoff n c hc hn π hs,
    fun π hts => bbi_res_length_totalSpace_tradeoff n c hc hn π hts⟩

end PNP.BBISuperlinearSpaceLowerBound
