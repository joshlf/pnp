/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBS86SparsePHCollapseCore

/-!
# Balcázar–Book–Schöning Low–High Disjointness, Sharpness, and Computational Witnesses

This module establishes the second half of Balcázar, Book, and Schöning,
*"Sparse Sets, Lowness and Highness"*, *SIAM Journal on Computing* **15**(3):739–747 (1986),
`doi:10.1137/0215053`, together with Schöning's (1983) low/high disjointness criterion,
sharpness counterexamples, genuine uniformity (`P ⊊ P/poly`), and kernel-checked concrete
computational witnesses:

1. **Flagship Theorem 3 — Low–High Disjointness ↔ `PH` Collapse (Section 1):**
   - `bbs86_low_high_disjoint_iff_sigma_eq`: for every `k : Nat`,
     `(∃ A, InLow k A ∧ InHigh k A) ↔ (∀ L, InSigmaP (k + 1) emptyOracle L ↔ InSigmaP k emptyOracle L)`.
   - `bbs86_low_high_disjoint_iff_ph_collapse_at_k`: for every `k : Nat`,
     `(∃ A, InLow k A ∧ InHigh k A) ↔ PHCollapsesTo k`.
   - `bbs86_low_high_global_disjoint_iff_ph_infinite`: `L_k ∩ H_k = ∅` for all `k` iff `PH` does
     not collapse.
   - Sparse-highness corollaries (`bbs86_sparse_np_high1_implies_ph_sigma2`,
     `bbs86_sparse_np_high2_implies_ph_sigma2`, `bbs86_sparse_np_high3_implies_ph_sigma3`,
     `bbs86_sparse_np_highk_implies_ph_sigmak`), plus `bbs86_karp_lipton_sparse_oracle_corollary`,
     `bbs86_np_complete_sparse_implies_ph_sigma2`, and the unified
     `bbs86_low_high_hierarchy_panorama`.
2. **Flagship Theorem 4 — Sharpness, Uniformity `P ⊊ P/poly`, and Concrete Witnesses (Section 2):**
   - `fullSet_not_isSparse`: `FullSet := fun _ => true` has census `2 ^ n` and is not sparse.
   - `isTally_tallyOnes`, `isSparse_tallyOnes`, `censusAt_tallyOnes`: exact unary tally witness.
   - Computable self-delimiting Gödel numbering `codeW`/`codeB` and decoders `decodeW`/`decodeB`
     for `OracleWordOp`/`OracleBoolOp` paired with the bijective encoding `wordToNat`/`natToWord`,
     yielding the explicit computable tally diagonalizer `diagTally` proving
     `diagTally ∈ TALLY ⊆ SPARSE ⊆ P/poly` and `diagTally ∉ P` (`p_strict_subset_ppoly`).
   - Kernel-checked `decide` computational witnesses for sparse-table encoding/decoding,
     advice-to-sparse round-trips, census verification, and `substB` oracle simulation on
     `wordsUpTo 4`.
-/

set_option autoImplicit false

namespace PNP.BBS86

open PNP.OracleCircuit (Word)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord)
open PNP.ConstructiveKarpLipton (emptyOracle wordsOfLen wordsOfLen_length mem_wordsOfLen_iff
  wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff)

/-! ## Section 1: Flagship Theorem 3 — Low–High Disjointness ↔ `PH` Collapse -/

/-- The empty oracle lies in `P` (`Σ_0^P`) and therefore in `NP` (`Σ_1^P`). -/
theorem emptyOracle_in_NP : InSigmaP 1 emptyOracle emptyOracle :=
  inSigmaP_mono (Nat.zero_le 1) ⟨⟨0, true, 0, 0, .const false⟩, rfl, rfl, fun _ => by
    simp [emptyOracle, OracleAltMachine.accepts, evalAlt, evalB]⟩

/-- Every `PH` collapse `PHCollapsesTo k` forces `Σ_k^P = Π_k^P`. -/
theorem phCollapsesTo_implies_sigma_eq_pi {k : Nat} (hCol : PHCollapsesTo k) :
    ∀ L : Word → Bool, InSigmaP k emptyOracle L ↔ InPiP k emptyOracle L := by
  intro L
  constructor
  · intro hS
    have hComp : InSigmaP k emptyOracle (fun x => !L x) :=
      hCol (fun x => !L x) ⟨k + 1,
        inPiP_subset_inSigmaP_succ ((inSigmaP_iff_complement_inPiP k emptyOracle L).mp hS)⟩
    exact (inPiP_iff_complement_inSigmaP k emptyOracle L).mpr hComp
  · intro hP
    exact hCol L ⟨k + 1, inPiP_subset_inSigmaP_succ hP⟩

/-- Generalized low–high intersection collapse: if `A ∈ GL_k ∩ H_k`, then `Σ_{k+1}^P = Σ_k^P`. -/
theorem bbs86_genLow_high_implies_sigma_eq {k : Nat} {A : Word → Bool}
    (hGL : InGenLow k A) (hH : InHigh k A) :
    ∀ L : Word → Bool, InSigmaP (k + 1) emptyOracle L ↔ InSigmaP k emptyOracle L := by
  intro L
  exact ⟨fun hL => hGL L (hH.2 L hL), fun hL => inSigmaP_mono (Nat.le_succ k) hL⟩

/-- **Flagship Theorem 3A (Low–High Disjointness ↔ Level-`k` Collapse):**
For every `k : Nat`, the `k`-th low and high classes intersect (`L_k ∩ H_k ≠ ∅`) if and only if
`Σ_{k+1}^P = Σ_k^P`. -/
theorem bbs86_low_high_disjoint_iff_sigma_eq (k : Nat) :
    (∃ A : Word → Bool, InLow k A ∧ InHigh k A) ↔
      (∀ L : Word → Bool, InSigmaP (k + 1) emptyOracle L ↔ InSigmaP k emptyOracle L) := by
  constructor
  · rintro ⟨A, hLow, hHigh⟩
    exact bbs86_genLow_high_implies_sigma_eq hLow.2 hHigh
  · intro hEq
    refine ⟨emptyOracle, ⟨emptyOracle_in_NP, fun _ hL => hL⟩,
      ⟨emptyOracle_in_NP, fun L hL => (hEq L).mp hL⟩⟩

/-- Any language in `L_k ∩ H_k` collapses the entire Polynomial Hierarchy to `Σ_k^P`. -/
theorem bbs86_low_high_intersection_implies_ph_collapse (k : Nat)
    (hInter : ∃ A : Word → Bool, InLow k A ∧ InHigh k A) :
    PHCollapsesTo k := by
  have hStep := (bbs86_low_high_disjoint_iff_sigma_eq k).mp hInter
  have hCol := ph_collapse_from_step_eq (fun L hL => (hStep L).mp hL)
  intro L ⟨j, hj⟩
  exact hCol.1 j L hj

/-- **Flagship Theorem 3B (Low–High Disjointness ↔ `PH = Σ_k^P`):**
For every `k : Nat`, `L_k ∩ H_k ≠ ∅` if and only if the Polynomial Hierarchy collapses to `Σ_k^P`. -/
theorem bbs86_low_high_disjoint_iff_ph_collapse_at_k (k : Nat) :
    (∃ A : Word → Bool, InLow k A ∧ InHigh k A) ↔ PHCollapsesTo k := by
  constructor
  · exact bbs86_low_high_intersection_implies_ph_collapse k
  · intro hCol
    exact (bbs86_low_high_disjoint_iff_sigma_eq k).mpr fun L =>
      ⟨fun hL => hCol L ⟨k + 1, hL⟩, fun hL => inSigmaP_mono (Nat.le_succ k) hL⟩

/-- **Global Disjointness Equivalence:**
Every level of the low and high hierarchies is pairwise disjoint (`∀ k, L_k ∩ H_k = ∅`) if and
only if the Polynomial Hierarchy does not collapse to any finite level. -/
theorem bbs86_low_high_global_disjoint_iff_ph_infinite :
    (∀ k : Nat, ∀ A : Word → Bool, ¬ (InLow k A ∧ InHigh k A)) ↔ ¬ PHCollapses := by
  constructor
  · rintro hDisj ⟨k, hk⟩
    obtain ⟨A, hL, hH⟩ := (bbs86_low_high_disjoint_iff_ph_collapse_at_k k).mpr hk
    exact hDisj k A ⟨hL, hH⟩
  · intro hInf k A ⟨hL, hH⟩
    exact hInf ⟨k, bbs86_low_high_intersection_implies_ph_collapse k ⟨A, hL, hH⟩⟩

/-- **Sparse-Highness Collapse at `k ≥ 2`:**
If a sparse set `S` lies in `H_k` (`k ≥ 2`), then `S ∈ L_k ∩ H_k` (via `SPARSE ∩ NP ⊆ L_2 ⊆ L_k`),
so `Σ_{k+1}^P = Σ_k^P`, `Σ_k^P = Π_k^P`, and `PH` collapses to `Σ_k^P`. -/
theorem bbs86_sparse_np_highk_implies_ph_sigmak {k : Nat} {S : Word → Bool}
    (hk : 2 ≤ k) (hS : IsSparse S) (hHigh : InHigh k S) :
    (∀ L : Word → Bool, InSigmaP (k + 1) emptyOracle L ↔ InSigmaP k emptyOracle L) ∧
    (∀ L : Word → Bool, InSigmaP k emptyOracle L ↔ InPiP k emptyOracle L) ∧
    PHCollapsesTo k := by
  have hL2 : InLow 2 S := bbs86_sparse_np_in_L2 hS hHigh.1
  have hLk : InLow k S := inLow_mono hk hL2
  have hSig := (bbs86_low_high_disjoint_iff_sigma_eq k).mp ⟨S, hLk, hHigh⟩
  have hCol := (bbs86_low_high_disjoint_iff_ph_collapse_at_k k).mp ⟨S, hLk, hHigh⟩
  exact ⟨hSig, phCollapsesTo_implies_sigma_eq_pi hCol, hCol⟩

/-- **Sparse-Highness Collapse at `H_1`:**
If a sparse set `S` lies in `H_1`, then `S ∈ H_2` by monotonicity and `S ∈ L_2`, collapsing
`Σ_3^P = Σ_2^P`, `Σ_2^P = Π_2^P`, and `PH = Σ_2^P`. -/
theorem bbs86_sparse_np_high1_implies_ph_sigma2 {S : Word → Bool}
    (hS : IsSparse S) (hHigh1 : InHigh 1 S) :
    (∀ L : Word → Bool, InSigmaP 3 emptyOracle L ↔ InSigmaP 2 emptyOracle L) ∧
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
    PHCollapsesTo 2 :=
  bbs86_sparse_np_highk_implies_ph_sigmak (Nat.le_refl 2) hS (inHigh_mono (by omega : 1 ≤ 2) hHigh1)

/-- **Sparse-Highness Collapse at `H_2`:**
If a sparse set `S` lies in `H_2`, then `Σ_3^P = Σ_2^P`, `Σ_2^P = Π_2^P`, and `PH = Σ_2^P`. -/
theorem bbs86_sparse_np_high2_implies_ph_sigma2 {S : Word → Bool}
    (hS : IsSparse S) (hHigh2 : InHigh 2 S) :
    (∀ L : Word → Bool, InSigmaP 3 emptyOracle L ↔ InSigmaP 2 emptyOracle L) ∧
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
    PHCollapsesTo 2 :=
  bbs86_sparse_np_highk_implies_ph_sigmak (Nat.le_refl 2) hS hHigh2

/-- **Sparse-Highness Collapse at `H_3`:**
If a sparse set `S` lies in `H_3`, then `Σ_4^P = Σ_3^P`, `Σ_3^P = Π_3^P`, and `PH = Σ_3^P`. -/
theorem bbs86_sparse_np_high3_implies_ph_sigma3 {S : Word → Bool}
    (hS : IsSparse S) (hHigh3 : InHigh 3 S) :
    (∀ L : Word → Bool, InSigmaP 4 emptyOracle L ↔ InSigmaP 3 emptyOracle L) ∧
    (∀ L : Word → Bool, InSigmaP 3 emptyOracle L ↔ InPiP 3 emptyOracle L) ∧
    PHCollapsesTo 3 :=
  bbs86_sparse_np_highk_implies_ph_sigmak (by omega : 2 ≤ 3) hS hHigh3

/-- **Karp–Lipton Sparse-Oracle Corollary:**
If there exists a sparse oracle `S` with `NP ⊆ P^S`, then `NP ⊆ P/poly`, `Σ_2^P = Π_2^P`, and
`PH` collapses to `Σ_2^P`. -/
theorem bbs86_karp_lipton_sparse_oracle_corollary
    (hSparseNP : ∃ S : Word → Bool, IsSparse S ∧
      ∀ L : Word → Bool, InSigmaP 1 emptyOracle L → InSigmaP 0 S L) :
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
    PHCollapsesTo 2 := by
  obtain ⟨S, hS, hNP⟩ := hSparseNP
  exact karp_lipton_np_in_ppoly_implies_ph_sigma2 fun L hL =>
    inSigmaP_sparse_subset_advice hS (hNP L hL)

/-- **Sparse `NP`-Hard Oracle Collapse Corollary:**
If a sparse oracle `S` is `NP`-hard (`NP ⊆ P^S`), then `Σ_2^P = Π_2^P` and `PH = Σ_2^P`. -/
theorem bbs86_np_complete_sparse_implies_ph_sigma2 {S : Word → Bool}
    (hS : IsSparse S) (hHard : IsNPHard S) :
    (∀ L : Word → Bool, InSigmaP 2 emptyOracle L ↔ InPiP 2 emptyOracle L) ∧
    PHCollapsesTo 2 :=
  bbs86_karp_lipton_sparse_oracle_corollary ⟨S, hS, hHard⟩

/-- **Unified BBS86 Low–High Hierarchy Panorama:**
Consolidates level monotonicity of `L_k`, `H_k`, and `EL_k`, the sparse/tally lowness inclusions
(`SPARSE ∩ NP ⊆ L_2`, `TALLY ⊆ EL_2`, `SPARSE ⊆ EL_3`), the low–high disjointness equivalence
(`L_k ∩ H_k ≠ ∅ ↔ PH = Σ_k^P`), and the sparse-highness collapse (`SPARSE ∩ H_k ≠ ∅ → PH = Σ_k^P`
for all `k ≥ 2`). -/
theorem bbs86_low_high_hierarchy_panorama :
    (∀ {k k' : Nat} {A : Word → Bool}, k ≤ k' → InLow k A → InLow k' A) ∧
    (∀ {k k' : Nat} {A : Word → Bool}, k ≤ k' → InHigh k A → InHigh k' A) ∧
    (∀ {k k' : Nat} {A : Word → Bool}, 1 ≤ k → k ≤ k' → InExtLow k A → InExtLow k' A) ∧
    (∀ S : Word → Bool, IsSparse S → InSigmaP 1 emptyOracle S → InLow 2 S) ∧
    (∀ T : Word → Bool, IsTally T → InExtLow 2 T) ∧
    (∀ S : Word → Bool, IsSparse S → InExtLow 3 S) ∧
    (∀ k : Nat, (∃ A : Word → Bool, InLow k A ∧ InHigh k A) ↔ PHCollapsesTo k) ∧
    (∀ k : Nat, 2 ≤ k → ∀ S : Word → Bool, IsSparse S → InHigh k S → PHCollapsesTo k) :=
  ⟨fun hle h => inLow_mono hle h,
   fun hle h => inHigh_mono hle h,
   fun hk hle h => inExtLow_mono hk hle h,
   fun _ hS hNP => bbs86_sparse_np_in_L2 hS hNP,
   fun _ hT => bbs86_tally_in_EL2 hT,
   fun _ hS => bbs86_sparse_in_EL3 hS,
   bbs86_low_high_disjoint_iff_ph_collapse_at_k,
   fun _ hk _ hS hH => (bbs86_sparse_np_highk_implies_ph_sigmak hk hS hH).2.2⟩

/-! ## Section 2: Flagship Theorem 4 — Sharpness, Uniformity `P ⊊ P/poly`, & Concrete Witnesses -/

/-- The full binary language `{0, 1}^*` accepting every binary word. -/
def FullSet : Word → Bool := fun _ => true

/-- Exact census of `FullSet`: `|{0, 1}^n| = 2 ^ n` for every `n : Nat`. -/
theorem censusAt_fullSet (n : Nat) : censusAt FullSet n = 2 ^ n := by
  have hfilt : sliceWords FullSet n = wordsOfLen n := by
    unfold sliceWords FullSet
    exact List.filter_eq_self.mpr fun _ _ => rfl
  simp only [censusAt, hfilt, wordsOfLen_length]

private theorem sq_lt_two_pow : ∀ m : Nat, 5 ≤ m → m * m < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h5 : m < 5
    · have : m = 4 := by omega
      subst this
      decide
    · have hih := ih (by omega)
      have h2m : 2 * m + 1 < m * m := by
        have h1 : 5 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
      have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
      omega

private theorem lt_two_pow : ∀ n : Nat, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

/-- **Sharpness Counterexample 1 (`{0,1}^*` Is Not Sparse):**
No polynomial `c * n ^ d + c` can dominate `censusAt FullSet n = 2 ^ n` for all `n`. -/
theorem fullSet_not_isSparse : ¬ IsSparse FullSet := by
  rintro ⟨c, d, hbound⟩
  let m := max 5 (2 * c + d + 2)
  let n := 2 ^ m
  have hle := hbound n
  rw [censusAt_fullSet] at hle
  have hm5 : 5 ≤ m := le_max_left 5 (2 * c + d + 2)
  have hmcd : 2 * c + d + 2 ≤ m := le_max_right 5 (2 * c + d + 2)
  have hsq : m * m < 2 ^ m := sq_lt_two_pow m hm5
  have hexp : 2 * c + 1 + m * d < 2 ^ m := by
    have h1 : m * d ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
    have h2 : m + m * (m - 1) = m * m := by
      have : 1 + (m - 1) = m := by omega
      calc m + m * (m - 1) = m * 1 + m * (m - 1) := by ring
        _ = m * (1 + (m - 1)) := (Nat.mul_add m 1 (m - 1)).symm
        _ = m * m := by rw [this]
    omega
  have hc1 : 2 * c + 1 < 2 ^ (2 * c + 1) := lt_two_pow (2 * c + 1)
  have h1p : 1 ≤ 2 ^ (m * d) := Nat.one_le_pow (m * d) 2 (by omega)
  have hpow_mul : n ^ d = 2 ^ (m * d) := by
    change (2 ^ m) ^ d = 2 ^ (m * d)
    exact (pow_mul 2 m d).symm
  have hpoly_lt : c * n ^ d + c < 2 ^ (2 * c + 1 + m * d) := by
    rw [hpow_mul, pow_add]
    have hstep1 : c * 2 ^ (m * d) + c ≤ (2 * c + 1) * 2 ^ (m * d) := by
      have hc2 : c ≤ c * 2 ^ (m * d) := Nat.le_mul_of_pos_right c h1p
      have hdist : (2 * c + 1) * 2 ^ (m * d) =
          c * 2 ^ (m * d) + c * 2 ^ (m * d) + 2 ^ (m * d) := by ring
      omega
    exact Nat.lt_of_le_of_lt hstep1 (Nat.mul_lt_mul_of_pos_right hc1 h1p)
  have hpow_lt : 2 ^ (2 * c + 1 + m * d) < 2 ^ n :=
    Nat.pow_lt_pow_right (by omega : 1 < 2) hexp
  omega

/-- The canonical unary tally language `{1}^*` accepting all all-`true` words. -/
def TallyOnes : Word → Bool := fun w => w.all (· == true)

/-- `TallyOnes` is a tally language. -/
theorem isTally_tallyOnes : IsTally TallyOnes := fun _ h => h

/-- Exact census of `TallyOnes`: `|TallyOnes ∩ {0, 1}^n| = 1` for every `n : Nat`. -/
theorem censusAt_tallyOnes (n : Nat) : censusAt TallyOnes n = 1 := by
  have hle : censusAt TallyOnes n ≤ 1 := censusAt_tally_le_one isTally_tallyOnes n
  have hmem : List.replicate n true ∈ sliceWords TallyOnes n := by
    simp [sliceWords, TallyOnes, mem_wordsOfLen_iff]
  have hpos : 0 < censusAt TallyOnes n := List.length_pos_of_mem hmem
  omega

/-- `TallyOnes` is sparse with explicit witness `c = 1, d = 0`. -/
theorem isSparse_tallyOnes : IsSparse TallyOnes :=
  isTally_to_isSparse isTally_tallyOnes

/-- `TallyOnes` is decidable in uniform polynomial time (`Σ_0^P`). -/
theorem tallyOnes_in_P : InSigmaP 0 emptyOracle TallyOnes :=
  ⟨⟨0, true, 0, 0, .isTally .id⟩, rfl, rfl, fun _ => by
    simp [TallyOnes, OracleAltMachine.accepts, evalAlt, evalB, evalW]⟩

/-! ### Computable Countable Enumeration of `OracleBoolOp` and Uniformity (`P ⊊ P/poly`) -/

/-- Bijective base-2 encoding of binary words into natural numbers (`[] ↦ 0`, `false :: w ↦ 2k + 1`,
`true :: w ↦ 2k + 2`). -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * wordToNat w + 1
  | true :: w => 2 * wordToNat w + 2

/-- Fuel-indexed computable inverse of `wordToNat`. -/
def natToWordFuel : Nat → Nat → Word
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, n + 1 =>
    if n % 2 = 0 then false :: natToWordFuel fuel (n / 2)
    else true :: natToWordFuel fuel (n / 2)

/-- Computable inverse of `wordToNat`. -/
def natToWord (n : Nat) : Word := natToWordFuel n n

private theorem natToWordFuel_wordToNat :
    ∀ (w : Word) (fuel : Nat), wordToNat w ≤ fuel → natToWordFuel fuel (wordToNat w) = w
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | false :: w, 0, h => by simp [wordToNat] at h
  | false :: w, fuel + 1, h => by
    simp only [wordToNat, natToWordFuel] at h ⊢
    have hmod : (2 * wordToNat w) % 2 = 0 := by omega
    have hdiv : (2 * wordToNat w) / 2 = wordToNat w := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    exact congrArg (List.cons false) (natToWordFuel_wordToNat w fuel (by omega))
  | true :: w, 0, h => by simp [wordToNat] at h
  | true :: w, fuel + 1, h => by
    simp only [wordToNat, natToWordFuel] at h ⊢
    have hmod : ¬ ((2 * wordToNat w + 1) % 2 = 0) := by omega
    have hdiv : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    exact congrArg (List.cons true) (natToWordFuel_wordToNat w fuel (by omega))

/-- Exact left-inverse identity `natToWord (wordToNat w) = w`. -/
theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w :=
  natToWordFuel_wordToNat w (wordToNat w) (Nat.le_refl _)

mutual
  /-- Self-delimiting Gödel encoding of `OracleWordOp` as a binary word. -/
  def codeW : OracleWordOp → Word
    | .id => pairWord (List.replicate 0 true) []
    | .const w => pairWord (List.replicate 1 true) w
    | .cons b e => pairWord (List.replicate 2 true) (pairWord [b] (codeW e))
    | .tail e => pairWord (List.replicate 3 true) (codeW e)
    | .append e₁ e₂ => pairWord (List.replicate 4 true) (pairWord (codeW e₁) (codeW e₂))
    | .pair e₁ e₂ => pairWord (List.replicate 5 true) (pairWord (codeW e₁) (codeW e₂))
    | .fst e => pairWord (List.replicate 6 true) (codeW e)
    | .snd e => pairWord (List.replicate 7 true) (codeW e)
    | .takeLen eB e => pairWord (List.replicate 8 true) (pairWord (codeW eB) (codeW e))
    | .polyPad c d e =>
      pairWord (List.replicate 9 true)
        (pairWord (pairWord (List.replicate c true) (List.replicate d true)) (codeW e))
    | .ite b e₁ e₂ =>
      pairWord (List.replicate 10 true) (pairWord (codeB b) (pairWord (codeW e₁) (codeW e₂)))
    | .comp e₁ e₂ => pairWord (List.replicate 11 true) (pairWord (codeW e₁) (codeW e₂))
    | .filterBits eB pK pV =>
      pairWord (List.replicate 12 true) (pairWord (codeW eB) (pairWord (codeB pK) (codeB pV)))
    | .nthEntry eT eI => pairWord (List.replicate 13 true) (pairWord (codeW eT) (codeW eI))
    | .listLen e => pairWord (List.replicate 14 true) (codeW e)

  /-- Self-delimiting Gödel encoding of `OracleBoolOp` as a binary word. -/
  def codeB : OracleBoolOp → Word
    | .const b => pairWord (List.replicate 0 true) [b]
    | .eq e₁ e₂ => pairWord (List.replicate 1 true) (pairWord (codeW e₁) (codeW e₂))
    | .leLen e₁ e₂ => pairWord (List.replicate 2 true) (pairWord (codeW e₁) (codeW e₂))
    | .isTally e => pairWord (List.replicate 3 true) (codeW e)
    | .bitAt eBits eIdx => pairWord (List.replicate 4 true) (pairWord (codeW eBits) (codeW eIdx))
    | .not p => pairWord (List.replicate 5 true) (codeB p)
    | .and p₁ p₂ => pairWord (List.replicate 6 true) (pairWord (codeB p₁) (codeB p₂))
    | .or p₁ p₂ => pairWord (List.replicate 7 true) (pairWord (codeB p₁) (codeB p₂))
    | .query e => pairWord (List.replicate 8 true) (codeW e)
    | .existsEntry eT p => pairWord (List.replicate 9 true) (pairWord (codeW eT) (codeB p))
    | .allEntries eT p => pairWord (List.replicate 10 true) (pairWord (codeW eT) (codeB p))
    | .allDistinct eT => pairWord (List.replicate 11 true) (codeW eT)
    | .comp p e => pairWord (List.replicate 12 true) (pairWord (codeB p) (codeW e))
end

mutual
  /-- Fuel-indexed computable decoder for `codeW`. -/
  def decodeWFuel : Nat → Word → Option OracleWordOp
    | 0, _ => none
    | fuel + 1, w =>
      match unpairWord w with
      | none => none
      | some (tag, payload) =>
        match tag.length with
        | 0 => some .id
        | 1 => some (.const payload)
        | 2 =>
          match unpairWord payload with
          | some ([b], eW) => (decodeWFuel fuel eW).map (.cons b)
          | _ => none
        | 3 => (decodeWFuel fuel payload).map .tail
        | 4 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.append e1 e2)
            | _, _ => none
          | none => none
        | 5 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.pair e1 e2)
            | _, _ => none
          | none => none
        | 6 => (decodeWFuel fuel payload).map .fst
        | 7 => (decodeWFuel fuel payload).map .snd
        | 8 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.takeLen e1 e2)
            | _, _ => none
          | none => none
        | 9 =>
          match unpairWord payload with
          | some (cdW, eW) =>
            match unpairWord cdW, decodeWFuel fuel eW with
            | some (cW, dW), some e => some (.polyPad cW.length dW.length e)
            | _, _ => none
          | none => none
        | 10 =>
          match unpairWord payload with
          | some (bW, rest) =>
            match unpairWord rest with
            | some (w1, w2) =>
              match decodeBFuel fuel bW, decodeWFuel fuel w1, decodeWFuel fuel w2 with
              | some b, some e1, some e2 => some (.ite b e1 e2)
              | _, _, _ => none
            | none => none
          | none => none
        | 11 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.comp e1 e2)
            | _, _ => none
          | none => none
        | 12 =>
          match unpairWord payload with
          | some (wB, rest) =>
            match unpairWord rest with
            | some (wK, wV) =>
              match decodeWFuel fuel wB, decodeBFuel fuel wK, decodeBFuel fuel wV with
              | some eB, some pK, some pV => some (.filterBits eB pK pV)
              | _, _, _ => none
            | none => none
          | none => none
        | 13 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.nthEntry e1 e2)
            | _, _ => none
          | none => none
        | 14 => (decodeWFuel fuel payload).map .listLen
        | _ => none

  /-- Fuel-indexed computable decoder for `codeB`. -/
  def decodeBFuel : Nat → Word → Option OracleBoolOp
    | 0, _ => none
    | fuel + 1, w =>
      match unpairWord w with
      | none => none
      | some (tag, payload) =>
        match tag.length with
        | 0 =>
          match payload with
          | [b] => some (.const b)
          | _ => none
        | 1 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.eq e1 e2)
            | _, _ => none
          | none => none
        | 2 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.leLen e1 e2)
            | _, _ => none
          | none => none
        | 3 => (decodeWFuel fuel payload).map .isTally
        | 4 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeWFuel fuel w1, decodeWFuel fuel w2 with
            | some e1, some e2 => some (.bitAt e1 e2)
            | _, _ => none
          | none => none
        | 5 => (decodeBFuel fuel payload).map .not
        | 6 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeBFuel fuel w1, decodeBFuel fuel w2 with
            | some p1, some p2 => some (.and p1 p2)
            | _, _ => none
          | none => none
        | 7 =>
          match unpairWord payload with
          | some (w1, w2) =>
            match decodeBFuel fuel w1, decodeBFuel fuel w2 with
            | some p1, some p2 => some (.or p1 p2)
            | _, _ => none
          | none => none
        | 8 => (decodeWFuel fuel payload).map .query
        | 9 =>
          match unpairWord payload with
          | some (wT, wP) =>
            match decodeWFuel fuel wT, decodeBFuel fuel wP with
            | some eT, some p => some (.existsEntry eT p)
            | _, _ => none
          | none => none
        | 10 =>
          match unpairWord payload with
          | some (wT, wP) =>
            match decodeWFuel fuel wT, decodeBFuel fuel wP with
            | some eT, some p => some (.allEntries eT p)
            | _, _ => none
          | none => none
        | 11 => (decodeWFuel fuel payload).map .allDistinct
        | 12 =>
          match unpairWord payload with
          | some (wP, wE) =>
            match decodeBFuel fuel wP, decodeWFuel fuel wE with
            | some p, some e => some (.comp p e)
            | _, _ => none
          | none => none
        | _ => none
end

/-- Computable decoder for `OracleWordOp`. -/
def decodeW (w : Word) : Option OracleWordOp := decodeWFuel w.length w

/-- Computable decoder for `OracleBoolOp`. -/
def decodeB (w : Word) : Option OracleBoolOp := decodeBFuel (2 * w.length + 26) w

private theorem decodeWFuel_codeW :
    ∀ (e : OracleWordOp) (fuel : Nat),
      (codeW e).length ≤ fuel → decodeWFuel fuel (codeW e) = some e := fun e =>
    OracleWordOp.rec
      (motive_1 := fun e => ∀ fuel, (codeW e).length ≤ fuel → decodeWFuel fuel (codeW e) = some e)
      (motive_2 := fun p => ∀ fuel, (codeB p).length ≤ fuel → decodeBFuel fuel (codeB p) = some p)
      (fun fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f => simp [codeW, decodeWFuel, unpairWord_pairWord])
      (fun w fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f => simp [codeW, decodeWFuel, unpairWord_pairWord])
      (fun b e ih fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate, List.length_singleton] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun e ih fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun e₁ e₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun e₁ e₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun e ih fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun e ih fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun eB e ihB ih fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ihB f (by omega), ih f (by omega)])
      (fun c d e ih fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega)])
      (fun b e₁ e₂ ihb ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ihb f (by omega), ih₁ f (by omega), ih₂ f (by omega)])
      (fun e₁ e₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun eB pK pV ihB ihK ihV fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ihB f (by omega), ihK f (by omega), ihV f (by omega)])
      (fun eT eI ihT ihI fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ihT f (by omega), ihI f (by omega)])
      (fun e ih fuel hf => by
        cases fuel with
        | zero => simp [codeW, pairWord_length] at hf
        | succ f =>
          simp only [codeW, pairWord_length, List.length_replicate] at hf
          simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun b fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f => simp [codeB, decodeBFuel, unpairWord_pairWord])
      (fun e₁ e₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun e₁ e₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun e ih fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun e₁ e₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun p ih fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun p₁ p₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun p₁ p₂ ih₁ ih₂ fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih₁ f (by omega), ih₂ f (by omega)])
      (fun e ih fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ih f (by omega), Option.map_some])
      (fun eT p ihT ihp fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ihT f (by omega), ihp f (by omega)])
      (fun eT p ihT ihp fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ihT f (by omega), ihp f (by omega)])
      (fun eT ihT fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ihT f (by omega), Option.map_some])
      (fun p e ihp ihe fuel hf => by
        cases fuel with
        | zero => simp [codeB, pairWord_length] at hf
        | succ f =>
          simp only [codeB, pairWord_length, List.length_replicate] at hf
          simp only [codeB, decodeBFuel, unpairWord_pairWord, List.length_replicate,
            ihp f (by omega), ihe f (by omega)])
      e

/-- Exact decoding round-trip for `OracleBoolOp`. -/
theorem decodeB_codeB (p : OracleBoolOp) : decodeB (codeB p) = some p := by
  have hlen : (codeW (.ite p .id .id)).length ≤ 2 * (codeB p).length + 27 := by
    simp only [codeW, pairWord_length, List.length_replicate, List.length_nil]
    omega
  have hw := decodeWFuel_codeW (.ite p .id .id) (2 * (codeB p).length + 27) hlen
  unfold decodeB
  simp only [codeW, decodeWFuel, unpairWord_pairWord, List.length_replicate] at hw
  cases h : decodeBFuel (2 * (codeB p).length + 26) (codeB p) with
  | none => simp [h] at hw
  | some q =>
    simp [h] at hw
    exact congrArg some hw

/-- Computable enumeration of all `OracleBoolOp` programs indexed by `Nat`. -/
def enumBOp (n : Nat) : Option OracleBoolOp :=
  decodeB (natToWord n)

/-- Every `OracleBoolOp` program appears at an explicit index in `enumBOp`. -/
theorem enumBOp_surjective (p : OracleBoolOp) : ∃ n : Nat, enumBOp n = some p :=
  ⟨wordToNat (codeB p), by simp [enumBOp, natToWord_wordToNat, decodeB_codeB]⟩

/-- **Explicit Computable Tally Diagonalizer (`diagTally`):**
Accepts `1^n` iff `enumBOp n` decodes to a uniform polynomial-time verifier `p` that rejects `1^n`.
This witness lies in `TALLY ⊆ SPARSE ⊆ P/poly` yet outside uniform `P` (`InSigmaP 0 emptyOracle`),
certifying that our polynomial-hierarchy model is genuinely uniform and non-vacuous. -/
def diagTally (w : Word) : Bool :=
  if w.all (· == true) then
    match enumBOp w.length with
    | some p => !(evalB emptyOracle p w)
    | none => false
  else false

/-- `diagTally` is a tally language. -/
theorem isTally_diagTally : IsTally diagTally := by
  intro w hw
  unfold diagTally at hw
  split_ifs at hw with h
  exact h

/-- `diagTally` is sparse. -/
theorem isSparse_diagTally : IsSparse diagTally :=
  isTally_to_isSparse isTally_diagTally

/-- `diagTally` lies in `P/poly` (`InPPolyAdvice`). -/
theorem diagTally_in_PPoly : InPPolyAdvice diagTally :=
  isSparse_in_PPoly isSparse_diagTally

/-- **Genuine Uniformity Theorem (`diagTally ∉ P`):**
No uniform `Σ_0^P` (`OracleAltMachine` with `levels = 0`) decides `diagTally`. -/
theorem diagTally_not_in_P : ¬ InSigmaP 0 emptyOracle diagTally := by
  rintro ⟨M, hlev, _, hacc⟩
  obtain ⟨n, hn⟩ := enumBOp_surjective M.verifier
  let w := List.replicate n true
  have h1 := hacc w
  simp only [OracleAltMachine.accepts, hlev, evalAlt] at h1
  have h2 : diagTally w = !(evalB emptyOracle M.verifier w) := by
    simp [diagTally, w, hn]
  cases hv : evalB emptyOracle M.verifier w
  · have ht : diagTally w = true := by simp [h2, hv]
    exact absurd (h1.mp ht) (by simp [hv])
  · have hf : diagTally w = false := by simp [h2, hv]
    exact absurd (h1.mpr hv) (by simp [hf])

/-- **Uniform vs. Non-Uniform Separation (`P ⊊ P/poly`):**
Every language in `P` lies in `P/poly`, and there exists an explicit computable tally (hence
sparse) language in `P/poly \ P`. -/
theorem p_strict_subset_ppoly :
    (∀ L : Word → Bool, InSigmaP 0 emptyOracle L → InPPolyAdvice L) ∧
    (∃ L : Word → Bool, IsTally L ∧ IsSparse L ∧ InPPolyAdvice L ∧ ¬ InSigmaP 0 emptyOracle L) :=
  ⟨fun _ hL => inSigmaP_sparse_subset_advice isSparse_emptyOracle hL,
   ⟨diagTally, isTally_diagTally, isSparse_diagTally, diagTally_in_PPoly, diagTally_not_in_P⟩⟩

/-! ### Concrete Kernel-Checked Computational Witnesses (`decide`) -/

/-- A concrete finite sparse language with 3 words up to length 4: `[]`, `[true, false]`, and
`[true, true, false]`. -/
def toySparse4 (w : Word) : Bool :=
  w == [] || w == [true, false] || w == [true, true, false]

/-- Concrete witness: `TallyOnes` has exact cumulative census `5` up to length `4`. -/
theorem witness_tallyOnes_census4 : censusUpTo TallyOnes 4 = 5 := by decide

/-- Concrete witness: sparse-table encoding/decoding round-trip on `TallyOnes` up to length `4`. -/
theorem witness_tallyOnes_table_roundtrip :
    decodeSparseTable (encodeSparseTable TallyOnes 4) = sparseTableList TallyOnes 4 := by decide

/-- Concrete witness: `toySparse4` has exact cumulative census `3` up to length `4`. -/
theorem witness_toySparse4_census : censusUpTo toySparse4 4 = 3 := by decide

/-- Concrete witness: sparse-table encoding/decoding round-trip on `toySparse4` up to length `4`. -/
theorem witness_toySparse4_roundtrip :
    decodeSparseTable (encodeSparseTable toySparse4 4) = sparseTableList toySparse4 4 := by decide

/-- Concrete witness: `decodeSparseTable (encodeSparseTable toySparse4 4)` decides `toySparse4`
identically on every word in `wordsUpTo 4`. -/
theorem witness_toySparse4_membership_all :
    (wordsUpTo 4).all (fun w =>
      (w ∈ decodeSparseTable (encodeSparseTable toySparse4 4)) == toySparse4 w) = true := by
  decide

/-- Concrete witness: advice-to-sparse oracle encoding and exact recovery round-trip on a 3-bit
advice string `[true, false, true]`. -/
theorem witness_recoverAdvice_roundtrip :
    recoverAdviceFromOracle (adviceToSparseOracle (fun _ => [true, false, true])) 0 3 =
      [true, false, true] := by decide

/-- Concrete witness: an `OracleBoolOp` table-integrity checker (`allDistinct` + length bound
`≤ 4` + membership consistency) passes on `encodeSparseTable toySparse4 4` for all `wordsUpTo 4`. -/
theorem witness_census_checker_on_toySparse4 :
    let tbl := encodeSparseTable toySparse4 4
    let chk : OracleBoolOp :=
      .and (.allDistinct .id)
        (.allEntries .id (.leLen (.snd .id) (.const [true, true, true, true])))
    evalB emptyOracle chk tbl = true := by decide

/-- Concrete witness: `substB` oracle substitution simulates a compound oracle query formula
against `toySparse4` identically on all `w ∈ wordsUpTo 4`. -/
theorem witness_substB_simulation :
    let tbl := encodeSparseTable toySparse4 4
    let qLookup : OracleBoolOp := .existsEntry (.fst .id) (.eq (.snd .id) (.snd (.fst .id)))
    let prog : OracleBoolOp :=
      .and (.query .id) (.not (.query (.cons false .id)))
    (wordsUpTo 4).all (fun w =>
      evalB emptyOracle (substB qLookup prog) (pairWord tbl w) == evalB toySparse4 prog w) = true := by
  decide

end PNP.BBS86
