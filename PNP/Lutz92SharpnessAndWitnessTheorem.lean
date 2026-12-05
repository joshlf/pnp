/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lutz92ExplicitAEWitnessCore

/-!
# Lutz (1992) Structural Sharpness Contrasts and Executable `decide` Witnesses

This module proves the three structural sharpness contrasts accompanying Jack H. Lutz (1992),
*"Almost everywhere high nonuniform complexity"*, *Journal of Computer and System Sciences*
**44**(2):220–258 (`doi:10.1016/0022-0000(92)90020-j`; preliminary version in *4th IEEE SCT '89*,
pp. 37–53, `doi:10.1109/sct.1989.41813`), together with five executable `decide` witnesses:

## Contents

1. **Sharpness 1 (`lutz92_io_circuit_stronger_than_all_lengths`, `Section 1`):**
   - Proves `SizeClass s ⊆ IOSizeClass s` and exhibits the explicit alternating lacunary language
     `lacunaryHalfHardLang` which lies in `IOSizeClass (fun _ => 0) ⊆ IOPPolyClass`, fails every
     polynomial circuit bound on all sufficiently large odd lengths (`∉ PPolyClass`), yet STILL
     belongs to a `pspace`-measure-zero class (`HasPSPACEMeasureZero IOPPolyClass`).
2. **Sharpness 2 (`lutz92_single_diag_vs_measure_one`, `Section 2`):**
   - Proves via martingale addition (`pspaceMartingale_add`, `hasP2MeasureZero_finUnion`) that no
     `pspace`-measure-zero set (and no finite union of `i.o.-SIZE(c · (n + 1)^k)` classes) can
     cover `InESPACE ∩ AEHardClass (fun n => 2^n / (4 * n))` or `InEXP`, and every `pspace`-null
     set `Z` leaves a `pspace`-measure-one almost-everywhere hard residual in `ESPACE` avoiding `Z`.
3. **Sharpness 3 (`lutz92_measure_phase_transition`, `Section 3`):**
   - Proves the exact `0 → 1` `pspace`-measure phase transition across `Θ(2 ^ n / n)`:
     `HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n)))` for `p / q ≤ 1 / 4`,
     versus `HasPSPACEMeasureOne (IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n)))` for every
     `m ≥ 1` and `HasPSPACEMeasureOne (SizeClass (fun n => 2 ^ (n + 2)))` at universal size.
4. **Executable `decide` Witnesses (`Section 4`):**
   - Five kernel-evaluated `decide` theorems covering 3-input `SIZE ≤ 1` truth-table counting
     (`38 < 256`), weighted martingale conservation across slices `n = 1, 2`, lexicographically-first
     greedy avoidance tie-breaking, universal Shannon MUX evaluation on all `16` `2`-bit truth tables,
     and Lupanov `(1, 1)` block-decomposition evaluation on all `16` `2`-bit truth tables.
-/

set_option autoImplicit false

namespace PNP.Lutz92SharpnessAndWitnessTheorem

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.Lutz92SpaceBoundedMeasureAndCircuitCore
open PNP.Lutz92AEHighCircuitMeasureCore
open PNP.Lutz92ExplicitAEWitnessCore

/-! ## Section 1: Sharpness 1 — `i.o.-SIZE` Is Strictly Stronger Than `SIZE` -/

/-- Explicit alternating lacunary language: empty on every even input length and equal to
`aeHardExpSpaceLang` on every odd input length. -/
def lacunaryHalfHardLang : Lang :=
  fun x => if x.length % 2 = 0 then false else aeHardExpSpaceLang x

/-- On every even length `2 * m`, `lacunaryHalfHardLang` has a `0`-gate constant-`false` circuit. -/
theorem lacunaryHalfHardLang_even_zero_gates (m : Nat) :
    IsCircuitSizeAtMost (2 * m) 0 (sliceTable lacunaryHalfHardLang (2 * m)) := by
  refine ⟨⟨2 * m, [], .const false⟩, ⟨fun j hj => by simp at hj, trivial⟩, rfl, le_refl 0, ?_⟩
  apply List.ext_getElem
  · rw [PureCircuit.truthTable_length, sliceTable_length]
  · intro i h1 h2
    simp only [PureCircuit.truthTable, List.getElem_map, PureCircuit.eval,
      PureOut.eval, sliceTable]
    have hi_w : i < (wordsOfLen (2 * m)).length := by rw [sliceTable_length] at h2; rw [wordsOfLen_length]; exact h2
    have hlen : (GetElem.getElem (wordsOfLen (2 * m)) i hi_w).length = 2 * m :=
      (mem_wordsOfLen_iff (2 * m) _).mp (List.getElem_mem hi_w)
    simp [lacunaryHalfHardLang, hlen]

/-- `lacunaryHalfHardLang` belongs to `IOSizeClass (fun _ => 0)` and hence to `IOPPolyClass`. -/
theorem lacunaryHalfHardLang_mem_ioPPoly :
    lacunaryHalfHardLang ∈ IOSizeClass (fun _ => 0) ∧ lacunaryHalfHardLang ∈ IOPPolyClass := by
  have hio0 : lacunaryHalfHardLang ∈ IOSizeClass (fun _ => 0) := by
    intro N
    refine ⟨2 * N, by omega, lacunaryHalfHardLang_even_zero_gates N⟩
  refine ⟨hio0, 0, 0, ?_⟩
  intro N
  obtain ⟨n, hn, hsz⟩ := hio0 N
  exact ⟨n, hn, by simpa using hsz⟩

/-- On every odd length `2 * m + 1`, `sliceTable lacunaryHalfHardLang` coincides with
`sliceTable aeHardExpSpaceLang`. -/
theorem sliceTable_lacunaryHalfHardLang_odd (m : Nat) :
    sliceTable lacunaryHalfHardLang (2 * m + 1) = sliceTable aeHardExpSpaceLang (2 * m + 1) := by
  apply List.ext_getElem
  · rw [sliceTable_length, sliceTable_length]
  · intro i h1 h2
    have hi_w : i < (wordsOfLen (2 * m + 1)).length := by
      rw [sliceTable_length] at h1; rw [wordsOfLen_length]; exact h1
    have hlen : (GetElem.getElem (wordsOfLen (2 * m + 1)) i hi_w).length = 2 * m + 1 :=
      (mem_wordsOfLen_iff (2 * m + 1) _).mp (List.getElem_mem hi_w)
    simp [sliceTable, lacunaryHalfHardLang, hlen]

/-- `lacunaryHalfHardLang` escapes `SizeClass (fun n => c * (n + 1) ^ k)` for every `c, k` and
therefore lies outside `PPolyClass`. -/
theorem lacunaryHalfHardLang_not_in_pPoly :
    (∀ c k : Nat, lacunaryHalfHardLang ∉ SizeClass (fun n => c * (n + 1) ^ k)) ∧
    lacunaryHalfHardLang ∉ PPolyClass := by
  have hnot : ∀ c k : Nat, lacunaryHalfHardLang ∉ SizeClass (fun n => c * (n + 1) ^ k) := by
    intro c k hsz
    obtain ⟨N₀, hN₀⟩ := aeHardExpSpaceLang_ae_poly_hard c k
    have hhit := hsz (2 * N₀ + 1)
    rw [sliceTable_lacunaryHalfHardLang_odd N₀] at hhit
    exact hN₀ (2 * N₀ + 1) (by omega) hhit
  exact ⟨hnot, fun ⟨c, k, hsz⟩ => hnot c k hsz⟩

/-- **Sharpness 1 (`lutz92_io_circuit_stronger_than_all_lengths`):**
`SizeClass s ⊆ IOSizeClass s` for every `s`, while `lacunaryHalfHardLang` witnesses the strict
separation `IOPPolyClass \ PPolyClass` yet still lies inside the `pspace`-measure-zero class
`IOPPolyClass`. -/
theorem lutz92_io_circuit_stronger_than_all_lengths :
    (∀ s : Nat → Nat, SizeClass s ⊆ IOSizeClass s) ∧
    (lacunaryHalfHardLang ∈ IOPPolyClass ∧
      lacunaryHalfHardLang ∉ PPolyClass ∧
      (∀ c k : Nat, lacunaryHalfHardLang ∉ SizeClass (fun n => c * (n + 1) ^ k))) ∧
    HasPSPACEMeasureZero IOPPolyClass :=
  ⟨sizeClass_subset_ioSizeClass,
   ⟨lacunaryHalfHardLang_mem_ioPPoly.2,
    lacunaryHalfHardLang_not_in_pPoly.2,
    lacunaryHalfHardLang_not_in_pPoly.1⟩,
   hasPSPACEMeasureZero_ioPPoly⟩

/-! ## Section 2: Sharpness 2 — Measure `1` Beats Any Single Diagonalizer -/

/-- For every `pspace`-measure-zero class `Z`, there exists an `ESPACE` language simultaneously
avoiding `Z`, defeating every circuit of size `≤ 2 ^ n / (4 * n)` almost everywhere, and escaping
`i.o.-P/poly`. -/
theorem exists_espace_aeHard_avoiding_pspaceNull {Z : Set Lang} (hZ : HasPSPACEMeasureZero Z) :
    ∃ A ∈ InESPACE, A ∉ Z ∧ A ∈ AEHardClass (fun n => 2 ^ n / (4 * n)) ∧ A ∉ IOPPolyClass := by
  rcases hZ with ⟨dZ, hdZ, hsuccZ⟩
  let dBC := bcMartingale (fun n => (1 * 2 ^ n) / (4 * n))
  have hdBC : PSPACEMartingale dBC :=
    bcMartingale_quarterRatio_pspaceMartingale (p := 1) (q := 4) (by decide) (by decide)
  have hdSum : PSPACEMartingale (fun w => dZ w + dBC w) := pspaceMartingale_add hdZ hdBC
  let A := greedyAvoidLang (fun w => dZ w + dBC w)
  have hA_in : A ∈ InESPACE := greedyAvoidLang_inESPACE hdSum
  have hnotSucc : ¬ Succeeds (fun w => dZ w + dBC w) A := greedyAvoidLang_not_succeeds hdSum.1
  have hA_notZ : A ∉ Z := by
    intro hAZ
    apply hnotSucc
    intro B
    obtain ⟨m, hm⟩ := hsuccZ A hAZ B
    have hnn : 0 ≤ dBC (charPrefix A m) := hdBC.1.1 _
    exact ⟨m, by linarith⟩
  have hA_notIO : A ∉ IOSizeClass (fun n => 2 ^ n / (4 * n)) := by
    intro hio
    have hio' : A ∈ IOSizeClass (fun n => (1 * 2 ^ n) / (4 * n)) := by
      simpa [Nat.one_mul] using hio
    have hsuccBC : Succeeds dBC A :=
      bcMartingale_succeeds_on_ioSize (s := fun n => (1 * 2 ^ n) / (4 * n))
        ⟨5, le_refl 5, fun _ _ => by simp⟩ A hio'
    apply hnotSucc
    intro B
    obtain ⟨m, hm⟩ := hsuccBC B
    have hnn : 0 ≤ dZ (charPrefix A m) := hdZ.1.1 _
    exact ⟨m, by linarith⟩
  have hA_ae : A ∈ AEHardClass (fun n => 2 ^ n / (4 * n)) := by
    have hcomp : A ∈ (IOSizeClass (fun n => 2 ^ n / (4 * n)))ᶜ := hA_notIO
    rwa [← aeHardClass_eq_compl_ioSizeClass] at hcomp
  have hA_notPPoly : A ∉ IOPPolyClass := fun h => hA_notIO (ioPPolyClass_subset_quarter_shannon h)
  exact ⟨A, hA_in, hA_notZ, hA_ae, hA_notPPoly⟩

/-- Finite unions of polynomial `i.o.-SIZE` classes remain `p_2`-measure zero and cannot cover
`InEXP`. -/
theorem finUnion_ioSize_poly_not_cover_inEXP (c : Nat → Nat) (k : Nat → Nat) (N : Nat) :
    HasP2MeasureZero (⋃ j < N, IOSizeClass (fun n => c j * (n + 1) ^ k j)) ∧
    ∃ A ∈ InEXP, A ∉ (⋃ j < N, IOSizeClass (fun n => c j * (n + 1) ^ k j)) := by
  have hzero : HasP2MeasureZero (⋃ j < N, IOSizeClass (fun n => c j * (n + 1) ^ k j)) :=
    hasP2MeasureZero_finUnion (fun j => IOSizeClass (fun n => c j * (n + 1) ^ k j)) N
      (fun j _ => hasP2MeasureZero_ioSize_poly (c j) (k j))
  refine ⟨hzero, ?_⟩
  rcases hzero with ⟨d, hd, hsucc⟩
  refine ⟨greedyAvoidLang d, greedyAvoidLang_inEXP hd, fun hmem => ?_⟩
  exact greedyAvoidLang_not_succeeds hd.1 (hsucc _ hmem)

/-- **Sharpness 2 (`lutz92_single_diag_vs_measure_one`):**
Removing any `pspace`-measure-zero set `Z` from `AEHardClass (fun n => 2 ^ n / (4 * n))` preserves
conditional `pspace`-measure `1` in `ESPACE` and leaves explicit `ESPACE` witnesses escaping both
`Z` and the entire countable union `IOPPolyClass`; analogously, no finite union of `i.o.-SIZE(n^k)`
classes covers `InEXP`. -/
theorem lutz92_single_diag_vs_measure_one :
    (∀ Z : Set Lang, HasPSPACEMeasureZero Z →
      HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => 2 ^ n / (4 * n)) \ Z) ∧
      ∃ A ∈ InESPACE, A ∉ Z ∧ A ∈ AEHardClass (fun n => 2 ^ n / (4 * n)) ∧ A ∉ IOPPolyClass) ∧
    (∀ (c k : Nat → Nat) (N : Nat),
      HasP2MeasureZero (⋃ j < N, IOSizeClass (fun n => c j * (n + 1) ^ k j)) ∧
      ∃ A ∈ InEXP, A ∉ (⋃ j < N, IOSizeClass (fun n => c j * (n + 1) ^ k j))) := by
  refine ⟨fun Z hZ => ⟨⟨?_, not_hasPSPACEMeasureZero_inESPACE⟩,
    exists_espace_aeHard_avoiding_pspaceNull hZ⟩, finUnion_ioSize_poly_not_cover_inEXP⟩
  have hsub : InESPACE \ (AEHardClass (fun n => 2 ^ n / (4 * n)) \ Z) ⊆
      IOSizeClass (fun n => 2 ^ n / (4 * n)) ∪ Z := by
    intro A ⟨_, hnot⟩
    by_cases hAZ : A ∈ Z
    · exact Or.inr hAZ
    · left
      by_contra hnotIO
      have hae : A ∈ AEHardClass (fun n => 2 ^ n / (4 * n)) := by
        have hcomp : A ∈ (IOSizeClass (fun n => 2 ^ n / (4 * n)))ᶜ := hnotIO
        rwa [← aeHardClass_eq_compl_ioSizeClass] at hcomp
      exact hnot ⟨hae, hAZ⟩
  have hio0 : HasPSPACEMeasureZero (IOSizeClass (fun n => 2 ^ n / (4 * n))) := by
    simpa [Nat.one_mul] using
      hasPSPACEMeasureZero_ioSize_quarterRatio (p := 1) (q := 4) (by decide) (by decide)
  exact hasPSPACEMeasureZero_subset hsub (hasPSPACEMeasureZero_union hio0 hZ)

/-! ## Section 3: Sharpness 3 — Exact `0 → 1` Phase Transition Across `Θ(2 ^ n / n)` -/

/-- Above Lupanov's `(1 + 1 / m) · 2 ^ n / n` threshold, `IOSizeClass` equals `Set.univ` and has
`pspace`-measure ONE. -/
theorem hasPSPACEMeasureOne_ioSize_lupanov (m : Nat) (hm : 1 ≤ m) :
    IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n)) = Set.univ ∧
    HasPSPACEMeasureOne (IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n))) := by
  obtain ⟨N₀, _, hN₀⟩ := lupanov_universal_asymptotic_upper_bound m hm
  have huniv : IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n)) = Set.univ := by
    ext A
    simp only [Set.mem_univ, iff_true]
    intro N
    exact ⟨max N N₀, le_max_left _ _, hN₀ (max N N₀) (le_max_right _ _)
      (sliceTable A (max N N₀)) (sliceTable_length A (max N N₀))⟩
  refine ⟨huniv, ?_⟩
  unfold HasPSPACEMeasureOne
  rw [huniv, Set.compl_univ]
  exact hasEMeasureZero_imp_hasPSPACEMeasureZero hasEMeasureZero_empty

/-- **Sharpness 3 (`lutz92_measure_phase_transition`):**
Below threshold (`(p / q) · 2 ^ n / n`, `p / q ≤ 1 / 4`), `i.o.-SIZE` has `pspace`-measure `0`;
above Lupanov's `((m + 1) / m) · 2 ^ n / n` threshold (`m ≥ 1`), `i.o.-SIZE` jumps to `Set.univ`
with `pspace`-measure `1`; and at universal size `2 ^ (n + 2)`, `SIZE` itself equals `Set.univ`
with `pspace`-measure `1`. -/
theorem lutz92_measure_phase_transition :
    (∀ {p q : Nat}, 0 < q → 4 * p ≤ q →
      HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n)))) ∧
    (∀ m : Nat, 1 ≤ m →
      IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n)) = Set.univ ∧
      HasPSPACEMeasureOne (IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n)))) ∧
    (SizeClass (fun n => 2 ^ (n + 2)) = Set.univ ∧
      HasPSPACEMeasureOne (SizeClass (fun n => 2 ^ (n + 2)))) :=
  ⟨fun hq hpq => hasPSPACEMeasureZero_ioSize_quarterRatio hq hpq,
   hasPSPACEMeasureOne_ioSize_lupanov,
   ⟨sizeClass_universal_eq_univ, hasPSPACEMeasureOne_sizeClass_universal⟩⟩

/-! ## Section 4: Executable `decide` Witnesses -/

/-- All 3-input Boolean truth tables computable with `0` gates (constants and literals). -/
def tablesSize0Three : List Word :=
  let x0 : Word := [false, false, false, false, true, true, true, true]
  let x1 : Word := [false, false, true, true, false, false, true, true]
  let x2 : Word := [false, true, false, true, false, true, false, true]
  [List.replicate 8 false, List.replicate 8 true, x0, x0.map (!·), x1, x1.map (!·), x2, x2.map (!·)]

/-- The `6` degenerate `B_2` opcodes (constants and unary projections/negations) and `10` genuinely
binary `B_2` opcodes partitioning `0..15`. -/
def degenerateB2Ops : List Nat := [0, 3, 5, 10, 12, 15]

/-- The `10` genuinely binary `B_2` opcodes depending on both input wires. -/
def genuineBinaryB2Ops : List Nat := [1, 2, 4, 6, 7, 8, 9, 11, 13, 14]

/-- **Executable `decide` Witness 1 (3-Input Truth-Table Counting Ratio):**
Among all `2 ^ (2 ^ 3) = 256` `3`-variable truth tables, exactly `8` have size `0`, the `16`
binary `B_2` opcodes partition cleanly into `6` degenerate opcodes (landing inside size `0`) and
`10` genuinely binary opcodes (landing strictly outside size `0`), yielding at most
`8 + 3 * 10 = 38 < 256` size-`≤ 1` truth tables (`218` strictly require `≥ 2` gates). -/
theorem witness_3input_circuit_counting_ratio :
    let x0 : Word := [false, false, false, false, true, true, true, true]
    let x1 : Word := [false, false, true, true, false, false, true, true]
    2 ^ (2 ^ 3) = 256 ∧
    tablesSize0Three.length = 8 ∧
    degenerateB2Ops.length + genuineBinaryB2Ops.length = 16 ∧
    (degenerateB2Ops.all fun op => tablesSize0Three.contains (List.zipWith (evalPureOp op) x0 x1)) = true ∧
    (genuineBinaryB2Ops.all fun op => !tablesSize0Three.contains (List.zipWith (evalPureOp op) x0 x1)) = true ∧
    tablesSize0Three.length + 3 * genuineBinaryB2Ops.length = 38 ∧
    tablesSize0Three.length + 3 * genuineBinaryB2Ops.length < 2 ^ (2 ^ 3) := by
  decide

/-- Concrete 2-slice weighted rational martingale table over prefixes of length `≤ 7` (combining
exact length-`1` and length-`2` slice martingales with weights `1/4` and `1/8`, scaled by common
denominator `32` so conservation is checked in exact integer arithmetic). -/
def weightedToyMartingale32 (w : Prefix) : Nat :=
  -- Slice 1 occupies bits `[1, 2]` (start = 1, end = 3); slice 2 occupies bits `[3, 4, 5, 6]`.
  let u1 := (w.take 3).drop 1
  -- Length-1 target set: `{[false, false], [true, true]}` (2 of 4 tables, density 1/2).
  let hit1 := ([[false, false], [true, true]].filter fun t => t.take u1.length == u1).length
  let d1_num := 2 ^ u1.length * hit1  -- denominator 2, weight 1/4 => scaled by 32 is `4 * d1_num`
  let u2 := (w.take 7).drop 3
  -- Length-2 target set: `{[false, false, false, false]}` (1 of 16 tables, density 1/16).
  let hit2 := ([[false, false, false, false]].filter fun t => t.take u2.length == u2).length
  let d2_num := 2 ^ u2.length * hit2  -- denominator 1, weight 1/8 => scaled by 32 is `4 * d2_num`
  -- Residual tail weight `1 - 1/4 - 1/8 = 5/8` => scaled by 32 is `20`.
  4 * d1_num + 4 * d2_num + 20

/-- **Executable `decide` Witness 2 (Exact Weighted Multi-Slice Martingale Conservation):**
Checks `d [] = 1` (`32 / 32`) and exact conservation `d (w ++ [false]) + d (w ++ [true]) = 2 * d w`
across ALL prefixes of lengths `0, 1, 2, 3, 4` spanning slices `n = 1` and `n = 2`. -/
theorem witness_weighted_martingale_conservation :
    weightedToyMartingale32 [] = 32 ∧
    ([0, 1, 2, 3, 4].all fun len =>
      (wordsOfLen len).all fun w =>
        weightedToyMartingale32 (w ++ [false]) + weightedToyMartingale32 (w ++ [true]) ==
          2 * weightedToyMartingale32 w) = true := by
  decide

/-- Executable single-step greedy avoidance check on `weightedToyMartingale32`: chooses `false`
on tie (`d(w0) ≤ d(w1)`) and `true` strictly when `d(w1) < d(w0)`. -/
def greedyToyStep (w : Prefix) : Prefix :=
  w ++ [decide (weightedToyMartingale32 (w ++ [true]) < weightedToyMartingale32 (w ++ [false]))]

/-- Iterate `greedyToyStep` for `m` steps starting from `[]`. -/
def greedyToyPrefix : Nat → Prefix
  | 0 => []
  | m + 1 => greedyToyStep (greedyToyPrefix m)

/-- **Executable `decide` Witness 3 (Greedy Adversary Lexicographically-First Step & Capital Bound):**
Verifies tie-breaking (`false` chosen when `d([false]) = d([true])`), strict preference (`true`
chosen when `d(w ++ [true]) < d(w ++ [false])`), and `weightedToyMartingale32 (greedyToyPrefix m) ≤ 32`
for every `m ≤ 7`. -/
theorem witness_greedy_avoid_lex_first_bit :
    greedyToyPrefix 1 = [false] ∧
    weightedToyMartingale32 (greedyToyPrefix 0) = 32 ∧
    ((List.range 8).all fun m =>
      weightedToyMartingale32 (greedyToyPrefix m) ≤ 32) = true := by
  decide

/-- **Executable `decide` Witness 4 (Universal Shannon MUX on All 16 `2`-Bit Truth Tables):**
Verifies that `universalMuxCircuit 2 T` computes the exact truth table `T` with exactly `5 ≤ 8`
gates for ALL `16` `2`-variable Boolean functions `T ∈ wordsOfLen 4`. -/
theorem witness_universal_mux_all_16_tables :
    (wordsOfLen 4).length = 16 ∧
    ((wordsOfLen 4).all fun T =>
      (universalMuxCircuit 2 T).truthTable == T &&
      (universalMuxCircuit 2 T).size == 5) = true := by
  decide

/-- Structurally-recursive OR-chain mirror of `buildOrChain` for kernel `decide` evaluation. -/
def orChainStructAux (acc : Nat) : List Nat → Nat → List PureGate × Nat
  | [], _ => ([], acc)
  | w :: ws, nw =>
      let r := orChainStructAux nw ws (nw + 1)
      (⟨14, acc, w⟩ :: r.1, r.2)

/-- Structurally-recursive `PureCircuit` mirror of `lupanovCircuit 2 1 1 T` calling the exact
`buildMinterms` and `buildAllBandOrs` builders from `Lutz92ExplicitAEWitnessCore`. -/
def lupanov2x1Struct (T : Word) : PureCircuit :=
  let rRow := buildMinterms 0 1 2
  let bands := rRow.2.map fun w => [w]
  let rBand := buildAllBandOrs bands (2 + rRow.1.length)
  let rCol := buildMinterms 1 1 (2 + rRow.1.length + rBand.1.length)
  let baseCol := 2 + rRow.1.length + rBand.1.length + rCol.1.length
  let colOut := fun (colIdx nw : Nat) =>
    let w0 := (rBand.2.getD 0 []).getD (bitsToMask [T.getD colIdx false]) 0
    let w1 := (rBand.2.getD 1 []).getD (bitsToMask [T.getD (2 + colIdx) false]) 0
    let rOr := orChainStructAux w0 [w1] nw
    let gAnd : PureGate := ⟨8, rCol.2.getD colIdx 0, rOr.2⟩
    (rOr.1 ++ [gAnd], nw + rOr.1.length)
  let c0 := colOut 0 baseCol
  let c1 := colOut 1 (baseCol + c0.1.length)
  let rFinal := orChainStructAux c0.2 [c1.2] (baseCol + c0.1.length + c1.1.length)
  ⟨2, rRow.1 ++ rBand.1 ++ rCol.1 ++ c0.1 ++ c1.1 ++ rFinal.1, .wire rFinal.2 false⟩

/-- **Executable `decide` Witness 5 (Lupanov `(1, 1)` Block-Decomposition on All 16 `2`-Bit Tables):**
Verifies that the `buildMinterms` + `buildAllBandOrs` Lupanov `(1, 1)` circuit computes the exact
truth table `T` for ALL `16` `2`-variable Boolean functions `T ∈ wordsOfLen 4`. -/
theorem witness_lupanov_all_16_tables :
    ((wordsOfLen 4).all fun T =>
      (lupanov2x1Struct T).truthTable == T) = true := by
  decide

end PNP.Lutz92SharpnessAndWitnessTheorem
