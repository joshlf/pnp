/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH89SublinearEnumCollapseCore

/-!
# Cai–Hemachandra (1989) Sharpness Contrasts and Concrete `decide` Witnesses

This module establishes the boundary and sharpness theorems demonstrating why each ingredient of
Cai and Hemachandra's *"Enumerative counting is hard"* (1989, `doi:10.1016/0890-5401(89)90063-1`;
SCT '88, `doi:10.1109/sct.1988.5279`) is tight, together with five executable `decide`-verified
concrete witnesses.

## Contents

1. **Sharpness & Boundary Contrasts (`Section 1`):**
   - `ch89_exp_enumerable_trivial`: listing `[0, 1, ..., 2^n]` trivially `(2^n + 1)`-enumerates
     `#SAT` (and any `2^{q(n)}`-bounded `#P` function) with zero knowledge of the formula.
   - `ch89_unpacked_k_enum_allows_exponential_branching` & `ch89_radix_packing_collapses_cartesian`:
     proves that `r` independent `k`-element candidate lists generate `k ^ r` Cartesian combinations
     (`k < k ^ r` for every `k ≥ 2, r ≥ 2`), whereas radix packing collapses all `r` queries into
     at most `k` joint `r`-tuples.
   - `ch89_one_enumerable_iff_inFP_sharpness` and `ch89_zero_enumerable_impossible`: exact `k = 1`
     equivalence with `InFP` and unconditional impossibility of `0`-enumerability.
2. **Concrete `decide`-Checked Witnesses (`Section 2`):**
   - `ch89_witness_radix_base5_pack_unpack`: base-`5` (`2^2 + 1`) packing/unpacking of three
     concrete `2`-variable `#SAT` formulas (`⊥`, `x₀ ∨ x₁`, `⊤`) with counts `(0, 3, 4) ↔ 115`.
   - `ch89_witness_k2_tree_pruning_or2`: `k = 2`-enumerator downward self-reduction pruning
     recovering `#SAT(x₀ ∨ x₁) = 3` from noisy 2-element candidate lists.
   - `ch89_witness_radix_vs_cartesian_blowup`: `k = 2, r = 4` blowup (`2` packed tuples vs `2^4 = 16`
     independent Cartesian combinations).
   - `ch89_witness_exhaustive_exp_list_n2`: `2^2 + 1 = 5` exhaustive-list `[0, 1, 2, 3, 4]` witness
     covering all five possible model counts of `2`-variable formulas, plus `k = 1` exactness.
   - `ch89_witness_distinguishing_column_compression`: partition-refinement column compression
     separating 3 root hypotheses over 4 frontier columns using only 2 columns (`2 < 3`).
-/

set_option autoImplicit false

namespace PNP.CH89SharpnessAndWitnessTheorem

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.CH89EnumerativeCountingAndSharpPCore
open PNP.CH89SublinearEnumCollapseCore

/-! ## Section 1: Sharpness and Structural Necessity Contrasts -/

/-- **Trivial Exponential `(2^n + 1)`-Enumerability (`ch89_exp_enumerable_trivial`):**
Every `n`-variable formula has `countSat f ≤ 2^n`, and every encoded input `xs : Word` satisfies
`sharpSAT xs ≤ 2^xs.length`, so the input-oblivious exhaustive list `List.range (2^xs.length + 1)`
always contains `sharpSAT xs` (and similarly `List.range (2^(q.eval x.length) + 1)` contains
`sharpCount V q x` for every `#P` function). -/
theorem ch89_exp_enumerable_trivial :
    (∀ {n : Nat} (f : Formula n),
      (List.range (2 ^ n + 1)).length = 2 ^ n + 1 ∧
      countSat f ∈ List.range (2 ^ n + 1)) ∧
    (∀ xs : Word,
      (List.range (2 ^ xs.length + 1)).length = 2 ^ xs.length + 1 ∧
      sharpSAT xs ∈ List.range (2 ^ xs.length + 1)) ∧
    (∀ (V : Lang) (q : PolyExpr) (x : Word),
      (List.range (2 ^ q.eval x.length + 1)).length = 2 ^ q.eval x.length + 1 ∧
      sharpCount V q x ∈ List.range (2 ^ q.eval x.length + 1)) := by
  refine ⟨fun f => ⟨List.length_range, List.mem_range.mpr (Nat.lt_succ_of_le (countSat_le_two_pow f))⟩,
    fun xs => ⟨List.length_range, List.mem_range.mpr ?_⟩,
    fun V q x => ⟨List.length_range, List.mem_range.mpr ?_⟩⟩
  · unfold sharpSAT
    cases hdec : decodeFormula xs with
    | none => simp
    | some p =>
        rcases p with ⟨n, f⟩
        have hxs : xs = encodeFormula f := SATCertificate.decodeFormula_sound hdec
        have hn_le : n ≤ xs.length := by
          rw [hxs, encodeFormula, List.length_append, SATCertificate.unary_length]; omega
        exact Nat.lt_succ_of_le (le_trans (countSat_le_two_pow f)
          (Nat.pow_le_pow_right (by decide) hn_le))
  · exact Nat.lt_succ_of_le (countWitnesses_le V x (q.eval x.length))

/-- Cartesian product of a list of candidate lists: all tuples picking one element from each list. -/
def cartesianLists {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun a => (cartesianLists ls).map fun rest => a :: rest

/-- Exact cardinality of `cartesianLists ls`: equals the product of the individual list lengths. -/
theorem cartesianLists_length {α : Type} :
    ∀ ls : List (List α), (cartesianLists ls).length = (ls.map List.length).prod
  | [] => rfl
  | l :: ls => by
      simp only [cartesianLists, List.map_cons, List.prod_cons, List.length_flatMap]
      have hmap : (l.map fun a => ((cartesianLists ls).map fun rest => a :: rest).length) =
          List.replicate l.length (cartesianLists ls).length := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp
      rw [hmap, List.sum_replicate, smul_eq_mul, cartesianLists_length ls]

/-- Membership in `cartesianLists ls`: a tuple `t` lies in `cartesianLists ls` iff `t.length = ls.length`
and every coordinate `t[i]` belongs to `ls[i]`. -/
theorem mem_cartesianLists {α : Type} :
    ∀ (ls : List (List α)) (t : List α),
      t ∈ cartesianLists ls ↔
        t.length = ls.length ∧ ∀ (i : Nat) (h1 : i < t.length) (h2 : i < ls.length), t[i] ∈ ls[i]
  | [], t => by
      cases t with
      | nil => simp [cartesianLists]
      | cons a as => simp [cartesianLists]
  | l :: ls, t => by
      cases t with
      | nil => simp [cartesianLists]
      | cons a as =>
          simp only [cartesianLists, List.mem_flatMap, List.mem_map, List.cons.injEq,
            List.length_cons]
          constructor
          · rintro ⟨a', ha', rest, hrest, rfl, rfl⟩
            obtain ⟨hlen, hall⟩ := (mem_cartesianLists ls rest).mp hrest
            refine ⟨congrArg Nat.succ hlen, fun i h1 h2 => ?_⟩
            cases i with
            | zero => simpa using ha'
            | succ j => exact hall j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
          · rintro ⟨hlen, hall⟩
            refine ⟨a, hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), as, ?_, rfl, rfl⟩
            exact (mem_cartesianLists ls as).mpr ⟨Nat.succ.inj hlen,
              fun j h1 h2 => hall (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩

/-- Uniform-width Cartesian product cardinality: `r` independent `k`-element lists yield `k ^ r`
candidate tuples. -/
theorem cartesianLists_length_uniform {α : Type} {k : Nat} (ls : List (List α))
    (huni : ∀ l ∈ ls, l.length = k) :
    (cartesianLists ls).length = k ^ ls.length := by
  rw [cartesianLists_length]
  induction ls with
  | nil => simp
  | cons l ls ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm]
      rw [huni l List.mem_cons_self, ih fun l' hl' => huni l' (List.mem_cons_of_mem l hl')]

/-- **Exponential Blowup Without Radix Packing (`ch89_unpacked_k_enum_allows_exponential_branching`):**
Enumerating `k` candidates independently for each of `r` queries produces `k ^ r` candidate tuples,
which strictly exceeds `k` whenever `k ≥ 2` and `r ≥ 2` (in particular `2 ^ r` for `k = 2`). -/
theorem ch89_unpacked_k_enum_allows_exponential_branching {k r : Nat}
    (hk : 2 ≤ k) (hr : 2 ≤ r) (ls : List (List Nat))
    (hlen : ls.length = r) (huni : ∀ l ∈ ls, l.length = k) :
    (cartesianLists ls).length = k ^ r ∧ k < (cartesianLists ls).length := by
  have hcard : (cartesianLists ls).length = k ^ r := by
    rw [cartesianLists_length_uniform ls huni, hlen]
  refine ⟨hcard, ?_⟩
  rw [hcard]
  have hpow : k ^ 2 ≤ k ^ r := Nat.pow_le_pow_right (by omega) hr
  have hsq : k < k ^ 2 := by
    have : k * 1 < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa [Nat.pow_two] using this
  exact lt_of_lt_of_le hsq hpow

/-- **Radix Packing Collapses Exponential Cartesian Branching (`ch89_radix_packing_collapses_cartesian`):**
Unpacking a single `k`-element candidate list for `radixPack B cs` yields at most `k` joint
`r`-tuples (independent of `r`), contains the exact true tuple `cs`, and strictly beats the `k ^ r`
independent-enumeration Cartesian product whenever `k ≥ 2` and `r ≥ 2`. -/
theorem ch89_radix_packing_collapses_cartesian {B k : Nat} {cs : List Nat}
    (hB : 0 < B) (hdig : ∀ c ∈ cs, c < B)
    (packedCands : List Nat) (hcard : packedCands.length ≤ k)
    (hmem : radixPack B cs ∈ packedCands) :
    let jointTuples := packedCands.map (radixUnpack B cs.length)
    jointTuples.length ≤ k ∧
    cs ∈ jointTuples ∧
    (∀ ls : List (List Nat), ls.length = cs.length → (∀ l ∈ ls, l.length = k) →
      2 ≤ k → 2 ≤ cs.length → jointTuples.length < (cartesianLists ls).length) := by
  refine ⟨by simpa using hcard, ?_, fun ls hlen huni hk hr => ?_⟩
  · rw [List.mem_map]
    exact ⟨radixPack B cs, hmem, ch89_radix_unique_decode hB hdig⟩
  · have hlt := (ch89_unpacked_k_enum_allows_exponential_branching hk hr ls hlen huni).2
    have hlen_j : (packedCands.map (radixUnpack B cs.length)).length ≤ k := by simpa using hcard
    exact lt_of_le_of_lt hlen_j hlt

/-- **Exact `k = 1` Boundary Equivalence (`ch89_one_enumerable_iff_inFP_sharpness`):**
`1`-enumerability coincides identically with exact polynomial-time computability `InFP`. -/
theorem ch89_one_enumerable_iff_inFP_sharpness (f : CountFn) :
    IsKEnumerable f (fun _ => 1) ↔ InFP f :=
  ch89_one_enumerable_iff_inFP f

/-- **`0`-Enumerability Is Unconditionally Impossible (`ch89_zero_enumerable_impossible`):**
No counting function `f : CountFn` can be `0`-enumerable, since an empty candidate list cannot
contain `f []`. -/
theorem ch89_zero_enumerable_impossible (f : CountFn) :
    ¬ IsKEnumerable f (fun _ => 0) := by
  rintro ⟨eW, _, hspec⟩
  obtain ⟨hlen, hmem⟩ := hspec []
  have hnil : decodeNatList (eW []) = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-! ## Section 2: Concrete Executable `decide` Witnesses -/

/-- Concrete `2`-variable formula `⊥` (0 satisfying assignments). -/
def witBot2 : Formula 2 := .falsum

/-- Concrete `2`-variable formula `x₀ ∧ x₁` (1 satisfying assignment). -/
def witAnd2 : Formula 2 := .conj (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)

/-- Concrete `2`-variable formula `x₀` (2 satisfying assignments). -/
def witVar0_2 : Formula 2 := .var ⟨0, by decide⟩

/-- Concrete `2`-variable formula `x₀ ∨ x₁` (3 satisfying assignments). -/
def witOr2 : Formula 2 := .neg (.conj (.neg (.var ⟨0, by decide⟩)) (.neg (.var ⟨1, by decide⟩)))

/-- Concrete `2`-variable formula `⊤` (4 satisfying assignments). -/
def witTop2 : Formula 2 := .neg .falsum

/-- **Executable `decide` Witness 1 (`ch89_witness_radix_base5_pack_unpack`):**
Three concrete `2`-variable formulas (`⊥`, `x₀ ∨ x₁`, `⊤`) have exact counts `[0, 3, 4]`,
pack uniquely in base `B = 2^2 + 1 = 5` as `0 + 3 * 5 + 4 * 25 = 115`, and unpack back to
`[0, 3, 4]`. -/
theorem ch89_witness_radix_base5_pack_unpack :
    [countSat witBot2, countSat witOr2, countSat witTop2] = [0, 3, 4] ∧
    radixPack 5 [0, 3, 4] = 115 ∧
    radixUnpack 5 3 115 = [0, 3, 4] := by
  decide

/-- **Executable `decide` Witness 2 (`ch89_witness_k2_tree_pruning_or2`):**
`k = 2`-enumerator tree-pruning recovery of `#SAT(x₀ ∨ x₁) = 3` from noisy `2`-element candidate
lists: root candidates `[[2], [3]]` and base-`8` (`2^(2 + 1)`) packed child candidates `[17, 8]`
(encoding child pairs `(1, 2)` with sum `3` and `(0, 1)` with sum `1`) prune uniquely to
`[[1, 2]]`, recovering exact root count `1 + 2 = 3 = countSat witOr2`. -/
theorem ch89_witness_k2_tree_pruning_or2 :
    let childTrue := [countSat (witOr2.restrict false), countSat (witOr2.restrict true)]
    let packedTrue := radixPack (2 ^ (2 + 1)) childTrue
    let packedNoise := radixPack (2 ^ (2 + 1)) [0, 1]
    let survived := ch89PruneRound 2 1 [[2], [3]] [packedNoise, packedTrue]
    childTrue = [1, 2] ∧
    packedTrue = 17 ∧
    packedNoise = 8 ∧
    survived = [[1, 2]] ∧
    pairSumList [1, 2] = [countSat witOr2] := by
  decide

/-- **Executable `decide` Witness 3 (`ch89_witness_radix_vs_cartesian_blowup`):**
For `k = 2` and `r = 4`, four independent `2`-element candidate lists yield `2^4 = 16` Cartesian
combinations, whereas two radix-packed base-`5` candidates (`555` and `86`) unpack to only `2`
joint `4`-tuples (`2 < 16`) containing the exact vector `[0, 1, 2, 4]`. -/
theorem ch89_witness_radix_vs_cartesian_blowup :
    let indep := [[0, 1], [1, 2], [2, 3], [0, 4]]
    let packed := [radixPack 5 [0, 1, 2, 4], radixPack 5 [1, 2, 3, 0]]
    let joint := packed.map (radixUnpack 5 4)
    (cartesianLists indep).length = 16 ∧
    packed = [555, 86] ∧
    joint = [[0, 1, 2, 4], [1, 2, 3, 0]] ∧
    joint.length < (cartesianLists indep).length ∧
    [0, 1, 2, 4] ∈ joint := by
  decide

/-- **Executable `decide` Witness 4 (`ch89_witness_exhaustive_exp_list_n2`):**
The five concrete `2`-variable formulas `⊥`, `x₀ ∧ x₁`, `x₀`, `x₀ ∨ x₁`, `⊤` realize all
`2^2 + 1 = 5` entries `[0, 1, 2, 3, 4] = List.range 5` of the trivial exhaustive list, and
exact `k = 1` singleton lists identify each formula uniquely. -/
theorem ch89_witness_exhaustive_exp_list_n2 :
    [countSat witBot2, countSat witAnd2, countSat witVar0_2, countSat witOr2, countSat witTop2] =
      List.range (2 ^ 2 + 1) ∧
    (List.range (2 ^ 2 + 1)).length = 5 ∧
    ([countSat witOr2].length = 1 ∧ countSat witOr2 ∈ [3]) := by
  decide

/-- **Executable `decide` Witness 5 (`ch89_witness_distinguishing_column_compression`):**
Three surviving hypotheses over 4 frontier columns are completely separated by projecting onto
strictly fewer than 3 columns (`[1, 3]`, length `2 < 3`), achieving `numProjectedClasses = 3`. -/
theorem ch89_witness_distinguishing_column_compression :
    let h0 : Word × List Word := ([false], [[false], [false], [false], [false]])
    let h1 : Word × List Word := ([true],  [[false], [true],  [false], [false]])
    let h2 : Word × List Word := ([false, true], [[false], [true], [false], [true]])
    let H := [h0, h1, h2]
    numProjectedClasses H [] = 1 ∧
    numProjectedClasses H [1] = 2 ∧
    numProjectedClasses H [1, 3] = 3 ∧
    projectVec [1, 3] h0.2 ≠ projectVec [1, 3] h1.2 ∧
    projectVec [1, 3] h1.2 ≠ projectVec [1, 3] h2.2 ∧
    projectVec [1, 3] h0.2 ≠ projectVec [1, 3] h2.2 := by
  decide

end PNP.CH89SharpnessAndWitnessTheorem
