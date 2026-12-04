/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJ78NumberProblemAndPseudoPolyCore
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Garey–Johnson (1978) Strong `NP` & `FPTAS` Barriers, `BIN-PACKING`, and Concrete Witnesses

This module proves the three flagship theorems of M. R. Garey and D. S. Johnson,
*"``Strong'' NP-Completeness Results: Motivation, Examples, and Implications"*,
*Journal of the ACM* **25**(3):499–508 (July 1978), `doi:10.1145/322077.322090`:

1. **Flagship Theorem 1 (`gj78_strong_np_no_pseudopoly` — Garey–Johnson Theorem 1):**
   If any strongly `NP`-hard number problem admits a pseudo-polynomial-time algorithm in
   `CompModel M`, then `PEqNP M` (`InP M threeSATProblem`). Instantiated concretely on
   `3-PARTITION`, `N3DM`, and `BIN-PACKING`: assuming `¬ PEqNP M`, none of them admits a
   pseudo-polynomial-time algorithm.
2. **Flagship Theorem 2 (`gj78_no_fptas_unless_p_eq_np` — Garey–Johnson Theorem 6 &
   `BIN-PACKING` Inapproximability):**
   Every integer-valued strongly `NP`-hard optimization problem with polynomially bounded
   optimal value (`optVal x ≤ q(bitLen x, maxVal x)`) admits **no `FPTAS`** unless
   `P = NP`. Instantiated concretely on **`BIN-PACKING`** via:
   - `3-PARTITION ≤_p BIN-PACKING` (`m` vs. `m + 1` bins, ruling out any `FPTAS` and any
     pseudo-polynomial decision algorithm unless `P = NP`), and
   - `3-SAT ≤_p SUBSET-SUM ≤_p PARTITION ≤_p BIN-PACKING` (`2` vs. `3` bins, ruling out
     any polynomial-time `(< 3/2)`-approximation algorithm unless `P = NP`!).
3. **Flagship Theorem 3 (`gj78_weak_vs_strong_np_dichotomy` & Concrete Kernel-Checked
   Witnesses, zero `native_decide`):**
   - Sharp dichotomy contrasting weakly `NP`-complete `SUBSET-SUM` / `PARTITION`
     (proved `3-SAT`-hard via exponential-weight digit packing, yet solved in exact
     `O(n · B)` / `O(n² · maxVal)` DP `subsetSumDP` / `partitionDP`) against strongly
     `NP`-complete `3-PARTITION` / `BIN-PACKING`.
   - Concrete kernel-checked witnesses: `m = 2` YES-instance `[4, 5, 6, 4, 5, 6]` (`B = 15`),
     `m = 2` NO-instance `[4, 4, 4, 6, 6, 6]` (`B = 15`), verified `subsetSumDP` /
     `partitionDP` YES/NO traces, and end-to-end `3-SAT → 3DM → N3DM → 3-PARTITION`
     traces on concrete small YES and NO `3-CNF` formulas.
-/

namespace PNP.GJ78StrongNP

/-! ## Section 1: Flagship Theorem 1 — Strong `NP`-Hardness Rules Out Pseudo-Poly Time -/

/-- `P = NP` collapse predicate in `CompModel M`: `3-SAT` is decidable in polynomial time. -/
def PEqNP (M : CompModel) : Prop :=
  InP M threeSATProblem

/-- **Flagship Theorem 1 (`gj78_strong_np_no_pseudopoly` — Garey–Johnson Theorem 1):**
If any strongly `NP`-hard number problem `P` admits a pseudo-polynomial-time algorithm,
then `P = NP` (`PEqNP M`). -/
theorem gj78_strong_np_no_pseudopoly {M : CompModel} {I : Type} {P : NumberProblem I}
    (hStrong : IsStronglyNPHard M threeSATProblem P)
    (hPseudo : IsPseudoPoly M P) :
    PEqNP M :=
  inP_ref_of_stronglyNPHard_and_pseudoPoly hStrong hPseudo

/-- Contrapositive of Garey–Johnson Theorem 1: if `P ≠ NP`, no strongly `NP`-hard number
problem admits a pseudo-polynomial-time algorithm. -/
theorem no_pseudopoly_of_strong_np_hard {M : CompModel} {I : Type} {P : NumberProblem I}
    (hSep : ¬ PEqNP M) (hStrong : IsStronglyNPHard M threeSATProblem P) :
    ¬ IsPseudoPoly M P :=
  fun hPseudo => hSep (gj78_strong_np_no_pseudopoly hStrong hPseudo)

/-- Polynomial output-length bound for `reduce3SATToN3DM` (`O(φ.size⁴)`). -/
theorem reduce3SATToN3DM_len_le (φ : Formula3SAT) :
    n3dmProblem.bitLen (reduce3SATToN3DM φ) ≤ (⟨76, 4⟩ : Poly).eval (threeSATProblem.bitLen φ) := by
  have hb1 := reduce3SATTo3DM_size_le φ
  have hb2 := reduce3DMToN3DM_bounds (reduce3SATTo3DM φ)
  have hs1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
  have h1_4 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs1
  have hpow : φ.size ^ 4 ≤ (φ.size + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
  simp only [n3dmProblem, reduce3SATToN3DM, Poly.eval, threeSATProblem]
  omega

/-- Polynomial numerical magnitude bound for `reduce3SATToN3DM φ` directly in terms of its
own output bit-length `n3dmProblem.bitLen (reduce3SATToN3DM φ)` (`O(L⁴)`). -/
theorem reduce3SATToN3DM_maxVal_le_poly_outBitLen (φ : Formula3SAT) :
    n3dmProblem.maxVal (reduce3SATToN3DM φ) ≤
      (⟨20 ^ 4, 4⟩ : Poly).eval (n3dmProblem.bitLen (reduce3SATToN3DM φ)) := by
  set d := reduce3SATTo3DM φ
  set n3 := reduce3DMToN3DM d
  have hMaxN3 : n3dmProblem.maxVal n3 ≤ (20 * (n3.m + 1)) ^ 4 := by
    by_cases hm0 : d.m = 0
    · have hn3Eq : n3 = ⟨0, [], [], [], 0, rfl, rfl, rfl⟩ := by simp [n3, reduce3DMToN3DM, hm0]
      rw [hn3Eq]; exact Nat.zero_le _
    · by_cases hcov : threeDMCovered d = true
      · by_cases hT : 0 < d.triples.length
        · have hcovP := (decide_eq_true_eq).mp hcov
          have hmLeT : d.m ≤ d.triples.length := by
            let f : Fin d.m → Fin d.triples.length := fun a => Classical.choose (hcovP a).1
            have hfinj : Function.Injective f := fun a₁ a₂ h => by
              have h1 : (d.triples[(f a₁).1]).1 = a₁ := Classical.choose_spec (hcovP a₁).1
              have h2 : (d.triples[(f a₂).1]).1 = a₂ := Classical.choose_spec (hcovP a₂).1
              have htr : (d.triples[(f a₁).1]).1 = (d.triples[(f a₂).1]).1 :=
                congrArg (fun t : Fin d.triples.length => (d.triples[t.1]).1) h
              exact h1.symm.trans (htr.trans h2)
            simpa using Fintype.card_le_of_injective f hfinj
          have hn3m : n3.m = 3 * d.triples.length := by
            simp [n3, reduce3DMToN3DM, hm0, hcov, hT]
          have hrad : 2 * d.triples.length + 2 * d.m + 16 ≤ 20 * (n3.m + 1) := by omega
          exact Nat.le_trans (reduce3DMToN3DM_bounds d).2 (Nat.pow_le_pow_left hrad 4)
        · have hn3Eq : n3 = canonicalNoN3DM := by simp [n3, reduce3DMToN3DM, hm0, hcov, hT]
          rw [hn3Eq]; decide
      · have hn3Eq : n3 = canonicalNoN3DM := by simp [n3, reduce3DMToN3DM, hm0, hcov]
        rw [hn3Eq]; decide
  have hbl : n3.m + 1 ≤ n3dmProblem.bitLen n3 + 1 := by simp [n3dmProblem]; omega
  calc n3dmProblem.maxVal n3
      ≤ (20 * (n3.m + 1)) ^ 4 := hMaxN3
    _ = 20 ^ 4 * (n3.m + 1) ^ 4 := Nat.mul_pow 20 _ 4
    _ ≤ 20 ^ 4 * (n3dmProblem.bitLen n3 + 1) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbl 4)
    _ = (⟨20 ^ 4, 4⟩ : Poly).eval (n3dmProblem.bitLen n3) := rfl

/-- Strong `NP`-hardness of **`N3DM`** in any `CompModel M` in which `reduce3SATToN3DM` is
polynomial-time computable. -/
theorem n3dm_isStronglyNPHard {M : CompModel} {pT : Poly}
    (hComp : M.Computes reduce3SATToN3DM (fun φ => pT.eval (threeSATProblem.bitLen φ))) :
    IsStronglyNPHard M threeSATProblem n3dmProblem := by
  let r : PolyReduces M threeSATProblem n3dmProblem :=
    { map := reduce3SATToN3DM
      timeBound := pT
      sizeBound := ⟨76, 4⟩
      computes := hComp
      len_le := reduce3SATToN3DM_len_le
      iff_yes := fun φ => (reduce3SATTo3DM_iff φ).trans (reduce3DMToN3DM_iff _) }
  exact isStronglyNPHard_of_polyVal_reduction r ⟨20 ^ 4, 4⟩
    reduce3SATToN3DM_maxVal_le_poly_outBitLen

/-- Strong `NP`-hardness of **`3-PARTITION`** in any `CompModel M` in which
`reduce3SATTo3Part` is polynomial-time computable. -/
theorem threePart_isStronglyNPHard {M : CompModel} {pT : Poly}
    (hComp : M.Computes reduce3SATTo3Part (fun φ => pT.eval (threeSATProblem.bitLen φ))) :
    IsStronglyNPHard M threeSATProblem threePartProblem := by
  let r : PolyReduces M threeSATProblem threePartProblem :=
    { map := reduce3SATTo3Part
      timeBound := pT
      sizeBound := ⟨82, 4⟩
      computes := hComp
      len_le := fun φ => by
        have hlen := (gj78_3sat_to_3partition_poly_val φ).2.2.1
        have hs1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
        have h1_4 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs1
        have hpow : φ.size ^ 4 ≤ (φ.size + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
        simp only [Poly.eval, threeSATProblem]
        omega
      iff_yes := fun φ => (gj78_3sat_to_3partition_poly_val φ).1 }
  exact isStronglyNPHard_of_polyVal_reduction r ⟨161 * 20 ^ 4, 4⟩
    reduce3SATTo3Part_maxVal_le_poly_outBitLen

/-! ## Section 2: Concrete `BIN-PACKING` and `3-PARTITION ≤_p BIN-PACKING` (`m` vs. `m + 1`) -/

/-- Concrete instance of `BIN-PACKING`: a list of item sizes `items` and a positive bin
capacity `capacity` with every item fitting in a single bin (`a ≤ capacity`). -/
structure BinPackInst where
  -- List of item sizes.
  items : List Nat
  -- Positive uniform bin capacity.
  capacity : Nat
  -- Positivity of bin capacity.
  hcap : 0 < capacity
  -- Every item fits in a single bin.
  hfit : ∀ a ∈ items, a ≤ capacity
  deriving DecidableEq

/-- Exact bin-packing feasibility: `k` bins suffice to pack all items of `inst` without
exceeding `inst.capacity` in any bin. -/
def BinPackFeasible (inst : BinPackInst) (k : Nat) : Prop :=
  ∃ assign : Fin inst.items.length → Fin k,
    ∀ b : Fin k,
      ∑ i ∈ Finset.univ.filter (fun i : Fin inst.items.length => assign i = b),
        inst.items[i.1] ≤ inst.capacity

/-- Placing each item in its own bin shows `inst.items.length` bins always suffice. -/
theorem binPackFeasible_self (inst : BinPackInst) :
    BinPackFeasible inst inst.items.length := by
  refine ⟨fun i => i, fun b => ?_⟩
  have hfilt : Finset.univ.filter (fun i : Fin inst.items.length => i = b) = {b} := by
    ext i; simp
  rw [hfilt, Finset.sum_singleton]
  exact inst.hfit _ (List.getElem_mem _)

/-- Monotonicity of `BinPackFeasible` in the number of bins `k`. -/
theorem binPackFeasible_mono {inst : BinPackInst} {k k' : Nat}
    (h : BinPackFeasible inst k) (hle : k ≤ k') :
    BinPackFeasible inst k' := by
  rcases h with ⟨assign, hbin⟩
  refine ⟨fun i => Fin.castLE hle (assign i), fun b => ?_⟩
  by_cases hb : b.1 < k
  · have hEq : Finset.univ.filter (fun i : Fin inst.items.length =>
        Fin.castLE hle (assign i) = b) =
        Finset.univ.filter (fun i : Fin inst.items.length => assign i = ⟨b.1, hb⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castLE]
    rw [hEq]
    exact hbin ⟨b.1, hb⟩
  · have hEmpty : Finset.univ.filter (fun i : Fin inst.items.length =>
        Fin.castLE hle (assign i) = b) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hEq
      have hv : (assign i).1 = b.1 := congrArg Fin.val hEq
      have := (assign i).2
      omega
    rw [hEmpty, Finset.sum_empty]
    exact Nat.zero_le _

/-- Total item weight is bounded by `k * inst.capacity` whenever `k` bins suffice. -/
theorem binPack_total_le_bins_mul_cap {inst : BinPackInst} {k : Nat}
    (h : BinPackFeasible inst k) :
    inst.items.sum ≤ k * inst.capacity := by
  rcases h with ⟨assign, hbin⟩
  rw [list_sum_eq_fin_sum inst.items]
  have hpart : ∑ i : Fin inst.items.length, inst.items[i.1] =
      ∑ b : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin inst.items.length => assign i = b),
        inst.items[i.1] := by
    rw [Finset.sum_fiberwise_of_maps_to (g := assign) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  calc ∑ b : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin inst.items.length => assign i = b),
        inst.items[i.1]
      ≤ ∑ _b : Fin k, inst.capacity := Finset.sum_le_sum fun b _ => hbin b
    _ = k * inst.capacity := by simp

/-- Optimal (minimum) number of bins required to pack `inst`. -/
noncomputable def binPackOptVal (inst : BinPackInst) : Nat :=
  by classical exact Nat.find (⟨inst.items.length, binPackFeasible_self inst⟩ :
    ∃ k, BinPackFeasible inst k)

/-- `binPackOptVal inst` is itself feasible. -/
theorem binPackOptVal_feasible (inst : BinPackInst) :
    BinPackFeasible inst (binPackOptVal inst) := by
  classical exact Nat.find_spec (⟨inst.items.length, binPackFeasible_self inst⟩ :
    ∃ k, BinPackFeasible inst k)

/-- `binPackOptVal inst` is at most any feasible bin count `k`. -/
theorem binPackOptVal_le_of_feasible {inst : BinPackInst} {k : Nat}
    (h : BinPackFeasible inst k) :
    binPackOptVal inst ≤ k := by
  classical exact Nat.find_min' (⟨inst.items.length, binPackFeasible_self inst⟩ :
    ∃ k, BinPackFeasible inst k) h

/-- Exact characterization: `binPackOptVal inst ≤ k ↔ BinPackFeasible inst k`. -/
theorem binPackOptVal_le_iff_feasible (inst : BinPackInst) (k : Nat) :
    binPackOptVal inst ≤ k ↔ BinPackFeasible inst k :=
  ⟨fun hle => binPackFeasible_mono (binPackOptVal_feasible inst) hle,
   binPackOptVal_le_of_feasible⟩

/-- Linear upper bound: `binPackOptVal inst ≤ inst.items.length`. -/
theorem binPackOptVal_le_length (inst : BinPackInst) :
    binPackOptVal inst ≤ inst.items.length :=
  binPackOptVal_le_of_feasible (binPackFeasible_self inst)

/-- `IntOptProblem` packaging for `BIN-PACKING` (minimization). -/
noncomputable def binPackOpt : IntOptProblem BinPackInst where
  bitLen inst := inst.items.length + 1
  maxVal inst := max inst.capacity (listMax inst.items)
  sense := .min
  optVal := binPackOptVal

/-- `binPackOpt` has polynomially (in fact linearly) bounded optimal value:
`optVal inst ≤ bitLen inst`. -/
def binPackOpt_polyBounded : PolyBoundedOpt binPackOpt where
  bound := ⟨1, 1, 0⟩
  optVal_le inst := by
    have := binPackOptVal_le_length inst
    simp only [binPackOpt, BivarPoly.eval, pow_one, pow_zero, Nat.one_mul, Nat.mul_one]
    omega

/-- Finite-sum saturation lemma: if `∀ b, f b ≤ B` and `∑ b : Fin m, f b = m * B`, then
every term satisfies `f b = B`! -/
theorem eq_of_le_of_sum_eq {m B : Nat} {f : Fin m → Nat}
    (hle : ∀ b : Fin m, f b ≤ B) (hsum : ∑ b : Fin m, f b = m * B) :
    ∀ b : Fin m, f b = B := by
  intro b
  by_contra hne
  have hlt : f b < B := Nat.lt_of_le_of_ne (hle b) hne
  have hsumLt : ∑ x : Fin m, f x < ∑ _x : Fin m, B :=
    Finset.sum_lt_sum (fun x _ => hle x) ⟨b, Finset.mem_univ b, hlt⟩
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsumLt
  omega

/-- Canonical infeasible-for-1-bin `BinPackInst` (`[2, 2]` with capacity `2`, `optVal = 2`). -/
def canonicalNoBinPack : BinPackInst where
  items := [2, 2]
  capacity := 2
  hcap := by decide
  hfit := by intro a ha; simp at ha; omega

/-- `canonicalNoBinPack` cannot be packed into `1` bin. -/
theorem canonicalNoBinPack_not_one : ¬ BinPackFeasible canonicalNoBinPack 1 := by
  intro h
  have htot := binPack_total_le_bins_mul_cap h
  norm_num [canonicalNoBinPack] at htot

/-- Reduction from `3-PARTITION` to `BIN-PACKING` threshold decision `(bp, k)`:
maps any valid `3-PARTITION` instance `(m, weights, B)` (with `0 < B`, every `a ≤ B`,
`weights.sum = m * B`) to `(⟨weights, B⟩, m)`, and malformed instances to `(canonicalNoBinPack, 1)`. -/
def reduce3PartToBinPack (inst : ThreePartInst) : BinPackInst × Nat :=
  if h : 0 < inst.B ∧ (∀ a ∈ inst.weights, a ≤ inst.B) ∧ inst.weights.sum = inst.m * inst.B then
    (⟨inst.weights, inst.B, h.1, h.2.1⟩, inst.m)
  else
    (canonicalNoBinPack, 1)

/-- **Exact `m` vs. `m + 1` Bin Gap for `3-PARTITION ≤_p BIN-PACKING`:**
For every well-formed `3-PARTITION` instance `inst` with `0 < inst.B`:
1. `ThreePartYes inst ↔ binPackOptVal (reduce3PartToBinPack inst).1 ≤ inst.m`,
2. `ThreePartYes inst → binPackOptVal (reduce3PartToBinPack inst).1 = inst.m`,
3. `¬ ThreePartYes inst → inst.m + 1 ≤ binPackOptVal (reduce3PartToBinPack inst).1`! -/
theorem threePart_to_binPack_gap (inst : ThreePartInst)
    (hwf : ThreePartWellFormed inst) (hBpos : 0 < inst.B) :
    let bp := (reduce3PartToBinPack inst).1
    (reduce3PartToBinPack inst).2 = inst.m ∧
    (ThreePartYes inst ↔ binPackOptVal bp ≤ inst.m) ∧
    (ThreePartYes inst → binPackOptVal bp = inst.m) ∧
    (¬ ThreePartYes inst → inst.m + 1 ≤ binPackOptVal bp) := by
  have hfit : ∀ a ∈ inst.weights, a ≤ inst.B := fun a ha => by
    have := (hwf.1 a ha).2; omega
  have hcond : 0 < inst.B ∧ (∀ a ∈ inst.weights, a ≤ inst.B) ∧
      inst.weights.sum = inst.m * inst.B := ⟨hBpos, hfit, hwf.2⟩
  have hred : reduce3PartToBinPack inst = (⟨inst.weights, inst.B, hBpos, hfit⟩, inst.m) := by
    unfold reduce3PartToBinPack
    split_ifs
    rfl
  set bp : BinPackInst := ⟨inst.weights, inst.B, hBpos, hfit⟩
  have hbp : (reduce3PartToBinPack inst).1 = bp := congrArg Prod.fst hred
  have hkm : (reduce3PartToBinPack inst).2 = inst.m := congrArg Prod.snd hred
  rw [hbp, hkm]
  have hiff : ThreePartYes inst ↔ BinPackFeasible bp inst.m := by
    constructor
    · rintro ⟨assign, hbin⟩
      refine ⟨fun i => assign (finCongr inst.hlen i), fun b => ?_⟩
      have hEq : ∑ i ∈ Finset.univ.filter (fun i : Fin bp.items.length =>
          assign (finCongr inst.hlen i) = b), bp.items[i.1] =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign j = b),
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) := by
        refine Finset.sum_equiv (finCongr inst.hlen) ?_ fun i _ => rfl
        intro i; simp
      rw [hEq, hbin b]
    · rintro ⟨assign, hbin⟩
      let assign' : Fin (3 * inst.m) → Fin inst.m := fun j => assign (finCongr inst.hlen.symm j)
      have hle : ∀ b : Fin inst.m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign' j = b),
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) ≤ inst.B := by
        intro b
        have hEq : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign' j = b),
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin bp.items.length => assign i = b), bp.items[i.1] := by
          refine Finset.sum_equiv (finCongr inst.hlen.symm) ?_ fun j _ => rfl
          intro j; simp [assign']
        rw [hEq]
        exact hbin b
      have htot : ∑ b : Fin inst.m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (3 * inst.m) => assign' j = b),
            inst.weights[j.1]'(inst.hlen.symm ▸ j.2) = inst.m * inst.B := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin (3 * inst.m))))
          (t := (Finset.univ : Finset (Fin inst.m)))
          (g := assign')
          (f := fun j : Fin (3 * inst.m) => inst.weights[j.1]'(inst.hlen.symm ▸ j.2))
          (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        have hsum : ∑ j : Fin (3 * inst.m), inst.weights[j.1]'(inst.hlen.symm ▸ j.2) =
            ∑ i : Fin inst.weights.length, inst.weights[i.1] :=
          Finset.sum_equiv (finCongr inst.hlen.symm) (by simp) fun j _ => rfl
        rw [hsum, ← list_sum_eq_fin_sum inst.weights, hwf.2]
      exact ⟨assign', eq_of_le_of_sum_eq hle htot⟩
  have hiffOpt : ThreePartYes inst ↔ binPackOptVal bp ≤ inst.m :=
    hiff.trans (binPackOptVal_le_iff_feasible bp inst.m).symm
  have hge : inst.m ≤ binPackOptVal bp := by
    have htot := binPack_total_le_bins_mul_cap (binPackOptVal_feasible bp)
    change inst.weights.sum ≤ binPackOptVal bp * inst.B at htot
    rw [hwf.2] at htot
    exact Nat.le_of_mul_le_mul_right htot hBpos
  refine ⟨rfl, hiffOpt, fun hYes => Nat.le_antisymm (hiffOpt.mp hYes) hge, fun hNo => ?_⟩
  have hnotle : ¬ binPackOptVal bp ≤ inst.m := fun h => hNo (hiffOpt.mpr h)
  omega

/-- Every instance produced by `reduce3SATTo3Part` has positive target `0 < B`. -/
theorem reduce3SATTo3Part_B_pos (φ : Formula3SAT) :
    0 < (reduce3SATTo3Part φ).B := by
  unfold reduce3SATTo3Part reduceN3DMTo3Part
  split_ifs
  · decide
  · change 0 < 40 * threePartShiftS (reduce3SATToN3DM φ) + (reduce3SATToN3DM φ).target
    have hM : 0 < threePartShiftM (reduce3SATToN3DM φ) := Nat.succ_pos _
    have hS : threePartShiftS (reduce3SATToN3DM φ) = 4 * threePartShiftM (reduce3SATToN3DM φ) := rfl
    omega
  · decide

/-- Elementary bound `Nat.log2 n ≤ n` for every natural number `n`. -/
theorem nat_log2_le (n : Nat) : Nat.log2 n ≤ n := by
  by_cases h : n = 0
  · simp [h]
  · have h1 := Nat.log2_self_le h
    have h2 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
    omega

/-- Composed reduction `3-SAT → BIN-PACKING` threshold decision problem. -/
def reduce3SATToBinPack (φ : Formula3SAT) : BinPackInst × Nat :=
  reduce3PartToBinPack (reduce3SATTo3Part φ)

/-- Exact correctness and polynomial-magnitude bounds for `reduce3SATToBinPack`. -/
theorem reduce3SATToBinPack_spec (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔ binPackOpt.thresholdProblem.Yes (reduce3SATToBinPack φ)) ∧
    binPackOpt.thresholdProblem.bitLen (reduce3SATToBinPack φ) ≤
      (⟨100, 4⟩ : Poly).eval (threeSATProblem.bitLen φ) ∧
    binPackOpt.thresholdProblem.maxVal (reduce3SATToBinPack φ) ≤
      (⟨161 * 20 ^ 4, 4⟩ : Poly).eval
        (binPackOpt.thresholdProblem.bitLen (reduce3SATToBinPack φ)) := by
  set tp := reduce3SATTo3Part φ
  have h3 := gj78_3sat_to_3partition_poly_val φ
  have hBpos : 0 < tp.B := reduce3SATTo3Part_B_pos φ
  have hwf : ThreePartWellFormed tp := h3.2.1
  have hgap := threePart_to_binPack_gap tp hwf hBpos
  have hfit : ∀ a ∈ tp.weights, a ≤ tp.B := fun a ha => by
    have := (hwf.1 a ha).2; omega
  have hcond : 0 < tp.B ∧ (∀ a ∈ tp.weights, a ≤ tp.B) ∧ tp.weights.sum = tp.m * tp.B :=
    ⟨hBpos, hfit, hwf.2⟩
  have hred : reduce3SATToBinPack φ = (⟨tp.weights, tp.B, hBpos, hfit⟩, tp.m) := by
    change reduce3PartToBinPack tp = _
    unfold reduce3PartToBinPack
    split_ifs
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [IntOptProblem.thresholdProblem, binPackOpt, reduce3SATToBinPack]
    rw [hgap.1]
    exact h3.1.trans hgap.2.1
  · rw [hred]
    simp only [IntOptProblem.thresholdProblem, binPackOpt, tp.hlen, Poly.eval, threeSATProblem]
    have hlog : Nat.log2 tp.m ≤ tp.m := nat_log2_le tp.m
    have hlen : 3 * tp.m + 1 ≤ 72 * φ.size ^ 4 + 10 := h3.2.2.1
    have hs1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
    have h1_4 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs1
    have h2_4 : 16 ≤ (φ.size + 1) ^ 4 := by
      have : 2 ≤ φ.size + 1 := by omega
      exact Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left this 4)
    have hpow : φ.size ^ 4 ≤ (φ.size + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
    have h4 : 96 * φ.size ^ 4 + 15 ≤ 100 * (φ.size + 1) ^ 4 := by nlinarith
    omega
  · rw [hred]
    have hblLe : threePartProblem.bitLen tp ≤
        binPackOpt.thresholdProblem.bitLen (⟨tp.weights, tp.B, hBpos, hfit⟩, tp.m) := by
      simp only [threePartProblem, IntOptProblem.thresholdProblem, binPackOpt, tp.hlen]
      omega
    have htpVal : threePartProblem.maxVal tp ≤
        (⟨161 * 20 ^ 4, 4⟩ : Poly).eval
          (binPackOpt.thresholdProblem.bitLen (⟨tp.weights, tp.B, hBpos, hfit⟩, tp.m)) :=
      Nat.le_trans (reduce3SATTo3Part_maxVal_le_poly_outBitLen φ)
        ((⟨161 * 20 ^ 4, 4⟩ : Poly).eval_mono hblLe)
    have hmVal : tp.m ≤
        (⟨161 * 20 ^ 4, 4⟩ : Poly).eval
          (binPackOpt.thresholdProblem.bitLen (⟨tp.weights, tp.B, hBpos, hfit⟩, tp.m)) := by
      set L := binPackOpt.thresholdProblem.bitLen (⟨tp.weights, tp.B, hBpos, hfit⟩, tp.m)
      have hmLeL : tp.m ≤ L + 1 := by
        simp only [L, IntOptProblem.thresholdProblem, binPackOpt, tp.hlen]; omega
      have hpow1 : L + 1 ≤ (L + 1) ^ 4 := by
        have h1 : 1 ≤ L + 1 := Nat.succ_pos L
        have := Nat.pow_le_pow_right h1 (show 1 ≤ 4 by decide)
        simpa using this
      have hc : 1 ≤ 161 * 20 ^ 4 := by decide
      simp only [Poly.eval]
      exact Nat.le_trans hmLeL (Nat.le_trans hpow1 (Nat.le_mul_of_pos_left _ hc))
    exact max_le htpVal hmVal

/-! ## Section 3: Flagship Theorem 2 — Garey–Johnson Theorem 6 (`NO FPTAS` & `NO < 3/2`) -/

/-- **Flagship Theorem 2 (`gj78_no_fptas_unless_p_eq_np` — Garey–Johnson Theorem 6):**
If an integer-valued optimization problem `O` has polynomially bounded optimal values
(`PolyBoundedOpt O`), a pseudo-polynomially computable accuracy parameter
`k(x) = q(bitLen x, maxVal x) + 1`, and a strongly `NP`-hard threshold decision problem
`O.thresholdProblem`, then any `FPTAS` for `O` implies **`P = NP`** (`PEqNP M`)! -/
theorem gj78_no_fptas_unless_p_eq_np {M : CompModel} {I : Type} (O : IntOptProblem I)
    (hBound : PolyBoundedOpt O)
    (qParam : BivarPoly)
    (hParamComp : M.Computes
      (fun x : I => hBound.bound.eval (O.bitLen x) (O.maxVal x) + 1)
      (fun x => qParam.eval (O.bitLen x) (O.maxVal x)))
    (hStrong : IsStronglyNPHard M threeSATProblem O.thresholdProblem)
    (hFPTAS : HasFPTAS M O) :
    PEqNP M :=
  gj78_strong_np_no_pseudopoly hStrong
    (gj78_fptas_implies_pseudopoly O hBound qParam hParamComp hFPTAS).2

/-- Concrete **`BIN-PACKING` No-`FPTAS` Barrier (`binPack_no_fptas_unless_p_eq_np`):**
In any `CompModel M` where `reduce3SATToBinPack` and the linear parameter
`x ↦ x.items.length + 3` are computable, `BIN-PACKING` admits **NO `FPTAS`** unless `P = NP`! -/
theorem binPack_no_fptas_unless_p_eq_np {M : CompModel} {pT : Poly} {qP : BivarPoly}
    (hComp : M.Computes reduce3SATToBinPack (fun φ => pT.eval (threeSATProblem.bitLen φ)))
    (hParam : M.Computes
      (fun x : BinPackInst => binPackOpt_polyBounded.bound.eval (binPackOpt.bitLen x)
        (binPackOpt.maxVal x) + 1)
      (fun x => qP.eval (binPackOpt.bitLen x) (binPackOpt.maxVal x)))
    (hFPTAS : HasFPTAS M binPackOpt) :
    PEqNP M := by
  have hStrong : IsStronglyNPHard M threeSATProblem binPackOpt.thresholdProblem := by
    let r : PolyReduces M threeSATProblem binPackOpt.thresholdProblem :=
      { map := reduce3SATToBinPack
        timeBound := pT
        sizeBound := ⟨100, 4⟩
        computes := hComp
        len_le := fun φ => (reduce3SATToBinPack_spec φ).2.1
        iff_yes := fun φ => (reduce3SATToBinPack_spec φ).1 }
    exact isStronglyNPHard_of_polyVal_reduction r ⟨161 * 20 ^ 4, 4⟩
      (fun φ => (reduce3SATToBinPack_spec φ).2.2)
  exact gj78_no_fptas_unless_p_eq_np binPackOpt binPackOpt_polyBounded qP hParam hStrong hFPTAS

/-! ## Section 4: `3-SAT ≤_p SUBSET-SUM ≤_p PARTITION ≤_p BIN-PACKING` (`2` vs. `3` Bins) -/

/-- Check whether literal `(v, pos)` appears in 3-clause `c`. -/
def litInClause3 {n : Nat} (v : Fin n) (pos : Bool) (c : Clause3 n) : Bool :=
  decide (c.l1 = ⟨v, pos⟩ ∨ c.l2 = ⟨v, pos⟩ ∨ c.l3 = ⟨v, pos⟩)

/-- Helper: base-10 digit sum of `f : Fin d → Nat` (`∑ i, f i * 10 ^ i.1`). -/
def packBase10 (d : Nat) (f : Fin d → Nat) : Nat :=
  ∑ i : Fin d, f i * 10 ^ i.1

/-- **Carry-Free Base-10 Uniqueness Lemma:**
If two digit vectors `f, g : Fin d → Nat` satisfy `∀ i, f i < 10` and `∀ i, g i < 10`,
then `packBase10 d f = packBase10 d g ↔ ∀ i, f i = g i`! -/
theorem packBase10_eq_iff (d : Nat) (f g : Fin d → Nat)
    (hf : ∀ i, f i < 10) (hg : ∀ i, g i < 10) :
    packBase10 d f = packBase10 d g ↔ ∀ i, f i = g i := by
  constructor
  · intro hEq
    induction d with
    | zero => intro i; exact Fin.elim0 i
    | succ d ih =>
        unfold packBase10 at hEq
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hEq
        have hpow : ∀ i : Fin d, 10 ^ (i.succ : Nat) = 10 * 10 ^ i.1 := fun i => by
          simp [Nat.pow_succ, Nat.mul_comm]
        simp only [Fin.val_zero, pow_zero, Nat.mul_one, hpow] at hEq
        have hfactor : ∀ (h : Fin d → Nat),
            ∑ i : Fin d, h i * (10 * 10 ^ i.1) = 10 * ∑ i : Fin d, h i * 10 ^ i.1 := by
          intro h
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfactor, hfactor] at hEq
        have h0 := (mul_add_eq_iff (hf 0) (hg 0)).mp hEq
        have htail := ih (fun i => f i.succ) (fun i => g i.succ)
          (fun i => hf i.succ) (fun i => hg i.succ) h0.2
        intro i
        refine Fin.cases ?_ ?_ i
        · exact h0.1
        · exact htail
  · intro h; simp only [packBase10, h]

/-- Base-10 weight of the variable-literal item `(v, pos)` in Sipser's `3-SAT → SUBSET-SUM`
reduction: `10 ^ (k + v)` plus `10 ^ j` for each clause `j` containing literal `(v, pos)`. -/
def satSSLitWeight (φ : Formula3SAT) (v : Fin φ.numVars) (pos : Bool) : Nat :=
  10 ^ (φ.clauses.length + v.1) +
    ∑ j : Fin φ.clauses.length,
      if litInClause3 v pos φ.clauses[j.1] then 10 ^ j.1 else 0

/-- **Reduction `3-SAT ≤_p SUBSET-SUM` (`reduce3SATToSubsetSum`):**
Classic Sipser base-10 digit-packing reduction with `2 * n + 2 * k` weights (note: exponential
numerical magnitude `maxVal ≥ 10 ^ (n + k)`, highlighting why `SUBSET-SUM` is only *weakly*
`NP`-complete). -/
def reduce3SATToSubsetSum (φ : Formula3SAT) : SubsetSumInst :=
  let n := φ.numVars
  let k := φ.clauses.length
  let posWs := (List.finRange n).map fun v => satSSLitWeight φ v true
  let negWs := (List.finRange n).map fun v => satSSLitWeight φ v false
  let slack1 := (List.finRange k).map fun j => 10 ^ j.1
  let slack2 := (List.finRange k).map fun j => 10 ^ j.1
  let target :=
    (∑ v : Fin n, 10 ^ (k + v.1)) + (∑ j : Fin k, 3 * 10 ^ j.1)
  ⟨posWs ++ negWs ++ slack1 ++ slack2, target⟩

/-- Exact length of the weight list produced by `reduce3SATToSubsetSum φ`. -/
theorem reduce3SATToSubsetSum_length (φ : Formula3SAT) :
    (reduce3SATToSubsetSum φ).weights.length = 2 * φ.numVars + 2 * φ.clauses.length := by
  simp only [reduce3SATToSubsetSum, List.length_append, List.length_map, List.length_finRange]
  ring

/-- **Exact Correctness of `3-SAT ≤_p SUBSET-SUM` (`reduce3SATToSubsetSum_iff`):**
For every `3-CNF` formula `φ`, `Satisfiable3SAT φ ↔ SubsetSumYes (reduce3SATToSubsetSum φ).weights
(reduce3SATToSubsetSum φ).target`. -/
theorem reduce3SATToSubsetSum_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔
      SubsetSumYes (reduce3SATToSubsetSum φ).weights (reduce3SATToSubsetSum φ).target := by
  set n := φ.numVars
  set k := φ.clauses.length
  let posWs := (List.finRange n).map fun v => satSSLitWeight φ v true
  let negWs := (List.finRange n).map fun v => satSSLitWeight φ v false
  let slack1 := (List.finRange k).map fun j => 10 ^ j.1
  let slack2 := (List.finRange k).map fun j => 10 ^ j.1
  let ws := posWs ++ negWs ++ slack1 ++ slack2
  let T := (∑ v : Fin n, 10 ^ (k + v.1)) + (∑ j : Fin k, 3 * 10 ^ j.1)
  change Satisfiable3SAT φ ↔ SubsetSumYes ws T
  have hwsLen : ws.length = n + n + k + k := by
    simp only [ws, posWs, negWs, slack1, slack2, List.length_append, List.length_map,
      List.length_finRange]
  -- Helper: any `Finset` over `ws.length` decomposes cleanly into 4 boolean masks:
  -- `bPos, bNeg : Fin n → Bool` and `s1, s2 : Fin k → Bool`.
  have hsumMask : ∀ (bPos bNeg : Fin n → Bool) (s1 s2 : Fin k → Bool),
      let sumVal :=
        (∑ v : Fin n, if bPos v then satSSLitWeight φ v true else 0) +
        (∑ v : Fin n, if bNeg v then satSSLitWeight φ v false else 0) +
        (∑ j : Fin k, if s1 j then 10 ^ j.1 else 0) +
        (∑ j : Fin k, if s2 j then 10 ^ j.1 else 0)
      sumVal = packBase10 (k + n) (fun d =>
        if hd : d.1 < k then
          let j : Fin k := ⟨d.1, hd⟩
          (∑ v : Fin n, if bPos v && litInClause3 v true φ.clauses[j.1] then 1 else 0) +
          (∑ v : Fin n, if bNeg v && litInClause3 v false φ.clauses[j.1] then 1 else 0) +
          (if s1 j then 1 else 0) + (if s2 j then 1 else 0)
        else
          let v : Fin n := ⟨d.1 - k, by omega⟩
          (if bPos v then 1 else 0) + (if bNeg v then 1 else 0)) := by
    intro bPos bNeg s1 s2
    dsimp only
    -- Split `packBase10 (k + n)` into low `k` digits and high `n` digits.
    have hsplit : ∀ f : Fin (k + n) → Nat,
        packBase10 (k + n) f =
          (∑ j : Fin k, f ⟨j.1, by omega⟩ * 10 ^ j.1) +
          (∑ v : Fin n, f ⟨k + v.1, by omega⟩ * 10 ^ (k + v.1)) := by
      intro f
      unfold packBase10
      rw [Fin.sum_univ_add]
      rfl
    rw [hsplit]
    have hlow : ∀ j : Fin k,
        ((if hd : j.1 < k then
            let j' : Fin k := ⟨j.1, hd⟩
            (∑ v : Fin n, if bPos v && litInClause3 v true φ.clauses[j'.1] then 1 else 0) +
            (∑ v : Fin n, if bNeg v && litInClause3 v false φ.clauses[j'.1] then 1 else 0) +
            (if s1 j' then 1 else 0) + (if s2 j' then 1 else 0)
          else
            let v : Fin n := ⟨j.1 - k, by omega⟩
            (if bPos v then 1 else 0) + (if bNeg v then 1 else 0)) * 10 ^ j.1) =
        (∑ v : Fin n, if bPos v then (if litInClause3 v true φ.clauses[j.1] then 10 ^ j.1 else 0) else 0) +
        (∑ v : Fin n, if bNeg v then (if litInClause3 v false φ.clauses[j.1] then 10 ^ j.1 else 0) else 0) +
        (if s1 j then 10 ^ j.1 else 0) + (if s2 j then 10 ^ j.1 else 0) := by
      intro j
      simp only [j.2, ↓reduceDIte, Nat.add_mul, Finset.sum_mul]
      congr 1; congr 1; congr 1
      · refine Finset.sum_congr rfl fun v _ => by cases bPos v <;> cases litInClause3 v true φ.clauses[j.1] <;> simp
      · refine Finset.sum_congr rfl fun v _ => by cases bNeg v <;> cases litInClause3 v false φ.clauses[j.1] <;> simp
      · cases s1 j <;> simp
      · cases s2 j <;> simp
    have hhigh : ∀ v : Fin n,
        ((if hd : k + v.1 < k then
            let j' : Fin k := ⟨k + v.1, hd⟩
            (∑ v' : Fin n, if bPos v' && litInClause3 v' true φ.clauses[j'.1] then 1 else 0) +
            (∑ v' : Fin n, if bNeg v' && litInClause3 v' false φ.clauses[j'.1] then 1 else 0) +
            (if s1 j' then 1 else 0) + (if s2 j' then 1 else 0)
          else
            let v' : Fin n := ⟨k + v.1 - k, by have hv : v.1 < n := v.2; omega⟩
            (if bPos v' then 1 else 0) + (if bNeg v' then 1 else 0)) * 10 ^ (k + v.1)) =
        (if bPos v then 10 ^ (k + v.1) else 0) + (if bNeg v then 10 ^ (k + v.1) else 0) := by
      intro v
      have hnot : ¬ (k + v.1 < k) := by omega
      have hvlt : v.1 < n := v.2
      have hsub : (⟨k + v.1 - k, by omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
      simp only [hnot, ↓reduceDIte, hsub, Nat.add_mul]
      cases bPos v <;> cases bNeg v <;> simp
    simp only [hlow, hhigh, Finset.sum_add_distrib]
    have hlitPos : ∑ v : Fin n, (if bPos v then satSSLitWeight φ v true else 0) =
        (∑ v : Fin n, if bPos v then 10 ^ (k + v.1) else 0) +
        (∑ j : Fin k, ∑ v : Fin n,
          if bPos v then (if litInClause3 v true φ.clauses[j.1] then 10 ^ j.1 else 0) else 0) := by
      have h1 : ∀ v : Fin n, (if bPos v then satSSLitWeight φ v true else 0) =
          (if bPos v then 10 ^ (k + v.1) else 0) +
          ∑ j : Fin k, if bPos v then (if litInClause3 v true φ.clauses[j.1] then 10 ^ j.1 else 0) else 0 := by
        intro v
        cases bPos v
        · simp
        · simp only [↓reduceIte]; rfl
      simp only [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    have hlitNeg : ∑ v : Fin n, (if bNeg v then satSSLitWeight φ v false else 0) =
        (∑ v : Fin n, if bNeg v then 10 ^ (k + v.1) else 0) +
        (∑ j : Fin k, ∑ v : Fin n,
          if bNeg v then (if litInClause3 v false φ.clauses[j.1] then 10 ^ j.1 else 0) else 0) := by
      have h1 : ∀ v : Fin n, (if bNeg v then satSSLitWeight φ v false else 0) =
          (if bNeg v then 10 ^ (k + v.1) else 0) +
          ∑ j : Fin k, if bNeg v then (if litInClause3 v false φ.clauses[j.1] then 10 ^ j.1 else 0) else 0 := by
        intro v
        cases bNeg v
        · simp
        · simp only [↓reduceIte]; rfl
      simp only [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    rw [hlitPos, hlitNeg]
    ring
  -- Express `T` in `packBase10 (k + n)`.
  have hTpack : T = packBase10 (k + n) (fun d => if d.1 < k then 3 else 1) := by
    unfold packBase10
    rw [Fin.sum_univ_add]
    have h1 : ∑ j : Fin k, (if (Fin.castAdd n j).1 < k then 3 else 1) * 10 ^ (Fin.castAdd n j).1 =
        ∑ j : Fin k, 3 * 10 ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have h2 : ∑ v : Fin n, (if (Fin.natAdd k v).1 < k then 3 else 1) * 10 ^ (Fin.natAdd k v).1 =
        ∑ v : Fin n, 10 ^ (k + v.1) := by
      refine Finset.sum_congr rfl fun v _ => by
        have hnot : ¬ (k + v.1 < k) := by omega
        simp [hnot]
    rw [h1, h2]
    ring
  -- Helper: relate `SubsetSumYes ws T` to existence of 4 masks `(bPos, bNeg, s1, s2)`.
  have hMasks : SubsetSumYes ws T ↔
      ∃ (bPos bNeg : Fin n → Bool) (s1 s2 : Fin k → Bool),
        (∑ v : Fin n, if bPos v then satSSLitWeight φ v true else 0) +
        (∑ v : Fin n, if bNeg v then satSSLitWeight φ v false else 0) +
        (∑ j : Fin k, if s1 j then 10 ^ j.1 else 0) +
        (∑ j : Fin k, if s2 j then 10 ^ j.1 else 0) = T := by
    have hApp : ∀ (l₁ l₂ : List Nat) (t : Nat),
        SubsetSumYes (l₁ ++ l₂) t ↔
        ∃ t₁ t₂, t₁ + t₂ = t ∧ SubsetSumYes l₁ t₁ ∧ SubsetSumYes l₂ t₂ := by
      intro l₁ l₂ t
      simp only [← subsetSumRec_iff_yes]
      induction l₁ generalizing t with
      | nil =>
          simp only [List.nil_append]
          constructor
          · intro h; exact ⟨0, t, by omega, .nil, h⟩
          · rintro ⟨t₁, t₂, hadd, h1, h2⟩
            cases h1
            have heq : t₂ = t := by omega
            subst heq; exact h2
      | cons a as ih =>
          simp only [List.cons_append]
          constructor
          · intro h
            cases h with
            | skip h' =>
                rcases (ih t).mp h' with ⟨t₁, t₂, hadd, h1, h2⟩
                exact ⟨t₁, t₂, hadd, .skip h1, h2⟩
            | @take _ _ s h' =>
                rcases (ih s).mp h' with ⟨t₁, t₂, hadd, h1, h2⟩
                exact ⟨a + t₁, t₂, by omega, .take h1, h2⟩
          · rintro ⟨t₁, t₂, hadd, h1, h2⟩
            cases h1 with
            | skip h1' => exact .skip ((ih t).mpr ⟨t₁, t₂, hadd, h1', h2⟩)
            | @take _ _ s h1' =>
                have : t = a + (s + t₂) := by omega
                rw [this]
                exact .take ((ih (s + t₂)).mpr ⟨s, t₂, rfl, h1', h2⟩)
    have hMapMask : ∀ {m : Nat} (f : Fin m → Nat) (t : Nat),
        SubsetSumYes ((List.finRange m).map f) t ↔
        ∃ mask : Fin m → Bool, ∑ i : Fin m, (if mask i then f i else 0) = t := by
      intro m f t
      constructor
      · rintro ⟨S, hS⟩
        have hlen : ((List.finRange m).map f).length = m := by simp
        refine ⟨fun i => decide (finCongr hlen.symm i ∈ S), ?_⟩
        rw [← hS]
        have h1 : ∑ i : Fin m, (if decide (finCongr hlen.symm i ∈ S) = true then f i else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => finCongr hlen.symm i ∈ S), f i := by
          simp [Finset.sum_filter]
        rw [h1]
        refine Finset.sum_equiv (finCongr hlen.symm) ?_ fun i _ => ?_
        · intro i; simp
        · simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]; rfl
      · rintro ⟨mask, hm⟩
        have hlen : ((List.finRange m).map f).length = m := by simp
        refine ⟨Finset.univ.filter (fun i : Fin ((List.finRange m).map f).length =>
            mask (finCongr hlen i) = true), ?_⟩
        rw [← hm]
        have h1 : ∑ i : Fin m, (if mask i = true then f i else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => mask i = true), f i := by
          simp [Finset.sum_filter]
        rw [h1]
        refine Finset.sum_equiv (finCongr hlen) ?_ fun i _ => ?_
        · intro i; simp
        · simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]; rfl
    -- Combine the 4 appends cleanly via `hApp` and `hMapMask`.
    simp only [ws, hApp]
    constructor
    · rintro ⟨t123, t4, h1234, ⟨t12, t3, h123, ⟨t1, t2, h12, hP, hN⟩, hS1⟩, hS2⟩
      rcases (hMapMask _ _).mp hP with ⟨bPos, hbP⟩
      rcases (hMapMask _ _).mp hN with ⟨bNeg, hbN⟩
      rcases (hMapMask _ _).mp hS1 with ⟨s1, hs1⟩
      rcases (hMapMask _ _).mp hS2 with ⟨s2, hs2⟩
      exact ⟨bPos, bNeg, s1, s2, by rw [hbP, hbN, hs1, hs2]; omega⟩
    · rintro ⟨bPos, bNeg, s1, s2, hEq⟩
      let t1 := ∑ v : Fin n, if bPos v then satSSLitWeight φ v true else 0
      let t2 := ∑ v : Fin n, if bNeg v then satSSLitWeight φ v false else 0
      let t3 := ∑ j : Fin k, if s1 j then 10 ^ j.1 else 0
      let t4 := ∑ j : Fin k, if s2 j then 10 ^ j.1 else 0
      refine ⟨t1 + t2 + t3, t4, hEq, ⟨t1 + t2, t3, rfl, ⟨t1, t2, rfl, ?_, ?_⟩, ?_⟩, ?_⟩
      · exact (hMapMask _ _).mpr ⟨bPos, rfl⟩
      · exact (hMapMask _ _).mpr ⟨bNeg, rfl⟩
      · exact (hMapMask _ _).mpr ⟨s1, rfl⟩
      · exact (hMapMask _ _).mpr ⟨s2, rfl⟩
  -- Helper: in any clause `c`, at most 3 `(v, pos)` pairs have `litInClause3 v pos c = true`!
  have hClauseCountLe3 : ∀ (c : Clause3 n) (bPos bNeg : Fin n → Bool),
      (∑ v : Fin n, if bPos v && litInClause3 v true c then 1 else 0) +
      (∑ v : Fin n, if bNeg v && litInClause3 v false c then 1 else 0) ≤ 3 := by
    intro c bPos bNeg
    have hle1 : (∑ v : Fin n, if bPos v && litInClause3 v true c then 1 else 0) ≤
        ∑ v : Fin n, if litInClause3 v true c then 1 else 0 :=
      Finset.sum_le_sum fun v _ => by cases bPos v <;> cases litInClause3 v true c <;> simp
    have hle2 : (∑ v : Fin n, if bNeg v && litInClause3 v false c then 1 else 0) ≤
        ∑ v : Fin n, if litInClause3 v false c then 1 else 0 :=
      Finset.sum_le_sum fun v _ => by cases bNeg v <;> cases litInClause3 v false c <;> simp
    -- Every `(v, pos)` with `litInClause3 v pos c = true` belongs to `{c.l1, c.l2, c.l3}`!
    let S : Finset (Lit3 n) := {c.l1, c.l2, c.l3}
    have hScard : S.card ≤ 3 := by
      calc S.card ≤ ({c.l2, c.l3} : Finset (Lit3 n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c.l3} : Finset (Lit3 n)).card + 1 + 1 := by
            have := Finset.card_insert_le c.l2 ({c.l3} : Finset (Lit3 n)); omega
        _ = 3 := by simp
    let SP : Finset (Lit3 n) :=
      (Finset.univ.filter (fun v : Fin n => litInClause3 v true c = true)).image
        (fun v => ⟨v, true⟩)
    let SN : Finset (Lit3 n) :=
      (Finset.univ.filter (fun v : Fin n => litInClause3 v false c = true)).image
        (fun v => ⟨v, false⟩)
    have hDisjPN : Disjoint SP SN := by
      rw [Finset.disjoint_left]
      intro l h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v2, _, hEq⟩
      cases hEq
    have hSub : SP ∪ SN ⊆ S := by
      intro l hl
      rcases Finset.mem_union.mp hl with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v, hv, rfl⟩
        have hlit := (Finset.mem_filter.mp hv).2
        simp only [litInClause3, decide_eq_true_eq] at hlit
        rcases hlit with h | h | h <;> simp [S, ← h]
      · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
        have hlit := (Finset.mem_filter.mp hv).2
        simp only [litInClause3, decide_eq_true_eq] at hlit
        rcases hlit with h | h | h <;> simp [S, ← h]
    have hCardP : SP.card = ∑ v : Fin n, if litInClause3 v true c then 1 else 0 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h),
        Finset.sum_boole, Nat.cast_id]
    have hCardN : SN.card = ∑ v : Fin n, if litInClause3 v false c then 1 else 0 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h),
        Finset.sum_boole, Nat.cast_id]
    have hUnionCard : SP.card + SN.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hDisjPN]
      exact Finset.card_le_card hSub
    omega
  rw [hMasks]
  constructor
  · -- Forward: satisfying assignment `a` yields masks `(bPos, bNeg, s1, s2)` summing to `T`.
    rintro ⟨a, ha⟩
    let bPos : Fin n → Bool := fun v => a v
    let bNeg : Fin n → Bool := fun v => !(a v)
    let cnt (j : Fin k) : Nat :=
      (∑ v : Fin n, if bPos v && litInClause3 v true φ.clauses[j.1] then 1 else 0) +
      (∑ v : Fin n, if bNeg v && litInClause3 v false φ.clauses[j.1] then 1 else 0)
    have hcntRange : ∀ j : Fin k, 1 ≤ cnt j ∧ cnt j ≤ 3 := by
      intro j
      refine ⟨?_, hClauseCountLe3 φ.clauses[j.1] bPos bNeg⟩
      have hcj := (evalClause3_eq_true_iff a φ.clauses[j.1]).mp (ha _ (List.getElem_mem _))
      have hLitPos : ∀ l : Lit3 n, evalLit3 a l = true →
          litInClause3 l.var l.pos φ.clauses[j.1] = true → 1 ≤ cnt j := by
        intro l hsat hmem
        have hval := (evalLit3_eq_true_iff a l).mp hsat
        cases hpos : l.pos
        · rw [hpos] at hval hmem
          have hterm : 1 ≤ ∑ v : Fin n, if bNeg v && litInClause3 v false φ.clauses[j.1] then 1 else 0 := by
            have := Finset.single_le_sum (f := fun v : Fin n =>
              if bNeg v && litInClause3 v false φ.clauses[j.1] then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ l.var)
            simp only [bNeg, hval, Bool.not_false, hmem, Bool.and_self, ↓reduceIte] at this
            exact this
          dsimp only [cnt]; omega
        · rw [hpos] at hval hmem
          have hterm : 1 ≤ ∑ v : Fin n, if bPos v && litInClause3 v true φ.clauses[j.1] then 1 else 0 := by
            have := Finset.single_le_sum (f := fun v : Fin n =>
              if bPos v && litInClause3 v true φ.clauses[j.1] then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ l.var)
            simp only [bPos, hval, hmem, Bool.and_self, ↓reduceIte] at this
            exact this
          dsimp only [cnt]; omega
      rcases hcj with h1 | h2 | h3
      · exact hLitPos _ h1 (by simp only [litInClause3, decide_eq_true_eq]; left; cases (φ.clauses[j.1]).l1; rfl)
      · exact hLitPos _ h2 (by simp only [litInClause3, decide_eq_true_eq]; right; left; cases (φ.clauses[j.1]).l2; rfl)
      · exact hLitPos _ h3 (by
          simp only [litInClause3, decide_eq_true_eq]; right; right; cases (φ.clauses[j.1]).l3; rfl)
    let s1 : Fin k → Bool := fun j => decide (cnt j ≤ 2)
    let s2 : Fin k → Bool := fun j => decide (cnt j ≤ 1)
    refine ⟨bPos, bNeg, s1, s2, ?_⟩
    rw [hsumMask, hTpack]
    refine congrArg (packBase10 (k + n)) (funext fun d => ?_)
    by_cases hd : d.1 < k
    · simp only [hd, ↓reduceDIte, ↓reduceIte]
      have hcr := hcntRange ⟨d.1, hd⟩
      change cnt ⟨d.1, hd⟩ + (if s1 ⟨d.1, hd⟩ then 1 else 0) + (if s2 ⟨d.1, hd⟩ then 1 else 0) = 3
      simp only [s1, s2, decide_eq_true_eq]
      split_ifs <;> omega
    · simp only [hd, ↓reduceDIte, ↓reduceIte]
      dsimp only [bPos, bNeg]
      have hbool : ∀ b : Bool, (if b = true then 1 else 0) + (if (!b) = true then 1 else 0) = 1 := by
        intro b; cases b <;> rfl
      exact hbool (a ⟨d.1 - k, by omega⟩)
  · -- Backward: any masks `(bPos, bNeg, s1, s2)` summing to `T` extract a satisfying `a`.
    rintro ⟨bPos, bNeg, s1, s2, hEq⟩
    rw [hsumMask, hTpack] at hEq
    have hlt10 : ∀ d : Fin (k + n),
        (if hd : d.1 < k then
          let j : Fin k := ⟨d.1, hd⟩
          (∑ v : Fin n, if bPos v && litInClause3 v true φ.clauses[j.1] then 1 else 0) +
          (∑ v : Fin n, if bNeg v && litInClause3 v false φ.clauses[j.1] then 1 else 0) +
          (if s1 j then 1 else 0) + (if s2 j then 1 else 0)
        else
          let v : Fin n := ⟨d.1 - k, by omega⟩
          (if bPos v then 1 else 0) + (if bNeg v then 1 else 0)) < 10 := by
      intro d
      by_cases hd : d.1 < k
      · simp only [hd, ↓reduceDIte]
        have h3 := hClauseCountLe3 φ.clauses[d.1] bPos bNeg
        split_ifs <;> omega
      · simp only [hd, ↓reduceDIte]
        split_ifs <;> omega
    have hTlt10 : ∀ d : Fin (k + n), (if d.1 < k then 3 else 1) < 10 := fun d => by
      split_ifs <;> omega
    have hDig := (packBase10_eq_iff (k + n) _ _ hlt10 hTlt10).mp hEq
    -- High digits force `bNeg v = !(bPos v)` for every variable `v : Fin n`.
    have hComp : ∀ v : Fin n, bNeg v = !(bPos v) := by
      intro v
      have hvlt : v.1 < n := v.2
      have hv := hDig ⟨k + v.1, by omega⟩
      have hnot : ¬ (k + v.1 < k) := by omega
      have hsub : (⟨k + v.1 - k, by omega⟩ : Fin n) = v := Fin.ext (by dsimp only; omega)
      simp only [hnot, ↓reduceDIte, ↓reduceIte, hsub] at hv
      cases hp : bPos v <;> cases hn : bNeg v <;> simp [hp, hn] at hv ⊢
    -- Low digits force at least one satisfied literal in every clause `j : Fin k`.
    refine ⟨bPos, fun c hc => ?_⟩
    rcases List.getElem_of_mem hc with ⟨jIdx, hjLt, rfl⟩
    have hjLt' : jIdx < k := hjLt
    have hj := hDig ⟨jIdx, by omega⟩
    simp only [hjLt', ↓reduceDIte, ↓reduceIte] at hj
    have hPos : 0 <
        (∑ v : Fin n, if bPos v && litInClause3 v true φ.clauses[jIdx] then 1 else 0) +
        (∑ v : Fin n, if bNeg v && litInClause3 v false φ.clauses[jIdx] then 1 else 0) := by
      have hs1 : (if s1 ⟨jIdx, hjLt'⟩ = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hs2 : (if s2 ⟨jIdx, hjLt'⟩ = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    have hOr : (0 < ∑ v : Fin n, if bPos v && litInClause3 v true φ.clauses[jIdx] then 1 else 0) ∨
        (0 < ∑ v : Fin n, if bNeg v && litInClause3 v false φ.clauses[jIdx] then 1 else 0) := by
      omega
    rw [evalClause3_eq_true_iff]
    rcases hOr with hP | hN
    · have hex : ∃ v : Fin n, bPos v = true ∧ litInClause3 v true φ.clauses[jIdx] = true := by
        by_contra hno
        push Not at hno
        have hzero : ∑ v : Fin n, (if bPos v && litInClause3 v true φ.clauses[jIdx] then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          cases hb : bPos v
          · simp
          · have := hno v hb; simp [this]
        omega
      rcases hex with ⟨v, hv, hlit⟩
      simp only [litInClause3, decide_eq_true_eq] at hlit
      rcases hlit with h | h | h
      · exact Or.inl (by rw [h, evalLit3_eq_true_iff]; exact hv)
      · exact Or.inr (Or.inl (by rw [h, evalLit3_eq_true_iff]; exact hv))
      · exact Or.inr (Or.inr (by rw [h, evalLit3_eq_true_iff]; exact hv))
    · have hex : ∃ v : Fin n, bNeg v = true ∧ litInClause3 v false φ.clauses[jIdx] = true := by
        by_contra hno
        push Not at hno
        have hzero : ∑ v : Fin n, (if bNeg v && litInClause3 v false φ.clauses[jIdx] then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          cases hb : bNeg v
          · simp
          · have := hno v hb; simp [this]
        omega
      rcases hex with ⟨v, hv, hlit⟩
      have hbPos : bPos v = false := by
        have := hComp v; rw [hv] at this; cases h : bPos v <;> simp [h] at this ⊢
      simp only [litInClause3, decide_eq_true_eq] at hlit
      rcases hlit with h | h | h
      · exact Or.inl (by rw [h, evalLit3_eq_true_iff]; exact hbPos)
      · exact Or.inr (Or.inl (by rw [h, evalLit3_eq_true_iff]; exact hbPos))
      · exact Or.inr (Or.inr (by rw [h, evalLit3_eq_true_iff]; exact hbPos))

/-- **Reduction `SUBSET-SUM ≤_p PARTITION` (`reduceSubsetSumToPartition`):**
Appends `[2 * S - T, S + T]` when `T ≤ S = ws.sum` (total sum `4 * S`, half `2 * S`),
or returns `[1]` (odd sum, impossible) when `T > S`. -/
def reduceSubsetSumToPartition (inst : SubsetSumInst) : List Nat :=
  let S := inst.weights.sum
  if inst.target ≤ S then
    inst.weights ++ [2 * S - inst.target, S + inst.target]
  else
    [1]

/-- **Exact Correctness of `SUBSET-SUM ≤_p PARTITION` (`reduceSubsetSumToPartition_iff`):**
For every `SubsetSumInst`, `SubsetSumYes inst.weights inst.target ↔
PartitionYes (reduceSubsetSumToPartition inst)`. -/
theorem reduceSubsetSumToPartition_iff (inst : SubsetSumInst) :
    SubsetSumYes inst.weights inst.target ↔
      PartitionYes (reduceSubsetSumToPartition inst) := by
  set ws := inst.weights
  set T := inst.target
  set S := ws.sum
  have hSubLeSum : ∀ U : Finset (Fin ws.length), ∑ i ∈ U, ws[i.1] ≤ S := fun U => by
    calc ∑ i ∈ U, ws[i.1] ≤ ∑ i : Fin ws.length, ws[i.1] :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = S := (list_sum_eq_fin_sum ws).symm
  by_cases hTle : T ≤ S
  · have hTle' : inst.target ≤ inst.weights.sum := hTle
    have hred : reduceSubsetSumToPartition inst = ws ++ [2 * S - T, S + T] := by
      dsimp only [reduceSubsetSumToPartition]
      split_ifs
      rfl
    rw [hred]
    set ws' := ws ++ [2 * S - T, S + T]
    have hsum' : ws'.sum = 4 * S := by
      simp only [ws', List.sum_append, List.sum_cons, List.sum_nil]; omega
    -- Use `SubsetSumRec` to split `ws ++ [a, b]` cleanly!
    have hPartIff : PartitionYes ws' ↔ SubsetSumRec ws' (2 * S) := by
      rw [subsetSumRec_iff_yes]
      constructor
      · rintro ⟨U, hU⟩; exact ⟨U, by omega⟩
      · rintro ⟨U, hU⟩; exact ⟨U, by omega⟩
    rw [hPartIff, ← subsetSumRec_iff_yes]
    have hApp2 : ∀ t : Nat,
        SubsetSumRec (ws ++ [2 * S - T, S + T]) t ↔
        SubsetSumRec ws t ∨
        (2 * S - T ≤ t ∧ SubsetSumRec ws (t - (2 * S - T))) ∨
        (S + T ≤ t ∧ SubsetSumRec ws (t - (S + T))) ∨
        (2 * S - T + (S + T) ≤ t ∧ SubsetSumRec ws (t - (2 * S - T + (S + T)))) := by
      intro t
      have h1 : ws ++ [2 * S - T, S + T] = (ws ++ [2 * S - T]) ++ [S + T] := by simp
      rw [h1, subsetSumRec_append_singleton, subsetSumRec_append_singleton,
        subsetSumRec_append_singleton]
      constructor
      · rintro ((h | ⟨ha, h⟩) | ⟨hb, h | ⟨ha, h⟩⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨ha, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hb, h⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
          have : t - (S + T) - (2 * S - T) = t - (2 * S - T + (S + T)) := by omega
          rwa [← this]
      · rintro (h | ⟨ha, h⟩ | ⟨hb, h⟩ | ⟨hab, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨ha, h⟩)
        · exact Or.inr ⟨hb, Or.inl h⟩
        · refine Or.inr ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
          have : t - (S + T) - (2 * S - T) = t - (2 * S - T + (S + T)) := by omega
          rwa [this]
    rw [hApp2 (2 * S)]
    constructor
    · intro h
      refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      have : 2 * S - (2 * S - T) = T := by omega
      rwa [this]
    · rintro (h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hab, h⟩)
      · -- `SubsetSumRec ws (2 * S)` forces `S = 0`, so `T = 0`!
        rcases (subsetSumRec_iff_yes ws (2 * S)).mp h with ⟨U, hU⟩
        simp only [Fin.getElem_fin] at hU
        have hle := hSubLeSum U
        have hS0 : S = 0 := by omega
        have hT0 : T = 0 := by omega
        rw [hT0]
        rw [subsetSumRec_iff_yes]; exact ⟨∅, by simp⟩
      · have : 2 * S - (2 * S - T) = T := by omega
        rwa [this] at h
      · -- Complement of a subset summing to `S - T` sums to `T`!
        have hsub : 2 * S - (S + T) = S - T := by omega
        rw [hsub] at h
        rcases (subsetSumRec_iff_yes ws (S - T)).mp h with ⟨U, hU⟩
        simp only [Fin.getElem_fin] at hU
        rw [subsetSumRec_iff_yes]
        refine ⟨Finset.univ \ U, ?_⟩
        simp only [Fin.getElem_fin]
        have hpart := Finset.sum_sdiff (f := fun i : Fin ws.length => ws[i.1]) (Finset.subset_univ U)
        have huniv : ∑ i : Fin ws.length, ws[i.1] = S := (list_sum_eq_fin_sum ws).symm
        omega
      · have hS0 : S = 0 := by omega
        have hT0 : T = 0 := by omega
        rw [hT0, subsetSumRec_iff_yes]; exact ⟨∅, by simp⟩
  · have hTle' : ¬ (inst.target ≤ inst.weights.sum) := hTle
    have hred : reduceSubsetSumToPartition inst = [1] := by
      dsimp only [reduceSubsetSumToPartition]
      split_ifs
      rfl
    rw [hred]
    constructor
    · rintro ⟨U, hU⟩
      simp only [Fin.getElem_fin] at hU
      have := hSubLeSum U
      omega
    · rintro ⟨U, hU⟩
      change 2 * ∑ i ∈ U, ([1] : List Nat)[i.1] = 1 at hU
      omega

/-- Reduction `PARTITION ≤_p BIN-PACKING` (`2` vs. `3` bins!):
when `ws` has positive even sum `2 * H` and every item `≤ H`, pack `ws` into bins of capacity `H`. -/
def reducePartitionToBinPack2 (ws : List Nat) : BinPackInst :=
  if h : 0 < ws.sum / 2 ∧ ws.sum % 2 = 0 ∧ (∀ a ∈ ws, a ≤ ws.sum / 2) then
    ⟨ws, ws.sum / 2, h.1, h.2.2⟩
  else if h0 : ws.sum = 0 then
    -- All weights are 0 -> trivially 2-partitionable (`optVal = 0 ≤ 2`).
    ⟨[], 1, Nat.one_pos, fun _ h => by cases h⟩
  else
    -- Odd sum or item > half-sum -> NOT partitionable; return a 3-bin NO-instance `[2, 2, 2]`, cap `2`!
    ⟨[2, 2, 2], 2, by decide, fun a ha => by simp at ha; omega⟩

/-- **Exact `2` vs. `3` Bin Gap for `PARTITION ≤_p BIN-PACKING` (`partition_to_binPack_2_vs_3`):**
For EVERY list `ws : List Nat`:
1. `PartitionYes ws ↔ binPackOptVal (reducePartitionToBinPack2 ws) ≤ 2`,
2. `¬ PartitionYes ws → 3 ≤ binPackOptVal (reducePartitionToBinPack2 ws)`! -/
theorem partition_to_binPack_2_vs_3 (ws : List Nat) :
    (PartitionYes ws ↔ binPackOptVal (reducePartitionToBinPack2 ws) ≤ 2) ∧
    (¬ PartitionYes ws → 3 ≤ binPackOptVal (reducePartitionToBinPack2 ws)) := by
  suffices h : PartitionYes ws ↔ binPackOptVal (reducePartitionToBinPack2 ws) ≤ 2 by
    refine ⟨h, fun hno => ?_⟩
    have hnot : ¬ binPackOptVal (reducePartitionToBinPack2 ws) ≤ 2 := fun hle => hno (h.mpr hle)
    omega
  rw [binPackOptVal_le_iff_feasible]
  classical
  by_cases hcond : 0 < ws.sum / 2 ∧ ws.sum % 2 = 0 ∧ (∀ a ∈ ws, a ≤ ws.sum / 2)
  · have hred : reducePartitionToBinPack2 ws = ⟨ws, ws.sum / 2, hcond.1, hcond.2.2⟩ := by
      unfold reducePartitionToBinPack2; split_ifs; rfl
    rw [hred]
    set H := ws.sum / 2
    have h2H : 2 * H = ws.sum := by dsimp only [H]; omega
    constructor
    · rintro ⟨S, hS⟩
      simp only [Fin.getElem_fin] at hS
      have hS_eq : ∑ i ∈ S, ws[i.1] = H := by omega
      have hC_eq : ∑ i ∈ Finset.univ \ S, ws[i.1] = H := by
        have hpart := Finset.sum_sdiff (f := fun i : Fin ws.length => ws[i.1]) (Finset.subset_univ S)
        have huniv : ∑ i : Fin ws.length, ws[i.1] = ws.sum := (list_sum_eq_fin_sum ws).symm
        omega
      refine ⟨fun i => if i ∈ S then (0 : Fin 2) else (1 : Fin 2), fun b => ?_⟩
      fin_cases b
      · have hfilt : Finset.univ.filter (fun i : Fin ws.length =>
            (if i ∈ S then (0 : Fin 2) else 1) = (0 : Fin 2)) = S := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ S <;> simp [hi]
        change ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length =>
            (if i ∈ S then (0 : Fin 2) else 1) = (0 : Fin 2)), ws[i.1] ≤ H
        rw [hfilt, hS_eq]
      · have hfilt : Finset.univ.filter (fun i : Fin ws.length =>
            (if i ∈ S then (0 : Fin 2) else 1) = (1 : Fin 2)) = Finset.univ \ S := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          by_cases hi : i ∈ S <;> simp [hi]
        change ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length =>
            (if i ∈ S then (0 : Fin 2) else 1) = (1 : Fin 2)), ws[i.1] ≤ H
        rw [hfilt, hC_eq]
    · rintro ⟨assign, hbin⟩
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => assign i = (0 : Fin 2)),
          ws[i.1] ≤ H := hbin 0
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin ws.length => assign i = (1 : Fin 2)),
          ws[i.1] ≤ H := hbin 1
      let S0 := Finset.univ.filter (fun i : Fin ws.length => assign i = (0 : Fin 2))
      let S1 := Finset.univ.filter (fun i : Fin ws.length => assign i = (1 : Fin 2))
      have htot : (∑ i ∈ S0, ws[i.1]) + (∑ i ∈ S1, ws[i.1]) = ws.sum := by
        rw [list_sum_eq_fin_sum ws]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin ws.length)))
          (t := (Finset.univ : Finset (Fin 2)))
          (g := assign) (f := fun i : Fin ws.length => ws[i.1]) (fun _ _ => Finset.mem_univ _)
        rw [← hfib, Fin.sum_univ_two]
      refine ⟨S0, ?_⟩
      simp only [Fin.getElem_fin]
      dsimp only [S0, S1] at htot ⊢
      omega
  · by_cases h0 : ws.sum = 0
    · have hred : reducePartitionToBinPack2 ws = ⟨[], 1, Nat.one_pos, fun _ h => by cases h⟩ := by
        unfold reducePartitionToBinPack2; split_ifs; rfl
      rw [hred]
      constructor
      · intro _; exact binPackFeasible_mono (binPackFeasible_self _) (by decide)
      · intro _; exact ⟨∅, by simp [h0]⟩
    · let no3 : BinPackInst :=
        ⟨[2, 2, 2], 2, by decide, fun a ha => by simp at ha; omega⟩
      have hred : reducePartitionToBinPack2 ws = no3 := by
        unfold reducePartitionToBinPack2; split_ifs; rfl
      rw [hred]
      have hno2 : ¬ BinPackFeasible no3 2 := by
        intro h
        have htot := binPack_total_le_bins_mul_cap h
        norm_num [no3] at htot
      have hnoPart : ¬ PartitionYes ws := by
        rintro ⟨S, hS⟩
        simp only [Fin.getElem_fin] at hS
        have heven : ws.sum % 2 = 0 := by omega
        have hpos : 0 < ws.sum / 2 := by omega
        have hfit : ∀ a ∈ ws, a ≤ ws.sum / 2 := by
          intro a ha
          rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
          by_cases hmem : (⟨i, hi⟩ : Fin ws.length) ∈ S
          · have hle : ws[i] ≤ ∑ j ∈ S, ws[j.1] :=
              Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.1])
                (fun _ _ => Nat.zero_le _) hmem
            omega
          · have hpart := Finset.sum_sdiff (f := fun j : Fin ws.length => ws[j.1]) (Finset.subset_univ S)
            have huniv : ∑ j : Fin ws.length, ws[j.1] = ws.sum := (list_sum_eq_fin_sum ws).symm
            have hle : ws[i] ≤ ∑ j ∈ Finset.univ \ S, ws[j.1] :=
              Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.1])
                (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩)
            omega
        exact hcond ⟨hpos, heven, hfit⟩
      exact ⟨fun h => absurd h hnoPart, fun h => absurd h hno2⟩

/-- A polynomial-time `(< 3/2)`-approximation algorithm for `BIN-PACKING`:
computes `A x` in polynomial time with `optVal x ≤ A x` and `2 * A x < 3 * optVal x`
(for all instances with `0 < optVal x`, and `A x = 0` when `optVal x = 0`). -/
structure HasSubThreeHalvesBinPackApprox (M : CompModel) where
  -- Approximation algorithm returning a valid bin count.
  algo : BinPackInst → Nat
  -- Polynomial runtime bound.
  timeBound : Poly
  -- Computability of `algo` in `timeBound (bitLen x)`.
  computes : M.Computes algo (fun x => timeBound.eval (binPackOpt.bitLen x))
  -- Lower bound: `algo x` never undercounts `optVal x`.
  ge_opt : ∀ x, binPackOptVal x ≤ algo x
  -- Strict `< 3/2` approximation guarantee (`2 * algo x < 3 * optVal x` when `optVal x > 0`,
  -- and exact `0` when `optVal x = 0`).
  lt_three_halves : ∀ x,
    (binPackOptVal x = 0 → algo x = 0) ∧
    (0 < binPackOptVal x → 2 * algo x < 3 * binPackOptVal x)

/-- **Strict `(< 3/2)`-Inapproximability of `BIN-PACKING` (`binPack_no_sub_three_halves_approx`):**
Any polynomial-time `(< 3/2)`-approximation algorithm for `BIN-PACKING` decides `PARTITION`
(and hence `3-SAT`, via `3-SAT ≤_p SUBSET-SUM ≤_p PARTITION ≤_p BIN-PACKING`) in polynomial
time, collapsing **`P = NP`** (`PEqNP M`)! -/
theorem binPack_no_sub_three_halves_approx_unless_p_eq_np {M : CompModel} {pR : Poly}
    (hComp : M.Computes
      (fun φ : Formula3SAT => reducePartitionToBinPack2
        (reduceSubsetSumToPartition (reduce3SATToSubsetSum φ)))
      (fun φ => pR.eval (threeSATProblem.bitLen φ)))
    (hConst2 : M.Computes (fun _ : Formula3SAT => (2 : Nat)) (fun _ => 1))
    (hApprox : HasSubThreeHalvesBinPackApprox M) :
    PEqNP M := by
  let f : Formula3SAT → BinPackInst :=
    fun φ => reducePartitionToBinPack2 (reduceSubsetSumToPartition (reduce3SATToSubsetSum φ))
  have hiff : ∀ φ : Formula3SAT, Satisfiable3SAT φ ↔ hApprox.algo (f φ) ≤ 2 := by
    intro φ
    have h1 := reduce3SATToSubsetSum_iff φ
    have h2 := reduceSubsetSumToPartition_iff (reduce3SATToSubsetSum φ)
    have h3 := (partition_to_binPack_2_vs_3
      (reduceSubsetSumToPartition (reduce3SATToSubsetSum φ))).1
    have hopt : Satisfiable3SAT φ ↔ binPackOptVal (f φ) ≤ 2 := h1.trans (h2.trans h3)
    rw [hopt]
    have hge := hApprox.ge_opt (f φ)
    have hlt := hApprox.lt_three_halves (f φ)
    constructor
    · intro hle2
      by_cases h0 : binPackOptVal (f φ) = 0
      · have := hlt.1 h0; omega
      · have := hlt.2 (Nat.pos_of_ne_zero h0); omega
    · intro hAle2
      omega
  have hlen : ∀ φ : Formula3SAT, binPackOpt.bitLen (f φ) ≤ (⟨4, 1⟩ : Poly).eval (threeSATProblem.bitLen φ) := by
    intro φ
    have hlenSS := reduce3SATToSubsetSum_length φ
    have hlenP : (reduceSubsetSumToPartition (reduce3SATToSubsetSum φ)).length ≤
        2 * φ.numVars + 2 * φ.clauses.length + 2 := by
      dsimp only [reduceSubsetSumToPartition]
      split_ifs
      · simp only [List.length_append, List.length_cons, List.length_nil, hlenSS]; omega
      · simp
    have hlenBP : (f φ).items.length ≤ (reduceSubsetSumToPartition (reduce3SATToSubsetSum φ)).length + 3 := by
      set p := reduceSubsetSumToPartition (reduce3SATToSubsetSum φ)
      change (reducePartitionToBinPack2 p).items.length ≤ p.length + 3
      dsimp only [reducePartitionToBinPack2]
      split_ifs <;> simp
    simp only [binPackOpt, Poly.eval, threeSATProblem, Formula3SAT.size, pow_one]
    omega
  have hCompAlgo : M.Computes (fun φ => hApprox.algo (f φ))
      (fun φ => pR.eval (threeSATProblem.bitLen φ) +
        hApprox.timeBound.eval (binPackOpt.bitLen (f φ))) :=
    M.computes_comp hComp hApprox.computes
  have hDec : M.Decides (fun φ => hApprox.algo (f φ) ≤ 2)
      (fun φ => (pR.eval (threeSATProblem.bitLen φ) +
        hApprox.timeBound.eval (binPackOpt.bitLen (f φ))) + 1 + 1) :=
    M.decides_le hCompAlgo hConst2
  have hDecSAT : M.Decides threeSATProblem.Yes
      (fun φ => (pR.eval (threeSATProblem.bitLen φ) +
        hApprox.timeBound.eval (binPackOpt.bitLen (f φ))) + 1 + 1) := by
    have hEq : threeSATProblem.Yes = (fun φ => hApprox.algo (f φ) ≤ 2) :=
      funext fun φ => propext (hiff φ)
    rwa [hEq]
  let pTot : Poly := (pR.add (hApprox.timeBound.comp ⟨4, 1⟩)).add (Poly.const 2)
  refine ⟨pTot, M.decides_mono hDecSAT fun φ => ?_⟩
  have h1 : hApprox.timeBound.eval (binPackOpt.bitLen (f φ)) ≤
      (hApprox.timeBound.comp ⟨4, 1⟩).eval (threeSATProblem.bitLen φ) :=
    Nat.le_trans (hApprox.timeBound.eval_mono (hlen φ))
      (hApprox.timeBound.comp_le_eval ⟨4, 1⟩ (threeSATProblem.bitLen φ))
  have h2 := Poly.add_le_eval pR (hApprox.timeBound.comp ⟨4, 1⟩) (threeSATProblem.bitLen φ)
  have h3 := Poly.add_le_eval (pR.add (hApprox.timeBound.comp ⟨4, 1⟩)) (Poly.const 2)
    (threeSATProblem.bitLen φ)
  simp only [Poly.eval_const] at h3
  dsimp only [pTot]
  omega

/-! ## Section 5: Flagship Theorem 3 — Weak vs. Strong `NP` Dichotomy & Concrete Witnesses -/

/-- **Flagship Theorem 3 (`gj78_weak_vs_strong_np_dichotomy`):**
Sharp dichotomy between **weakly `NP`-complete** problems (`SUBSET-SUM`, `PARTITION`) and
**strongly `NP`-complete** problems (`3-PARTITION`, `N3DM`, `BIN-PACKING`):
1. `SUBSET-SUM` and `PARTITION` are `3-SAT`-hard (`reduce3SATToSubsetSum_iff`,
   `reduceSubsetSumToPartition_iff`), YET both admit constructive exact pseudo-polynomial
   dynamic-programming deciders (`subsetSumDP`, `partitionDP`) with `O(n · B)` and
   `O(n² · maxVal)` step bounds!
2. `3-PARTITION`, `N3DM`, and `BIN-PACKING` admit polynomial-magnitude `3-SAT` reductions,
   so under `¬ PEqNP M`, NONE of them admits a pseudo-polynomial algorithm, and
   `BIN-PACKING` admits NEITHER an `FPTAS` NOR a polynomial-time `(< 3/2)`-approximation! -/
theorem gj78_weak_vs_strong_np_dichotomy (M : CompModel) (hSep : ¬ PEqNP M)
    {p3P pN3 pBP pR : Poly} {qP : BivarPoly}
    (hComp3P : M.Computes reduce3SATTo3Part (fun φ => p3P.eval (threeSATProblem.bitLen φ)))
    (hCompN3 : M.Computes reduce3SATToN3DM (fun φ => pN3.eval (threeSATProblem.bitLen φ)))
    (hCompBP : M.Computes reduce3SATToBinPack (fun φ => pBP.eval (threeSATProblem.bitLen φ)))
    (hParamBP : M.Computes
      (fun x : BinPackInst => binPackOpt_polyBounded.bound.eval (binPackOpt.bitLen x)
        (binPackOpt.maxVal x) + 1)
      (fun x => qP.eval (binPackOpt.bitLen x) (binPackOpt.maxVal x)))
    (hCompR : M.Computes
      (fun φ : Formula3SAT => reducePartitionToBinPack2
        (reduceSubsetSumToPartition (reduce3SATToSubsetSum φ)))
      (fun φ => pR.eval (threeSATProblem.bitLen φ)))
    (hConst2 : M.Computes (fun _ : Formula3SAT => (2 : Nat)) (fun _ => 1)) :
    -- (1) Weak NP-completeness of SUBSET-SUM & PARTITION: 3-SAT-hard YET exact O(n·B) DP
    ((∀ φ, Satisfiable3SAT φ ↔
        SubsetSumYes (reduce3SATToSubsetSum φ).weights (reduce3SATToSubsetSum φ).target) ∧
     (∀ ws T, subsetSumDP ws T = true ↔ SubsetSumYes ws T) ∧
     (∀ ws T, subsetSumDPSteps ws T = (ws.length + 1) * (T + 1)) ∧
     (∀ ws, partitionDP ws = true ↔ PartitionYes ws) ∧
     (∀ ws, partitionDPSteps ws ≤ (⟨2, 2, 1⟩ : BivarPoly).eval ws.length (listMax ws))) ∧
    -- (2) Strong NP-completeness barrier: no pseudo-poly for 3-PARTITION, N3DM, BIN-PACKING
    (¬ IsPseudoPoly M threePartProblem ∧
     ¬ IsPseudoPoly M n3dmProblem ∧
     ¬ IsPseudoPoly M binPackOpt.thresholdProblem) ∧
    -- (3) Optimization barrier: no FPTAS and no (< 3/2)-approximation for BIN-PACKING
    ((HasFPTAS M binPackOpt → False) ∧
     (HasSubThreeHalvesBinPackApprox M → False)) := by
  have hStrongBP : IsStronglyNPHard M threeSATProblem binPackOpt.thresholdProblem := by
    let r : PolyReduces M threeSATProblem binPackOpt.thresholdProblem :=
      { map := reduce3SATToBinPack
        timeBound := pBP
        sizeBound := ⟨100, 4⟩
        computes := hCompBP
        len_le := fun φ => (reduce3SATToBinPack_spec φ).2.1
        iff_yes := fun φ => (reduce3SATToBinPack_spec φ).1 }
    exact isStronglyNPHard_of_polyVal_reduction r ⟨161 * 20 ^ 4, 4⟩
      (fun φ => (reduce3SATToBinPack_spec φ).2.2)
  exact
    ⟨⟨reduce3SATToSubsetSum_iff, subsetSumDP_iff, fun ws T => (subsetSumDP_steps_le ws T).1,
      partitionDP_iff, partitionDP_steps_le⟩,
     ⟨no_pseudopoly_of_strong_np_hard hSep (threePart_isStronglyNPHard hComp3P),
      no_pseudopoly_of_strong_np_hard hSep (n3dm_isStronglyNPHard hCompN3),
      no_pseudopoly_of_strong_np_hard hSep hStrongBP⟩,
     ⟨fun hF => hSep (binPack_no_fptas_unless_p_eq_np hCompBP hParamBP hF),
      fun hA => hSep (binPack_no_sub_three_halves_approx_unless_p_eq_np hCompR hConst2 hA)⟩⟩

/-! ## Section 6: Concrete Kernel-Checked Witnesses (Zero `native_decide`) -/

/-- Concrete `m = 2` YES-instance of `3-PARTITION`: `[4, 5, 6, 4, 5, 6]` with `B = 15`. -/
def witnessThreePartYes : ThreePartInst where
  m := 2
  weights := [4, 5, 6, 4, 5, 6]
  B := 15
  hlen := rfl

/-- Kernel-checked proof that `witnessThreePartYes` (`[4, 5, 6, 4, 5, 6]`, `B = 15`) is
both well-formed (`15/4 < a_i < 15/2`, sum `30 = 2 * 15`) and a **YES**-instance! -/
theorem witness_3part_m2_yes :
    ThreePartWellFormed witnessThreePartYes ∧ ThreePartYes witnessThreePartYes := by
  refine ⟨⟨fun a ha => ?_, rfl⟩, ?_⟩
  · simp only [witnessThreePartYes, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · refine ⟨fun i => if i.1 < 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩, fun b => ?_⟩
    fin_cases b <;> decide

/-- Kernel-checked proof that `canonicalNoThreePart` (`[4, 4, 4, 6, 6, 6]`, `B = 15`) is
well-formed (`15/4 < a_i < 15/2`, sum `30 = 2 * 15`) yet a **NO**-instance! -/
theorem witness_3part_m2_no :
    ThreePartWellFormed canonicalNoThreePart ∧ ¬ ThreePartYes canonicalNoThreePart :=
  ⟨canonicalNoThreePart_wellFormed, canonicalNoThreePart_not_yes⟩

/-- Kernel-checked `subsetSumDP` and `partitionDP` YES/NO execution traces (zero `native_decide`). -/
theorem witness_dp_traces :
    (subsetSumDP [3, 5, 7, 11] 15 = true ∧ SubsetSumYes [3, 5, 7, 11] 15) ∧
    (subsetSumDP [4, 4, 6, 6] 15 = false ∧ ¬ SubsetSumYes [4, 4, 6, 6] 15) ∧
    (partitionDP [3, 5, 8] = true ∧ PartitionYes [3, 5, 8]) ∧
    (partitionDP [3, 5, 9] = false ∧ ¬ PartitionYes [3, 5, 9]) := by
  have h1 : subsetSumDP [3, 5, 7, 11] 15 = true := by decide
  have h2 : subsetSumDP [4, 4, 6, 6] 15 = false := by decide
  have h3 : partitionDP [3, 5, 8] = true := by decide
  have h4 : partitionDP [3, 5, 9] = false := by decide
  exact
    ⟨⟨h1, (subsetSumDP_iff _ _).mp h1⟩,
     ⟨h2, fun hy => by have := (subsetSumDP_iff _ _).mpr hy; rw [h2] at this; cases this⟩,
     ⟨h3, (partitionDP_iff _).mp h3⟩,
     ⟨h4, fun hy => by have := (partitionDP_iff _).mpr hy; rw [h4] at this; cases this⟩⟩

/-- Concrete 1-variable, 1-clause satisfiable `3-SAT` formula `(x₀ ∨ x₀ ∨ x₀)`. -/
def sampleFormulaYes : Formula3SAT where
  numVars := 1
  clauses := [⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩]

/-- Concrete 1-variable, 2-clause unsatisfiable `3-SAT` formula
`(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)`. -/
def sampleFormulaNo : Formula3SAT where
  numVars := 1
  clauses := [⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩, ⟨⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩⟩]

/-- **Kernel-Checked End-to-End Reduction Chain Trace (`witness_reduction_chain_trace`):**
Traces both `sampleFormulaYes` (SAT) and `sampleFormulaNo` (UNSAT) across the complete chain
`3-SAT → 3DM → N3DM → 3-PARTITION`, verifying exact truth preservation, `ThreePartWellFormed`,
and concrete output cardinalities (zero `native_decide`). -/
theorem witness_reduction_chain_trace :
    (Satisfiable3SAT sampleFormulaYes ∧
     ThreeDMYes (reduce3SATTo3DM sampleFormulaYes) ∧
     N3DMYes (reduce3SATToN3DM sampleFormulaYes) ∧
     ThreePartYes (reduce3SATTo3Part sampleFormulaYes) ∧
     ThreePartWellFormed (reduce3SATTo3Part sampleFormulaYes) ∧
     (reduce3SATTo3DM sampleFormulaYes).m = 2 ∧
     (reduce3SATTo3DM sampleFormulaYes).triples.length = 5) ∧
    (¬ Satisfiable3SAT sampleFormulaNo ∧
     ¬ ThreeDMYes (reduce3SATTo3DM sampleFormulaNo) ∧
     ¬ N3DMYes (reduce3SATToN3DM sampleFormulaNo) ∧
     ¬ ThreePartYes (reduce3SATTo3Part sampleFormulaNo) ∧
     ThreePartWellFormed (reduce3SATTo3Part sampleFormulaNo) ∧
     (reduce3SATTo3DM sampleFormulaNo).m = 4 ∧
     (reduce3SATTo3DM sampleFormulaNo).triples.length = 10) := by
  have hSatYes : Satisfiable3SAT sampleFormulaYes :=
    ⟨fun _ => true, fun c hc => by
      change c ∈ [⟨⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩⟩] at hc
      simp only [List.mem_singleton] at hc
      subst hc; rfl⟩
  have hSatNo : ¬ Satisfiable3SAT sampleFormulaNo := by
    rintro ⟨a, ha⟩
    have h1 := ha sampleFormulaNo.clauses[0] (List.getElem_mem _)
    have h2 := ha sampleFormulaNo.clauses[1] (List.getElem_mem _)
    simp [sampleFormulaNo, evalClause3, evalLit3] at h1 h2
    rw [h1] at h2
    cases h2
  have hY3dm := (reduce3SATTo3DM_iff sampleFormulaYes).mp hSatYes
  have hYn3 := (reduce3DMToN3DM_iff _).mp hY3dm
  have hY3p := (reduceN3DMTo3Part_iff _).mp hYn3
  have hN3dm : ¬ ThreeDMYes (reduce3SATTo3DM sampleFormulaNo) :=
    fun h => hSatNo ((reduce3SATTo3DM_iff sampleFormulaNo).mpr h)
  have hNn3 : ¬ N3DMYes (reduce3SATToN3DM sampleFormulaNo) :=
    fun h => hN3dm ((reduce3DMToN3DM_iff _).mpr h)
  have hN3p : ¬ ThreePartYes (reduce3SATTo3Part sampleFormulaNo) :=
    fun h => hNn3 ((reduceN3DMTo3Part_iff _).mpr h)
  have hYlen : (reduce3SATTo3DM sampleFormulaYes).triples.length = 5 := by
    change (build3DMTriples sampleFormulaYes (by decide)).length = 5
    rw [build3DMTriples_length]; decide
  have hNlen : (reduce3SATTo3DM sampleFormulaNo).triples.length = 10 := by
    change (build3DMTriples sampleFormulaNo (by decide)).length = 10
    rw [build3DMTriples_length]; decide
  exact
    ⟨⟨hSatYes, hY3dm, hYn3, hY3p, reduceN3DMTo3Part_wellFormed _, rfl, hYlen⟩,
     ⟨hSatNo, hN3dm, hNn3, hN3p, reduceN3DMTo3Part_wellFormed _, rfl, hNlen⟩⟩

end PNP.GJ78StrongNP
