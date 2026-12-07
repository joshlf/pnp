/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LSTSetMultilinearImbalancedCore
import PNP.LSTConstantDepthConversionCore
import PNP.StraighteningAndConstantDepthIPSCore
import PNP.FunctionalLowerBoundMethodIPS
import PNP.SubsetSumROABPIPSLowerBound
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Depth 4-Tensor Subset-Sum Axioms & Constant-Depth Multilinear `IPS` Lower Bounds

This module formalizes the depth-2 4-tensor Subset-Sum lower bound for constant-depth multilinear
`IPS` (`AC⁰-ml-IPS`), following Nashlen Govindasamy, Tuomas Hakoniemi, and Iddo Tzameret,
*Simple Hard Instances for Low-Depth Algebraic Proofs* (*FOCS '22*,
`doi:10.1109/FOCS54457.2022.00025`), building on Nutan Limaye, Srikanth Srinivasan, and Sébastien
Tavenas (*J. ACM* 72(4), 2025, `doi:10.1145/3734215`) and Forbes–Shpilka–Tzameret–Wigderson
(*Theory of Computing* 17(10):1–88, 2021, `doi:10.4086/toc.2021.v017a010`; *CCC '16*,
`doi:10.4230/LIPIcs.CCC.2016.32`).

Prior constant-depth `IPS` lower bounds (such as determinantal-ideal and isolated-multiple
instances in `PNP.ConstantDepthAlgebraicAndIPSAtlas`) relied on high-complexity target axioms
that do not themselves have small constant-depth circuits. Here we resolve that simplicity gap:

1. **Depth-2 4-Tensor Subset-Sum Axiom (`Section 1`):**
   - Defines `tensor4SubsetSumPoly F n β` over `n + n^4` variables (`x_i` and 4-tensor selectors
     `z_{i,j,k,ℓ}`): `∑_{i,j,k,ℓ ∈ Fin n} z_{i,j,k,ℓ} x_i x_j x_k x_ℓ - β`.
   - Constructs an explicit well-formed **depth-2** (`prodDepth ≤ 1`) circuit
     `tensor4SubsetSumCircuit F n β` of wire size `O(n^4)`, and proves global Boolean
     unsatisfiability at `β = -1` over every field of characteristic `0` (`ℚ`) and every prime
     field `ZMod p` with `n^4 + 1 < p`.
2. **Exact Alternating Harmonic Identity & 4-Tensor Fibonacci Hypergraph Embedding (`Section 2`):**
   - Proves the exact alternating harmonic binomial identity
     `∑_{T ⊆ S} (-1)^{|S| - |T|} / (1 + |T|) = (-1)^{|S|} / (|S| + 1)` over every field with
     `HasInvertibleUpTo F (|S| + 1)`.
   - Constructs an explicit 4-tensor hypergraph `fibTensor4Selector r d` on `WordVar (fibSturmianWord r d)`
     where each negative block `j` contributes one hyperedge of arity at most `4` (`j` together
     with the `1`, `2`, or `3` positive blocks covering its base-4 digit interval plus any single
     trailing positive block).
   - Proves that every multilinear polynomial `M` inverting `1 + fibTensor4Poly` on
     `BlockAtMostOne` has exact `imbalPDMatrix` equal to `((-1)^Q / (Q + 1))` times a full-column-rank
     matching matrix (`rank = 4 ^ negWeight`, `evalImbalancedRelRank ≥ (1/2)^(3 * Nat.fib r)`).
3. **Unconditional `AC⁰-ml-IPS` Lower Bound for the Depth-2 4-Tensor Axiom (`Section 3`):**
   - Combines `lst_depthDelta_to_setMultilinear` with `lst_setMultilinear_relRank_ub` to prove
     `ght22_depth2_tensor4_subset_sum_constDepth_ml_ips_lb` over every field with
     `HasInvertibleUpTo F (d + 1)` (covering `[CharZero F]` and sufficiently large `ZMod p`) and
     `ght22_depth2_tensor4_subset_sum_beats_any_poly` over `ℚ` (beating every fixed polynomial
     `c * (M + 2)^k` in the total variable count `M = N + N^4`).
4. **Asymmetric vs. Symmetric 4-Tensor Sharpness & Small-Field Guard (`Section 4`):**
   - Exhibits the concrete asymmetric 4-tensor `P_asym(x) = 3 x₀⁴ + 6 x₁⁴ + 2 x₂⁴ + 4 x₃⁴ + x₀ x₁ x₂ x₃`,
     proving via `decide` that `1 / (P_asym(x) - 1)` achieves full `4/4` `evalMatrix` rank over
     `ℚ` and `ZMod 17` (and `ZMod 19`, `ZMod 31`, `ZMod 37`), while `P_asym(x) - 1` vanishes on
     `{0,1}^4` over `ZMod 2` and `ZMod 3`.
   - Proves that the symmetric quartic `(x₀ + x₁ + x₂ + x₃)^4 - β` fails full rank (`rank ≤ 3`)
     over every field and every `β` (with concrete `ℚ` witness verified by `decide`).

## Prior-Art Credit

Non-overlapping neighbor formalizations and roadmaps:
- `https://github.com/facebookresearch/atlas-lean` (`constant-depth-multilinear-ips-lower-bound.md`,
  informal roadmap document with `0` `.lean` files).
- `https://github.com/cslib-community/cslib-frontier` (`HittingSet/ConstantDepth.lean`, focused on
  constant-depth formula hitting sets rather than depth-2 tensor `IPS` refutations).
-/

namespace PNP.LowDepthTensorSubsetSumIPSLB

open scoped BigOperators
open Matrix
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.StraighteningAndConstantDepthIPSCore
open PNP.FunctionalLowerBoundMethodIPS

/-! ## Section 1: Depth-2 4-Tensor Subset-Sum Axiom & `O(n^4)` Circuit -/

/-- Index encoding for the 4-tensor selector variable `z_{i,j,k,ℓ}` inside `Fin (n + n ^ 4)`. -/
def tensor4ZIdx {n : Nat} (i j k l : Fin n) : Fin (n + n ^ 4) :=
  ⟨n + (((i.val * n + j.val) * n + k.val) * n + l.val), by
    have h1 : i.val * n + j.val < n * n := by
      have hi : i.val + 1 ≤ n := i.isLt
      have hj : j.val < n := j.isLt
      nlinarith
    have h2 : (i.val * n + j.val) * n + k.val < n * n * n := by
      have hk : k.val < n := k.isLt
      nlinarith
    have h3 : ((i.val * n + j.val) * n + k.val) * n + l.val < n ^ 4 := by
      have hl : l.val < n := l.isLt
      have hn4 : n ^ 4 = n * n * n * n := by ring
      rw [hn4]
      nlinarith
    omega⟩

/-- Index encoding for the base variable `x_i` inside `Fin (n + n ^ 4)`. -/
def tensor4XIdx {n : Nat} (i : Fin n) : Fin (n + n ^ 4) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n (n ^ 4))⟩

/-- `tensor4ZIdx` is injective on 4-tuples `(i, j, k, l) : Fin n × Fin n × Fin n × Fin n`. -/
theorem tensor4ZIdx_injective {n : Nat} :
    Function.Injective (fun t : Fin n × Fin n × Fin n × Fin n =>
      tensor4ZIdx t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  rintro ⟨i₁, j₁, k₁, l₁⟩ ⟨i₂, j₂, k₂, l₂⟩ h
  have hval : (((i₁.val * n + j₁.val) * n + k₁.val) * n + l₁.val) =
      (((i₂.val * n + j₂.val) * n + k₂.val) * n + l₂.val) := by
    have hv := congrArg Fin.val h
    simp only [tensor4ZIdx] at hv
    omega
  have hl : l₁.val = l₂.val := by
    have hm := congrArg (· % n) hval
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt l₁.isLt, Nat.mod_eq_of_lt l₂.isLt] at hm
    exact hm
  have hq1 : (i₁.val * n + j₁.val) * n + k₁.val = (i₂.val * n + j₂.val) * n + k₂.val := by
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := i₁.isLt; omega)
    nlinarith
  have hk : k₁.val = k₂.val := by
    have hm := congrArg (· % n) hq1
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hm
    exact hm
  have hq2 : i₁.val * n + j₁.val = i₂.val * n + j₂.val := by
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := i₁.isLt; omega)
    nlinarith
  have hj : j₁.val = j₂.val := by
    have hm := congrArg (· % n) hq2
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hm
    exact hm
  have hi : i₁.val = i₂.val := by
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := i₁.isLt; omega)
    nlinarith
  ext <;> assumption

/-- `tensor4XIdx` and `tensor4ZIdx` have disjoint ranges. -/
theorem tensor4XIdx_ne_tensor4ZIdx {n : Nat} (a i j k l : Fin n) :
    tensor4XIdx a ≠ tensor4ZIdx i j k l := by
  intro h
  have hv := congrArg Fin.val h
  simp only [tensor4XIdx, tensor4ZIdx] at hv
  have ha := a.isLt
  omega

/-- **4-Tensor Subset-Sum Polynomial (`tensor4SubsetSumPoly R n β`):**
The degree-5 polynomial `∑_{i,j,k,ℓ ∈ Fin n} z_{i,j,k,ℓ} x_i x_j x_k x_ℓ - β` over `n + n ^ 4`
variables, corresponding to the depth-2 hard instance of Govindasamy–Hakoniemi–Tzameret (*FOCS '22*). -/
noncomputable def tensor4SubsetSumPoly (R : Type) [CommRing R] (n : Nat) (β : R) :
    MvPolynomial (Fin (n + n ^ 4)) R :=
  (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    MvPolynomial.X (tensor4ZIdx i j k l) * MvPolynomial.X (tensor4XIdx i) *
      MvPolynomial.X (tensor4XIdx j) * MvPolynomial.X (tensor4XIdx k) *
      MvPolynomial.X (tensor4XIdx l)) - MvPolynomial.C β

/-- Explicit list of all `n ^ 4` 4-tuples in `Fin n`, in canonical lexicographic order. -/
def allQuads (n : Nat) : List (Fin n × Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      (List.finRange n).flatMap fun k =>
        (List.finRange n).map fun l => (i, j, k, l)

/-- `allQuads n` has exact length `n ^ 4`. -/
theorem allQuads_length (n : Nat) : (allQuads n).length = n ^ 4 := by
  unfold allQuads
  simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- Helper: sum of a `flatMap` equals the sum of the mapped sums. -/
theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper: sum over `allQuads n` equals the 4-fold `Finset.univ` sum. -/
theorem sum_allQuads {M : Type*} [AddCommMonoid M] (n : Nat)
    (f : Fin n → Fin n → Fin n → Fin n → M) :
    ((allQuads n).map fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2).sum =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f i j k l := by
  have hsum_finRange : ∀ (g : Fin n → M), ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
    intro g
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  unfold allQuads
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def]
  rw [hsum_finRange]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum_finRange]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsum_finRange]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsum_finRange]

/-- Helper: gate list for a depth-2 (`prodDepth ≤ 1`) `ConstDepthAlgCircuit` computing
`tensor4SubsetSumPoly R n β`:
- Wires `0 .. n + n^4 - 1` emit all input variables `v : Fin (n + n^4)`.
- Wire `n + n^4` emits constant `-β`.
- For each quad `t` at index `q` (`0 ≤ q < n^4`), wire `n + n^4 + 1 + q` emits the 5-input
  product gate `z_{ijkl} * x_i * x_j * x_k * x_l`.
- The final output wire `n + n^4 + 1 + n^4` emits the top sum gate adding `-β` and all `n^4`
  product gates. -/
def tensor4SubsetSumCircuit (R : Type) [CommRing R] (n : Nat) (β : R) :
    ConstDepthAlgCircuit R (n + n ^ 4) :=
  let N := n + n ^ 4
  let varGates : List (ConstDepthGate R N) := (List.finRange N).map ConstDepthGate.var
  let constGate : List (ConstDepthGate R N) := [.const (-β)]
  let prodGates : List (ConstDepthGate R N) :=
    (allQuads n).map fun t =>
      .prod [(tensor4ZIdx t.1 t.2.1 t.2.2.1 t.2.2.2).val,
        (tensor4XIdx t.1).val, (tensor4XIdx t.2.1).val,
        (tensor4XIdx t.2.2.1).val, (tensor4XIdx t.2.2.2).val]
  let topInputs : List Nat := N :: (List.finRange (allQuads n).length).map (fun q => N + 1 + q.val)
  let topGate : List (ConstDepthGate R N) := [.sum topInputs]
  { gates := varGates ++ constGate ++ prodGates ++ topGate
    out := N + 1 + (allQuads n).length }

/-- **Depth-2 Circuit Size, Well-Formedness, and Exactness (`tensor4SubsetSumCircuit_spec`):**
Over every commutative ring `R`, `tensor4SubsetSumCircuit R n β` is well-formed, has **product
depth `≤ 1`** (a depth-2 `ΣΠ` circuit!), wire size `≤ 8 * n ^ 4 + 2 * n + 4`, and evaluates
identically to `tensor4SubsetSumPoly R n β`. -/
theorem tensor4SubsetSumCircuit_spec (R : Type) [CommRing R] (n : Nat) (β : R) :
    let C := tensor4SubsetSumCircuit R n β
    C.WellFormed ∧
    C.prodDepth ≤ 1 ∧
    C.eval = tensor4SubsetSumPoly R n β ∧
    C.wireSize ≤ 8 * n ^ 4 + 2 * n + 4 := by
  let N := n + n ^ 4
  let Q := (allQuads n).length
  have hQ : Q = n ^ 4 := allQuads_length n
  let varGates : List (ConstDepthGate R N) := (List.finRange N).map ConstDepthGate.var
  let constGate : List (ConstDepthGate R N) := [.const (-β)]
  let prodGates : List (ConstDepthGate R N) :=
    (allQuads n).map fun t =>
      .prod [(tensor4ZIdx t.1 t.2.1 t.2.2.1 t.2.2.2).val,
        (tensor4XIdx t.1).val, (tensor4XIdx t.2.1).val,
        (tensor4XIdx t.2.2.1).val, (tensor4XIdx t.2.2.2).val]
  let topInputs : List Nat := N :: (List.finRange Q).map (fun q => N + 1 + q.val)
  let topGate : List (ConstDepthGate R N) := [.sum topInputs]
  let pre2 : List (ConstDepthGate R N) := varGates ++ constGate
  let pre : List (ConstDepthGate R N) := pre2 ++ prodGates
  let C : ConstDepthAlgCircuit R N := tensor4SubsetSumCircuit R n β
  have hgates : C.gates = pre ++ topGate := rfl
  have hvarLen : varGates.length = N := by simp [varGates]
  have hpre2Len : pre2.length = N + 1 := by simp [pre2, varGates, constGate]
  have hprodLen : prodGates.length = Q := by simp [prodGates, Q]
  have hpreLen : pre.length = N + 1 + Q := by simp [pre, hpre2Len, hprodLen]
  have hlen : C.gates.length = N + 1 + Q + 1 := by
    rw [hgates, List.length_append, hpreLen]; simp [topGate]
  have hget_var : ∀ i (hi : i < N),
      C.gates[i]'(by omega) = .var ⟨i, hi⟩ := by
    intro i hi
    have h1 : C.gates[i]'(by omega) = pre[i]'(by omega) := by
      simp only [hgates]; exact List.getElem_append_left (by omega)
    have h2 : pre[i]'(by omega) = pre2[i]'(by omega) := by
      simp only [pre]; exact List.getElem_append_left (by omega)
    have h3 : pre2[i]'(by omega) = varGates[i]'(by omega) := by
      simp only [pre2]; exact List.getElem_append_left (by omega)
    rw [h1, h2, h3]; simp [varGates]
  have hget_const : C.gates[N]'(by omega) = .const (-β) := by
    have h1 : C.gates[N]'(by omega) = pre[N]'(by omega) := by
      simp only [hgates]; exact List.getElem_append_left (by omega)
    have h2 : pre[N]'(by omega) = pre2[N]'(by omega) := by
      simp only [pre]; exact List.getElem_append_left (by omega)
    rw [h1, h2]
    simp only [pre2]
    rw [List.getElem_append_right (by omega)]
    simp [varGates, constGate]
  have hget_prod : ∀ q (hq : q < Q),
      C.gates[N + 1 + q]'(by omega) =
        let qs := allQuads n
        let t := qs[q]'hq
        .prod [(tensor4ZIdx t.1 t.2.1 t.2.2.1 t.2.2.2).val,
          (tensor4XIdx t.1).val, (tensor4XIdx t.2.1).val,
          (tensor4XIdx t.2.2.1).val, (tensor4XIdx t.2.2.2).val] := by
    intro q hq
    have h1 : C.gates[N + 1 + q]'(by omega) = pre[N + 1 + q]'(by omega) := by
      simp only [hgates]; exact List.getElem_append_left (by omega)
    rw [h1]
    simp only [pre]
    rw [List.getElem_append_right (by omega)]
    have hidx : N + 1 + q - pre2.length = q := by omega
    simp only [hidx, prodGates, List.getElem_map]
  have hget_top : C.gates[N + 1 + Q]'(by omega) = .sum topInputs := by
    simp only [hgates]
    rw [List.getElem_append_right (by omega)]
    have hidx : N + 1 + Q - pre.length = 0 := by omega
    simp [hidx, topGate]
  have hWF : C.WellFormed := by
    refine ⟨fun i hi => ?_, Or.inr (by change N + 1 + Q < C.gates.length; omega)⟩
    by_cases h1 : i < N
    · rw [hget_var i h1]; trivial
    · by_cases h2 : i = N
      · subst h2; rw [hget_const]; trivial
      · by_cases h3 : i < N + 1 + Q
        · have hq : i - (N + 1) < Q := by omega
          have heq : i = N + 1 + (i - (N + 1)) := by omega
          have hg := hget_prod (i - (N + 1)) hq
          simp only [← heq] at hg
          rw [hg]
          intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact lt_of_lt_of_le (Fin.isLt _) (by omega)
        · have hi_eq : i = N + 1 + Q := by omega
          subst hi_eq
          rw [hget_top]
          intro w hw
          simp only [topInputs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hw
          rcases hw with rfl | ⟨q, rfl⟩
          · omega
          · have := q.isLt; omega
  have heval_var : ∀ i (hi : i < N), C.evalWire i = MvPolynomial.X ⟨i, hi⟩ := by
    intro i hi
    rw [C.evalWire_eq_gate hWF (by omega), hget_var i hi]
    rfl
  have hpd_var : ∀ i (hi : i < N), C.wireProdDepth i = 0 := by
    intro i hi
    rw [C.wireProdDepth_eq_gate hWF (by omega), hget_var i hi]
    rfl
  have heval_const : C.evalWire N = MvPolynomial.C (-β) := by
    rw [C.evalWire_eq_gate hWF (by omega), hget_const]
    rfl
  have hpd_const : C.wireProdDepth N = 0 := by
    rw [C.wireProdDepth_eq_gate hWF (by omega), hget_const]
    rfl
  have heval_prod : ∀ q (hq : q < Q),
      let qs := allQuads n
      let t := qs[q]'hq
      C.evalWire (N + 1 + q) =
        MvPolynomial.X (tensor4ZIdx t.1 t.2.1 t.2.2.1 t.2.2.2) *
          MvPolynomial.X (tensor4XIdx t.1) * MvPolynomial.X (tensor4XIdx t.2.1) *
          MvPolynomial.X (tensor4XIdx t.2.2.1) * MvPolynomial.X (tensor4XIdx t.2.2.2) := by
    intro q hq
    rw [C.evalWire_eq_gate hWF (by omega), hget_prod q hq]
    dsimp only [evalConstDepthGate]
    have hlookup : ∀ v : Fin N, polyAt C.wireVals v.val = MvPolynomial.X v := fun v =>
      heval_var v.val v.isLt
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hlookup]
    ring
  have hpd_prod : ∀ q (hq : q < Q), C.wireProdDepth (N + 1 + q) ≤ 1 := by
    intro q hq
    rw [C.wireProdDepth_eq_gate hWF (by omega), hget_prod q hq]
    dsimp only [gateProdDepth]
    have hlookup : ∀ v : Fin N, natAt C.wireProdDepths v.val = 0 := fun v =>
      hpd_var v.val v.isLt
    simp [hlookup, listMax]
  have hpd_out : C.prodDepth ≤ 1 := by
    change C.wireProdDepth (N + 1 + Q) ≤ 1
    rw [C.wireProdDepth_eq_gate hWF (by omega), hget_top]
    dsimp only [gateProdDepth]
    rw [listMax_le_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
    simp only [topInputs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hw
    rcases hw with rfl | ⟨q, rfl⟩
    · change C.wireProdDepth N ≤ 1; rw [hpd_const]; omega
    · exact hpd_prod q.val q.isLt
  have heval_out : C.eval = tensor4SubsetSumPoly R n β := by
    change C.evalWire (N + 1 + Q) = tensor4SubsetSumPoly R n β
    rw [C.evalWire_eq_gate hWF (by omega), hget_top]
    dsimp only [evalConstDepthGate, topInputs]
    rw [List.map_cons, List.sum_cons, List.map_map]
    have h0 : polyAt C.wireVals N = MvPolynomial.C (-β) := heval_const
    have hrest : ((List.finRange Q).map fun q =>
        polyAt C.wireVals (N + 1 + q.val)) =
        (allQuads n).map fun t =>
          MvPolynomial.X (tensor4ZIdx t.1 t.2.1 t.2.2.1 t.2.2.2) *
            MvPolynomial.X (tensor4XIdx t.1) * MvPolynomial.X (tensor4XIdx t.2.1) *
            MvPolynomial.X (tensor4XIdx t.2.2.1) * MvPolynomial.X (tensor4XIdx t.2.2.2) := by
      refine List.ext_getElem (by simp [Q]) fun q h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_finRange]
      exact heval_prod q (by simpa [Q] using h1)
    simp only [Function.comp_def]
    rw [h0, hrest,
      sum_allQuads n (fun i j k l =>
        MvPolynomial.X (tensor4ZIdx i j k l) * MvPolynomial.X (tensor4XIdx i) *
          MvPolynomial.X (tensor4XIdx j) * MvPolynomial.X (tensor4XIdx k) *
          MvPolynomial.X (tensor4XIdx l)),
      tensor4SubsetSumPoly, map_neg]
    ring
  have hwire : C.wireSize ≤ 8 * n ^ 4 + 2 * n + 4 := by
    unfold ConstDepthAlgCircuit.wireSize
    rw [hlen]
    have hfan : (C.gates.map ConstDepthGate.fanIn).sum = 6 * Q + 1 := by
      rw [hgates]
      simp only [pre, pre2, List.map_append, List.sum_append]
      have hf1 : (varGates.map ConstDepthGate.fanIn).sum = 0 := by
        simp [varGates, List.map_map, Function.comp_def, ConstDepthGate.fanIn]
      have hf2 : (constGate.map ConstDepthGate.fanIn).sum = 0 := by
        simp [constGate, ConstDepthGate.fanIn]
      have hf3 : (prodGates.map ConstDepthGate.fanIn).sum = 5 * Q := by
        simp only [prodGates, List.map_map, Function.comp_def, ConstDepthGate.fanIn,
          List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, Q]
        ring
      have hf4 : (topGate.map ConstDepthGate.fanIn).sum = Q + 1 := by
        simp [topGate, ConstDepthGate.fanIn, topInputs]
      omega
    rw [hfan]
    omega
  exact ⟨hWF, hpd_out, heval_out, hwire⟩

/-- **Global Boolean Unsatisfiability of `tensor4SubsetSumPoly F n (-1)`:**
Over any field `F` where `1, ..., n ^ 4 + 1` are nonzero in `F` (automatically satisfied over every
`[CharZero F]` such as `ℚ`, and over every prime field `ZMod p` with `n ^ 4 + 1 < p`), the depth-2
4-tensor Subset-Sum axiom `∑_{i,j,k,ℓ} z_{i,j,k,ℓ} x_i x_j x_k x_ℓ + 1` never vanishes on
`{0, 1}^{n + n ^ 4}`. -/
theorem tensor4SubsetSumPoly_nonvan_bool {F : Type} [Field F] {n : Nat}
    (hinv : HasInvertibleUpTo F (n ^ 4 + 1)) (a : Fin (n + n ^ 4) → Bool) :
    MvPolynomial.eval (fun v => boolToField (F := F) (a v)) (tensor4SubsetSumPoly F n (-1)) ≠ 0 := by
  have hterm_nat : ∀ i j k l : Fin n,
      ∃ b : Nat, b ≤ 1 ∧
        boolToField (F := F) (a (tensor4ZIdx i j k l)) *
          boolToField (F := F) (a (tensor4XIdx i)) *
          boolToField (F := F) (a (tensor4XIdx j)) *
          boolToField (F := F) (a (tensor4XIdx k)) *
          boolToField (F := F) (a (tensor4XIdx l)) = (b : F) := by
    intro i j k l
    by_cases h : a (tensor4ZIdx i j k l) = true ∧ a (tensor4XIdx i) = true ∧
        a (tensor4XIdx j) = true ∧ a (tensor4XIdx k) = true ∧ a (tensor4XIdx l) = true
    · rcases h with ⟨hz, hi, hj, hk, hl⟩
      exact ⟨1, le_rfl, by simp [boolToField, hz, hi, hj, hk, hl]⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      cases hz : a (tensor4ZIdx i j k l) <;> cases hi : a (tensor4XIdx i) <;>
        cases hj : a (tensor4XIdx j) <;> cases hk : a (tensor4XIdx k) <;>
        cases hl : a (tensor4XIdx l) <;> simp_all [boolToField]
  let ind : Fin n → Fin n → Fin n → Fin n → Nat := fun i j k l =>
    if a (tensor4ZIdx i j k l) && a (tensor4XIdx i) && a (tensor4XIdx j) &&
        a (tensor4XIdx k) && a (tensor4XIdx l) then 1 else 0
  let m : Nat := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ind i j k l
  have hm_le : m ≤ n ^ 4 := by
    calc m ≤ ∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, ∑ _l : Fin n, (1 : Nat) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          dsimp only [ind]; split_ifs <;> omega
      _ = n ^ 4 := by simp; ring
  have heval : MvPolynomial.eval (fun v => boolToField (F := F) (a v))
      (tensor4SubsetSumPoly F n (-1)) = ((m + 1 : Nat) : F) := by
    unfold tensor4SubsetSumPoly
    rw [map_sub, MvPolynomial.eval_C, sub_neg_eq_add, Nat.cast_add, Nat.cast_one]
    congr 1
    simp only [map_sum, map_mul, MvPolynomial.eval_X]
    have hcast : ((m : Nat) : F) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((ind i j k l : Nat) : F) := by
      simp only [m, Nat.cast_sum]
    rw [hcast]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    dsimp only [ind]
    cases a (tensor4ZIdx i j k l) <;> cases a (tensor4XIdx i) <;>
      cases a (tensor4XIdx j) <;> cases a (tensor4XIdx k) <;>
      cases a (tensor4XIdx l) <;> simp [boolToField]
  rw [heval]
  exact hinv (m + 1) (by omega) (by omega)

/-- Over any `[CharZero F]`, `HasInvertibleUpTo F d` holds for every `d : Nat`. -/
theorem hasInvertibleUpTo_of_charZero (F : Type) [Field F] [CharZero F] (d : Nat) :
    HasInvertibleUpTo F d := by
  intro m hm _
  exact Nat.cast_ne_zero.mpr (by omega)

/-! ## Section 2: Alternating Harmonic Identity & 4-Tensor Fibonacci Hypergraph Embedding -/

/-- **Exact Alternating Harmonic Binomial Identity (`alt_harmonic_binom_sum`):**
Over every field `F` with `HasInvertibleUpTo F (Q + 1)`,
`∑_{k=0}^Q (-1)^{Q - k} * C(Q, k) * (k + 1)⁻¹ = (-1)^Q * (Q + 1)⁻¹`. -/
theorem alt_harmonic_binom_sum {F : Type} [Field F] :
    ∀ (Q : Nat), HasInvertibleUpTo F (Q + 1) →
      (∑ k ∈ Finset.range (Q + 1),
        (-1 : F) ^ (Q - k) * ((Nat.choose Q k : Nat) : F) * ((k + 1 : Nat) : F)⁻¹) =
        (-1 : F) ^ Q * ((Q + 1 : Nat) : F)⁻¹ := by
  intro Q hinv
  have hQ1 : ((Q + 1 : Nat) : F) ≠ 0 := hinv (Q + 1) (by omega) le_rfl
  suffices hmul : ((Q + 1 : Nat) : F) *
      (∑ k ∈ Finset.range (Q + 1),
        (-1 : F) ^ (Q - k) * ((Nat.choose Q k : Nat) : F) * ((k + 1 : Nat) : F)⁻¹) =
      (-1 : F) ^ Q by
    calc (∑ k ∈ Finset.range (Q + 1),
            (-1 : F) ^ (Q - k) * ((Nat.choose Q k : Nat) : F) * ((k + 1 : Nat) : F)⁻¹)
        = ((Q + 1 : Nat) : F)⁻¹ * (((Q + 1 : Nat) : F) *
            ∑ k ∈ Finset.range (Q + 1),
              (-1 : F) ^ (Q - k) * ((Nat.choose Q k : Nat) : F) * ((k + 1 : Nat) : F)⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hQ1, one_mul]
      _ = ((Q + 1 : Nat) : F)⁻¹ * (-1 : F) ^ Q := by rw [hmul]
      _ = (-1 : F) ^ Q * ((Q + 1 : Nat) : F)⁻¹ := mul_comm _ _
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (Q + 1),
      ((Q + 1 : Nat) : F) *
        ((-1 : F) ^ (Q - k) * ((Nat.choose Q k : Nat) : F) * ((k + 1 : Nat) : F)⁻¹) =
      (-1 : F) ^ (Q - k) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F) := by
    intro k hk
    have hk_le : k ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk1 : ((k + 1 : Nat) : F) ≠ 0 := hinv (k + 1) (by omega) (by omega)
    have hbin : (Q + 1) * Nat.choose Q k = (k + 1) * Nat.choose (Q + 1) (k + 1) := by
      rw [Nat.add_one_mul_choose_eq, mul_comm]
    have hbinF : ((Q + 1 : Nat) : F) * ((Nat.choose Q k : Nat) : F) =
        ((k + 1 : Nat) : F) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hbin]
    calc ((Q + 1 : Nat) : F) *
          ((-1 : F) ^ (Q - k) * ((Nat.choose Q k : Nat) : F) * ((k + 1 : Nat) : F)⁻¹)
        = (-1 : F) ^ (Q - k) * (((Q + 1 : Nat) : F) * ((Nat.choose Q k : Nat) : F)) *
            ((k + 1 : Nat) : F)⁻¹ := by ring
      _ = (-1 : F) ^ (Q - k) * (((k + 1 : Nat) : F) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F)) *
            ((k + 1 : Nat) : F)⁻¹ := by rw [hbinF]
      _ = (-1 : F) ^ (Q - k) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F) *
            (((k + 1 : Nat) : F) * ((k + 1 : Nat) : F)⁻¹) := by ring
      _ = (-1 : F) ^ (Q - k) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F) := by
          rw [mul_inv_cancel₀ hk1, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have hbinom0 : (∑ j ∈ Finset.range (Q + 2),
      (-1 : F) ^ (Q + 1 - j) * ((Nat.choose (Q + 1) j : Nat) : F)) = 0 := by
    have h := add_pow (1 : F) (-1 : F) (Q + 1)
    simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero Q), one_pow, one_mul] at h
    exact h.symm
  rw [Finset.sum_range_succ'] at hbinom0
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbinom0
  have hshift : (∑ k ∈ Finset.range (Q + 1),
      (-1 : F) ^ (Q + 1 - (k + 1)) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F)) =
      ∑ k ∈ Finset.range (Q + 1),
        (-1 : F) ^ (Q - k) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F) := by
    refine Finset.sum_congr rfl fun k _ => by
      have : Q + 1 - (k + 1) = Q - k := by omega
      rw [this]
  rw [hshift] at hbinom0
  have hpow : (-1 : F) ^ (Q + 1) = -((-1 : F) ^ Q) := by rw [pow_succ]; ring
  rw [hpow] at hbinom0
  have hsub : (∑ k ∈ Finset.range (Q + 1),
      (-1 : F) ^ (Q - k) * ((Nat.choose (Q + 1) (k + 1) : Nat) : F)) - (-1 : F) ^ Q = 0 := by
    simpa [sub_eq_add_neg] using hbinom0
  exact sub_eq_zero.mp hsub

/-- **Finset Form of the Alternating Harmonic Sum (`powerset_alt_harmonic_sum`):**
For any finite set `S : Finset α` over a field `F` with `HasInvertibleUpTo F (S.card + 1)`,
`∑ T ∈ S.powerset, (-1)^{S.card - T.card} * (T.card + 1)⁻¹ = (-1)^{S.card} * (S.card + 1)⁻¹`. -/
theorem powerset_alt_harmonic_sum {α : Type*} [DecidableEq α] {F : Type} [Field F]
    (S : Finset α) (hinv : HasInvertibleUpTo F (S.card + 1)) :
    (∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) * ((T.card + 1 : Nat) : F)⁻¹) =
      (-1 : F) ^ S.card * ((S.card + 1 : Nat) : F)⁻¹ := by
  have hfiber : (∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) * ((T.card + 1 : Nat) : F)⁻¹) =
      ∑ k ∈ Finset.range (S.card + 1),
        ∑ T ∈ S.powerset.filter (fun T => T.card = k),
          (-1 : F) ^ (S.card - T.card) * ((T.card + 1 : Nat) : F)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1))]
    intro T hT
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))
  rw [hfiber, ← alt_harmonic_binom_sum S.card hinv]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∀ T ∈ S.powerset.filter (fun T => T.card = k),
      (-1 : F) ^ (S.card - T.card) * ((T.card + 1 : Nat) : F)⁻¹ =
        (-1 : F) ^ (S.card - k) * ((k + 1 : Nat) : F)⁻¹ := by
    intro T hT
    rw [(Finset.mem_filter.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.powerset.filter (fun T => T.card = k)).card = Nat.choose S.card k := by
    rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
  rw [hcard]
  ring

/-- Helper: alternating sum over `S.powerset` vanishes whenever `f` is independent of some `v ∈ S`. -/
theorem powerset_alt_sum_eq_zero_of_indep {α : Type*} [DecidableEq α] {R : Type} [CommRing R]
    (S : Finset α) (v : α) (hv : v ∈ S) (f : Finset α → R)
    (hindep : ∀ T ⊆ S, v ∉ T → f (insert v T) = f T) :
    (∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f T) = 0 := by
  let S' := S.erase v
  have hcardS : S.card = S'.card + 1 := (Finset.card_erase_add_one hv).symm
  have hdisj : Disjoint S'.powerset (S'.powerset.image (insert v)) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    rcases Finset.mem_image.mp h2 with ⟨U, _, rfl⟩
    have hvT : v ∈ insert v U := Finset.mem_insert_self v U
    have hvS' : v ∈ S' := Finset.mem_powerset.mp h1 hvT
    exact Finset.notMem_erase v S hvS'
  have hunion : S.powerset = S'.powerset ∪ S'.powerset.image (insert v) := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hTS
      by_cases hvT : v ∈ T
      · right
        refine ⟨T.erase v, fun x hx => Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, hTS (Finset.mem_erase.mp hx).2⟩,
          Finset.insert_erase hvT⟩
      · left
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hvT (h ▸ hx), hTS hx⟩
    · rintro (h1 | ⟨U, hU, rfl⟩)
      · exact h1.trans (Finset.erase_subset v S)
      · exact Finset.insert_subset_iff.mpr ⟨hv, hU.trans (Finset.erase_subset v S)⟩
  rw [hunion, Finset.sum_union hdisj]
  have hinj : Set.InjOn (insert v) (S'.powerset : Set (Finset α)) := by
    intro U₁ h1 U₂ h2 heq
    have hv1 : v ∉ U₁ := fun h => Finset.notMem_erase v S (Finset.mem_powerset.mp h1 h)
    have hv2 : v ∉ U₂ := fun h => Finset.notMem_erase v S (Finset.mem_powerset.mp h2 h)
    have h1' : (insert v U₁).erase v = U₁ := Finset.erase_insert hv1
    have h2' : (insert v U₂).erase v = U₂ := Finset.erase_insert hv2
    rw [← h1', ← h2', heq]
  rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hTS' : T ⊆ S' := Finset.mem_powerset.mp hT
  have hTS : T ⊆ S := hTS'.trans (Finset.erase_subset v S)
  have hvT : v ∉ T := fun h => Finset.notMem_erase v S (hTS' h)
  have hcard_le : T.card ≤ S'.card := Finset.card_le_card hTS'
  have hcard_ins : (insert v T).card = T.card + 1 := Finset.card_insert_of_notMem hvT
  rw [hindep T hTS hvT, hcard_ins, hcardS]
  have hsub1 : S'.card + 1 - T.card = (S'.card - T.card) + 1 := by omega
  have hsub2 : S'.card + 1 - (T.card + 1) = S'.card - T.card := by omega
  rw [hsub1, hsub2, pow_succ]
  ring

/-- Helper: extract the `k`-th base-4 digit of a natural number `x`. -/
def base4Digit (x k : Nat) : Nat := (x / 4 ^ k) % 4

/-- Helper: reconstruct an integer `< 4 ^ L` from its base-4 digits. -/
theorem eq_of_base4Digit_eq : ∀ (L x y : Nat), x < 4 ^ L → y < 4 ^ L →
    (∀ k < L, base4Digit x k = base4Digit y k) → x = y := by
  intro L
  induction L with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ L ih =>
      intro x y hx hy hdig
      have h0 : x % 4 = y % 4 := by
        have := hdig 0 (Nat.zero_lt_succ L)
        simpa [base4Digit] using this
      have hdiv : x / 4 = y / 4 := by
        apply ih
        · rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)]
          have : 4 ^ (L + 1) = 4 ^ L * 4 := by rw [pow_succ]
          omega
        · rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)]
          have : 4 ^ (L + 1) = 4 ^ L * 4 := by rw [pow_succ]
          omega
        · intro k hk
          have := hdig (k + 1) (Nat.succ_lt_succ hk)
          unfold base4Digit at this ⊢
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
          exact this
      omega

/-- Helper: positive-block list `posList w` (sorted indices `i : Fin d` with `0 < w i`). -/
def posList {d : Nat} (w : WordSig d) : List (Fin d) :=
  (List.finRange d).filter fun i => decide (0 < w i)

/-- Helper: negative-block list `negList w` (sorted indices `j : Fin d` with `w j < 0`). -/
def negList {d : Nat} (w : WordSig d) : List (Fin d) :=
  (List.finRange d).filter fun j => decide (w j < 0)

/-- `posList w` has no duplicates. -/
theorem posList_nodup {d : Nat} (w : WordSig d) : (posList w).Nodup :=
  (List.nodup_finRange d).filter _

/-- `negList w` has no duplicates. -/
theorem negList_nodup {d : Nat} (w : WordSig d) : (negList w).Nodup :=
  (List.nodup_finRange d).filter _

/-- `posList w` has the exact same elements as `posIndices w Finset.univ`. -/
theorem posList_toFinset {d : Nat} (w : WordSig d) :
    (posList w).toFinset = posIndices w Finset.univ := by
  ext i
  simp [posList, posIndices]

/-- `negList w` has the exact same elements as `negIndices w Finset.univ`. -/
theorem negList_toFinset {d : Nat} (w : WordSig d) :
    (negList w).toFinset = negIndices w Finset.univ := by
  ext j
  simp [negList, negIndices]

/-- Length of `posList w` equals `(posIndices w Finset.univ).card`. -/
theorem posList_length {d : Nat} (w : WordSig d) :
    (posList w).length = (posIndices w Finset.univ).card := by
  rw [← posList_toFinset, List.toFinset_card_of_nodup (posList_nodup w)]

/-- Length of `negList w` equals `(negIndices w Finset.univ).card`. -/
theorem negList_length {d : Nat} (w : WordSig d) :
    (negList w).length = (negIndices w Finset.univ).card := by
  rw [← negList_toFinset, List.toFinset_card_of_nodup (negList_nodup w)]

/-- For `w = fibSturmianWord r d`, every positive block has absolute weight `Nat.fib (r + 1)`. -/
theorem fibSturmianWord_pos_natAbs {r d : Nat} {i : Fin d}
    (hi : i ∈ posIndices (fibSturmianWord r d) Finset.univ) :
    (fibSturmianWord r d i).natAbs = Nat.fib (r + 1) := by
  have hpos : 0 < fibSturmianWord r d i := (Finset.mem_filter.mp hi).2
  unfold fibSturmianWord at hpos ⊢
  split_ifs at hpos ⊢ with hlt
  · simp
  · exfalso; omega

/-- For `w = fibSturmianWord r d`, every negative block has absolute weight `Nat.fib r`. -/
theorem fibSturmianWord_neg_natAbs {r d : Nat} {j : Fin d}
    (hj : j ∈ negIndices (fibSturmianWord r d) Finset.univ) :
    (fibSturmianWord r d j).natAbs = Nat.fib r := by
  have hneg : fibSturmianWord r d j < 0 := (Finset.mem_filter.mp hj).2
  unfold fibSturmianWord at hneg ⊢
  split_ifs at hneg ⊢ with hlt
  · exfalso; omega
  · simp

/-- Exact positive weight formula for `fibSturmianWord r d`. -/
theorem fibSturmianWord_posWeight_eq {r d : Nat} :
    posWeight (fibSturmianWord r d) Finset.univ =
      (posList (fibSturmianWord r d)).length * Nat.fib (r + 1) := by
  unfold posWeight
  rw [Finset.sum_congr rfl fun i hi => fibSturmianWord_pos_natAbs hi, Finset.sum_const,
    smul_eq_mul, posList_length]

/-- Exact negative weight formula for `fibSturmianWord r d`. -/
theorem fibSturmianWord_negWeight_eq {r d : Nat} :
    negWeight (fibSturmianWord r d) Finset.univ =
      (negList (fibSturmianWord r d)).length * Nat.fib r := by
  unfold negWeight
  rw [Finset.sum_congr rfl fun j hj => fibSturmianWord_neg_natAbs hj, Finset.sum_const,
    smul_eq_mul, negList_length]

/-- Exact balance relation for `fibSturmianWord r d`:
`negWeight ≤ posWeight` and `posWeight - negWeight = fibPrefixSum r d < Nat.fib (r + 2)`. -/
theorem fibSturmianWord_weight_balance {r d : Nat} (hr : 1 ≤ r) :
    let w := fibSturmianWord r d
    negWeight w Finset.univ ≤ posWeight w Finset.univ ∧
    posWeight w Finset.univ - negWeight w Finset.univ = fibPrefixSum r d ∧
    fibPrefixSum r d < Nat.fib (r + 1) + Nat.fib r := by
  let w := fibSturmianWord r d
  have hsw : signedWeight w Finset.univ =
      (posWeight w Finset.univ : ℤ) - (negWeight w Finset.univ : ℤ) := by
    have hsplit : Finset.univ = posIndices w Finset.univ ∪ negIndices w Finset.univ := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, posIndices, negIndices, Finset.mem_filter,
        true_and, true_iff]
      have hnz : w i ≠ 0 := fibSturmianWord_isNonzero (r := r) (d := d) hr i
      omega
    have hdisj : Disjoint (posIndices w Finset.univ) (negIndices w Finset.univ) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    unfold signedWeight posWeight negWeight
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, Nat.cast_sum, Nat.cast_sum]
    have hp : ∑ i ∈ posIndices w Finset.univ, w i =
        ∑ i ∈ posIndices w Finset.univ, ((w i).natAbs : ℤ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h0 : 0 < w i := (Finset.mem_filter.mp hi).2
      omega
    have hn : ∑ j ∈ negIndices w Finset.univ, w j =
        -(∑ j ∈ negIndices w Finset.univ, ((w j).natAbs : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h0 : w j < 0 := (Finset.mem_filter.mp hj).2
      omega
    rw [hp, hn]; ring
  have heq : (fibPrefixSum r d : ℤ) =
      (posWeight w Finset.univ : ℤ) - (negWeight w Finset.univ : ℤ) :=
    fibPrefixSum_eq_signedWeight.trans hsw
  have hlt := fibPrefixSum_lt hr d
  have hfib2 : Nat.fib (r + 2) = Nat.fib (r + 1) + Nat.fib r := by
    rw [Nat.fib_add_two]; ring
  rw [hfib2] at hlt
  dsimp only [w] at heq ⊢
  exact ⟨by omega, by omega, hlt⟩

/-- For `r ≥ 2` and `d ≥ 3`, `fibSturmianWord r d` has at least one positive block and at least
one negative block. -/
theorem fibSturmianWord_pos_neg_nonempty {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    1 ≤ (posList (fibSturmianWord r d)).length ∧ 1 ≤ (negList (fibSturmianWord r d)).length := by
  have hfr : 1 ≤ Nat.fib r := by
    have : Nat.fib 2 ≤ Nat.fib r := Nat.fib_mono hr
    norm_num at this; omega
  have hfr1 : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
  have h0 : 0 < fibSturmianWord r d ⟨0, by omega⟩ := by
    simp [fibSturmianWord, fibPrefixSum]; omega
  have h1 : fibSturmianWord r d ⟨1, by omega⟩ < 0 := by
    have hpos : 0 < Nat.fib r := by omega
    have hp1 : fibPrefixSum r 1 = Nat.fib (r + 1) := by
      simp [fibPrefixSum, hpos]
    have hnot : ¬ (fibPrefixSum r 1 < Nat.fib r) := by rw [hp1]; omega
    simp [fibSturmianWord, hnot]; omega
  constructor
  · rw [posList_length]
    exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  · rw [negList_length]
    exact Finset.card_pos.mpr ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩

/-- **4-Tensor Block-Matching Hypergraph (`FibHyperedge`):**
For a Fibonacci Sturmian word `w = fibSturmianWord r d` (`r ≥ 2`, `d ≥ 3`), every negative block
index `t : Fin Q` is matched against the positive blocks covering its base-4 digit interval
`[t * F_r, (t + 1) * F_r)` — namely `posIdx1 t = (t * F_r) / F_{r+1}` and
`posIdx2 t = ((t + 1) * F_r - 1) / F_{r+1}` — plus the trailing positive block `P - 1` on the last
negative block `t = Q - 1` whenever `P - 1` is not yet covered. Every hyperedge has at most
`1 + 3 = 4` distinct blocks, so each hyperedge embeds literally into a single 4-tensor monomial
`z_{v_0, v_1, v_2, v_3} x_{v_0} x_{v_1} x_{v_2} x_{v_3}`. -/
def fibNegPosIdx1 (r _d t : Nat) : Nat :=
  (t * Nat.fib r) / Nat.fib (r + 1)

/-- Second positive block index overlapped by the `t`-th negative block. -/
def fibNegPosIdx2 (r _d t : Nat) : Nat :=
  ((t + 1) * Nat.fib r - 1) / Nat.fib (r + 1)

/-- Optional third positive block index attached to the `t`-th negative block (`P - 1` when `t = Q - 1`
and `P ≥ 1`, else `fibNegPosIdx2 r d t`). -/
def fibNegPosIdx3 (r d t : Nat) : Nat :=
  let P := (posList (fibSturmianWord r d)).length
  let Q := (negList (fibSturmianWord r d)).length
  if t + 1 = Q then P - 1 else fibNegPosIdx2 r d t

/-- All three positive block indices assigned to `t < Q` lie strictly below `P`. -/
theorem fibNegPosIdx_lt {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d) {t : Nat}
    (ht : t < (negList (fibSturmianWord r d)).length) :
    let P := (posList (fibSturmianWord r d)).length
    fibNegPosIdx1 r d t < P ∧ fibNegPosIdx2 r d t < P ∧ fibNegPosIdx3 r d t < P := by
  have hfr_pos : 0 < Nat.fib r := by
    have : Nat.fib 2 ≤ Nat.fib r := Nat.fib_mono hr
    norm_num at this; omega
  have hfr1_pos : 0 < Nat.fib (r + 1) := by
    have : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
    omega
  have hbal := fibSturmianWord_weight_balance (r := r) (d := d) (by omega)
  dsimp only at hbal
  rw [fibSturmianWord_posWeight_eq, fibSturmianWord_negWeight_eq] at hbal
  have hPQ := fibSturmianWord_pos_neg_nonempty hr hd
  have h2_lt : ((t + 1) * Nat.fib r - 1) < (posList (fibSturmianWord r d)).length * Nat.fib (r + 1) := by
    have hmul : (t + 1) * Nat.fib r ≤ (negList (fibSturmianWord r d)).length * Nat.fib r :=
      Nat.mul_le_mul_right _ ht
    have hpos : 0 < (t + 1) * Nat.fib r := Nat.mul_pos (Nat.succ_pos t) hfr_pos
    omega
  have h1_lt : t * Nat.fib r < (posList (fibSturmianWord r d)).length * Nat.fib (r + 1) := by
    have : t * Nat.fib r ≤ (t + 1) * Nat.fib r - 1 := by
      have : (t + 1) * Nat.fib r = t * Nat.fib r + Nat.fib r := by ring
      omega
    omega
  dsimp only
  refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm (Nat.fib (r + 1))]; exact h1_lt),
    Nat.div_lt_of_lt_mul (by rw [mul_comm (Nat.fib (r + 1))]; exact h2_lt), ?_⟩
  unfold fibNegPosIdx3
  dsimp only
  split_ifs
  · omega
  · exact Nat.div_lt_of_lt_mul (by rw [mul_comm (Nat.fib (r + 1))]; exact h2_lt)

/-- Every positive block index `u < P` is covered by at least one negative block `t < Q` via
`{fibNegPosIdx1 r d t, fibNegPosIdx2 r d t, fibNegPosIdx3 r d t}`. -/
theorem fibNegPosIdx_covers_all_pos {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (u : Nat) (hu : u < (posList (fibSturmianWord r d)).length) :
    ∃ t < (negList (fibSturmianWord r d)).length,
      u = fibNegPosIdx1 r d t ∨ u = fibNegPosIdx2 r d t ∨ u = fibNegPosIdx3 r d t := by
  let P := (posList (fibSturmianWord r d)).length
  let Q := (negList (fibSturmianWord r d)).length
  have hfr_pos : 0 < Nat.fib r := by
    have : Nat.fib 2 ≤ Nat.fib r := Nat.fib_mono hr
    norm_num at this; omega
  have hfr_le : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_mono (by omega)
  have hfr1_pos : 0 < Nat.fib (r + 1) := by omega
  have hbal := fibSturmianWord_weight_balance (r := r) (d := d) (by omega)
  dsimp only at hbal
  rw [fibSturmianWord_posWeight_eq, fibSturmianWord_negWeight_eq] at hbal
  have hPQ := fibSturmianWord_pos_neg_nonempty hr hd
  by_cases hlast : u = P - 1
  · refine ⟨Q - 1, by omega, Or.inr (Or.inr ?_)⟩
    unfold fibNegPosIdx3
    have : Q - 1 + 1 = Q := by omega
    simp [this, hlast, P, Q]
  · have hu_lt : u + 1 < P := by dsimp only [P] at *; omega
    have hstart_lt : u * Nat.fib (r + 1) < Q * Nat.fib r := by
      have h1 : (u + 2) * Nat.fib (r + 1) ≤ P * Nat.fib (r + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (u + 2) * Nat.fib (r + 1) = u * Nat.fib (r + 1) + 2 * Nat.fib (r + 1) := by ring
      dsimp only [P, Q] at *
      omega
    let t := (u * Nat.fib (r + 1)) / Nat.fib r
    have ht_lt : t < Q :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm (Nat.fib r)]; exact hstart_lt)
    have hmul_le : t * Nat.fib r ≤ u * Nat.fib (r + 1) := Nat.div_mul_le_self _ _
    have hmul_gt : u * Nat.fib (r + 1) < (t + 1) * Nat.fib r := by
      have hrem : u * Nat.fib (r + 1) = Nat.fib r * t + u * Nat.fib (r + 1) % Nat.fib r :=
        (Nat.div_add_mod _ _).symm
      have hmod : u * Nat.fib (r + 1) % Nat.fib r < Nat.fib r := Nat.mod_lt _ hfr_pos
      have : (t + 1) * Nat.fib r = Nat.fib r * t + Nat.fib r := by ring
      omega
    have hhi_ge : u * Nat.fib (r + 1) ≤ (t + 1) * Nat.fib r - 1 := by omega
    have hhi_lt : (t + 1) * Nat.fib r - 1 < (u + 1) * Nat.fib (r + 1) := by
      have : (t + 1) * Nat.fib r = t * Nat.fib r + Nat.fib r := by ring
      have : (u + 1) * Nat.fib (r + 1) = u * Nat.fib (r + 1) + Nat.fib (r + 1) := by ring
      omega
    have hidx2 : fibNegPosIdx2 r d t = u := by
      unfold fibNegPosIdx2
      have hge' : u ≤ ((t + 1) * Nat.fib r - 1) / Nat.fib (r + 1) :=
        (Nat.le_div_iff_mul_le hfr1_pos).mpr hhi_ge
      have hlt' : ((t + 1) * Nat.fib r - 1) / Nat.fib (r + 1) < u + 1 :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm (Nat.fib (r + 1))]; exact hhi_lt)
      omega
    exact ⟨t, ht_lt, Or.inr (Or.inl hidx2.symm)⟩

/-- Helper: look up the `k`-th base-4 digit (`k < P * F_{r+1}`) inside a pair of positive block
values `a₁` (at block `u₁`), `a₂` (at block `u₂`), `a₃` (at block `u₃`), given block index `u` and
offset `off`. -/
def posDigitMatch (r d t : Nat) (b a₁ a₂ a₃ : Nat) : Bool :=
  let Fp := Nat.fib (r + 1)
  let Fm := Nat.fib r
  let Q := (negList (fibSturmianWord r d)).length
  let u1 := fibNegPosIdx1 r d t
  let u2 := fibNegPosIdx2 r d t
  let u3 := fibNegPosIdx3 r d t
  -- Every digit `off < F_r` of negative block `t` corresponds to global digit `pos = t * F_r + off`
  let negOk := (List.range Fm).all fun off =>
    let g := t * Fm + off
    let blk := g / Fp
    let loc := g % Fp
    let aval := if blk = u1 then a₁ else a₂
    decide (base4Digit b off = base4Digit aval loc)
  -- Any trailing positive digits in `u1, u2, u3` at global position `≥ Q * F_r` must equal `0`
  let trailOk :=
    (List.range Fp).all fun loc =>
      (if u1 * Fp + loc ≥ Q * Fm then decide (base4Digit a₁ loc = 0) else true) &&
      (if u2 * Fp + loc ≥ Q * Fm then decide (base4Digit a₂ loc = 0) else true) &&
      (if u3 * Fp + loc ≥ Q * Fm then decide (base4Digit a₃ loc = 0) else true)
  negOk && trailOk

/-- **Boolean 4-Tensor Selector (`fibTensor4Selector`):**
Selects precisely the 4-tensor monomials `x_{j, b} x_{i₁, a₁} x_{i₂, a₂} x_{i₃, a₃}` corresponding
to valid digit-matching hyperedges of `fibSturmianWord r d`. When plugged into the depth-2
4-tensor Subset-Sum axiom `tensor4SubsetSumPoly F N (-1)` via the selector variables `z_{i,j,k,ℓ}`,
every single term is a `0/1`-weighted 4-tensor monomial! -/
def fibTensor4Selector {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (v₀ v₁ v₂ v₃ : WordVar (fibSturmianWord r d)) : Bool :=
  let w := fibSturmianWord r d
  let nl := negList w
  let pl := posList w
  (List.finRange nl.length).any fun t =>
    let hlt := fibNegPosIdx_lt hr hd t.isLt
    decide (v₀.1 = nl[t.val]'t.isLt) &&
    decide (v₁.1 = pl[fibNegPosIdx1 r d t.val]'hlt.1) &&
    decide (v₂.1 = pl[fibNegPosIdx2 r d t.val]'hlt.2.1) &&
    decide (v₃.1 = pl[fibNegPosIdx3 r d t.val]'hlt.2.2) &&
    posDigitMatch r d t.val v₀.2.val v₁.2.val v₂.2.val v₃.2.val

/-- **Specialized 4-Tensor Polynomial (`fibTensor4Poly F r d hr hd`):**
The exact specialization of `1 + ∑ z_{v₀,v₁,v₂,v₃} x_{v₀} x_{v₁} x_{v₂} x_{v₃}` at
`z = fibTensor4Selector hr hd` over `WordVar (fibSturmianWord r d)`. -/
noncomputable def fibTensor4Poly (F : Type) [CommRing F] {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    MvPolynomial (WordVar (fibSturmianWord r d)) F :=
  1 + ∑ v₀ : WordVar (fibSturmianWord r d),
      ∑ v₁ : WordVar (fibSturmianWord r d),
      ∑ v₂ : WordVar (fibSturmianWord r d),
      ∑ v₃ : WordVar (fibSturmianWord r d),
        if fibTensor4Selector hr hd v₀ v₁ v₂ v₃ then
          MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂ * MvPolynomial.X v₃
        else 0

/-- Helper: active hyperedge predicate on a positive/negative monomial pair `(p, q)` at negative
block `t < Q`. -/
def fibHyperedgeMatches {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (p : PosMono (fibSturmianWord r d) Finset.univ)
    (q : NegMono (fibSturmianWord r d) Finset.univ)
    (t : Fin (negList (fibSturmianWord r d)).length) : Bool :=
  let w := fibSturmianWord r d
  let nl := negList w
  let pl := posList w
  let hlt := fibNegPosIdx_lt hr hd t.isLt
  have hj_mem : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
    rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
  have hi1_mem : pl[fibNegPosIdx1 r d t.val]'hlt.1 ∈ posIndices w Finset.univ := by
    rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.1)
  have hi2_mem : pl[fibNegPosIdx2 r d t.val]'hlt.2.1 ∈ posIndices w Finset.univ := by
    rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.1)
  have hi3_mem : pl[fibNegPosIdx3 r d t.val]'hlt.2.2 ∈ posIndices w Finset.univ := by
    rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.2)
  posDigitMatch r d t.val (q ⟨_, hj_mem⟩).val (p ⟨_, hi1_mem⟩).val
    (p ⟨_, hi2_mem⟩).val (p ⟨_, hi3_mem⟩).val

/-- Explicit support Finset of `combineWordMono w Finset.univ p q`: one variable per block
`i : Fin d`. -/
def wordPairSupport {d : Nat} {w : WordSig d} (_hw : IsNonzeroWord w)
    (p : PosMono w Finset.univ) (q : NegMono w Finset.univ) : Finset (WordVar w) :=
  (posIndices w Finset.univ).attach.image (fun i => ⟨i.1, p i⟩) ∪
  (negIndices w Finset.univ).attach.image (fun j => ⟨j.1, q j⟩)

/-- Helper: `combineWordMono w Finset.univ p q` equals `setExp (wordPairSupport hw p q)`. -/
theorem combineWordMono_eq_setExp {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w)
    (p : PosMono w Finset.univ) (q : NegMono w Finset.univ) :
    combineWordMono w Finset.univ p q = setExp (wordPairSupport hw p q) := by
  classical
  ext ⟨i, a⟩
  unfold combineWordMono posMonoExp negMonoExp setExp wordPairSupport
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  have hpos_sum : (∑ x : posIndices w Finset.univ,
      (Finsupp.single (⟨x.1, p x⟩ : WordVar w) 1) ⟨i, a⟩) =
      if h : i ∈ posIndices w Finset.univ then if a = p ⟨i, h⟩ then 1 else 0 else 0 := by
    by_cases hi : i ∈ posIndices w Finset.univ
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i, hi⟩ : posIndices w Finset.univ)]
      · by_cases ha : a = p ⟨i, hi⟩
        · subst ha; simp
        · simp only [ha, ↓reduceIte, Finsupp.single_apply]
          have hne : (⟨i, p ⟨i, hi⟩⟩ : WordVar w) ≠ ⟨i, a⟩ := fun heq =>
            ha (eq_of_heq (Sigma.mk.inj heq).2).symm
          simp [hne]
      · intro x _ hne
        have hne' : (⟨x.1, p x⟩ : WordVar w) ≠ ⟨i, a⟩ := fun heq =>
          hne (Subtype.ext (Sigma.mk.inj heq).1)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne' : (⟨x.1, p x⟩ : WordVar w) ≠ ⟨i, a⟩ := fun heq =>
        hi ((Sigma.mk.inj heq).1 ▸ x.2)
      simp [hne']
  have hneg_sum : (∑ x : negIndices w Finset.univ,
      (Finsupp.single (⟨x.1, q x⟩ : WordVar w) 1) ⟨i, a⟩) =
      if h : i ∈ negIndices w Finset.univ then if a = q ⟨i, h⟩ then 1 else 0 else 0 := by
    by_cases hi : i ∈ negIndices w Finset.univ
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨i, hi⟩ : negIndices w Finset.univ)]
      · by_cases ha : a = q ⟨i, hi⟩
        · subst ha; simp
        · simp only [ha, ↓reduceIte, Finsupp.single_apply]
          have hne : (⟨i, q ⟨i, hi⟩⟩ : WordVar w) ≠ ⟨i, a⟩ := fun heq =>
            ha (eq_of_heq (Sigma.mk.inj heq).2).symm
          simp [hne]
      · intro x _ hne
        have hne' : (⟨x.1, q x⟩ : WordVar w) ≠ ⟨i, a⟩ := fun heq =>
          hne (Subtype.ext (Sigma.mk.inj heq).1)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne' : (⟨x.1, q x⟩ : WordVar w) ≠ ⟨i, a⟩ := fun heq =>
        hi ((Sigma.mk.inj heq).1 ▸ x.2)
      simp [hne']
  rw [hpos_sum, hneg_sum]
  let U : Finset (WordVar w) :=
    (posIndices w Finset.univ).attach.image (fun x => (⟨x.1, p x⟩ : WordVar w)) ∪
    (negIndices w Finset.univ).attach.image (fun x => (⟨x.1, q x⟩ : WordVar w))
  have hmem : (⟨i, a⟩ : WordVar w) ∈ U ↔
      (∃ h : i ∈ posIndices w Finset.univ, a = p ⟨i, h⟩) ∨
      (∃ h : i ∈ negIndices w Finset.univ, a = q ⟨i, h⟩) := by
    dsimp only [U]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro (⟨i', hi', heq⟩ | ⟨i', hi', heq⟩)
      · obtain ⟨rfl, ha⟩ := Sigma.mk.inj heq
        exact Or.inl ⟨hi', (eq_of_heq ha).symm⟩
      · obtain ⟨rfl, ha⟩ := Sigma.mk.inj heq
        exact Or.inr ⟨hi', (eq_of_heq ha).symm⟩
    · rintro (⟨hi, rfl⟩ | ⟨hi, rfl⟩)
      · exact Or.inl ⟨i, hi, rfl⟩
      · exact Or.inr ⟨i, hi, rfl⟩
  have hsingle_sum : (∑ x ∈ U, (Finsupp.single x 1) ⟨i, a⟩) =
      if (⟨i, a⟩ : WordVar w) ∈ U then 1 else 0 := by
    by_cases hm : (⟨i, a⟩ : WordVar w) ∈ U
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i, a⟩]
      · simp
      · intro y _ hne; simp [hne]
      · intro hnot; exact absurd hm hnot
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : y ≠ ⟨i, a⟩ := fun heq => hm (heq ▸ hy)
      simp [hne]
  change _ = ∑ x ∈ U, (Finsupp.single x 1) ⟨i, a⟩
  rw [hsingle_sum]
  have hnz := hw i
  by_cases hp : i ∈ posIndices w Finset.univ
  · have hnotn : i ∉ negIndices w Finset.univ := by
      intro hn
      have := (Finset.mem_filter.mp hp).2
      have := (Finset.mem_filter.mp hn).2
      omega
    simp only [hp, hnotn, ↓reduceDIte, add_zero]
    by_cases ha : a = p ⟨i, hp⟩
    · have hm : (⟨i, a⟩ : WordVar w) ∈ U := hmem.mpr (Or.inl ⟨hp, ha⟩)
      subst ha
      simp only [hm, ↓reduceIte]
    · have hnm : (⟨i, a⟩ : WordVar w) ∉ U := by
        intro hm
        rcases hmem.mp hm with ⟨_, h⟩ | ⟨hn, _⟩
        · exact ha h
        · exact hnotn hn
      simp only [ha, hnm, ↓reduceIte]
  · have hn : i ∈ negIndices w Finset.univ := by
      simp only [posIndices, negIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      omega
    simp only [hp, hn, ↓reduceDIte, zero_add]
    by_cases ha : a = q ⟨i, hn⟩
    · have hm : (⟨i, a⟩ : WordVar w) ∈ U := hmem.mpr (Or.inr ⟨hn, ha⟩)
      subst ha
      simp only [hm, ↓reduceIte]
    · have hnm : (⟨i, a⟩ : WordVar w) ∉ U := by
        intro hm
        rcases hmem.mp hm with ⟨hp', _⟩ | ⟨_, h⟩
        · exact hp hp'
        · exact ha h
      simp only [ha, hnm, ↓reduceIte]

/-- Any subset `T ⊆ wordPairSupport hw p q` satisfies `BlockAtMostOne (finsetBoolVec T)`. -/
theorem blockAtMostOne_of_subset_wordPairSupport {d : Nat} {w : WordSig d} (hw : IsNonzeroWord w)
    (p : PosMono w Finset.univ) (q : NegMono w Finset.univ)
    {T : Finset (WordVar w)} (hT : T ⊆ wordPairSupport hw p q) :
    BlockAtMostOne (finsetBoolVec T) := by
  intro i a₁ a₂ h1 h2
  have hm1 := hT (of_decide_eq_true h1)
  have hm2 := hT (of_decide_eq_true h2)
  unfold wordPairSupport at hm1 hm2
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm1 hm2
  rcases hm1 with ⟨i₁, hi₁, heq1⟩ | ⟨i₁, hi₁, heq1⟩ <;>
    rcases hm2 with ⟨i₂, hi₂, heq2⟩ | ⟨i₂, hi₂, heq2⟩
  · obtain ⟨rfl, ha1⟩ := Sigma.mk.inj heq1
    obtain ⟨rfl, ha2⟩ := Sigma.mk.inj heq2
    exact (eq_of_heq ha1).symm.trans (eq_of_heq ha2)
  · obtain ⟨rfl, _⟩ := Sigma.mk.inj heq1
    obtain ⟨rfl, _⟩ := Sigma.mk.inj heq2
    have := (Finset.mem_filter.mp hi₁).2
    have := (Finset.mem_filter.mp hi₂).2
    omega
  · obtain ⟨rfl, _⟩ := Sigma.mk.inj heq1
    obtain ⟨rfl, _⟩ := Sigma.mk.inj heq2
    have := (Finset.mem_filter.mp hi₁).2
    have := (Finset.mem_filter.mp hi₂).2
    omega
  · obtain ⟨rfl, ha1⟩ := Sigma.mk.inj heq1
    obtain ⟨rfl, ha2⟩ := Sigma.mk.inj heq2
    exact (eq_of_heq ha1).symm.trans (eq_of_heq ha2)

/-- Predicate stating that negative block `t`'s hyperedge matches `(p, q)` AND all 4 of its
endpoints lie in `T`. -/
def fibHyperedgeActive {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (p : PosMono (fibSturmianWord r d) Finset.univ)
    (q : NegMono (fibSturmianWord r d) Finset.univ)
    (T : Finset (WordVar (fibSturmianWord r d)))
    (t : Fin (negList (fibSturmianWord r d)).length) : Prop :=
  let w := fibSturmianWord r d
  let nl := negList w
  let pl := posList w
  let hlt := fibNegPosIdx_lt hr hd t.isLt
  have hj_mem : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
    rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
  have hi1_mem : pl[fibNegPosIdx1 r d t.val]'hlt.1 ∈ posIndices w Finset.univ := by
    rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.1)
  have hi2_mem : pl[fibNegPosIdx2 r d t.val]'hlt.2.1 ∈ posIndices w Finset.univ := by
    rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.1)
  have hi3_mem : pl[fibNegPosIdx3 r d t.val]'hlt.2.2 ∈ posIndices w Finset.univ := by
    rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.2)
  fibHyperedgeMatches hr hd p q t = true ∧
  (⟨nl[t.val]'t.isLt, q ⟨_, hj_mem⟩⟩ : WordVar w) ∈ T ∧
  (⟨pl[fibNegPosIdx1 r d t.val]'hlt.1, p ⟨_, hi1_mem⟩⟩ : WordVar w) ∈ T ∧
  (⟨pl[fibNegPosIdx2 r d t.val]'hlt.2.1, p ⟨_, hi2_mem⟩⟩ : WordVar w) ∈ T ∧
  (⟨pl[fibNegPosIdx3 r d t.val]'hlt.2.2, p ⟨_, hi3_mem⟩⟩ : WordVar w) ∈ T

/-- Number of active matching hyperedges of `(p, q)` contained in `T`. -/
noncomputable def fibActiveCount {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (p : PosMono (fibSturmianWord r d) Finset.univ)
    (q : NegMono (fibSturmianWord r d) Finset.univ)
    (T : Finset (WordVar (fibSturmianWord r d))) : Nat :=
  letI := Classical.decPred (fibHyperedgeActive hr hd p q T)
  ((Finset.univ : Finset (Fin (negList (fibSturmianWord r d)).length)).filter
    (fibHyperedgeActive hr hd p q T)).card

/-- Exact evaluation of `fibTensor4Poly` on `finsetBoolVec T` for any subset
`T ⊆ wordPairSupport hw p q`: it equals `1 + fibActiveCount hr hd p q T`. -/
theorem eval_fibTensor4Poly_on_subset {F : Type} [Field F] {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (p : PosMono (fibSturmianWord r d) Finset.univ)
    (q : NegMono (fibSturmianWord r d) Finset.univ)
    {T : Finset (WordVar (fibSturmianWord r d))}
    (hT : T ⊆ wordPairSupport (fibSturmianWord_isNonzero (by omega)) p q) :
    MvPolynomial.eval (wordBoolVec (F := F) (finsetBoolVec T)) (fibTensor4Poly F hr hd) =
      ((fibActiveCount hr hd p q T + 1 : Nat) : F) := by
  classical
  let w := fibSturmianWord r d
  let nl := negList w
  let pl := posList w
  let hw := fibSturmianWord_isNonzero (r := r) (d := d) (by omega)
  have hT_unique : ∀ (i : Fin d) (a : Fin (4 ^ (w i).natAbs)),
      (⟨i, a⟩ : WordVar w) ∈ T →
      (∀ hi : i ∈ posIndices w Finset.univ, a = p ⟨i, hi⟩) ∧
      (∀ hi : i ∈ negIndices w Finset.univ, a = q ⟨i, hi⟩) := by
    intro i a hm
    have hm' := hT hm
    unfold wordPairSupport at hm'
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hm'
    constructor
    · intro hi
      rcases hm' with ⟨i', hi', heq⟩ | ⟨i', hi', heq⟩
      · obtain ⟨rfl, ha⟩ := Sigma.mk.inj heq; exact (eq_of_heq ha).symm
      · obtain ⟨rfl, _⟩ := Sigma.mk.inj heq
        have h1 : 0 < w i' := (Finset.mem_filter.mp hi).2
        have h2 : w i' < 0 := (Finset.mem_filter.mp hi').2
        omega
    · intro hi
      rcases hm' with ⟨i', hi', heq⟩ | ⟨i', hi', heq⟩
      · obtain ⟨rfl, _⟩ := Sigma.mk.inj heq
        have h1 : w i' < 0 := (Finset.mem_filter.mp hi).2
        have h2 : 0 < w i' := (Finset.mem_filter.mp hi').2
        omega
      · obtain ⟨rfl, ha⟩ := Sigma.mk.inj heq; exact (eq_of_heq ha).symm
  unfold fibTensor4Poly
  simp only [map_add, map_one, map_sum, Nat.cast_add, Nat.cast_one]
  rw [add_comm]
  congr 1
  have hterm : ∀ v₀ v₁ v₂ v₃ : WordVar w,
      MvPolynomial.eval (wordBoolVec (F := F) (finsetBoolVec T))
        (if fibTensor4Selector hr hd v₀ v₁ v₂ v₃ = true then
          MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂ * MvPolynomial.X v₃
        else 0) =
      if fibTensor4Selector hr hd v₀ v₁ v₂ v₃ = true ∧ v₀ ∈ T ∧ v₁ ∈ T ∧ v₂ ∈ T ∧ v₃ ∈ T
      then (1 : F) else 0 := by
    intro v₀ v₁ v₂ v₃
    by_cases hs : fibTensor4Selector hr hd v₀ v₁ v₂ v₃ = true
    · simp only [hs, ↓reduceIte, map_mul, MvPolynomial.eval_X, wordBoolVec, boolToField, finsetBoolVec, true_and]
      by_cases h0 : v₀ ∈ T <;> by_cases h1 : v₁ ∈ T <;> by_cases h2 : v₂ ∈ T <;> by_cases h3 : v₃ ∈ T <;>
        simp [h0, h1, h2, h3]
    · simp [hs]
  simp_rw [hterm]
  let vOfT : Fin nl.length → WordVar w × WordVar w × WordVar w × WordVar w := fun t =>
    let hlt := fibNegPosIdx_lt hr hd t.isLt
    have hj_mem : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
      rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
    have hi1_mem : pl[fibNegPosIdx1 r d t.val]'hlt.1 ∈ posIndices w Finset.univ := by
      rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.1)
    have hi2_mem : pl[fibNegPosIdx2 r d t.val]'hlt.2.1 ∈ posIndices w Finset.univ := by
      rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.1)
    have hi3_mem : pl[fibNegPosIdx3 r d t.val]'hlt.2.2 ∈ posIndices w Finset.univ := by
      rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.2)
    (⟨nl[t.val]'t.isLt, q ⟨_, hj_mem⟩⟩,
     ⟨pl[fibNegPosIdx1 r d t.val]'hlt.1, p ⟨_, hi1_mem⟩⟩,
     ⟨pl[fibNegPosIdx2 r d t.val]'hlt.2.1, p ⟨_, hi2_mem⟩⟩,
     ⟨pl[fibNegPosIdx3 r d t.val]'hlt.2.2, p ⟨_, hi3_mem⟩⟩)
  let actSet := (Finset.univ : Finset (Fin nl.length)).filter fun t =>
    let x := vOfT t
    fibHyperedgeMatches hr hd p q t = true ∧
      x.1 ∈ T ∧ x.2.1 ∈ T ∧ x.2.2.1 ∈ T ∧ x.2.2.2 ∈ T
  have hprod_sum : (∑ v₀ : WordVar w, ∑ v₁ : WordVar w, ∑ v₂ : WordVar w, ∑ v₃ : WordVar w,
      if fibTensor4Selector hr hd v₀ v₁ v₂ v₃ = true ∧ v₀ ∈ T ∧ v₁ ∈ T ∧ v₂ ∈ T ∧ v₃ ∈ T
      then (1 : F) else 0) =
      ∑ x : WordVar w × WordVar w × WordVar w × WordVar w,
        if fibTensor4Selector hr hd x.1 x.2.1 x.2.2.1 x.2.2.2 = true ∧
          x.1 ∈ T ∧ x.2.1 ∈ T ∧ x.2.2.1 ∈ T ∧ x.2.2.2 ∈ T
        then (1 : F) else 0 := by
    simp only [Fintype.sum_prod_type]
  rw [hprod_sum, ← Finset.sum_filter]
  have hfilter_eq : (Finset.univ.filter fun x : WordVar w × WordVar w × WordVar w × WordVar w =>
      fibTensor4Selector hr hd x.1 x.2.1 x.2.2.1 x.2.2.2 = true ∧
        x.1 ∈ T ∧ x.2.1 ∈ T ∧ x.2.2.1 ∈ T ∧ x.2.2.2 ∈ T) =
      actSet.image vOfT := by
    ext ⟨v₀, v₁, v₂, v₃⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, actSet]
    constructor
    · rintro ⟨hsel, h0, h1, h2, h3⟩
      unfold fibTensor4Selector at hsel
      rw [List.any_eq_true] at hsel
      rcases hsel with ⟨t, _, ht_ok⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht_ok
      rcases ht_ok with ⟨⟨⟨⟨heq0, heq1⟩, heq2⟩, heq3⟩, hpm⟩
      have hlt := fibNegPosIdx_lt hr hd t.isLt
      have hj_mem : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
        rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
      have hi1_mem : pl[fibNegPosIdx1 r d t.val]'hlt.1 ∈ posIndices w Finset.univ := by
        rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.1)
      have hi2_mem : pl[fibNegPosIdx2 r d t.val]'hlt.2.1 ∈ posIndices w Finset.univ := by
        rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.1)
      have hi3_mem : pl[fibNegPosIdx3 r d t.val]'hlt.2.2 ∈ posIndices w Finset.univ := by
        rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.2)
      have hv0 : v₀ = ⟨nl[t.val]'t.isLt, q ⟨_, hj_mem⟩⟩ := by
        rcases v₀ with ⟨i, a⟩; dsimp only at heq0; subst heq0
        exact Sigma.ext rfl (heq_of_eq ((hT_unique _ a h0).2 hj_mem))
      have hv1 : v₁ = ⟨pl[fibNegPosIdx1 r d t.val]'hlt.1, p ⟨_, hi1_mem⟩⟩ := by
        rcases v₁ with ⟨i, a⟩; dsimp only at heq1; subst heq1
        exact Sigma.ext rfl (heq_of_eq ((hT_unique _ a h1).1 hi1_mem))
      have hv2 : v₂ = ⟨pl[fibNegPosIdx2 r d t.val]'hlt.2.1, p ⟨_, hi2_mem⟩⟩ := by
        rcases v₂ with ⟨i, a⟩; dsimp only at heq2; subst heq2
        exact Sigma.ext rfl (heq_of_eq ((hT_unique _ a h2).1 hi2_mem))
      have hv3 : v₃ = ⟨pl[fibNegPosIdx3 r d t.val]'hlt.2.2, p ⟨_, hi3_mem⟩⟩ := by
        rcases v₃ with ⟨i, a⟩; dsimp only at heq3; subst heq3
        exact Sigma.ext rfl (heq_of_eq ((hT_unique _ a h3).1 hi3_mem))
      have htuple : vOfT t = (v₀, v₁, v₂, v₃) := by
        dsimp only [vOfT]; rw [← hv0, ← hv1, ← hv2, ← hv3]
      refine ⟨t, ⟨?_, ?_, ?_, ?_, ?_⟩, htuple⟩
      · unfold fibHyperedgeMatches
        have hpm' := hpm
        rw [hv0, hv1, hv2, hv3] at hpm'
        exact hpm'
      · rw [htuple]; exact h0
      · rw [htuple]; exact h1
      · rw [htuple]; exact h2
      · rw [htuple]; exact h3
    · rintro ⟨t, ⟨hmatch, h0, h1, h2, h3⟩, htuple⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := htuple
      refine ⟨?_, h0, h1, h2, h3⟩
      unfold fibTensor4Selector
      rw [List.any_eq_true]
      refine ⟨t, List.mem_finRange t, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hmatch⟩
  have hvOfT_inj : Function.Injective vOfT := by
    intro t₁ t₂ heq
    have h1 := congrArg (fun x => x.1.1) heq
    dsimp only [vOfT] at h1
    have hnd := negList_nodup w
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  rw [hfilter_eq, Finset.sum_image (fun _ _ _ _ h => hvOfT_inj h), Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  unfold fibActiveCount
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, actSet, vOfT, fibHyperedgeActive]
  rfl

/-- Helper: reconstruct the unique matching positive monomial `fibMatchPos hr hd q : PosMono`
from any `q : NegMono (fibSturmianWord r d) Finset.univ` by packing the `Q * F_r` base-4 digits of
`q` into the `P` positive blocks (padding trailing digits with `0`). -/
def fibMatchPos {r d : Nat} (_hr : 2 ≤ r) (_hd : 3 ≤ d)
    (q : NegMono (fibSturmianWord r d) Finset.univ) :
    PosMono (fibSturmianWord r d) Finset.univ := fun i =>
  let w := fibSturmianWord r d
  let pl := posList w
  let nl := negList w
  let Fp := Nat.fib (r + 1)
  let Fm := Nat.fib r
  let u := pl.idxOf i.1
  let digitAt : Nat → Nat := fun loc =>
    let g := u * Fp + loc
    let t := g / Fm
    let off := g % Fm
    if ht : t < nl.length then
      have hj_mem : nl[t]'ht ∈ negIndices w Finset.univ := by
        rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem ht)
      base4Digit (q ⟨_, hj_mem⟩).val off
    else 0
  let val := ∑ loc ∈ Finset.range Fp, digitAt loc * 4 ^ loc
  have hval_lt : val < 4 ^ (w i.1).natAbs := by
    rw [fibSturmianWord_pos_natAbs i.2]
    have hbound : ∀ k : Nat, (∑ loc ∈ Finset.range k, digitAt loc * 4 ^ loc) < 4 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ]
          have hd_lt : digitAt k ≤ 3 := by
            dsimp only [digitAt]
            split_ifs
            · exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num : 0 < 4))
            · omega
          have hpow : 4 ^ (k + 1) = 4 ^ k + 3 * 4 ^ k := by rw [pow_succ]; ring
          have hmul : digitAt k * 4 ^ k ≤ 3 * 4 ^ k := Nat.mul_le_mul_right _ hd_lt
          omega
    exact hbound Fp
  ⟨val, hval_lt⟩

/-- Helper: extracting the `loc`-th base-4 digit of a weighted base-4 sum recovers `f loc`. -/
theorem base4Digit_sum {k : Nat} (f : Nat → Nat) (hf : ∀ j < k, f j < 4) :
    ∀ loc < k, base4Digit (∑ j ∈ Finset.range k, f j * 4 ^ j) loc = f loc := by
  intro loc hloc
  have hsplit : (∑ j ∈ Finset.range k, f j * 4 ^ j) =
      (∑ j ∈ Finset.range loc, f j * 4 ^ j) +
        f loc * 4 ^ loc +
        4 ^ (loc + 1) * (∑ j ∈ Finset.range (k - (loc + 1)), f (loc + 1 + j) * 4 ^ j) := by
    have h1 := Finset.sum_range_add (fun j => f j * 4 ^ j) (loc + 1) (k - (loc + 1))
    have hlen : loc + 1 + (k - (loc + 1)) = k := by omega
    rw [hlen] at h1
    rw [h1, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  have hlow : (∑ j ∈ Finset.range loc, f j * 4 ^ j) < 4 ^ loc := by
    have hgen : ∀ m ≤ loc, (∑ j ∈ Finset.range m, f j * 4 ^ j) < 4 ^ m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ]
          have h1 := ih (by omega)
          have h2 : f m ≤ 3 := Nat.lt_succ_iff.mp (hf m (by omega))
          have h3 : f m * 4 ^ m ≤ 3 * 4 ^ m := Nat.mul_le_mul_right _ h2
          have h4 : 4 ^ (m + 1) = 4 ^ m + 3 * 4 ^ m := by rw [pow_succ]; ring
          omega
    exact hgen loc le_rfl
  unfold base4Digit
  rw [hsplit]
  set lo := ∑ j ∈ Finset.range loc, f j * 4 ^ j
  set hi := ∑ j ∈ Finset.range (k - (loc + 1)), f (loc + 1 + j) * 4 ^ j
  have hdiv : (lo + f loc * 4 ^ loc + 4 ^ (loc + 1) * hi) / 4 ^ loc = f loc + 4 * hi := by
    have heq : lo + f loc * 4 ^ loc + 4 ^ (loc + 1) * hi = lo + (f loc + 4 * hi) * 4 ^ loc := by
      rw [pow_succ]; ring
    rw [heq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf loc hloc)]

/-- **Exact Matching Characterization (`fibHyperedgeMatches_all_iff`):**
All `Q` negative-block hyperedges match `(p, q)` **if and only if** `p = fibMatchPos hr hd q`. -/
theorem fibHyperedgeMatches_all_iff {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (p : PosMono (fibSturmianWord r d) Finset.univ)
    (q : NegMono (fibSturmianWord r d) Finset.univ) :
    (∀ t : Fin (negList (fibSturmianWord r d)).length, fibHyperedgeMatches hr hd p q t = true) ↔
      p = fibMatchPos hr hd q := by
  let w := fibSturmianWord r d
  let nl := negList w
  let pl := posList w
  let Fp := Nat.fib (r + 1)
  let Fm := Nat.fib r
  have hfr_pos : 0 < Fm := by
    have : Nat.fib 2 ≤ Nat.fib r := Nat.fib_mono hr
    norm_num at this; omega
  have hfr_le : Fm ≤ Fp := Nat.fib_mono (by omega)
  have hfr1_pos : 0 < Fp := by omega
  have hmatch_digit : ∀ (u : Nat) (hu : u < pl.length) (loc : Nat) (hloc : loc < Fp),
      have hi_mem : pl[u]'hu ∈ posIndices w Finset.univ := by
        rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hu)
      base4Digit (fibMatchPos hr hd q ⟨pl[u]'hu, hi_mem⟩).val loc =
        if ht : (u * Fp + loc) / Fm < nl.length then
          have hj_mem : nl[(u * Fp + loc) / Fm]'ht ∈ negIndices w Finset.univ := by
            rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem ht)
          base4Digit (q ⟨_, hj_mem⟩).val ((u * Fp + loc) % Fm)
        else 0 := by
    intro u hu loc hloc hi_mem
    unfold fibMatchPos
    dsimp only
    have hidx : pl.idxOf (pl[u]'hu) = u := (posList_nodup w).idxOf_getElem u hu
    have hsum_eq : (∑ loc_1 ∈ Finset.range Fp,
        (if ht : (pl.idxOf (pl[u]'hu) * Fp + loc_1) / Fm < nl.length then
            base4Digit (q ⟨nl[(pl.idxOf (pl[u]'hu) * Fp + loc_1) / Fm]'ht, by
              rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem ht)⟩).val
              ((pl.idxOf (pl[u]'hu) * Fp + loc_1) % Fm)
          else 0) * 4 ^ loc_1) =
        ∑ loc_1 ∈ Finset.range Fp,
          (if ht : (u * Fp + loc_1) / Fm < nl.length then
            base4Digit (q ⟨nl[(u * Fp + loc_1) / Fm]'ht, by
              rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem ht)⟩).val
              ((u * Fp + loc_1) % Fm)
          else 0) * 4 ^ loc_1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hterm_eq : ∀ u₁ u₂ : Nat, u₁ = u₂ →
          (if ht : (u₁ * Fp + j) / Fm < nl.length then
              base4Digit (q ⟨nl[(u₁ * Fp + j) / Fm]'ht, by
                rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem ht)⟩).val
                ((u₁ * Fp + j) % Fm)
            else 0) =
          (if ht : (u₂ * Fp + j) / Fm < nl.length then
              base4Digit (q ⟨nl[(u₂ * Fp + j) / Fm]'ht, by
                rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem ht)⟩).val
                ((u₂ * Fp + j) % Fm)
            else 0) := by rintro _ _ rfl; rfl
      exact hterm_eq _ _ hidx
    rw [hsum_eq]
    refine base4Digit_sum _ (fun j _ => ?_) loc hloc
    split_ifs
    · exact Nat.mod_lt _ (by norm_num : 0 < 4)
    · norm_num
  constructor
  · intro hall
    funext ⟨i, hi⟩
    have hi_pl : i ∈ pl := List.mem_toFinset.mp (posList_toFinset w ▸ hi)
    let u := pl.idxOf i
    have hu : u < pl.length := List.idxOf_lt_length_of_mem hi_pl
    have hget_u : pl[u]'hu = i := List.getElem_idxOf hu
    apply Fin.ext
    apply eq_of_base4Digit_eq Fp
    · dsimp only [Fp]; rw [← fibSturmianWord_pos_natAbs hi]; exact (p ⟨i, hi⟩).isLt
    · dsimp only [Fp]; rw [← fibSturmianWord_pos_natAbs hi]; exact (fibMatchPos hr hd q ⟨i, hi⟩).isLt
    · intro loc hloc
      have hi_eq : (⟨pl[u]'hu, by rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hu)⟩ :
          posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext hget_u
      have hmd : base4Digit (fibMatchPos hr hd q ⟨i, hi⟩).val loc =
          if ht : (u * Fp + loc) / Fm < nl.length then
            have hj_mem : nl[(u * Fp + loc) / Fm]'ht ∈ negIndices w Finset.univ := by
              rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem ht)
            base4Digit (q ⟨_, hj_mem⟩).val ((u * Fp + loc) % Fm)
          else 0 := by
        have h := hmatch_digit u hu loc hloc
        dsimp only at h
        have hval_eq : (fibMatchPos hr hd q ⟨i, hi⟩).val =
            (fibMatchPos hr hd q ⟨pl[u]'hu, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hu)⟩).val :=
          congrArg (fun x : posIndices w Finset.univ => (fibMatchPos hr hd q x).val) hi_eq.symm
        rw [hval_eq]
        exact h
      rw [hmd]
      by_cases hlt_g : (u * Fp + loc) / Fm < nl.length
      · simp only [hlt_g, ↓reduceDIte]
        let t : Fin nl.length := ⟨(u * Fp + loc) / Fm, hlt_g⟩
        let off := (u * Fp + loc) % Fm
        have hoff : off < Fm := Nat.mod_lt _ hfr_pos
        have hg_eq : t.val * Fm + off = u * Fp + loc := by
          have := Nat.div_add_mod (u * Fp + loc) Fm
          dsimp only [t, off]; linarith
        have hblk : (t.val * Fm + off) / Fp = u := by
          rw [hg_eq, mul_comm u Fp, Nat.mul_add_div hfr1_pos, Nat.div_eq_of_lt hloc, add_zero]
        have hloc' : (t.val * Fm + off) % Fp = loc := by
          rw [hg_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hloc]
        have hht := hall t
        unfold fibHyperedgeMatches posDigitMatch at hht
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hht
        have hdig := hht.1 off hoff
        rw [hblk, hloc'] at hdig
        have hu_is : u = fibNegPosIdx1 r d t.val ∨ u = fibNegPosIdx2 r d t.val := by
          have hlo : t.val * Fm ≤ u * Fp + loc := by omega
          have hhi : u * Fp + loc ≤ (t.val + 1) * Fm - 1 := by
            have : (t.val + 1) * Fm = t.val * Fm + Fm := by ring
            omega
          have hge1 : fibNegPosIdx1 r d t.val ≤ u := by
            unfold fibNegPosIdx1
            have : (t.val * Fm) / Fp ≤ (u * Fp + loc) / Fp := Nat.div_le_div_right hlo
            rwa [mul_comm u Fp, Nat.mul_add_div hfr1_pos, Nat.div_eq_of_lt hloc, add_zero] at this
          have hle2 : u ≤ fibNegPosIdx2 r d t.val := by
            unfold fibNegPosIdx2
            have : (u * Fp + loc) / Fp ≤ ((t.val + 1) * Fm - 1) / Fp := Nat.div_le_div_right hhi
            rwa [mul_comm u Fp, Nat.mul_add_div hfr1_pos, Nat.div_eq_of_lt hloc, add_zero] at this
          have hdiff : fibNegPosIdx2 r d t.val ≤ fibNegPosIdx1 r d t.val + 1 := by
            unfold fibNegPosIdx1 fibNegPosIdx2
            have h1 : (t.val + 1) * Fm - 1 ≤ t.val * Fm + Fp := by
              have : (t.val + 1) * Fm = t.val * Fm + Fm := by ring
              omega
            have h2 := Nat.div_le_div_right (c := Fp) h1
            rwa [Nat.add_div_right _ hfr1_pos] at h2
          omega
        rcases hu_is with hu1 | hu2
        · simp only [hu1, ↓reduceIte] at hdig
          have hsub : (⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩ :
              posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext (by simp only [← hu1, hget_u])
          have hp_eq : (p ⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩).val =
              (p ⟨i, hi⟩).val := congrArg (fun x : posIndices w Finset.univ => (p x).val) hsub
          rw [hp_eq] at hdig
          exact hdig.symm
        · by_cases hu1 : u = fibNegPosIdx1 r d t.val
          · simp only [hu1, ↓reduceIte] at hdig
            have hsub : (⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, by
                rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩ :
                posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext (by simp only [← hu1, hget_u])
            have hp_eq : (p ⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, by
                rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩).val =
                (p ⟨i, hi⟩).val := congrArg (fun x : posIndices w Finset.univ => (p x).val) hsub
            rw [hp_eq] at hdig
            exact hdig.symm
          · simp only [hu1, ↓reduceIte] at hdig
            have hsub : (⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, by
                rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩ :
                posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext (by simp only [← hu2, hget_u])
            have hp_eq : (p ⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, by
                rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩).val =
                (p ⟨i, hi⟩).val := congrArg (fun x : posIndices w Finset.univ => (p x).val) hsub
            rw [hp_eq] at hdig
            exact hdig.symm
      · simp only [hlt_g, ↓reduceDIte]
        have hge_Q : u * Fp + loc ≥ nl.length * Fm := by
          by_contra hlt_prod
          push Not at hlt_prod
          exact hlt_g (Nat.div_lt_of_lt_mul (by rw [mul_comm Fm]; exact hlt_prod))
        obtain ⟨tval, ht_lt, hcov⟩ := fibNegPosIdx_covers_all_pos hr hd u hu
        let t : Fin nl.length := ⟨tval, ht_lt⟩
        have hht := hall t
        unfold fibHyperedgeMatches posDigitMatch at hht
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hht
        have htr := hht.2 loc hloc
        rcases hcov with hu1 | hu2 | hu3
        · have htr1 := htr.1.1
          have hge1 : fibNegPosIdx1 r d t.val * Fp + loc ≥ nl.length * Fm := by rw [← hu1]; exact hge_Q
          rw [ite_eq_left_iff.mpr (fun h => absurd hge1 h)] at htr1
          have hsub : (⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩ :
              posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext (by
                have : pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1 = pl[u]'hu := by
                  congr 1; exact hu1.symm
                exact this.trans hget_u)
          have hp_eq : (p ⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩).val =
              (p ⟨i, hi⟩).val := congrArg (fun x : posIndices w Finset.univ => (p x).val) hsub
          rw [hp_eq] at htr1
          exact of_decide_eq_true htr1
        · have htr2 := htr.1.2
          have hge2 : fibNegPosIdx2 r d t.val * Fp + loc ≥ nl.length * Fm := by rw [← hu2]; exact hge_Q
          rw [ite_eq_left_iff.mpr (fun h => absurd hge2 h)] at htr2
          have hsub : (⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩ :
              posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext (by
                have : pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1 = pl[u]'hu := by
                  congr 1; exact hu2.symm
                exact this.trans hget_u)
          have hp_eq : (p ⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩).val =
              (p ⟨i, hi⟩).val := congrArg (fun x : posIndices w Finset.univ => (p x).val) hsub
          rw [hp_eq] at htr2
          exact of_decide_eq_true htr2
        · have htr3 := htr.2
          have hge3 : fibNegPosIdx3 r d t.val * Fp + loc ≥ nl.length * Fm := by rw [← hu3]; exact hge_Q
          rw [ite_eq_left_iff.mpr (fun h => absurd hge3 h)] at htr3
          have hsub : (⟨pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩ :
              posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext (by
                have : pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2 = pl[u]'hu := by
                  congr 1; exact hu3.symm
                exact this.trans hget_u)
          have hp_eq : (p ⟨pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩).val =
              (p ⟨i, hi⟩).val := congrArg (fun x : posIndices w Finset.univ => (p x).val) hsub
          rw [hp_eq] at htr3
          exact of_decide_eq_true htr3
  · rintro rfl t
    unfold fibHyperedgeMatches posDigitMatch
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    have hlt := fibNegPosIdx_lt hr hd t.isLt
    constructor
    · intro off hoff
      let g := t.val * Fm + off
      let blk := g / Fp
      let loc := g % Fp
      have hloc : loc < Fp := Nat.mod_lt _ hfr1_pos
      have hg_re : blk * Fp + loc = g := by
        have := Nat.div_add_mod g Fp; dsimp only [blk, loc]; linarith
      have hg_div : g / Fm = t.val := by
        dsimp only [g]
        rw [mul_comm t.val Fm, Nat.mul_add_div hfr_pos, Nat.div_eq_of_lt hoff, add_zero]
      have hg_mod : g % Fm = off := by
        dsimp only [g]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hoff]
      have hblk_cases : blk = fibNegPosIdx1 r d t.val ∨ blk = fibNegPosIdx2 r d t.val := by
        have hlo : fibNegPosIdx1 r d t.val ≤ blk := by
          unfold fibNegPosIdx1; dsimp only [blk, g, Fm, Fp]
          exact Nat.div_le_div_right (by omega)
        have hhi : blk ≤ fibNegPosIdx2 r d t.val := by
          unfold fibNegPosIdx2; dsimp only [blk, g, Fm, Fp]
          exact Nat.div_le_div_right (by
            have : (t.val + 1) * Nat.fib r = t.val * Nat.fib r + Nat.fib r := by ring
            omega)
        have hdiff : fibNegPosIdx2 r d t.val ≤ fibNegPosIdx1 r d t.val + 1 := by
          unfold fibNegPosIdx1 fibNegPosIdx2
          have h1 : (t.val + 1) * Fm - 1 ≤ t.val * Fm + Fp := by
            have : (t.val + 1) * Fm = t.val * Fm + Fm := by ring
            omega
          have h2 := Nat.div_le_div_right (c := Fp) h1
          rwa [Nat.add_div_right _ hfr1_pos] at h2
        omega
      by_cases hb1 : blk = fibNegPosIdx1 r d t.val
      · have hite : (if blk = fibNegPosIdx1 r d t.val then
            (fibMatchPos hr hd q ⟨pl[fibNegPosIdx1 r d t.val]'hlt.1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.1)⟩).val
          else
            (fibMatchPos hr hd q ⟨pl[fibNegPosIdx2 r d t.val]'hlt.2.1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.1)⟩).val) =
          (fibMatchPos hr hd q ⟨pl[fibNegPosIdx1 r d t.val]'hlt.1, by
            rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.1)⟩).val :=
          ite_eq_left_iff.mpr (fun h => absurd hb1 h)
        change base4Digit (q _).val off = base4Digit _ loc
        rw [hite]
        have hmd := hmatch_digit (fibNegPosIdx1 r d t.val) hlt.1 loc hloc
        dsimp only at hmd
        rw [hmd, ← hb1, hg_re, hg_div, hg_mod]
        have ht_nl : t.val < nl.length := t.isLt
        simp only [ht_nl, ↓reduceDIte]
        rfl
      · have hite : (if blk = fibNegPosIdx1 r d t.val then
            (fibMatchPos hr hd q ⟨pl[fibNegPosIdx1 r d t.val]'hlt.1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.1)⟩).val
          else
            (fibMatchPos hr hd q ⟨pl[fibNegPosIdx2 r d t.val]'hlt.2.1, by
              rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.1)⟩).val) =
          (fibMatchPos hr hd q ⟨pl[fibNegPosIdx2 r d t.val]'hlt.2.1, by
            rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hlt.2.1)⟩).val :=
          ite_eq_right_iff.mpr (fun h => absurd h hb1)
        change base4Digit (q _).val off = base4Digit _ loc
        rw [hite]
        have hb2 : blk = fibNegPosIdx2 r d t.val := hblk_cases.resolve_left hb1
        have hmd := hmatch_digit (fibNegPosIdx2 r d t.val) hlt.2.1 loc hloc
        dsimp only at hmd
        rw [hmd, ← hb2, hg_re, hg_div, hg_mod]
        have ht_nl : t.val < nl.length := t.isLt
        simp only [ht_nl, ↓reduceDIte]
        rfl
    · intro loc hloc
      have hzero : ∀ (u : Nat) (hu : u < pl.length),
          u * Fp + loc ≥ nl.length * Fm →
          base4Digit (fibMatchPos hr hd q ⟨pl[u]'hu, by
            rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem hu)⟩).val loc = 0 := by
        intro u hu hge
        have hmd := hmatch_digit u hu loc hloc
        dsimp only at hmd
        rw [hmd]
        have hnot : ¬ ((u * Fp + loc) / Fm < nl.length) := by
          intro hlt'
          have h1 : (u * Fp + loc) / Fm + 1 ≤ nl.length := hlt'
          have h2 := Nat.div_add_mod (u * Fp + loc) Fm
          have h3 := Nat.mod_lt (u * Fp + loc) hfr_pos
          have h4 : ((u * Fp + loc) / Fm + 1) * Fm ≤ nl.length * Fm :=
            Nat.mul_le_mul_right _ h1
          nlinarith
        simp only [hnot, ↓reduceDIte]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · split_ifs with hge
        · exact decide_eq_true (hzero _ hlt.1 hge)
        · rfl
      · split_ifs with hge
        · exact decide_eq_true (hzero _ hlt.2.1 hge)
        · rfl
      · split_ifs with hge
        · exact decide_eq_true (hzero _ hlt.2.2 hge)
        · rfl

/-- `fibMatchPos hr hd` is injective: distinct negative monomials `q₁ ≠ q₂` induce distinct
matched positive monomials. -/
theorem fibMatchPos_injective {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d) :
    Function.Injective (fibMatchPos (r := r) (d := d) hr hd) := by
  intro q₁ q₂ heq
  let w := fibSturmianWord r d
  let nl := negList w
  let pl := posList w
  let Fp := Nat.fib (r + 1)
  let Fm := Nat.fib r
  have hfr_pos : 0 < Fm := by
    have : Nat.fib 2 ≤ Nat.fib r := Nat.fib_mono hr
    norm_num at this; omega
  have hfr1_pos : 0 < Fp := by
    have : Fm ≤ Fp := Nat.fib_mono (by omega); omega
  have h1 := (fibHyperedgeMatches_all_iff hr hd (fibMatchPos hr hd q₁) q₁).mpr rfl
  have h2 := (fibHyperedgeMatches_all_iff hr hd (fibMatchPos hr hd q₂) q₂).mpr rfl
  rw [← heq] at h2
  funext ⟨j, hj⟩
  have hj_nl : j ∈ nl := List.mem_toFinset.mp (negList_toFinset w ▸ hj)
  let tval := nl.idxOf j
  have ht : tval < nl.length := List.idxOf_lt_length_of_mem hj_nl
  have hget_t : nl[tval]'ht = j := List.getElem_idxOf ht
  let t : Fin nl.length := ⟨tval, ht⟩
  have hm1 := h1 t
  have hm2 := h2 t
  unfold fibHyperedgeMatches posDigitMatch at hm1 hm2
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hm1 hm2
  apply Fin.ext
  apply eq_of_base4Digit_eq Fm
  · dsimp only [Fm]; rw [← fibSturmianWord_neg_natAbs hj]; exact (q₁ ⟨j, hj⟩).isLt
  · dsimp only [Fm]; rw [← fibSturmianWord_neg_natAbs hj]; exact (q₂ ⟨j, hj⟩).isLt
  · intro off hoff
    have hd1 := hm1.1 off hoff
    have hd2 := hm2.1 off hoff
    have hsub : (⟨nl[t.val]'t.isLt, by
        rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)⟩ :
        negIndices w Finset.univ) = ⟨j, hj⟩ := Subtype.ext hget_t
    have hq1 : (q₁ ⟨nl[t.val]'t.isLt, by
        rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)⟩).val =
        (q₁ ⟨j, hj⟩).val := congrArg (fun x : negIndices w Finset.univ => (q₁ x).val) hsub
    have hq2 : (q₂ ⟨nl[t.val]'t.isLt, by
        rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)⟩).val =
        (q₂ ⟨j, hj⟩).val := congrArg (fun x : negIndices w Finset.univ => (q₂ x).val) hsub
    rw [hq1] at hd1
    rw [hq2] at hd2
    exact hd1.trans hd2.symm

/-- **Exact `imbalPDMatrix` Formula for the Multilinear Inverse of `fibTensor4Poly`
(`imbalPDMatrix_fibTensor4_inv_eq`):**
Over every field `F` with `HasInvertibleUpTo F ((negList (fibSturmianWord r d)).length + 1)`,
let `M` be **any** multilinear polynomial on `WordVar (fibSturmianWord r d)` that inverts
`fibTensor4Poly F hr hd` on all `BlockAtMostOne` Boolean assignments. Then for every `(p, q)`:
`(imbalPDMatrix (fibSturmianWord r d) Finset.univ M) p q =
  if p = fibMatchPos hr hd q then (-1)^Q * (Q + 1)⁻¹ else 0`. -/
theorem imbalPDMatrix_fibTensor4_inv_eq {F : Type} [Field F] {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (hinv : HasInvertibleUpTo F ((negList (fibSturmianWord r d)).length + 1))
    {M : MvPolynomial (WordVar (fibSturmianWord r d)) F} (hM : IsMultilinearPoly M)
    (hinv_bool : ∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
      MvPolynomial.eval (wordBoolVec (F := F) a) (fibTensor4Poly F hr hd) *
        MvPolynomial.eval (wordBoolVec (F := F) a) M = 1)
    (p : PosMono (fibSturmianWord r d) Finset.univ)
    (q : NegMono (fibSturmianWord r d) Finset.univ) :
    imbalPDMatrix (fibSturmianWord r d) Finset.univ M p q =
      if p = fibMatchPos hr hd q then
        (-1 : F) ^ (negList (fibSturmianWord r d)).length *
          (((negList (fibSturmianWord r d)).length + 1 : Nat) : F)⁻¹
      else 0 := by
  classical
  let w := fibSturmianWord r d
  let nl := negList w
  let pl := posList w
  let hw := fibSturmianWord_isNonzero (r := r) (d := d) (by omega)
  let S := wordPairSupport hw p q
  let Spos : Finset (WordVar w) := (posIndices w Finset.univ).attach.image (fun i => ⟨i.1, p i⟩)
  let Sneg : Finset (WordVar w) := (negIndices w Finset.univ).attach.image (fun j => ⟨j.1, q j⟩)
  have hS_eq : S = Spos ∪ Sneg := rfl
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Spos, Sneg, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h1 h2
    rcases h1 with ⟨i, hi, rfl⟩
    rcases h2 with ⟨j, hj, heq⟩
    obtain ⟨rfl, _⟩ := Sigma.mk.inj heq
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    omega
  -- Exact active-hyperedge count function on `T ⊆ S`
  let actCount : Finset (WordVar w) → Nat := fun T => fibActiveCount hr hd p q T
  have hM_eval : ∀ T ⊆ S,
      MvPolynomial.eval (fun v => boolToField (F := F) (finsetBoolVec T v)) M =
        ((actCount T + 1 : Nat) : F)⁻¹ := by
    intro T hTS
    have hmul := hinv_bool (finsetBoolVec T) (blockAtMostOne_of_subset_wordPairSupport hw p q hTS)
    have hf := eval_fibTensor4Poly_on_subset (F := F) hr hd p q hTS
    change MvPolynomial.eval (wordBoolVec (F := F) (finsetBoolVec T)) (fibTensor4Poly F hr hd) *
        MvPolynomial.eval (fun v => boolToField (F := F) (finsetBoolVec T v)) M = 1 at hmul
    rw [hf] at hmul
    have hle : actCount T ≤ nl.length := by
      dsimp only [actCount, fibActiveCount]
      calc ((Finset.univ : Finset (Fin nl.length)).filter _).card
          ≤ (Finset.univ : Finset (Fin nl.length)).card := Finset.card_filter_le _ _
        _ = nl.length := Fintype.card_fin _
    have hnz : ((actCount T + 1 : Nat) : F) ≠ 0 := by
      dsimp only [nl, w] at hle
      exact hinv (actCount T + 1) (by omega) (by omega)
    calc MvPolynomial.eval (fun v => boolToField (F := F) (finsetBoolVec T v)) M
        = ((actCount T + 1 : Nat) : F)⁻¹ *
            (((actCount T + 1 : Nat) : F) *
              MvPolynomial.eval (fun v => boolToField (F := F) (finsetBoolVec T v)) M) := by
          rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
      _ = ((actCount T + 1 : Nat) : F)⁻¹ := by rw [hmul, mul_one]
  -- Apply Möbius inversion to `imbalPDMatrix`
  unfold imbalPDMatrix
  simp only [Matrix.of_apply]
  rw [combineWordMono_eq_setExp hw p q, multilinear_coeff_mobius hM S]
  have hrewrite : (∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) *
      MvPolynomial.eval (fun v => boolToField (F := F) (finsetBoolVec T v)) M) =
      ∑ T ∈ S.powerset, (-1 : F) ^ (S.card - T.card) * ((actCount T + 1 : Nat) : F)⁻¹ := by
    refine Finset.sum_congr rfl fun T hT => by rw [hM_eval T (Finset.mem_powerset.mp hT)]
  rw [hrewrite]
  by_cases hmatch : p = fibMatchPos hr hd q
  · simp only [hmatch, ↓reduceIte]
    have hall := (fibHyperedgeMatches_all_iff hr hd p q).mpr hmatch
    -- Split `S.powerset` as `Spos.powerset × Sneg.powerset`
    have hsplit_sum : (∑ T ∈ S.powerset,
        (-1 : F) ^ (S.card - T.card) * ((actCount T + 1 : Nat) : F)⁻¹) =
        ∑ Tpos ∈ Spos.powerset, (-1 : F) ^ (Spos.card - Tpos.card) *
          (∑ Tneg ∈ Sneg.powerset,
            (-1 : F) ^ (Sneg.card - Tneg.card) * ((actCount (Tpos ∪ Tneg) + 1 : Nat) : F)⁻¹) := by
      have hcardS : S.card = Spos.card + Sneg.card := Finset.card_union_of_disjoint hdisj
      have hbij : (∑ T ∈ S.powerset,
          (-1 : F) ^ (S.card - T.card) * ((actCount T + 1 : Nat) : F)⁻¹) =
          ∑ x ∈ Spos.powerset ×ˢ Sneg.powerset,
            (-1 : F) ^ (S.card - (x.1 ∪ x.2).card) * ((actCount (x.1 ∪ x.2) + 1 : Nat) : F)⁻¹ := by
        refine (Finset.sum_nbij (fun x : Finset (WordVar w) × Finset (WordVar w) => x.1 ∪ x.2)
          (fun x hx => Finset.mem_powerset.mpr (Finset.union_subset
            ((Finset.mem_powerset.mp (Finset.mem_product.mp hx).1).trans Finset.subset_union_left)
            ((Finset.mem_powerset.mp (Finset.mem_product.mp hx).2).trans Finset.subset_union_right)))
          (fun x₁ h1 x₂ h2 heq => by
            dsimp only at heq
            have hx1_l : x₁.1 = (x₁.1 ∪ x₁.2) ∩ Spos := by
              rw [Finset.union_inter_distrib_right,
                Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_product.mp h1).1),
                Finset.disjoint_iff_inter_eq_empty.mp
                  (hdisj.symm.mono_left (Finset.mem_powerset.mp (Finset.mem_product.mp h1).2)),
                Finset.union_empty]
            have hx2_l : x₂.1 = (x₂.1 ∪ x₂.2) ∩ Spos := by
              rw [Finset.union_inter_distrib_right,
                Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_product.mp h2).1),
                Finset.disjoint_iff_inter_eq_empty.mp
                  (hdisj.symm.mono_left (Finset.mem_powerset.mp (Finset.mem_product.mp h2).2)),
                Finset.union_empty]
            have hx1_r : x₁.2 = (x₁.1 ∪ x₁.2) ∩ Sneg := by
              rw [Finset.union_inter_distrib_right,
                Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_product.mp h1).2),
                Finset.disjoint_iff_inter_eq_empty.mp
                  (hdisj.mono_left (Finset.mem_powerset.mp (Finset.mem_product.mp h1).1)),
                Finset.empty_union]
            have hx2_r : x₂.2 = (x₂.1 ∪ x₂.2) ∩ Sneg := by
              rw [Finset.union_inter_distrib_right,
                Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_product.mp h2).2),
                Finset.disjoint_iff_inter_eq_empty.mp
                  (hdisj.mono_left (Finset.mem_powerset.mp (Finset.mem_product.mp h2).1)),
                Finset.empty_union]
            exact Prod.ext (by rw [hx1_l, heq, ← hx2_l]) (by rw [hx1_r, heq, ← hx2_r]))
          (fun T hT => ⟨(T ∩ Spos, T ∩ Sneg),
            Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
              Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
            by dsimp only
               rw [← Finset.inter_union_distrib_left]
               exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)⟩)
          (fun _ _ => rfl)).symm
      rw [hbij, Finset.sum_product]
      refine Finset.sum_congr rfl fun Tpos hTpos => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Tneg hTneg => ?_
      have hd' : Disjoint Tpos Tneg := hdisj.mono (Finset.mem_powerset.mp hTpos) (Finset.mem_powerset.mp hTneg)
      have hc1 : Tpos.card ≤ Spos.card := Finset.card_le_card (Finset.mem_powerset.mp hTpos)
      have hc2 : Tneg.card ≤ Sneg.card := Finset.card_le_card (Finset.mem_powerset.mp hTneg)
      rw [hcardS, Finset.card_union_of_disjoint hd']
      have hexp : Spos.card + Sneg.card - (Tpos.card + Tneg.card) =
          (Spos.card - Tpos.card) + (Sneg.card - Tneg.card) := by omega
      rw [hexp, pow_add]; ring
    rw [hsplit_sum]
    -- Every `Tpos ≠ Spos` gives inner sum `0` because some covered negative block `t` cannot fire
    rw [Finset.sum_eq_single Spos]
    · simp only [Nat.sub_self, pow_zero, one_mul]
      -- When `Tpos = Spos`, `actCount (Spos ∪ Tneg) = Tneg.card`!
      have hact_eq : ∀ Tneg ∈ Sneg.powerset, actCount (Spos ∪ Tneg) = Tneg.card := by
        intro Tneg hTneg
        have hTneg_sub : Tneg ⊆ Sneg := Finset.mem_powerset.mp hTneg
        let emb : Fin nl.length → WordVar w := fun t =>
          have hj_mem : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
            rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
          ⟨nl[t.val]'t.isLt, q ⟨_, hj_mem⟩⟩
        have hemb_inj : Function.Injective emb := by
          intro t₁ t₂ h
          have h1 := congrArg Sigma.fst h
          exact Fin.ext ((List.Nodup.getElem_inj_iff (negList_nodup w)).mp h1)
        let _ : DecidablePred (fibHyperedgeActive hr hd p q (Spos ∪ Tneg)) :=
          Classical.decPred _
        have himg : ((Finset.univ : Finset (Fin nl.length)).filter
            (fibHyperedgeActive hr hd p q (Spos ∪ Tneg))).image emb = Tneg := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            fibHyperedgeActive]
          constructor
          · rintro ⟨t, ⟨_, hmem, _, _, _⟩, rfl⟩
            rcases Finset.mem_union.mp hmem with hsp | htn
            · exfalso
              have hsn : emb t ∈ Sneg := Finset.mem_image.mpr
                ⟨⟨nl[t.val]'t.isLt, by rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)⟩,
                  Finset.mem_attach _ _, rfl⟩
              exact Finset.disjoint_left.mp hdisj hsp hsn
            · exact htn
          · intro hx
            have hx_sn : x ∈ Sneg := hTneg_sub hx
            simp only [Sneg, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx_sn
            rcases hx_sn with ⟨j, hj, rfl⟩
            have hj_nl : j ∈ nl := List.mem_toFinset.mp (negList_toFinset w ▸ hj)
            let tval := nl.idxOf j
            have ht : tval < nl.length := List.idxOf_lt_length_of_mem hj_nl
            have hget : nl[tval]'ht = j := List.getElem_idxOf ht
            let t : Fin nl.length := ⟨tval, ht⟩
            have hj_mem_t : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
              rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
            have hsub_t : (⟨nl[t.val]'t.isLt, hj_mem_t⟩ : negIndices w Finset.univ) = ⟨j, hj⟩ :=
              Subtype.ext hget
            have heq_x : emb t = ⟨j, q ⟨j, hj⟩⟩ := by
              dsimp only [emb]
              exact Sigma.ext hget (by
                have := congrArg (fun u : negIndices w Finset.univ => (⟨u.1, q u⟩ : WordVar w)) hsub_t
                exact (Sigma.mk.inj this).2)
            have hmem_t : (⟨nl[t.val]'t.isLt, q ⟨_, hj_mem_t⟩⟩ : WordVar w) ∈ Tneg := by
              change emb t ∈ Tneg; rw [heq_x]; exact hx
            refine ⟨t, ⟨hall t, Finset.mem_union_right _ hmem_t, ?_, ?_, ?_⟩, heq_x⟩
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, _⟩,
                  Finset.mem_attach _ _, rfl⟩)
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, _⟩,
                  Finset.mem_attach _ _, rfl⟩)
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨⟨pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2, _⟩,
                  Finset.mem_attach _ _, rfl⟩)
        dsimp only [actCount, fibActiveCount]
        calc ((Finset.univ.filter (fibHyperedgeActive hr hd p q (Spos ∪ Tneg))).card)
            = ((Finset.univ.filter (fibHyperedgeActive hr hd p q (Spos ∪ Tneg))).image emb).card :=
              (Finset.card_image_of_injective _ hemb_inj).symm
          _ = Tneg.card := by rw [himg]
      have hcard_Sneg : Sneg.card = nl.length := by
        have hinj_n : Function.Injective (fun j : negIndices w Finset.univ => (⟨j.1, q j⟩ : WordVar w)) := by
          intro j₁ j₂ h; exact Subtype.ext (congrArg Sigma.fst h)
        rw [Finset.card_image_of_injective _ hinj_n, Finset.card_attach, negList_length]
      have hsum_eq : (∑ Tneg ∈ Sneg.powerset,
          (-1 : F) ^ (Sneg.card - Tneg.card) * ((actCount (Spos ∪ Tneg) + 1 : Nat) : F)⁻¹) =
          ∑ Tneg ∈ Sneg.powerset, (-1 : F) ^ (Sneg.card - Tneg.card) * ((Tneg.card + 1 : Nat) : F)⁻¹ := by
        refine Finset.sum_congr rfl fun Tneg hTneg => by rw [hact_eq Tneg hTneg]
      rw [hsum_eq, powerset_alt_harmonic_sum Sneg (by rwa [hcard_Sneg]), hcard_Sneg]
    · intro Tpos hTpos hne
      have hsub := Finset.mem_powerset.mp hTpos
      obtain ⟨x, hxS, hxNot⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      simp only [Spos, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hxS
      rcases hxS with ⟨i, hi, rfl⟩
      have hi_pl : i ∈ pl := List.mem_toFinset.mp (posList_toFinset w ▸ hi)
      let u := pl.idxOf i
      have hu : u < pl.length := List.idxOf_lt_length_of_mem hi_pl
      have hget_u : pl[u]'hu = i := List.getElem_idxOf hu
      obtain ⟨tval, ht_lt, hcov⟩ := fibNegPosIdx_covers_all_pos hr hd u hu
      let t : Fin nl.length := ⟨tval, ht_lt⟩
      have hj_mem : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
        rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
      let v : WordVar w := ⟨nl[t.val]'t.isLt, q ⟨_, hj_mem⟩⟩
      have hv_Sneg : v ∈ Sneg := Finset.mem_image.mpr ⟨⟨_, hj_mem⟩, Finset.mem_attach _ _, rfl⟩
      have hzero_inner : (∑ Tneg ∈ Sneg.powerset,
          (-1 : F) ^ (Sneg.card - Tneg.card) * ((actCount (Tpos ∪ Tneg) + 1 : Nat) : F)⁻¹) = 0 := by
        apply powerset_alt_sum_eq_zero_of_indep Sneg v hv_Sneg
        intro Tneg hTneg_sub _
        congr 2
        dsimp only [actCount, fibActiveCount]
        congr 2
        ext t'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fibHyperedgeActive]
        by_cases hteq : t' = t
        · subst hteq
          have hnot_in : ∀ U ⊆ Sneg, (⟨i, p ⟨i, hi⟩⟩ : WordVar w) ∉ Tpos ∪ U := by
            intro U hU hm
            rcases Finset.mem_union.mp hm with hm1 | hm2
            · exact hxNot hm1
            · exact Finset.disjoint_left.mp hdisj
                (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) (hU hm2)
          have hi1_m : pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1 ∈ posIndices w Finset.univ := by
            rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          have hi2_m : pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1 ∈ posIndices w Finset.univ := by
            rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          have hi3_m : pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2 ∈ posIndices w Finset.univ := by
            rw [← posList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          have hfalse1 : ∀ U ⊆ Sneg,
              ¬ (fibHyperedgeMatches hr hd p q t = true ∧
                v ∈ Tpos ∪ U ∧
                (⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, p ⟨_, hi1_m⟩⟩ :
                  WordVar w) ∈ Tpos ∪ U ∧
                (⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, p ⟨_, hi2_m⟩⟩ :
                  WordVar w) ∈ Tpos ∪ U ∧
                (⟨pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2, p ⟨_, hi3_m⟩⟩ :
                  WordVar w) ∈ Tpos ∪ U) := by
            intro U hU ⟨_, _, hp1, hp2, hp3⟩
            rcases hcov with h1 | h2 | h3
            · have hget1 : pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1 = i :=
                (congrArg (fun idx => pl[idx]?) h1.symm |> fun _ => by
                  have : pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1 =
                      pl[u]'hu := by congr 1; exact h1.symm
                  exact this.trans hget_u)
              have heq : (⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, p ⟨_, hi1_m⟩⟩ : WordVar w) =
                  ⟨i, p ⟨i, hi⟩⟩ :=
                Sigma.ext hget1 (by
                  have hsub : (⟨pl[fibNegPosIdx1 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).1, hi1_m⟩ :
                      posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext hget1
                  exact (Sigma.mk.inj (congrArg (fun x : posIndices w Finset.univ => (⟨x.1, p x⟩ : WordVar w)) hsub)).2)
              exact hnot_in U hU (heq ▸ hp1)
            · have hget2 : pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1 = i := by
                have : pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1 =
                    pl[u]'hu := by congr 1; exact h2.symm
                exact this.trans hget_u
              have heq : (⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, p ⟨_, hi2_m⟩⟩ : WordVar w) =
                  ⟨i, p ⟨i, hi⟩⟩ :=
                Sigma.ext hget2 (by
                  have hsub : (⟨pl[fibNegPosIdx2 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.1, hi2_m⟩ :
                      posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext hget2
                  exact (Sigma.mk.inj (congrArg (fun x : posIndices w Finset.univ => (⟨x.1, p x⟩ : WordVar w)) hsub)).2)
              exact hnot_in U hU (heq ▸ hp2)
            · have hget3 : pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2 = i := by
                have : pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2 =
                    pl[u]'hu := by congr 1; exact h3.symm
                exact this.trans hget_u
              have heq : (⟨pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2, p ⟨_, hi3_m⟩⟩ : WordVar w) =
                  ⟨i, p ⟨i, hi⟩⟩ :=
                Sigma.ext hget3 (by
                  have hsub : (⟨pl[fibNegPosIdx3 r d t.val]'(fibNegPosIdx_lt hr hd t.isLt).2.2, hi3_m⟩ :
                      posIndices w Finset.univ) = ⟨i, hi⟩ := Subtype.ext hget3
                  exact (Sigma.mk.inj (congrArg (fun x : posIndices w Finset.univ => (⟨x.1, p x⟩ : WordVar w)) hsub)).2)
              exact hnot_in U hU (heq ▸ hp3)
          exact iff_of_false (hfalse1 (insert v Tneg) (Finset.insert_subset_iff.mpr ⟨hv_Sneg, hTneg_sub⟩))
            (hfalse1 Tneg hTneg_sub)
        · have hv_ne_j : (⟨nl[t'.val]'t'.isLt, q ⟨_, by
              rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t'.isLt)⟩⟩ :
              WordVar w) ≠ v := by
            intro h
            have h1 := congrArg Sigma.fst h
            exact hteq (Fin.ext ((List.Nodup.getElem_inj_iff (negList_nodup w)).mp h1))
          have hv_ne_pos : ∀ (k : Fin d) (hk : k ∈ posIndices w Finset.univ),
              (⟨k, p ⟨k, hk⟩⟩ : WordVar w) ≠ v := by
            intro k hk h
            have h1 := congrArg Sigma.fst h
            have := (Finset.mem_filter.mp hk).2
            have := (Finset.mem_filter.mp hj_mem).2
            dsimp only [v] at h1; rw [h1] at *; omega
          have hmem_iff : ∀ x : WordVar w, x ≠ v → (x ∈ Tpos ∪ insert v Tneg ↔ x ∈ Tpos ∪ Tneg) := by
            intro x hne; simp [Finset.mem_union, Finset.mem_insert, hne]
          rw [hmem_iff _ hv_ne_j, hmem_iff _ (hv_ne_pos _ _), hmem_iff _ (hv_ne_pos _ _),
            hmem_iff _ (hv_ne_pos _ _)]
      rw [hzero_inner, mul_zero]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr le_rfl) hnot
  · simp only [hmatch, ↓reduceIte]
    have hnot_all : ¬ (∀ t : Fin nl.length, fibHyperedgeMatches hr hd p q t = true) :=
      fun hall => hmatch ((fibHyperedgeMatches_all_iff hr hd p q).mp hall)
    push Not at hnot_all
    rcases hnot_all with ⟨t, ht_false⟩
    have hj_mem : nl[t.val]'t.isLt ∈ negIndices w Finset.univ := by
      rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t.isLt)
    let v : WordVar w := ⟨nl[t.val]'t.isLt, q ⟨_, hj_mem⟩⟩
    have hv_S : v ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨_, hj_mem⟩, Finset.mem_attach _ _, rfl⟩)
    apply powerset_alt_sum_eq_zero_of_indep S v hv_S
    intro T _ _
    congr 2
    dsimp only [actCount, fibActiveCount]
    congr 2
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fibHyperedgeActive]
    by_cases hteq : t' = t
    · subst hteq
      simp [ht_false]
    · have hv_ne_j : (⟨nl[t'.val]'t'.isLt, q ⟨_, by
          rw [← negList_toFinset]; exact List.mem_toFinset.mpr (List.getElem_mem t'.isLt)⟩⟩ :
          WordVar w) ≠ v := by
        intro h
        have h1 := congrArg Sigma.fst h
        exact hteq (Fin.ext ((List.Nodup.getElem_inj_iff (negList_nodup w)).mp h1))
      have hv_ne_pos : ∀ (k : Fin d) (hk : k ∈ posIndices w Finset.univ),
          (⟨k, p ⟨k, hk⟩⟩ : WordVar w) ≠ v := by
        intro k hk h
        have h1 := congrArg Sigma.fst h
        have := (Finset.mem_filter.mp hk).2
        have := (Finset.mem_filter.mp hj_mem).2
        dsimp only [v] at h1; rw [h1] at *; omega
      have hmem_iff : ∀ x : WordVar w, x ≠ v → (x ∈ insert v T ↔ x ∈ T) := by
        intro x hne; simp [Finset.mem_insert, hne]
      rw [hmem_iff _ hv_ne_j, hmem_iff _ (hv_ne_pos _ _), hmem_iff _ (hv_ne_pos _ _),
        hmem_iff _ (hv_ne_pos _ _)]

/-- **Full Column Rank & Imbalanced Relative-Rank Lower Bound for `1 / fibTensor4Poly`
(`fibTensor4_inv_relRank_ge`):**
Over every field `F` with `HasInvertibleUpTo F (d + 1)`, every multilinear polynomial `M` inverting
`fibTensor4Poly F hr hd` on `BlockAtMostOne` achieves exact full column rank
`2 ^ (2 * negWeight)` and relative rank `(1 / 2 : ℚ) ^ (3 * Nat.fib r) ≤ evalImbalancedRelRank F ... M`. -/
theorem fibTensor4_inv_relRank_ge {F : Type} [Field F] {r d : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (hinv : HasInvertibleUpTo F (d + 1))
    {M : MvPolynomial (WordVar (fibSturmianWord r d)) F} (hM : IsMultilinearPoly M)
    (hinv_bool : ∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
      MvPolynomial.eval (wordBoolVec (F := F) a) (fibTensor4Poly F hr hd) *
        MvPolynomial.eval (wordBoolVec (F := F) a) M = 1) :
    (imbalPDMatrix (fibSturmianWord r d) Finset.univ M).rank =
      2 ^ (2 * negWeight (fibSturmianWord r d) Finset.univ) ∧
    (1 / 2 : ℚ) ^ (3 * Nat.fib r) ≤
      evalImbalancedRelRank F (fibSturmianWord r d) Finset.univ M := by
  classical
  let w := fibSturmianWord r d
  let Q := (negList w).length
  have hQ_le : Q ≤ d := by
    dsimp only [Q]; rw [negList_length]
    exact (Finset.card_le_univ _).trans (by simp)
  have hinv_Q : HasInvertibleUpTo F (Q + 1) := fun m h1 hm => hinv m h1 (by omega)
  let c : F := (-1 : F) ^ Q * ((Q + 1 : Nat) : F)⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero Q (by norm_num)) (inv_ne_zero (hinv_Q (Q + 1) (by omega) le_rfl))
  have hmat := imbalPDMatrix_fibTensor4_inv_eq hr hd hinv_Q hM hinv_bool
  -- `imbalPDMatrix w univ M` has linearly independent columns (injective `mulVecLin`)!
  have hlin_inj : Function.Injective (Matrix.mulVecLin (imbalPDMatrix w Finset.univ M)) := by
    intro v₁ v₂ hmv
    funext q
    have hrow := congrFun hmv (fibMatchPos hr hd q)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hrow
    have hsum_single : ∀ v : NegMono w Finset.univ → F,
        (∑ q' : NegMono w Finset.univ, imbalPDMatrix w Finset.univ M (fibMatchPos hr hd q) q' * v q') =
          c * v q := by
      intro v
      rw [Finset.sum_eq_single q]
      · rw [hmat]; simp only [↓reduceIte]; rfl
      · intro q' _ hne
        have hne' : fibMatchPos hr hd q ≠ fibMatchPos hr hd q' := fun heq =>
          hne (fibMatchPos_injective hr hd heq.symm)
        rw [hmat]; simp only [hne', ↓reduceIte, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ q) hnot
    rw [hsum_single v₁, hsum_single v₂] at hrow
    exact mul_left_cancel₀ hc_ne hrow
  have hrank : (imbalPDMatrix w Finset.univ M).rank = Fintype.card (NegMono w Finset.univ) := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hlin_inj, Module.finrank_pi]
  have hcard_neg : Fintype.card (NegMono w Finset.univ) = 2 ^ (2 * negWeight w Finset.univ) := by
    unfold NegMono negWeight
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_coe_sort (negIndices w Finset.univ) (fun j => 4 ^ (w j).natAbs)]
    have h4 : ∀ j : Fin d, 4 ^ (w j).natAbs = 2 ^ (2 * (w j).natAbs) := fun j => by
      have : (4 : Nat) = 2 ^ 2 := by norm_num
      rw [this, ← pow_mul]
    simp_rw [h4, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  rw [hcard_neg] at hrank
  refine ⟨hrank, ?_⟩
  -- Deduce `evalImbalancedRelRank ≥ (1/2)^(3 * Nat.fib r)` from
  -- `posWeight - negWeight < Nat.fib (r + 2) ≤ 3 * Nat.fib r`
  have hbal := fibSturmianWord_weight_balance (r := r) (d := d) (by omega)
  dsimp only at hbal
  have htot := totalAbsWeight_eq_pos_add_neg (fibSturmianWord_isNonzero (r := r) (d := d) (by omega)) Finset.univ
  have hfib_bd : Nat.fib (r + 1) + Nat.fib r ≤ 3 * Nat.fib r := by
    have hle : Nat.fib (r + 1) ≤ 2 * Nat.fib r := by
      have hsub : r = (r - 1) + 1 := by omega
      have hfib1 : Nat.fib (r + 1) = Nat.fib r + Nat.fib (r - 1) := by
        conv_lhs => rw [hsub]; rw [Nat.fib_add_two]
        rw [← hsub]; ring
      have hmono : Nat.fib (r - 1) ≤ Nat.fib r := Nat.fib_mono (by omega)
      omega
    omega
  have hdiff_le : posWeight w Finset.univ - negWeight w Finset.univ ≤ 3 * Nat.fib r := by
    dsimp only [w]; omega
  unfold evalImbalancedRelRank
  rw [hrank, htot]
  have hexp_eq : 2 * negWeight w Finset.univ + (posWeight w Finset.univ - negWeight w Finset.univ) =
      posWeight w Finset.univ + negWeight w Finset.univ := by dsimp only [w]; omega
  have hdiv : ((2 ^ (2 * negWeight w Finset.univ) : Nat) : ℚ) /
      ((2 : ℚ) ^ (posWeight w Finset.univ + negWeight w Finset.univ)) =
      (1 / 2 : ℚ) ^ (posWeight w Finset.univ - negWeight w Finset.univ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← hexp_eq, pow_add, one_div, inv_pow]
    field_simp
  rw [hdiv]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiff_le

/-! ## Section 3: Unconditional `AC⁰-ml-IPS` Lower Bound for the Depth-2 4-Tensor Axiom (`GHT '22`) -/

/-- **General `LST` Set-Multilinear Lower Bound from Imbalanced Relative Rank
(`lst_setMultilinear_lb_of_relRank`):**
Any well-formed `SetMultilinAlgCircuit F (fibSturmianWord r d)` of product-depth `≤ Δ` computing a
polynomial with `evalImbalancedRelRank ≥ (1/2)^(3 * Nat.fib r)` obeys the full `LST` lower bound
`2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size` and `(4 ^ Nat.fib (r + 2)) ^ (Λ - 3) ≤ C.size ^ 6`. -/
theorem lst_setMultilinear_lb_of_relRank {F : Type} [Field F] {r d Δ Λ : Nat}
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hΛ : 4 ≤ Λ)
    (hK : 4 * Λ * lstBeta Λ Δ ≤ Nat.fib r) (hd_ge : Λ * lstBeta Λ Δ ≤ d)
    (C : SetMultilinAlgCircuit F (fibSturmianWord r d)) (hWF : C.WellFormed)
    (hpd : C.prodDepth ≤ Δ) (hws : C.wireSet C.out = Finset.univ)
    (hrel : (1 / 2 : ℚ) ^ (3 * Nat.fib r) ≤
      evalImbalancedRelRank F (fibSturmianWord r d) Finset.univ C.eval) :
    2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size ∧
      (4 ^ Nat.fib (r + 2)) ^ (Λ - 3) ≤ C.size ^ 6 := by
  have h1 : 2 ^ (Nat.fib r * (Λ - 3)) ≤ C.size := by
    by_contra hlt
    push Not at hlt
    have hsize_le : (C.size : ℚ) ≤ (2 : ℚ) ^ (Nat.fib r * Λ) := by
      have hnat : C.size ≤ 2 ^ (Nat.fib r * Λ) :=
        (Nat.le_of_lt hlt).trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left _ (by omega)))
      exact_mod_cast hnat
    have hout_lt : C.out < C.gates.length := by
      rcases hWF.2 with h0 | hlt_g
      · exfalso
        have hws0 : C.wireSet C.out = ∅ := by
          unfold SetMultilinAlgCircuit.wireSet
          have : C.gates[C.out]? = none := List.getElem?_eq_none (by omega)
          simp [this]
        rw [hws] at hws0
        exact Finset.Nonempty.ne_empty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hws0
      · exact hlt_g
    have hne : (C.wireSet C.out).Nonempty := by rw [hws]; exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hub := lst_setMultilinear_relRank_ub hr (by omega) hK C hWF hsize_le Δ hΔ le_rfl
      C.out hout_lt hpd hne
    rw [hws, Finset.card_univ, Fintype.card_fin] at hub
    have hβ_pos : 1 ≤ lstBeta Λ Δ := lstBeta_pos (by omega) Δ
    have hcomb : ((1 / 2 : ℚ) ^ (3 * Nat.fib r)) ^ lstBeta Λ Δ ≤
        (C.size : ℚ) ^ lstBeta Λ Δ * (1 / 2 : ℚ) ^ (Nat.fib r * d) :=
      (pow_le_pow_left₀ (by positivity) hrel _).trans hub
    rw [← pow_mul] at hcomb
    have hexp_split : 3 * Nat.fib r * lstBeta Λ Δ + Nat.fib r * (Λ - 3) * lstBeta Λ Δ ≤
        Nat.fib r * d := by
      have h1 : 3 * Nat.fib r * lstBeta Λ Δ + Nat.fib r * (Λ - 3) * lstBeta Λ Δ =
          Nat.fib r * (Λ * lstBeta Λ Δ) := by
        have : 3 + (Λ - 3) = Λ := by omega
        calc 3 * Nat.fib r * lstBeta Λ Δ + Nat.fib r * (Λ - 3) * lstBeta Λ Δ
            = Nat.fib r * ((3 + (Λ - 3)) * lstBeta Λ Δ) := by ring
          _ = Nat.fib r * (Λ * lstBeta Λ Δ) := by rw [this]
      rw [h1]
      exact Nat.mul_le_mul_left _ hd_ge
    have hstep2 : (1 / 2 : ℚ) ^ (Nat.fib r * d) ≤
        (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) *
          (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_split
    have hstep3 : (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) ≤
        (C.size : ℚ) ^ lstBeta Λ Δ *
          ((1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) *
            (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ)) :=
      hcomb.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    have hpos_c : (0 : ℚ) < (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) := by positivity
    have hstep4 : (1 : ℚ) ≤ (C.size : ℚ) ^ lstBeta Λ Δ *
        (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) := by
      have : (1 : ℚ) * (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) ≤
          ((C.size : ℚ) ^ lstBeta Λ Δ * (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ)) *
            (1 / 2 : ℚ) ^ (3 * Nat.fib r * lstBeta Λ Δ) := by
        linarith
      exact le_of_mul_le_mul_right this hpos_c
    have hlt_q : (C.size : ℚ) < (2 : ℚ) ^ (Nat.fib r * (Λ - 3)) := by exact_mod_cast hlt
    have hpow_lt : (C.size : ℚ) ^ lstBeta Λ Δ <
        ((2 : ℚ) ^ (Nat.fib r * (Λ - 3))) ^ lstBeta Λ Δ :=
      pow_lt_pow_left₀ hlt_q (Nat.cast_nonneg _) (by omega)
    rw [← pow_mul] at hpow_lt
    have hprod_lt : (C.size : ℚ) ^ lstBeta Λ Δ *
        (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) < 1 := by
      have hpos_r : (0 : ℚ) < (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) := by positivity
      have hm := mul_lt_mul_of_pos_right hpow_lt hpos_r
      have hcan : (2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) *
          (1 / 2 : ℚ) ^ (Nat.fib r * (Λ - 3) * lstBeta Λ Δ) = 1 := by
        rw [← mul_pow]; norm_num
      linarith
    linarith
  refine ⟨h1, ?_⟩
  have hfib_le : Nat.fib (r + 2) ≤ 3 * Nat.fib r := by
    have hfib2 : Nat.fib (r + 2) = Nat.fib (r + 1) + Nat.fib r := by rw [Nat.fib_add_two]; ring
    have hsub : r = (r - 1) + 1 := by omega
    have hfib1 : Nat.fib (r + 1) = Nat.fib r + Nat.fib (r - 1) := by
      conv_lhs => rw [hsub]; rw [Nat.fib_add_two]
      rw [← hsub]; ring
    have hmono : Nat.fib (r - 1) ≤ Nat.fib r := Nat.fib_mono (by omega)
    omega
  have h4 : (4 ^ Nat.fib (r + 2)) ^ (Λ - 3) ≤ (2 ^ (Nat.fib r * (Λ - 3))) ^ 6 := by
    have h4eq : (4 : Nat) = 2 ^ 2 := by norm_num
    rw [h4eq, ← pow_mul, ← pow_mul, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have : 2 * Nat.fib (r + 2) * (Λ - 3) ≤ 6 * Nat.fib r * (Λ - 3) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  exact h4.trans (Nat.pow_le_pow_left h1 6)

/-- Substitute each variable `v : Fin m` of a `ConstDepthAlgCircuit R m` by either a constant `c : R`
or a variable `w : Fin n`, preserving `WellFormed`, `prodDepth`, and exact `wireSize`. -/
def substVarOrConstCircuit {R : Type} {m n : Nat} (σ : Fin m → Sum R (Fin n))
    (C : ConstDepthAlgCircuit R m) : ConstDepthAlgCircuit R n where
  gates := C.gates.map fun g =>
    match g with
    | .const c => .const c
    | .var v => match σ v with | .inl c => .const c | .inr w => .var w
    | .sum ins => .sum ins
    | .prod ins => .prod ins
  out := C.out

/-- Exact specification of `substVarOrConstCircuit`: preserves `WellFormed`, `prodDepth`, and
`wireSize`, and commutes with polynomial evaluation. -/
theorem substVarOrConstCircuit_spec {R : Type} [CommRing R] {m n : Nat}
    (σ : Fin m → Sum R (Fin n)) (C : ConstDepthAlgCircuit R m) (hWF : C.WellFormed) :
    let C' := substVarOrConstCircuit σ C
    C'.WellFormed ∧
    C'.prodDepth = C.prodDepth ∧
    C'.wireSize = C.wireSize ∧
    C'.eval = MvPolynomial.aeval (fun v => match σ v with
      | .inl c => MvPolynomial.C c | .inr w => MvPolynomial.X w) C.eval := by
  let C' := substVarOrConstCircuit σ C
  have hlen : C'.gates.length = C.gates.length := List.length_map _
  have hWF' : C'.WellFormed := by
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i < C.gates.length := hlen ▸ hi
      have hgw := hWF.1 i hi'
      simp only [C', substVarOrConstCircuit, List.getElem_map]
      cases hg : C.gates[i]'hi' with
      | const _ => trivial
      | var v =>
          dsimp only
          cases hσ : σ v <;> simp [ConstDepthGate.WellFormed]
      | sum ins => rw [hg] at hgw; exact hgw
      | prod ins => rw [hg] at hgw; exact hgw
    · rcases hWF.2 with h0 | hlt
      · exact Or.inl (by simp [C', substVarOrConstCircuit, h0])
      · exact Or.inr (by simp [C', substVarOrConstCircuit, hlt])
  have hwire : C'.wireSize = C.wireSize := by
    unfold ConstDepthAlgCircuit.wireSize
    simp only [C', substVarOrConstCircuit, List.length_map, List.map_map]
    have hmap : (C.gates.map (ConstDepthGate.fanIn ∘ fun g =>
        match g with
        | .const c => .const c
        | .var v => match σ v with | .inl c => .const c | .inr w => .var w
        | .sum ins => .sum ins
        | .prod ins => .prod ins)) = C.gates.map ConstDepthGate.fanIn := by
      refine List.map_congr_left fun g _ => ?_
      cases g with
      | const _ => rfl
      | var v =>
          dsimp only [Function.comp_def]
          cases hσ : σ v <;> simp [ConstDepthGate.fanIn]
      | sum _ => rfl
      | prod _ => rfl
    rw [hmap]
  let φ : Fin m → MvPolynomial (Fin n) R := fun v =>
    match σ v with | .inl c => MvPolynomial.C c | .inr w => MvPolynomial.X w
  have hind : ∀ i < C.gates.length,
      C'.evalWire i = MvPolynomial.aeval φ (C.evalWire i) ∧
      C'.wireProdDepth i = C.wireProdDepth i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
        intro hi
        have hi' : i < C'.gates.length := hlen.symm ▸ hi
        have hgw := hWF.1 i hi
        rw [C'.evalWire_eq_gate hWF' hi', C.evalWire_eq_gate hWF hi,
          C'.wireProdDepth_eq_gate hWF' hi', C.wireProdDepth_eq_gate hWF hi]
        simp only [C', substVarOrConstCircuit, List.getElem_map]
        cases hg : C.gates[i]'hi with
        | const c => simp [evalConstDepthGate, gateProdDepth]
        | var v =>
            dsimp only [φ]
            cases hσ : σ v <;> simp [evalConstDepthGate, gateProdDepth, hσ]
        | sum ins =>
            rw [hg] at hgw
            dsimp only [evalConstDepthGate, gateProdDepth]
            have hev_list : (ins.map (polyAt C'.wireVals)).sum =
                MvPolynomial.aeval φ (ins.map (polyAt C.wireVals)).sum := by
              rw [map_list_sum, List.map_map]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              have hwi : w < i := hgw w hw
              exact (ih w hwi (hwi.trans hi)).1
            have hpd_list : ins.map (natAt C'.wireProdDepths) =
                ins.map (natAt C.wireProdDepths) := by
              refine List.map_congr_left fun w hw => ?_
              have hwi : w < i := hgw w hw
              exact (ih w hwi (hwi.trans hi)).2
            exact ⟨hev_list, congrArg listMax hpd_list⟩
        | prod ins =>
            rw [hg] at hgw
            dsimp only [evalConstDepthGate, gateProdDepth]
            have hev_list : (ins.map (polyAt C'.wireVals)).prod =
                MvPolynomial.aeval φ (ins.map (polyAt C.wireVals)).prod := by
              rw [map_list_prod, List.map_map]
              congr 1
              refine List.map_congr_left fun w hw => ?_
              have hwi : w < i := hgw w hw
              exact (ih w hwi (hwi.trans hi)).1
            have hpd_list : ins.map (natAt C'.wireProdDepths) =
                ins.map (natAt C.wireProdDepths) := by
              refine List.map_congr_left fun w hw => ?_
              have hwi : w < i := hgw w hw
              exact (ih w hwi (hwi.trans hi)).2
            exact ⟨hev_list, congrArg (fun l => listMax l + 1) hpd_list⟩
  rcases hWF.2 with h0 | hlt
  · have h0' : C'.gates.length = 0 := by omega
    have he1 : C'.eval = 0 := by
      change polyAt C'.wireVals C'.out = 0
      unfold polyAt
      have : C'.wireVals[C'.out]? = none := List.getElem?_eq_none (by simp [ConstDepthAlgCircuit.wireVals_length, h0'])
      simp [this]
    have he2 : C.eval = 0 := by
      change polyAt C.wireVals C.out = 0
      unfold polyAt
      have : C.wireVals[C.out]? = none := List.getElem?_eq_none (by simp [ConstDepthAlgCircuit.wireVals_length, h0])
      simp [this]
    have hp1 : C'.prodDepth = 0 := by
      change natAt C'.wireProdDepths C'.out = 0
      unfold natAt
      have hlen_pd : C'.wireProdDepths.length = 0 := by
        simp [ConstDepthAlgCircuit.wireProdDepths, prodDepthPrefix_length, h0']
      have : C'.wireProdDepths[C'.out]? = none := List.getElem?_eq_none (by omega)
      simp [this]
    have hp2 : C.prodDepth = 0 := by
      change natAt C.wireProdDepths C.out = 0
      unfold natAt
      have hlen_pd : C.wireProdDepths.length = 0 := by
        simp [ConstDepthAlgCircuit.wireProdDepths, prodDepthPrefix_length, h0]
      have : C.wireProdDepths[C.out]? = none := List.getElem?_eq_none (by omega)
      simp [this]
    exact ⟨hWF', by rw [hp1, hp2], hwire, by rw [he1, he2, map_zero]⟩
  · have h := hind C.out hlt
    exact ⟨hWF', h.2, hwire, h.1⟩

/-- **Specialization Map from `Fin (N + N ^ 4)` to `Sum F (Fin N)` (`tensor4SpecMap`):**
Fixes selector variables `z_{i,j,k,ℓ}` to their Boolean `fibTensor4Selector` constants and keeps
all `N` base variables `x_i` active. -/
def tensor4SpecMap (F : Type) [CommRing F] {r d N : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (e : WordVar (fibSturmianWord r d) ≃ Fin N) :
    Fin (N + N ^ 4) → Sum F (Fin N) := fun idx =>
  if h : idx.val < N then
    .inr ⟨idx.val, h⟩
  else
    let q := idx.val - N
    let l := q % N
    let k := (q / N) % N
    let j := (q / N / N) % N
    let i := (q / N / N / N) % N
    if hN : 0 < N then
      .inl (boolToField (F := F) (fibTensor4Selector hr hd
        (e.symm ⟨i, Nat.mod_lt _ hN⟩) (e.symm ⟨j, Nat.mod_lt _ hN⟩)
        (e.symm ⟨k, Nat.mod_lt _ hN⟩) (e.symm ⟨l, Nat.mod_lt _ hN⟩)))
    else .inl 0

/-- Helper: `tensor4SpecMap` recovers the exact selector bit on `tensor4ZIdx i j k l`. -/
theorem tensor4SpecMap_zIdx (F : Type) [CommRing F] {r d N : Nat} (hr : 2 ≤ r) (hd : 3 ≤ d)
    (e : WordVar (fibSturmianWord r d) ≃ Fin N)
    (i j k l : Fin N) :
    tensor4SpecMap F hr hd e (tensor4ZIdx i j k l) =
      .inl (boolToField (F := F) (fibTensor4Selector hr hd
        (e.symm i) (e.symm j) (e.symm k) (e.symm l))) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by have := i.isLt; omega)
  unfold tensor4SpecMap tensor4ZIdx
  dsimp only
  split_ifs with h1
  · omega
  · have hsub : N + (((i.val * N + j.val) * N + k.val) * N + l.val) - N =
        (((i.val * N + j.val) * N + k.val) * N + l.val) := by omega
    have hl : (((i.val * N + j.val) * N + k.val) * N + l.val) % N = l.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l.isLt]
    have hq1 : (((i.val * N + j.val) * N + k.val) * N + l.val) / N = (i.val * N + j.val) * N + k.val := by
      rw [mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt l.isLt, add_zero]
    have hk : ((i.val * N + j.val) * N + k.val) % N = k.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    have hq2 : ((i.val * N + j.val) * N + k.val) / N = i.val * N + j.val := by
      rw [mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, add_zero]
    have hj : (i.val * N + j.val) % N = j.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hq3 : (i.val * N + j.val) / N = i.val := by
      rw [mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, add_zero]
    have hi : i.val % N = i.val := Nat.mod_eq_of_lt i.isLt
    change Sum.inl (boolToField (F := F) (fibTensor4Selector hr hd
        (e.symm ⟨(N + (((i.val * N + j.val) * N + k.val) * N + l.val) - N) / N / N / N % N, _⟩)
        (e.symm ⟨(N + (((i.val * N + j.val) * N + k.val) * N + l.val) - N) / N / N % N, _⟩)
        (e.symm ⟨(N + (((i.val * N + j.val) * N + k.val) * N + l.val) - N) / N % N, _⟩)
        (e.symm ⟨(N + (((i.val * N + j.val) * N + k.val) * N + l.val) - N) % N, _⟩))) = _
    simp only [hsub, hl, hq1, hk, hq2, hj, hq3, hi, Fin.eta]

/-- Helper: specializing `tensor4SubsetSumPoly F N (-1)` via `tensor4SpecMap` and pulling back along
`e.symm` produces `fibTensor4Poly F hr hd` identically! -/
theorem tensor4SubsetSumPoly_spec_eq_fibTensor4Poly (F : Type) [CommRing F] {r d N : Nat}
    (hr : 2 ≤ r) (hd : 3 ≤ d)
    (e : WordVar (fibSturmianWord r d) ≃ Fin N) :
    let p_spec := MvPolynomial.aeval (fun v => match tensor4SpecMap F hr hd e v with
      | .inl c => MvPolynomial.C c | .inr w => MvPolynomial.X w) (tensor4SubsetSumPoly F N (-1))
    MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v))) p_spec =
      fibTensor4Poly F hr hd := by
  dsimp only
  unfold tensor4SubsetSumPoly fibTensor4Poly
  rw [map_sub, map_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_neg, map_one,
    sub_neg_eq_add, add_comm]
  congr 1
  simp only [map_sum, map_mul, MvPolynomial.aeval_X]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tensor4SpecMap_zIdx]
  have hx : ∀ u : Fin N, tensor4SpecMap F hr hd e (tensor4XIdx u) = .inr u := fun u => by
    unfold tensor4SpecMap tensor4XIdx
    simp only [u.isLt, ↓reduceDIte]
  rw [hx i, hx j, hx k, hx l]
  simp only [MvPolynomial.aeval_C, MvPolynomial.aeval_X, optVarEval]
  cases fibTensor4Selector hr hd (e.symm i) (e.symm j) (e.symm k) (e.symm l) <;>
    simp [boolToField]

/-- Generic evaluation-composition helper parameterized by abstract dimensions `m, k`. -/
private theorem eval_aeval_subst_opt {F : Type} [Field F] {m k : Nat} {d : Nat} {w : WordSig d}
    (σ : Fin m → F ⊕ Fin k) (g : Fin k → WordVar w) (a : WordVar w → Bool)
    (P : MvPolynomial (Fin m) F) :
    MvPolynomial.eval (wordBoolVec (F := F) a)
      (MvPolynomial.aeval (optVarEval (R := F) (fun v => some (g v)))
        (MvPolynomial.aeval (fun v => match σ v with
          | .inl c => MvPolynomial.C c | .inr u => MvPolynomial.X u) P)) =
      MvPolynomial.eval (fun idx => match σ idx with
        | .inl c => c | .inr v => boolToField (F := F) (a (g v))) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p idx hp =>
      simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      congr 1
      cases σ idx with
      | inl c => simp
      | inr v => simp [optVarEval, wordBoolVec]

/-- **GHT '22 Main Theorem (`ght22_depth2_tensor4_subset_sum_constDepth_ml_ips_lb`):**
Over every field `F` with `HasInvertibleUpTo F (d + 1)` (covering `[CharZero F]` such as `ℚ`, and
every prime field `ZMod p` with `d + 1 < p`), let `r ≥ 2`, `d ≥ 3`, `Δ ≥ 1`, `Λ ≥ 4` satisfy
`4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r` and `Λ * lstBeta Λ (2 * Δ) ≤ d`, and let
`e : WordVar (fibSturmianWord r d) ≃ Fin N` be any bijection onto `Fin N`.
Then for **every** constant-depth linear `IPS` refutation
`π : ConstDepthLinearIPSProof F Δ [tensor4SubsetSumPoly F N (-1)]` whose axiom multiplier
`C₀ := π.axMults[0]` evaluates to a multilinear polynomial after specializing the selector
variables `z` to `fibTensor4Selector`:
1. `2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C₀.wireSize`; and
2. Whenever `lstConvOverhead d ≤ 2 ^ Nat.fib r`:
   `2 ^ (Nat.fib r * (Λ - 4)) ≤ C₀.wireSize` and
   `(4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C₀.wireSize ^ 6`.

Crucially, unlike high-complexity determinantal axioms, `tensor4SubsetSumPoly F N (-1)` is itself
computed by the explicit **depth-2** (`prodDepth ≤ 1`) `O(N^4)` circuit `tensor4SubsetSumCircuit`. -/
theorem ght22_depth2_tensor4_subset_sum_constDepth_ml_ips_lb {F : Type} [Field F] {r d N Δ Λ : Nat}
    (hinv : HasInvertibleUpTo F (d + 1))
    (hr : 2 ≤ r) (hd : 3 ≤ d) (hΔ : 1 ≤ Δ) (hΛ : 4 ≤ Λ)
    (hK : 4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r)
    (hd_ge : Λ * lstBeta Λ (2 * Δ) ≤ d)
    (e : WordVar (fibSturmianWord r d) ≃ Fin N)
    (π : ConstDepthLinearIPSProof F Δ [tensor4SubsetSumPoly F N (-1)])
    (hM : IsMultilinearPoly
      (MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v)))
        (substVarOrConstCircuit (tensor4SpecMap F hr hd e)
          (π.axMults[0]'(by rw [π.axLen]; simp))).eval)) :
    let C₀ := π.axMults[0]'(by rw [π.axLen]; simp)
    2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C₀.wireSize ∧
      (lstConvOverhead d ≤ 2 ^ Nat.fib r →
        2 ^ (Nat.fib r * (Λ - 4)) ≤ C₀.wireSize ∧
        (4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ C₀.wireSize ^ 6) := by
  let C₀ := π.axMults[0]'(by rw [π.axLen]; simp)
  have hC0_mem : C₀ ∈ π.axMults := List.getElem_mem _
  obtain ⟨hC0_wf, hC0_pd⟩ := π.axWF C₀ hC0_mem
  let C_spec := substVarOrConstCircuit (tensor4SpecMap F hr hd e) C₀
  obtain ⟨hCs_wf, hCs_pd, hCs_ws, hCs_ev⟩ := substVarOrConstCircuit_spec (tensor4SpecMap F hr hd e) C₀ hC0_wf
  let M : MvPolynomial (WordVar (fibSturmianWord r d)) F :=
    MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v))) C_spec.eval
  -- Prove `M` is an exact Boolean inverse of `fibTensor4Poly F hr hd` on ALL Boolean assignments!
  have hinv_bool : ∀ a : WordVar (fibSturmianWord r d) → Bool, BlockAtMostOne a →
      MvPolynomial.eval (wordBoolVec (F := F) a) (fibTensor4Poly F hr hd) *
        MvPolynomial.eval (wordBoolVec (F := F) a) M = 1 := by
    intro a _
    let σ_val : Fin (N + N ^ 4) → F := fun idx =>
      match tensor4SpecMap F hr hd e idx with
      | .inl c => c
      | .inr v => boolToField (F := F) (a (e.symm v))
    have hbool_zero : ∀ idx : Fin (N + N ^ 4), σ_val idx ^ 2 - σ_val idx = 0 := by
      intro idx
      dsimp only [σ_val, tensor4SpecMap]
      split_ifs with h1 h2
      · cases a (e.symm ⟨idx.val, h1⟩) <;> simp [boolToField]
      · cases fibTensor4Selector hr hd _ _ _ _ <;> simp [boolToField]
      · simp
    have hsum := congrArg (MvPolynomial.eval σ_val) π.sum_eq_one
    simp only [map_add, map_sum, map_mul, map_sub, map_pow, MvPolynomial.eval_X, map_one] at hsum
    have hax_sum : (∑ x : Fin [tensor4SubsetSumPoly F N (-1)].length,
        MvPolynomial.eval σ_val (π.axMults[x.val]'(by rw [π.axLen]; exact x.isLt)).eval *
          MvPolynomial.eval σ_val ([tensor4SubsetSumPoly F N (-1)][x.val]'x.isLt)) =
        MvPolynomial.eval σ_val C₀.eval * MvPolynomial.eval σ_val (tensor4SubsetSumPoly F N (-1)) := by
      change (∑ x : Fin 1, _) = _
      rw [Fin.sum_univ_one]
      rfl
    have hbool_sum : (∑ i : Fin (N + N ^ 4),
        MvPolynomial.eval σ_val (π.boolMults i).eval * (σ_val i ^ 2 - σ_val i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hbool_zero i, mul_zero]
    rw [hax_sum, hbool_sum, add_zero] at hsum
    have hev_comp := eval_aeval_subst_opt (F := F) (σ := tensor4SpecMap F hr hd e)
      (g := fun v => e.symm v) a
    have hM_eq : MvPolynomial.eval (wordBoolVec (F := F) a) M = MvPolynomial.eval σ_val C₀.eval := by
      change MvPolynomial.eval (wordBoolVec (F := F) a)
        (MvPolynomial.aeval (optVarEval (R := F) (fun v => some (e.symm v)))
          (substVarOrConstCircuit (tensor4SpecMap F hr hd e) C₀).eval) = _
      rw [hCs_ev]
      exact hev_comp C₀.eval
    have hf_eq : MvPolynomial.eval (wordBoolVec (F := F) a) (fibTensor4Poly F hr hd) =
        MvPolynomial.eval σ_val (tensor4SubsetSumPoly F N (-1)) := by
      have hspec := tensor4SubsetSumPoly_spec_eq_fibTensor4Poly F hr hd e
      dsimp only at hspec
      rw [← hspec]
      exact hev_comp (tensor4SubsetSumPoly F N (-1))
    rw [hf_eq, hM_eq, mul_comm]
    exact hsum
  have hinv_d : HasInvertibleUpTo F d := fun m h1 hm => hinv m h1 (by omega)
  obtain ⟨C_sm, hWF_sm, hpd_sm, hws_sm, heval_sm, hsize_sm⟩ :=
    lst_depthDelta_to_setMultilinear hinv_d (fun v => some (e.symm v)) C_spec hCs_wf
  -- `setMultilinPart` preserves `imbalPDMatrix` identically!
  have himbal_eq : imbalPDMatrix (fibSturmianWord r d) Finset.univ C_sm.eval =
      imbalPDMatrix (fibSturmianWord r d) Finset.univ M := by
    rw [heval_sm]
    ext p q
    unfold imbalPDMatrix
    simp only [Matrix.of_apply]
    rw [coeff_setMultilinPart]
    have hsm : isSMMono (fibSturmianWord r d) Finset.univ
        (combineWordMono (fibSturmianWord r d) Finset.univ p q) := by
      have hw := fibSturmianWord_isNonzero (r := r) (d := d) (by omega)
      rw [combineWordMono_eq_setExp hw p q]
      constructor
      · intro i _
        have hpos_or_neg : i ∈ posIndices (fibSturmianWord r d) Finset.univ ∨
            i ∈ negIndices (fibSturmianWord r d) Finset.univ := by
          have := hw i
          simp only [posIndices, negIndices, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rcases hpos_or_neg with hip | hin
        · rw [Finset.sum_eq_single (p ⟨i, hip⟩)]
          · unfold setExp; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨i, p ⟨i, hip⟩⟩]
            · simp
            · intro x _ hne; simp [hne]
            · intro hnot
              exact absurd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨i, hip⟩, Finset.mem_attach _ _, rfl⟩)) hnot
          · intro a _ hne
            unfold setExp; rw [Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun x hx => ?_
            have hne' : x ≠ ⟨i, a⟩ := by
              intro heq; subst heq
              exact hne (by
                have hmem := hx
                unfold wordPairSupport at hmem
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
                rcases hmem with ⟨i', hi', h⟩ | ⟨i', hi', h⟩
                · obtain ⟨rfl, ha⟩ := Sigma.mk.inj h; exact (eq_of_heq ha).symm
                · obtain ⟨rfl, _⟩ := Sigma.mk.inj h
                  have := (Finset.mem_filter.mp hip).2; have := (Finset.mem_filter.mp hi').2; omega)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · rw [Finset.sum_eq_single (q ⟨i, hin⟩)]
          · unfold setExp; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨i, q ⟨i, hin⟩⟩]
            · simp
            · intro x _ hne; simp [hne]
            · intro hnot
              exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, hin⟩, Finset.mem_attach _ _, rfl⟩)) hnot
          · intro a _ hne
            unfold setExp; rw [Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun x hx => ?_
            have hne' : x ≠ ⟨i, a⟩ := by
              intro heq; subst heq
              exact hne (by
                have hmem := hx
                unfold wordPairSupport at hmem
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
                rcases hmem with ⟨i', hi', h⟩ | ⟨i', hi', h⟩
                · obtain ⟨rfl, _⟩ := Sigma.mk.inj h
                  have := (Finset.mem_filter.mp hin).2; have := (Finset.mem_filter.mp hi').2; omega
                · obtain ⟨rfl, ha⟩ := Sigma.mk.inj h; exact (eq_of_heq ha).symm)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro i hi; exact absurd (Finset.mem_univ i) hi
    simp only [hsm, ↓reduceIte]
    rfl
  have hrel_M := (fibTensor4_inv_relRank_ge hr hd hinv hM hinv_bool).2
  have hrel_Csm : (1 / 2 : ℚ) ^ (3 * Nat.fib r) ≤
      evalImbalancedRelRank F (fibSturmianWord r d) Finset.univ C_sm.eval := by
    unfold evalImbalancedRelRank at hrel_M ⊢
    rw [himbal_eq]
    exact hrel_M
  have hlb := lst_setMultilinear_lb_of_relRank hr (by omega) (by omega : 1 ≤ 2 * Δ) hΛ hK hd_ge
    C_sm hWF_sm (hpd_sm.trans (Nat.mul_le_mul_left 2 (hCs_pd ▸ hC0_pd))) hws_sm hrel_Csm
  rw [hCs_ws] at hsize_sm
  have h1 : 2 ^ (Nat.fib r * (Λ - 3)) ≤ lstConvOverhead d * C₀.wireSize := hlb.1.trans hsize_sm
  refine ⟨h1, fun hov => ?_⟩
  have h2_bd : 2 ^ (Nat.fib r * (Λ - 4)) ≤ C₀.wireSize := by
    have hsplit : 2 ^ (Nat.fib r * (Λ - 3)) = 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4)) := by
      rw [← pow_add]; congr 1
      have : Λ - 3 = 1 + (Λ - 4) := by omega
      rw [this, mul_add, mul_one]
    have hmul : 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4)) ≤ 2 ^ Nat.fib r * C₀.wireSize := by
      calc 2 ^ Nat.fib r * 2 ^ (Nat.fib r * (Λ - 4))
          = 2 ^ (Nat.fib r * (Λ - 3)) := hsplit.symm
        _ ≤ lstConvOverhead d * C₀.wireSize := h1
        _ ≤ 2 ^ Nat.fib r * C₀.wireSize := Nat.mul_le_mul_right _ hov
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hfib_le : Nat.fib (r + 2) ≤ 3 * Nat.fib r := by
    have hfib2 : Nat.fib (r + 2) = Nat.fib (r + 1) + Nat.fib r := by rw [Nat.fib_add_two]; ring
    have hsub : r = (r - 1) + 1 := by omega
    have hfib1 : Nat.fib (r + 1) = Nat.fib r + Nat.fib (r - 1) := by
      conv_lhs => rw [hsub]; rw [Nat.fib_add_two]
      rw [← hsub]; ring
    have hmono : Nat.fib (r - 1) ≤ Nat.fib r := Nat.fib_mono (by omega)
    omega
  have h4 : (4 ^ Nat.fib (r + 2)) ^ (Λ - 4) ≤ (2 ^ (Nat.fib r * (Λ - 4))) ^ 6 := by
    have h4pow : 4 ^ Nat.fib (r + 2) = 2 ^ (2 * Nat.fib (r + 2)) := by
      rw [show (4 : Nat) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4pow, ← pow_mul, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hstep : 2 * Nat.fib (r + 2) * (Λ - 4) ≤ 6 * Nat.fib r * (Λ - 4) :=
      Nat.mul_le_mul_right _ (by omega)
    calc 2 * Nat.fib (r + 2) * (Λ - 4) ≤ 6 * Nat.fib r * (Λ - 4) := hstep
      _ = Nat.fib r * (Λ - 4) * 6 := by ring
  exact ⟨h2_bd, h4.trans (Nat.pow_le_pow_left h2_bd 6)⟩

/-- Upper bound on the total variable count `Fintype.card (WordVar (fibSturmianWord r d))`:
`N ≤ d * 4 ^ Nat.fib (r + 2)`. -/
theorem card_wordVar_fibSturmian_le (r d : Nat) :
    Fintype.card (WordVar (fibSturmianWord r d)) ≤ d * 4 ^ Nat.fib (r + 2) := by
  rw [Fintype.card_sigma]
  calc (∑ i : Fin d, Fintype.card (Fin (4 ^ (fibSturmianWord r d i).natAbs)))
      = ∑ i : Fin d, 4 ^ (fibSturmianWord r d i).natAbs := by simp
    _ ≤ ∑ _i : Fin d, 4 ^ Nat.fib (r + 2) := by
        refine Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) ?_
        unfold fibSturmianWord
        split_ifs
        · simp only [Int.natAbs_natCast]; exact Nat.fib_mono (by omega)
        · simp only [Int.natAbs_neg, Int.natAbs_natCast]; exact Nat.fib_mono (by omega)
    _ = d * 4 ^ Nat.fib (r + 2) := by simp

/-- **Super-Polynomial Dominance Over `ℚ` (`ght22_depth2_tensor4_subset_sum_beats_any_poly`):**
For every fixed product depth `Δ ≥ 1` and every fixed polynomial bound `c * (M + 2) ^ k`, there
exist `r ≥ 2`, `d ≥ 3` such that with `N := Fintype.card (WordVar (fibSturmianWord r d))` and total
variable count `M := N + N ^ 4`:
1. The axiom `tensor4SubsetSumPoly ℚ N (-1)` is computed by an explicit **depth-2** (`prodDepth ≤ 1`)
   `O(N^4)` circuit (`tensor4SubsetSumCircuit ℚ N (-1)`) and is globally Boolean-unsatisfiable; AND
2. **Every** multilinear `ConstDepthLinearIPSProof ℚ Δ [tensor4SubsetSumPoly ℚ N (-1)]` has axiom
   multiplier wire size strictly exceeding `c * (M + 2) ^ k`. -/
theorem ght22_depth2_tensor4_subset_sum_beats_any_poly (Δ c k : Nat) (hΔ : 1 ≤ Δ) :
    ∃ r d : Nat, ∃ hr : 2 ≤ r, ∃ hd : 3 ≤ d,
      let N := Fintype.card (WordVar (fibSturmianWord r d))
      let M := N + N ^ 4
      (tensor4SubsetSumCircuit ℚ N (-1)).WellFormed ∧
      (tensor4SubsetSumCircuit ℚ N (-1)).prodDepth ≤ 1 ∧
      (tensor4SubsetSumCircuit ℚ N (-1)).eval = tensor4SubsetSumPoly ℚ N (-1) ∧
      (∀ a : Fin M → Bool,
        MvPolynomial.eval (fun v => boolToField (F := ℚ) (a v))
          (tensor4SubsetSumPoly ℚ N (-1)) ≠ 0) ∧
      ∀ (e : WordVar (fibSturmianWord r d) ≃ Fin N)
        (π : ConstDepthLinearIPSProof ℚ Δ [tensor4SubsetSumPoly ℚ N (-1)]),
        IsMultilinearPoly
          (MvPolynomial.aeval (optVarEval (R := ℚ) (fun v => some (e.symm v)))
            (substVarOrConstCircuit (tensor4SpecMap ℚ hr hd e)
              (π.axMults[0]'(by rw [π.axLen]; simp))).eval) →
        c * (M + 2) ^ k < (π.axMults[0]'(by rw [π.axLen]; simp)).wireSize := by
  let Λ : Nat := 24 * k + 10
  have hΛ : 4 ≤ Λ := by dsimp only [Λ]; omega
  let β := lstBeta Λ (2 * Δ)
  have hβ_pos : 1 ≤ β := lstBeta_pos (by omega) (2 * Δ)
  let d : Nat := Λ * β
  have hd3 : 3 ≤ d := by
    have : 4 * 1 ≤ Λ * β := Nat.mul_le_mul hΛ hβ_pos
    dsimp only [d]; omega
  let ov := lstConvOverhead d
  let Cconst : Nat := (c + 1) ^ 6 * (2 * d ^ 4 + 2) ^ (6 * k) + 1
  let r : Nat := max (4 * Λ * β + ov + Cconst + 10) 10
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hfib_r : r - 5 ≤ Nat.fib r := by
    have h := le_fib_add_five (r - 5)
    have hsub : r - 5 + 5 = r := by dsimp only [r]; omega
    rwa [hsub] at h
  have hK : 4 * Λ * lstBeta Λ (2 * Δ) ≤ Nat.fib r := by
    change 4 * Λ * β ≤ Nat.fib r
    have : 4 * Λ * β ≤ r - 5 := by dsimp only [r]; omega
    omega
  have hov : lstConvOverhead d ≤ 2 ^ Nat.fib r := by
    have h1 : ov ≤ Nat.fib r := by
      have : ov ≤ r - 5 := by dsimp only [r]; omega
      omega
    exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨r, d, hr2, hd3, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tensor4SubsetSumCircuit_spec ℚ _ (-1)).1
  · exact (tensor4SubsetSumCircuit_spec ℚ _ (-1)).2.1
  · exact (tensor4SubsetSumCircuit_spec ℚ _ (-1)).2.2.1
  · intro a
    exact tensor4SubsetSumPoly_nonvan_bool (hasInvertibleUpTo_rat _) a
  · intro e π hM
    let N := Fintype.card (WordVar (fibSturmianWord r d))
    let M := N + N ^ 4
    let n := 4 ^ Nat.fib (r + 2)
    have hlb := ((ght22_depth2_tensor4_subset_sum_constDepth_ml_ips_lb
      (hasInvertibleUpTo_rat (d + 1)) hr2 hd3 hΔ hΛ hK le_rfl e π hM).2 hov).2
    have hN_le : N ≤ d * n := card_wordVar_fibSturmian_le r d
    have hn_ge1 : 1 ≤ n := Nat.one_le_pow _ 4 (by norm_num)
    have hM_le : M + 2 ≤ (2 * d ^ 4 + 2) * n ^ 4 := by
      have h1 : N ^ 4 ≤ (d * n) ^ 4 := Nat.pow_le_pow_left hN_le 4
      have h2 : (d * n) ^ 4 = d ^ 4 * n ^ 4 := mul_pow d n 4
      have h3 : N ≤ d ^ 4 * n ^ 4 := by
        have hd1 : d ≤ d ^ 4 := by
          calc d = d ^ 1 := (pow_one d).symm
            _ ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have hn4 : n ≤ n ^ 4 := by
          calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ 4 := Nat.pow_le_pow_right hn_ge1 (by omega)
        exact hN_le.trans (Nat.mul_le_mul hd1 hn4)
      have h4 : 2 ≤ 2 * n ^ 4 := by
        have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn_ge1
        omega
      dsimp only [M]; nlinarith
    have hCconst_lt_n : Cconst < n := by
      have h1 : Cconst < Nat.fib r := by
        have : Cconst + 1 ≤ r - 5 := by dsimp only [r]; omega
        omega
      have h2 : Nat.fib r ≤ Nat.fib (r + 2) := Nat.fib_mono (by omega)
      have h3 : Nat.fib (r + 2) < 2 ^ Nat.fib (r + 2) := Nat.lt_two_pow_self
      have h4 : 2 ^ Nat.fib (r + 2) ≤ 4 ^ Nat.fib (r + 2) := Nat.pow_le_pow_left (by norm_num) _
      dsimp only [n]; omega
    have hpow6 : (c * (M + 2) ^ k) ^ 6 < n ^ (Λ - 4) := by
      have hLHS : (c * (M + 2) ^ k) ^ 6 ≤ (c + 1) ^ 6 * (2 * d ^ 4 + 2) ^ (6 * k) * n ^ (24 * k) := by
        calc (c * (M + 2) ^ k) ^ 6
            = c ^ 6 * (M + 2) ^ (6 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 6]
          _ ≤ (c + 1) ^ 6 * ((2 * d ^ 4 + 2) * n ^ 4) ^ (6 * k) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ c) 6) (Nat.pow_le_pow_left hM_le _)
          _ = (c + 1) ^ 6 * ((2 * d ^ 4 + 2) ^ (6 * k) * (n ^ 4) ^ (6 * k)) := by rw [mul_pow]
          _ = (c + 1) ^ 6 * (2 * d ^ 4 + 2) ^ (6 * k) * n ^ (24 * k) := by
              rw [← pow_mul, mul_assoc]; congr 2; ring
      have hRHS : (c + 1) ^ 6 * (2 * d ^ 4 + 2) ^ (6 * k) * n ^ (24 * k) < n ^ (Λ - 4) := by
        have hexp : Λ - 4 = 24 * k + 6 := by dsimp only [Λ]; omega
        rw [hexp, pow_add]
        have hlt1 : (c + 1) ^ 6 * (2 * d ^ 4 + 2) ^ (6 * k) < n := by
          dsimp only [Cconst] at hCconst_lt_n; omega
        have hn6 : n ≤ n ^ 6 := by
          calc n = n ^ 1 := (pow_one n).symm
            _ ≤ n ^ 6 := Nat.pow_le_pow_right hn_ge1 (by omega)
        have hlt2 : (c + 1) ^ 6 * (2 * d ^ 4 + 2) ^ (6 * k) < n ^ 6 := lt_of_lt_of_le hlt1 hn6
        have hpos : 0 < n ^ (24 * k) := Nat.pow_pos hn_ge1
        calc (c + 1) ^ 6 * (2 * d ^ 4 + 2) ^ (6 * k) * n ^ (24 * k)
            < n ^ 6 * n ^ (24 * k) := Nat.mul_lt_mul_of_pos_right hlt2 hpos
          _ = n ^ (24 * k) * n ^ 6 := mul_comm _ _
      exact lt_of_le_of_lt hLHS hRHS
    by_contra hge
    push Not at hge
    have h6 : (π.axMults[0]'(by rw [π.axLen]; simp)).wireSize ^ 6 ≤ (c * (M + 2) ^ k) ^ 6 :=
      Nat.pow_le_pow_left hge 6
    dsimp only [n] at hpow6
    omega

/-! ## Section 4: Asymmetric vs. Symmetric 4-Tensor Sharpness & Small-Field Witness (`decide`) -/

/-- Primality fact for `17` enabling `Field (ZMod 17)` for the finite-field sharpness witness. -/
instance factPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete asymmetric 4-tensor polynomial on 4 Boolean variables `(x₀, x₁, x₂, x₃)`:
`P_asym(x) = 3 x₀⁴ + 6 x₁⁴ + 2 x₂⁴ + 4 x₃⁴ + x₀ x₁ x₂ x₃` (coefficients `z_{0000}=3, z_{1111}=6,
z_{2222}=2, z_{3333}=4, z_{0123}=1`). -/
def asymTensor4Eval {R : Type} [CommRing R] (x₀ x₁ x₂ x₃ : Bool) : R :=
  let b : Bool → R := fun v => if v then 1 else 0
  3 * b x₀ * b x₀ * b x₀ * b x₀ + 6 * b x₁ * b x₁ * b x₁ * b x₁ +
    2 * b x₂ * b x₂ * b x₂ * b x₂ + 4 * b x₃ * b x₃ * b x₃ * b x₃ +
    b x₀ * b x₁ * b x₂ * b x₃

/-- Concrete symmetric 4-tensor polynomial on 4 Boolean variables:
`S_sym(x) = (x₀ + x₁ + x₂ + x₃) ^ 4`. -/
def symTensor4Eval {R : Type} [CommRing R] (x₀ x₁ x₂ x₃ : Bool) : R :=
  let b : Bool → R := fun v => if v then 1 else 0
  (b x₀ + b x₁ + b x₂ + b x₃) ^ 4

/-- `4 × 4` evaluation matrix of `1 / (P(x) - β)` across the bipartition `(x₀, x₁) × (x₂, x₃)`
encoded via `Fin 4` indices (`0 ↦ (F,F), 1 ↦ (F,T), 2 ↦ (T,F), 3 ↦ (T,T)`). -/
def evalMatrix4x4 {F : Type} [Field F] (P : Bool → Bool → Bool → Bool → F) (β : F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun r c =>
    let x₀ : Bool := decide (2 ≤ r.val)
    let x₁ : Bool := decide (r.val % 2 = 1)
    let x₂ : Bool := decide (2 ≤ c.val)
    let x₃ : Bool := decide (c.val % 2 = 1)
    (P x₀ x₁ x₂ x₃ - β)⁻¹

/-- Helper: Laplace expansion of a `4 × 4` determinant via `Matrix.det_succ_row_zero` and
`Matrix.det_fin_three`. -/
theorem det_fin4_eq {R : Type} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
               M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
               M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
               M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
               M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.castSucc_zero, Fin.castSucc_one]
  norm_num
  ring

/-- **Symmetric 4-Tensor Rank Failure (`symTensor4_evalMatrix_rank_le_three`):**
Over **every** field `F` and **every** shift `β : F`, the `4 × 4` evaluation matrix of
`1 / ((x₀ + x₁ + x₂ + x₃)^4 - β)` has identical rows `1` (`(F, T)`) and `2` (`(T, F)`), hence
`det = 0` and `rank ≤ 3`. -/
theorem symTensor4_evalMatrix_rank_le_three (F : Type) [Field F] (β : F) :
    (evalMatrix4x4 (symTensor4Eval (R := F)) β).det = 0 ∧
    (evalMatrix4x4 (symTensor4Eval (R := F)) β).rank ≤ 3 := by
  let M := evalMatrix4x4 (symTensor4Eval (R := F)) β
  have hrow12 : M (1 : Fin 4) = M (2 : Fin 4) := by
    funext c
    simp only [M, evalMatrix4x4, Matrix.of_apply, symTensor4Eval]
    have h1 : (2 ≤ (1 : Fin 4).val) = false := by decide
    have h2 : ((1 : Fin 4).val % 2 = 1) = true := by decide
    have h3 : (2 ≤ (2 : Fin 4).val) = true := by decide
    have h4 : ((2 : Fin 4).val % 2 = 1) = false := by decide
    simp only [decide_eq_true_eq, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
  have hdet : M.det = 0 := Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := (2 : Fin 4))
    (by decide) hrow12
  have hrank : M.rank ≤ 3 := by
    let kerMap : (Fin 4 → F) →ₗ[F] F :=
      { toFun := fun v => v 1 - v 2
        map_add' := fun u v => by simp; ring
        map_smul' := fun a v => by simp; ring }
    have hsub : LinearMap.range M.mulVecLin ≤ LinearMap.ker kerMap := by
      rintro v ⟨w, rfl⟩
      simp only [LinearMap.mem_ker, kerMap, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      have h : (∑ j : Fin 4, M 1 j * w j) = ∑ j : Fin 4, M 2 j * w j := by
        refine Finset.sum_congr rfl fun j _ => by rw [congrFun hrow12 j]
      rw [h, sub_self]
    have hle := Submodule.finrank_mono hsub
    have hker_dim : Module.finrank F (LinearMap.ker kerMap) = 3 := by
      have hsurj : Function.Surjective kerMap := fun y =>
        ⟨fun i => if i = 1 then y else 0, by simp [kerMap]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker kerMap
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_pi] at hrn
      simp only [Fintype.card_fin] at hrn
      omega
    unfold Matrix.rank
    omega
  exact ⟨hdet, hrank⟩

/-- Concrete determinant of `evalMatrix4x4 asymTensor4Eval 1` over `ℚ` equals `13 / 198000 ≠ 0`,
verified by `decide`, implying full `4/4` `evalMatrix` rank! -/
theorem asymTensor4_rat_full_rank_witness :
    (∀ x₀ x₁ x₂ x₃ : Bool, asymTensor4Eval (R := ℚ) x₀ x₁ x₂ x₃ - 1 ≠ 0) ∧
    (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).det = (13 : ℚ) / 198000 ∧
    (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).rank = 4 := by
  have hnv : ∀ x₀ x₁ x₂ x₃ : Bool, asymTensor4Eval (R := ℚ) x₀ x₁ x₂ x₃ - 1 ≠ 0 := by
    intro x₀ x₁ x₂ x₃
    cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> norm_num [asymTensor4Eval]
  have hdet : (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).det = (13 : ℚ) / 198000 := by
    rw [det_fin4_eq]
    simp only [evalMatrix4x4, Matrix.of_apply, asymTensor4Eval]
    norm_num
  have hdet_ne : (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).det ≠ 0 := by
    rw [hdet]; norm_num
  have hrank : (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).rank = 4 := by
    have hunit : IsUnit (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).det := hdet_ne.isUnit
    have hlin : Function.Injective (evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).mulVecLin := by
      have hinv := (Matrix.isUnit_iff_isUnit_det _).mpr hunit
      obtain ⟨U, hU⟩ := hinv
      intro v₁ v₂ h
      have h1 : ((U⁻¹ : (Matrix (Fin 4) (Fin 4) ℚ)ˣ) : Matrix (Fin 4) (Fin 4) ℚ).mulVec
          ((evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).mulVec v₁) =
          ((U⁻¹ : (Matrix (Fin 4) (Fin 4) ℚ)ˣ) : Matrix (Fin 4) (Fin 4) ℚ).mulVec
          ((evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).mulVec v₂) :=
        congrArg _ h
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hU, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hlin, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hnv, hdet, hrank⟩

/-- Concrete determinant and full `4/4` rank of `1 / (P_asym(x) - 1)` over `𝔽₁₇` (`ZMod 17`), plus
nonvanishing and vanishing witnesses over `𝔽₂` and `𝔽₃`, all verified by `decide`! -/
theorem asymTensor4_finite_field_sharpness_witness :
    -- (1) Over 𝔽₁₇: globally nonvanishing on {0,1}⁴ and full rank 4/4
    ((∀ x₀ x₁ x₂ x₃ : Bool, asymTensor4Eval (R := ZMod 17) x₀ x₁ x₂ x₃ - 1 ≠ 0) ∧
      (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).det ≠ 0 ∧
      (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).rank = 4) ∧
    -- (2) Over 𝔽₂: vanishes at (true, false, false, false) (3 - 1 = 2 ≡ 0 mod 2)
    (asymTensor4Eval (R := ZMod 2) true false false false - 1 = 0) ∧
    -- (3) Over 𝔽₃: vanishes at (false, false, false, true) (4 - 1 = 3 ≡ 0 mod 3)
    (asymTensor4Eval (R := ZMod 3) false false false true - 1 = 0) := by
  have hnv17 : ∀ x₀ x₁ x₂ x₃ : Bool, asymTensor4Eval (R := ZMod 17) x₀ x₁ x₂ x₃ - 1 ≠ 0 := by decide
  have hdet17 : (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).det ≠ 0 := by
    have hi2 : (2 : ZMod 17)⁻¹ = 9 := inv_eq_of_mul_eq_one_right (by decide)
    have hi3 : (3 : ZMod 17)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
    have hi4 : (4 : ZMod 17)⁻¹ = 13 := inv_eq_of_mul_eq_one_right (by decide)
    have hi5 : (5 : ZMod 17)⁻¹ = 7 := inv_eq_of_mul_eq_one_right (by decide)
    have hi6 : (6 : ZMod 17)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    have hi7 : (7 : ZMod 17)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
    have hi8 : (8 : ZMod 17)⁻¹ = 15 := inv_eq_of_mul_eq_one_right (by decide)
    have hi9 : (9 : ZMod 17)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
    have hi10 : (10 : ZMod 17)⁻¹ = 12 := inv_eq_of_mul_eq_one_right (by decide)
    have hi11 : (11 : ZMod 17)⁻¹ = 14 := inv_eq_of_mul_eq_one_right (by decide)
    have hi12 : (12 : ZMod 17)⁻¹ = 10 := inv_eq_of_mul_eq_one_right (by decide)
    have hi15 : (15 : ZMod 17)⁻¹ = 8 := inv_eq_of_mul_eq_one_right (by decide)
    have hval : (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).det = (13 : ZMod 17) := by
      rw [det_fin4_eq]
      simp only [evalMatrix4x4, Matrix.of_apply, asymTensor4Eval,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      simp only [hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12, hi15]
      decide
    rw [hval]
    decide
  have hrank17 : (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).rank = 4 := by
    have hunit : IsUnit (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).det := hdet17.isUnit
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hunit
    have hlin : Function.Injective (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).mulVecLin := by
      intro v₁ v₂ h
      have h1 : ((U⁻¹ : (Matrix (Fin 4) (Fin 4) (ZMod 17))ˣ) : Matrix (Fin 4) (Fin 4) (ZMod 17)).mulVec
          ((evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).mulVec v₁) =
          ((U⁻¹ : (Matrix (Fin 4) (Fin 4) (ZMod 17))ˣ) : Matrix (Fin 4) (Fin 4) (ZMod 17)).mulVec
          ((evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).mulVec v₂) := congrArg _ h
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hU, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1
      exact h1
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hlin, Module.finrank_pi, Fintype.card_fin]
  have hf2 : asymTensor4Eval (R := ZMod 2) true false false false - 1 = 0 := by decide
  have hf3 : asymTensor4Eval (R := ZMod 3) false false false true - 1 = 0 := by decide
  exact ⟨⟨hnv17, hdet17, hrank17⟩, hf2, hf3⟩

/-- **Unified 4-Tensor Sharpness Witness (`tensor4_asymmetric_vs_symmetric_witness`):**
Combines the full `4/4` rank of `1 / (P_asym(x) - 1)` over `ℚ` and `𝔽₁₇`, the vanishing failures
over `𝔽₂` and `𝔽₃`, and the symmetric `(∑ x_i)^4 - β` rank collapse (`rank ≤ 3` for every field and
every `β`, with concrete `ℚ` witness at `β = -1`). -/
theorem tensor4_asymmetric_vs_symmetric_witness :
    ((evalMatrix4x4 (asymTensor4Eval (R := ℚ)) 1).rank = 4 ∧
      (evalMatrix4x4 (asymTensor4Eval (R := ZMod 17)) 1).rank = 4) ∧
    (asymTensor4Eval (R := ZMod 2) true false false false - 1 = 0 ∧
      asymTensor4Eval (R := ZMod 3) false false false true - 1 = 0) ∧
    ((∀ (F : Type) [Field F] (β : F), (evalMatrix4x4 (symTensor4Eval (R := F)) β).rank ≤ 3) ∧
      (evalMatrix4x4 (symTensor4Eval (R := ℚ)) (-1)).det = 0) :=
  ⟨⟨asymTensor4_rat_full_rank_witness.2.2, asymTensor4_finite_field_sharpness_witness.1.2.2⟩,
   ⟨asymTensor4_finite_field_sharpness_witness.2.1, asymTensor4_finite_field_sharpness_witness.2.2⟩,
   ⟨fun F _ β => (symTensor4_evalMatrix_rank_le_three F β).2,
    (symTensor4_evalMatrix_rank_le_three ℚ (-1)).1⟩⟩

end PNP.LowDepthTensorSubsetSumIPSLB
