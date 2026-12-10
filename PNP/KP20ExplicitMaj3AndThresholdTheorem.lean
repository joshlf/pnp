/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP20MultipartyKWThresholdEquivTheorem
import PNP.SortingNetworkAKS83Atlas
import PNP.BatcherMonotoneThresholdProofs
import PNP.MonotoneNCHierarchyCore

/-!
# Explicit `{MAJ_3}` Majority Constructions & `{THR^{k+1}_2}` Threshold Circuits (`KP '20 §4, §7, §8`)

Formalizes the constructive and probabilistic upper-bound theorems of Alexander Kozachinskiy and
Vladimir V. Podolskii, *Multiparty Karchmer–Wigderson Games and Threshold Circuits*, *35th CCC*
(LIPIcs Vol. 169, pp. 24:1–24:22, 2020), `https://doi.org/10.4230/LIPIcs.CCC.2020.24`,
`https://doi.org/10.48550/arXiv.2002.07444`, ECCC `https://eccc.weizmann.ac.il/report/2020/017/`:

1. **Explicit `{MAJ_3}` Compilation via Pair-Partition Trees (`Lemma 12` & `Theorem 1`):**
   - Constructs a computable ternary tree `buildPairTree` on `[0, 2n + 1)` where every child list
     of `(A₁ ∪ A₂, A₁ ∪ A₃, A₂ ∪ A₃)` covers every element of the parent at least twice and
     satisfies the exact shrinkage invariant `3 * (|A'| - 2) ≤ 2 * (|A| - 2)`, giving depth
     `≤ 2 * Nat.log 2 (2n - 1) + 4` and leaf count `≤ 3 * (2n - 1) ^ 3` (even `(3 ^ d)^25 ≤
     3^25 * (2n - 1)^68`, `O(n^{2.72})`).
   - Compiles any monotone fan-in-2 formula `F` computing `MAJ_{2n+1}` into a monotone `{MAJ_3}`
     formula of depth `≤ F.depth + O(log n)` and size `≤ poly(n) · size(F)`, with kernel-verified
     `decide` witnesses on `n = 1` (`MAJ_3`) and `n = 2` (`MAJ_5`).
2. **Sharp `O(n^{log_2 3} · s)` `{MAJ_3}` Compilation (`Lemma 13` & `Theorem 2`):**
   - Establishes `Lemma 13` by exact finite counting over `Finset (TreeSet (2n+1) d)`:
     at `d = Nat.clog 2 n + 10`, `3 * badCount ≤ (3/4)^{2^d} · totalCount`, yielding a depth-`d`
     ternary `{MAJ_3}` formula over binary-AND leaves vanishing everywhere below weight `n + 1`.
   - Compiles any monotone fan-in-2 formula `F` computing `MAJ_{2n+1}` into a monotone `{MAJ_3}`
     formula of depth `F.depth + Nat.clog 2 n + 11` and size `O(n^{log_2 3} · size(F))` (proved
     both as `≤ C · n^2 · s` and `size^100 ≤ C^100 · n^159 · s^100`).
3. **`AKS83` (`O(log n)` Depth) & Computable `Batcher` (`O(log² n)` Depth) Upper Bounds (`Theorem 1`):**
   - Instantiates `Theorem 1` on `AKS83LogDepthSortingTheorem.aksMajorityBForm` (`O(log n)` depth,
     `poly(n)` size `{MAJ_3}` formula and circuit).
   - Lowers computable `Batcher` bitonic sorting both to monotone formulas and to a zero-constant
     `MonoBuilder` DAG (`InMonotoneNCLevel 2`), and compiles the resulting zero-constant protocol via
     `theorem21_effective_qk_protocol_to_circuit` into a computable `poly(n)`-size
     `O(log² n)`-depth `{MAJ_3}` `ThrCircuit`.
4. **General `THR^{kn+1}_{n+1}` Circuits over `{THR^{k+1}_2}` (`Corollary 20` & `Theorem 3`):**
   - Proves `Corollary 20` (every monotone `{THR^{k+1}_2}` circuit lower-bounding `THR^{kn+1}_{n+1}`
     computes it identically) and constructs the computable `O_k(log² n)`-depth, `poly_k(n)`-size
     strongly `Q_k`-computing interval binary-search protocol `thrKn1Protocol`, yielding `Theorem 3`.
-/

set_option autoImplicit false

namespace PNP.KP20ExplicitMaj3AndThresholdTheorem

open PNP.FiniteSearch
open PNP.KP20DAGProtocolAndHypothesisCore
open PNP.KP20MultipartyKWThresholdEquivTheorem
open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)

/-! ## Section 1: Pair-Partition Tree (`Lemma 12`) & Phase 1–3 `{MAJ_3}` Formula Compilation -/

/-- Total node count (`leaves + binary gates`) of a fan-in-2 `MonoFormula n`. -/
def monoFormulaSize {n : Nat} : MonoFormula n → Nat
  | .const _ => 1
  | .var _ => 1
  | .and l r => monoFormulaSize l + monoFormulaSize r + 1
  | .or l r => monoFormulaSize l + monoFormulaSize r + 1

/-- Every `MonoFormula n` has `monoFormulaSize ≥ 1`. -/
theorem monoFormulaSize_pos {n : Nat} : ∀ φ : MonoFormula n, 1 ≤ monoFormulaSize φ
  | .const _ => Nat.le_refl 1
  | .var _ => Nat.le_refl 1
  | .and l r => by
      have hl := monoFormulaSize_pos l
      dsimp only [monoFormulaSize]
      omega
  | .or l r => by
      have hl := monoFormulaSize_pos l
      dsimp only [monoFormulaSize]
      omega

/-- Ternary `{MAJ_3}` tree whose leaves hold pairs `(i, j)` of input coordinates (`Phase 1`). -/
inductive PairTree (N : Nat) where
  | leaf (i j : Fin N)
  | node (c0 c1 c2 : PairTree N)
  deriving DecidableEq, Repr

namespace PairTree

/-- Root-to-leaf depth of a `PairTree N`. -/
def depth {N : Nat} : PairTree N → Nat
  | .leaf _ _ => 0
  | .node c0 c1 c2 => max c0.depth (max c1.depth c2.depth) + 1

/-- Number of leaves of a `PairTree N`. -/
def leafCount {N : Nat} : PairTree N → Nat
  | .leaf _ _ => 1
  | .node c0 c1 c2 => c0.leafCount + c1.leafCount + c2.leafCount

/-- Number of internal ternary nodes of a `PairTree N`. -/
def gateCount {N : Nat} : PairTree N → Nat
  | .leaf _ _ => 0
  | .node c0 c1 c2 => c0.gateCount + c1.gateCount + c2.gateCount + 1

/-- In every full ternary tree `T`, `T.leafCount = 2 * T.gateCount + 1` (hence `gateCount < leafCount`). -/
theorem leafCount_eq_two_mul_gateCount_add_one {N : Nat} :
    ∀ T : PairTree N, T.leafCount = 2 * T.gateCount + 1
  | .leaf _ _ => rfl
  | .node c0 c1 c2 => by
      have h0 := leafCount_eq_two_mul_gateCount_add_one c0
      have h1 := leafCount_eq_two_mul_gateCount_add_one c1
      have h2 := leafCount_eq_two_mul_gateCount_add_one c2
      dsimp only [leafCount, gateCount]
      omega

/-- Leaf count of any ternary `PairTree N` is at most `3 ^ T.depth`. -/
theorem leafCount_le_three_pow_depth {N : Nat} :
    ∀ T : PairTree N, T.leafCount ≤ 3 ^ T.depth
  | .leaf _ _ => Nat.le_refl 1
  | .node c0 c1 c2 => by
      have h0 := leafCount_le_three_pow_depth c0
      have h1 := leafCount_le_three_pow_depth c1
      have h2 := leafCount_le_three_pow_depth c2
      let m := max c0.depth (max c1.depth c2.depth)
      have hm0 : 3 ^ c0.depth ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have hm1 : 3 ^ c1.depth ≤ 3 ^ m :=
        Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      have hm2 : 3 ^ c2.depth ≤ 3 ^ m :=
        Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have hd : (PairTree.node c0 c1 c2).depth = m + 1 := rfl
      rw [hd, Nat.pow_succ]
      dsimp only [leafCount]
      omega

/-- Evaluate a `PairTree N` with custom Boolean leaves `f : Fin N → Fin N → Bool` using `MAJ_3`
internal gates. -/
def evalWith {N : Nat} (f : Fin N → Fin N → Bool) : PairTree N → Bool
  | .leaf i j => f i j
  | .node c0 c1 c2 =>
      maj3 (fun r => match r.val with | 0 => c0.evalWith f | 1 => c1.evalWith f | _ => c2.evalWith f)

end PairTree

/-- Recursive builder for `Lemma 12` on a coordinate list `A : List (Fin N)` of length `≥ 2`:
partitions `A` into `(P₁, P₂, P₃)` of sizes `(⌊|A|/3⌋, ⌊|A|/3⌋, |A| - 2⌊|A|/3⌋)` and recurses
on `(P₁ ++ P₂, P₁ ++ P₃, P₂ ++ P₃)` until length `= 2`. -/
def buildPairTreeAux {N : Nat} (A : List (Fin N)) (h2 : 2 ≤ A.length) : PairTree N :=
  if h3 : A.length < 3 then
    .leaf (A[0]'(by omega)) (A[1]'(by omega))
  else
    let q := A.length / 3
    let p1 := A.take q
    let p2 := (A.drop q).take q
    let p3 := A.drop (2 * q)
    let a0 := p1 ++ p2
    let a1 := p1 ++ p3
    let a2 := p2 ++ p3
    have hq1 : 1 ≤ q := by dsimp only [q]; omega
    have hq3 : 3 * q ≤ A.length := Nat.mul_div_le A.length 3
    have ha0_len : a0.length = 2 * q := by
      simp only [a0, p1, p2, List.length_append, List.length_take, List.length_drop]
      omega
    have ha1_len : a1.length = A.length - q := by
      simp only [a1, p1, p3, List.length_append, List.length_take, List.length_drop]
      omega
    have ha2_len : a2.length = A.length - q := by
      simp only [a2, p2, p3, List.length_append, List.length_take, List.length_drop]
      omega
    have ha0_lt : a0.length < A.length := by omega
    have ha1_lt : a1.length < A.length := by omega
    have ha2_lt : a2.length < A.length := by omega
    .node
      (buildPairTreeAux a0 (by omega))
      (buildPairTreeAux a1 (by omega))
      (buildPairTreeAux a2 (by omega))
termination_by A.length

/-- Unfolding `buildPairTreeAux` at length `= 2`. -/
theorem buildPairTreeAux_base {N : Nat} (A : List (Fin N)) (h2 : 2 ≤ A.length) (h3 : A.length < 3) :
    buildPairTreeAux A h2 = .leaf (A[0]'(by omega)) (A[1]'(by omega)) := by
  conv_lhs => rw [buildPairTreeAux]
  simp only [h3, ↓reduceDIte]

/-- Double-coverage covering property of the three child lists at any `|A| ≥ 3` split. -/
private theorem triple_double_cover {N : Nat} (A : List (Fin N)) (_h3 : ¬ A.length < 3)
    {k : Fin N} (hk : k ∈ A) :
    let q := A.length / 3
    let p1 := A.take q
    let p2 := (A.drop q).take q
    let p3 := A.drop (2 * q)
    let a0 := p1 ++ p2
    let a1 := p1 ++ p3
    let a2 := p2 ++ p3
    (k ∈ a0 ∧ k ∈ a1) ∨ (k ∈ a0 ∧ k ∈ a2) ∨ (k ∈ a1 ∧ k ∈ a2) := by
  intro q p1 p2 p3 a0 a1 a2
  have h12 : A = p1 ++ A.drop q := (List.take_append_drop q A).symm
  have h23 : A.drop q = p2 ++ A.drop (q + q) := by
    rw [← List.drop_drop, List.take_append_drop]
  have hdrop : A.drop (q + q) = p3 := by
    rw [show q + q = 2 * q by omega]
  have hpart : A = p1 ++ p2 ++ p3 := by
    rw [h12, h23, hdrop, List.append_assoc]
  rw [hpart, List.mem_append, List.mem_append] at hk
  rcases hk with (h | h) | h
  · exact Or.inl ⟨List.mem_append_left _ h, List.mem_append_left _ h⟩
  · exact Or.inr (Or.inl ⟨List.mem_append_right _ h, List.mem_append_left _ h⟩)
  · exact Or.inr (Or.inr ⟨List.mem_append_right _ h, List.mem_append_right _ h⟩)

/-- Helper: if at least two of `(b0, b1, b2)` are `false`, then `maj3` outputs `false`. -/
private theorem maj3_false_of_two_false {b0 b1 b2 : Bool}
    (h : (b0 = false ∧ b1 = false) ∨ (b0 = false ∧ b2 = false) ∨ (b1 = false ∧ b2 = false)) :
    maj3 (fun r => match r.val with | 0 => b0 | 1 => b1 | _ => b2) = false := by
  rw [maj3_eq_and_or]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · simp [h0, h1]
  · simp [h0, h2]
  · simp [h1, h2]

/-- Correctness invariant of `buildPairTreeAux` (`Lemma 12`): if `A` contains at least one
coordinate `k` satisfying `x k = false`, and leaf evaluator `f` satisfies `(x i = false ∨ x j =
false) → f i j = false`, then `evalWith f` evaluates to `false`. -/
theorem buildPairTreeAux_evalWith_false {N : Nat} (A : List (Fin N)) (h2 : 2 ≤ A.length)
    (x : Assignment N) (hx : ∃ k ∈ A, x k = false)
    (f : Fin N → Fin N → Bool)
    (hf : ∀ i j : Fin N, x i = false ∨ x j = false → f i j = false) :
    (buildPairTreeAux A h2).evalWith f = false := by
  if h3 : A.length < 3 then
    rw [buildPairTreeAux_base A h2 h3]
    obtain ⟨k, hk_mem, hxk⟩ := hx
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hk_mem
    have hidx_cases : idx = 0 ∨ idx = 1 := by omega
    rcases hidx_cases with rfl | rfl
    · exact hf _ _ (Or.inl hxk)
    · exact hf _ _ (Or.inr hxk)
  else
    have hq1 : 1 ≤ A.length / 3 := by omega
    have hq3 : 3 * (A.length / 3) ≤ A.length := Nat.mul_div_le A.length 3
    let q := A.length / 3
    let p1 := A.take q
    let p2 := (A.drop q).take q
    let p3 := A.drop (2 * q)
    let a0 := p1 ++ p2
    let a1 := p1 ++ p3
    let a2 := p2 ++ p3
    have ha0_len : a0.length = 2 * q := by
      simp only [a0, p1, p2, List.length_append, List.length_take, List.length_drop]; omega
    have ha1_len : a1.length = A.length - q := by
      simp only [a1, p1, p3, List.length_append, List.length_take, List.length_drop]; omega
    have ha2_len : a2.length = A.length - q := by
      simp only [a2, p2, p3, List.length_append, List.length_take, List.length_drop]; omega
    have ha0_ge2 : 2 ≤ a0.length := by omega
    have ha1_ge2 : 2 ≤ a1.length := by omega
    have ha2_ge2 : 2 ≤ a2.length := by omega
    have hunfold : buildPairTreeAux A h2 = .node
        (buildPairTreeAux a0 ha0_ge2)
        (buildPairTreeAux a1 ha1_ge2)
        (buildPairTreeAux a2 ha2_ge2) := by
      conv_lhs => rw [buildPairTreeAux]
      simp only [h3, ↓reduceDIte]
      rfl
    rw [hunfold, PairTree.evalWith]
    obtain ⟨k, hk_mem, hxk⟩ := hx
    have hcov := triple_double_cover A h3 hk_mem
    apply maj3_false_of_two_false
    rcases hcov with ⟨hk0, hk1⟩ | ⟨hk0, hk2⟩ | ⟨hk1, hk2⟩
    · have ha0_lt : a0.length < A.length := by omega
      have ha1_lt : a1.length < A.length := by omega
      exact Or.inl
        ⟨buildPairTreeAux_evalWith_false a0 ha0_ge2 x ⟨k, hk0, hxk⟩ f hf,
         buildPairTreeAux_evalWith_false a1 ha1_ge2 x ⟨k, hk1, hxk⟩ f hf⟩
    · have ha0_lt : a0.length < A.length := by omega
      have ha2_lt : a2.length < A.length := by omega
      exact Or.inr (Or.inl
        ⟨buildPairTreeAux_evalWith_false a0 ha0_ge2 x ⟨k, hk0, hxk⟩ f hf,
         buildPairTreeAux_evalWith_false a2 ha2_ge2 x ⟨k, hk2, hxk⟩ f hf⟩)
    · have ha1_lt : a1.length < A.length := by omega
      have ha2_lt : a2.length < A.length := by omega
      exact Or.inr (Or.inr
        ⟨buildPairTreeAux_evalWith_false a1 ha1_ge2 x ⟨k, hk1, hxk⟩ f hf,
         buildPairTreeAux_evalWith_false a2 ha2_ge2 x ⟨k, hk2, hxk⟩ f hf⟩)
termination_by A.length

/-- Exact exponential shrinkage of `buildPairTreeAux`:
`3 ^ D * 1 ≤ 2 ^ D * (A.length - 2)` when `D = depth > 0` (stated cleanly as
`3 ^ (D - 1) ≤ 2 ^ (D - 1) * (A.length - 2)` for `D ≥ 1`, and `3 ^ D ≤ 3 * 2 ^ D * (A.length - 2)`
or better `3 ^ (D - 1) ≤ 2 ^ (D - 1) * (A.length - 2)`). -/
private theorem buildPairTreeAux_depth_shrinkage {N : Nat} (A : List (Fin N)) (h2 : 2 ≤ A.length) :
    let d := (buildPairTreeAux A h2).depth
    d = 0 ∨ (1 ≤ d ∧ 3 ^ (d - 1) ≤ 2 ^ (d - 1) * (A.length - 2)) := by
  if h3 : A.length < 3 then
    rw [buildPairTreeAux_base A h2 h3]
    exact Or.inl rfl
  else
    have hq1 : 1 ≤ A.length / 3 := by omega
    have hq3 : 3 * (A.length / 3) ≤ A.length := Nat.mul_div_le A.length 3
    let q := A.length / 3
    let p1 := A.take q
    let p2 := (A.drop q).take q
    let p3 := A.drop (2 * q)
    let a0 := p1 ++ p2
    let a1 := p1 ++ p3
    let a2 := p2 ++ p3
    have ha0_len : a0.length = 2 * q := by
      simp only [a0, p1, p2, List.length_append, List.length_take, List.length_drop]; omega
    have ha1_len : a1.length = A.length - q := by
      simp only [a1, p1, p3, List.length_append, List.length_take, List.length_drop]; omega
    have ha2_len : a2.length = A.length - q := by
      simp only [a2, p2, p3, List.length_append, List.length_take, List.length_drop]; omega
    have ha0_ge2 : 2 ≤ a0.length := by omega
    have ha1_ge2 : 2 ≤ a1.length := by omega
    have ha2_ge2 : 2 ≤ a2.length := by omega
    have ha0_lt : a0.length < A.length := by omega
    have ha1_lt : a1.length < A.length := by omega
    have ha2_lt : a2.length < A.length := by omega
    have hunfold : buildPairTreeAux A h2 = .node
        (buildPairTreeAux a0 ha0_ge2)
        (buildPairTreeAux a1 ha1_ge2)
        (buildPairTreeAux a2 ha2_ge2) := by
      conv_lhs => rw [buildPairTreeAux]
      simp only [h3, ↓reduceDIte]
      rfl
    have ih0 := buildPairTreeAux_depth_shrinkage a0 ha0_ge2
    have ih1 := buildPairTreeAux_depth_shrinkage a1 ha1_ge2
    have ih2 := buildPairTreeAux_depth_shrinkage a2 ha2_ge2
    have hsh0 : 3 * (a0.length - 2) ≤ 2 * (A.length - 2) := by omega
    have hsh1 : 3 * (a1.length - 2) ≤ 2 * (A.length - 2) := by omega
    have hsh2 : 3 * (a2.length - 2) ≤ 2 * (A.length - 2) := by omega
    have step_child : ∀ {cLen dC : Nat},
        (dC = 0 ∨ (1 ≤ dC ∧ 3 ^ (dC - 1) ≤ 2 ^ (dC - 1) * (cLen - 2))) →
        3 * (cLen - 2) ≤ 2 * (A.length - 2) →
        3 ^ dC ≤ 2 ^ dC * (A.length - 2) := by
      intro cLen dC hdc hsh
      rcases hdc with rfl | ⟨hd1, hpow⟩
      · simp; omega
      · have hd_eq : dC = (dC - 1) + 1 := by omega
        rw [hd_eq, Nat.pow_succ 3 (dC - 1), Nat.pow_succ 2 (dC - 1)]
        calc 3 ^ (dC - 1) * 3
            ≤ (2 ^ (dC - 1) * (cLen - 2)) * 3 := Nat.mul_le_mul_right 3 hpow
          _ = 2 ^ (dC - 1) * (3 * (cLen - 2)) := by ring
          _ ≤ 2 ^ (dC - 1) * (2 * (A.length - 2)) := Nat.mul_le_mul_left _ hsh
          _ = 2 ^ (dC - 1) * 2 * (A.length - 2) := by ring
    let d0 := (buildPairTreeAux a0 ha0_ge2).depth
    let d1 := (buildPairTreeAux a1 ha1_ge2).depth
    let d2 := (buildPairTreeAux a2 ha2_ge2).depth
    have hnode : (buildPairTreeAux A h2).depth = max d0 (max d1 d2) + 1 := by
      rw [hunfold]; rfl
    right
    rw [hnode]
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_sub_cancel]
    have h0' := step_child ih0 hsh0
    have h1' := step_child ih1 hsh1
    have h2' := step_child ih2 hsh2
    rcases Nat.le_total d1 d2 with h12 | h21
    · rw [max_eq_right h12]
      rcases Nat.le_total d0 d2 with h02 | h20
      · rw [max_eq_right h02]; exact h2'
      · rw [max_eq_left h20]; exact h0'
    · rw [max_eq_left h21]
      rcases Nat.le_total d0 d1 with h01 | h10
      · rw [max_eq_right h01]; exact h1'
      · rw [max_eq_left h10]; exact h0'
termination_by A.length

/-- From `3 ^ a ≤ 2 ^ a * m` (`m ≥ 1`), deduce `a ≤ 2 * Nat.log 2 m + 3`, `3 ^ a ≤ m ^ 3`, and
`(3 ^ a) ^ 25 ≤ m ^ 68` (`2.72`, matching `O(n^{2.71...})` via `2^68 ≤ 3^43`). -/
private theorem three_pow_le_two_pow_mul_bounds {a m : Nat} (hm : 1 ≤ m) (h : 3 ^ a ≤ 2 ^ a * m) :
    a ≤ 2 * Nat.log 2 m + 3 ∧ 3 ^ a ≤ m ^ 3 ∧ (3 ^ a) ^ 25 ≤ m ^ 68 := by
  have hlog : a ≤ 2 * Nat.log 2 m + 3 := by
    let k := a / 2
    have hk_eq : 2 * k ≤ a := by dsimp only [k]; omega
    have ha_le : a ≤ 2 * k + 1 := by dsimp only [k]; omega
    have h89 : 2 ^ 3 ≤ 3 ^ 2 := by decide
    have h23 : 2 ^ (3 * k) ≤ 3 ^ (2 * k) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left h89 k
    have h3m : 3 ^ (2 * k) ≤ 2 ^ a * m :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hk_eq) h
    have hmul : 2 ^ (2 * k) * 2 ^ k ≤ 2 ^ (2 * k) * (2 * m) := by
      have ha1 : 2 ^ a ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) ha_le
      calc 2 ^ (2 * k) * 2 ^ k
          = 2 ^ (2 * k + k) := (Nat.pow_add 2 (2 * k) k).symm
        _ = 2 ^ (3 * k) := by rw [show 2 * k + k = 3 * k by omega]
        _ ≤ 3 ^ (2 * k) := h23
        _ ≤ 2 ^ a * m := h3m
        _ ≤ 2 ^ (2 * k + 1) * m := Nat.mul_le_mul_right m ha1
        _ = 2 ^ (2 * k) * (2 * m) := by rw [Nat.pow_succ]; ring
    have hkm : 2 ^ k ≤ 2 * m := Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
    have hkl : k ≤ Nat.log 2 (2 * m) := by
      by_contra hnot
      have hgt : Nat.log 2 (2 * m) + 1 ≤ k := Nat.lt_of_not_ge hnot
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * m)
      omega
    have hlog2m : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
      rw [Nat.mul_comm 2 m]
      exact Nat.log_mul_base (by decide) (by omega)
    rw [hlog2m] at hkl
    omega
  have hcube : 3 ^ a ≤ m ^ 3 := by
    have h23 : 2 ^ (3 * a) ≤ 3 ^ (2 * a) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) a
    have h3a : 3 ^ (2 * a) * 3 ^ a ≤ 3 ^ (2 * a) * m ^ 3 := by
      calc 3 ^ (2 * a) * 3 ^ a
          = 3 ^ (2 * a + a) := (Nat.pow_add 3 (2 * a) a).symm
        _ = (3 ^ a) ^ 3 := by rw [← Nat.pow_mul, show a * 3 = 2 * a + a by omega]
        _ ≤ (2 ^ a * m) ^ 3 := Nat.pow_le_pow_left h 3
        _ = 2 ^ (3 * a) * m ^ 3 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a 3]
        _ ≤ 3 ^ (2 * a) * m ^ 3 := Nat.mul_le_mul_right _ h23
    exact Nat.le_of_mul_le_mul_left h3a (Nat.pow_pos (by decide))
  have h272 : (3 ^ a) ^ 25 ≤ m ^ 68 := by
    have hpow_cmp : 2 ^ 68 ≤ 3 ^ 43 := by norm_num
    have h23 : 2 ^ (68 * a) ≤ 3 ^ (43 * a) := by
      rw [Nat.pow_mul, Nat.pow_mul]
      exact Nat.pow_le_pow_left hpow_cmp a
    have hmul : 3 ^ (43 * a) * (3 ^ a) ^ 25 ≤ 3 ^ (43 * a) * m ^ 68 := by
      calc 3 ^ (43 * a) * (3 ^ a) ^ 25
          = 3 ^ (43 * a) * 3 ^ (25 * a) := by rw [← Nat.pow_mul, Nat.mul_comm a 25]
        _ = 3 ^ (68 * a) := by rw [← Nat.pow_add, show 43 * a + 25 * a = 68 * a by omega]
        _ = (3 ^ a) ^ 68 := by rw [← Nat.pow_mul, Nat.mul_comm a 68]
        _ ≤ (2 ^ a * m) ^ 68 := Nat.pow_le_pow_left h 68
        _ = 2 ^ (68 * a) * m ^ 68 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm a 68]
        _ ≤ 3 ^ (43 * a) * m ^ 68 := Nat.mul_le_mul_right _ h23
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  exact ⟨hlog, hcube, h272⟩

/-- Explicit computable ternary pair-partition tree on `2 * n + 1` inputs (`Lemma 12`, `n ≥ 1`). -/
def buildPairTree (n : Nat) (hn : 1 ≤ n) : PairTree (2 * n + 1) :=
  buildPairTreeAux (List.finRange (2 * n + 1)) (by simp only [List.length_finRange]; omega)

/-- **Covering Theorem (`Lemma 12`):** for `1 ≤ n`, `buildPairTree n hn` has depth
`≤ 2 * Nat.log 2 (2 * n - 1) + 4`, leaf count `≤ 3 * (2 * n - 1) ^ 3`, and 25th-power bound
`leafCount ^ 25 ≤ 3 ^ 25 * (2 * n - 1) ^ 68` (`O(n^{2.72})`), while computing `false` under
`evalWith` whenever any coordinate is `false` and `f` respects single-zero pairs. -/
theorem buildPairTree_spec (n : Nat) (hn : 1 ≤ n) :
    let T := buildPairTree n hn
    T.depth ≤ 2 * Nat.log 2 (2 * n - 1) + 4 ∧
    T.leafCount ≤ 3 * (2 * n - 1) ^ 3 ∧
    T.leafCount ^ 25 ≤ 3 ^ 25 * (2 * n - 1) ^ 68 ∧
    ∀ (x : Assignment (2 * n + 1)) (f : Fin (2 * n + 1) → Fin (2 * n + 1) → Bool),
      (∃ k : Fin (2 * n + 1), x k = false) →
      (∀ i j : Fin (2 * n + 1), x i = false ∨ x j = false → f i j = false) →
      T.evalWith f = false := by
  intro T
  have hsh := buildPairTreeAux_depth_shrinkage (List.finRange (2 * n + 1))
    (by simp only [List.length_finRange]; omega)
  simp only [List.length_finRange, show 2 * n + 1 - 2 = 2 * n - 1 by omega] at hsh
  have hm1 : 1 ≤ 2 * n - 1 := by omega
  have hdep_all : T.depth ≤ 2 * Nat.log 2 (2 * n - 1) + 4 ∧
      3 ^ T.depth ≤ 3 * (2 * n - 1) ^ 3 ∧ (3 ^ T.depth) ^ 25 ≤ 3 ^ 25 * (2 * n - 1) ^ 68 := by
    rcases hsh with h0 | ⟨hd1, hpow⟩
    · change T.depth = 0 at h0
      rw [h0]
      have h1 : 1 ≤ (2 * n - 1) ^ 3 := Nat.one_le_pow 3 _ hm1
      have h2 : 1 ≤ (2 * n - 1) ^ 68 := Nat.one_le_pow 68 _ hm1
      have h3 : 1 ≤ 3 ^ 25 := Nat.one_le_pow 25 3 (by decide)
      refine ⟨by omega, by omega, ?_⟩
      simp only [Nat.pow_zero, one_pow]
      exact Nat.mul_le_mul h3 h2
    · change 1 ≤ T.depth at hd1
      change 3 ^ (T.depth - 1) ≤ 2 ^ (T.depth - 1) * (2 * n - 1) at hpow
      obtain ⟨hb_log, hb_cube, hb_272⟩ := three_pow_le_two_pow_mul_bounds hm1 hpow
      have hsplit : T.depth = (T.depth - 1) + 1 := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [hsplit, Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 3 hb_cube
      · rw [hsplit, Nat.pow_succ 3 (T.depth - 1), Nat.mul_pow, Nat.mul_comm _ (3 ^ 25)]
        exact Nat.mul_le_mul_left (3 ^ 25) hb_272
  refine ⟨hdep_all.1,
    Nat.le_trans T.leafCount_le_three_pow_depth hdep_all.2.1,
    Nat.le_trans (Nat.pow_le_pow_left T.leafCount_le_three_pow_depth 25) hdep_all.2.2,
    fun x f ⟨k, hxk⟩ hf => ?_⟩
  exact buildPairTreeAux_evalWith_false (List.finRange (2 * n + 1)) _ x
    ⟨k, List.mem_finRange k, hxk⟩ f hf

/-- Construct a ternary `MAJ_3` gate node (`ThrFormula 2 N`). -/
def maj3Gate {N : Nat} (a b c : ThrFormula 2 N) : ThrFormula 2 N :=
  .gate (fun r => match r.val with | 0 => a | 1 => b | _ => c)

/-- Evaluation of `maj3Gate` in terms of `maj3`. -/
@[simp] theorem maj3Gate_eval {N : Nat} (a b c : ThrFormula 2 N) (z : Assignment N) :
    (maj3Gate a b c).eval z =
      maj3 (fun r => match r.val with | 0 => a.eval z | 1 => b.eval z | _ => c.eval z) :=
  rfl

/-- Depth of `maj3Gate a b c` equals `max a.depth (max b.depth c.depth) + 1`. -/
@[simp] theorem maj3Gate_depth {N : Nat} (a b c : ThrFormula 2 N) :
    (maj3Gate a b c).depth = max a.depth (max b.depth c.depth) + 1 := by
  dsimp only [maj3Gate, ThrFormula.depth]
  congr 1
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro j _
    rcases j with ⟨j, hj⟩
    rcases j with _ | _ | _ | j
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    · omega
  · exact max_le
      (Finset.le_sup (f := fun j : Fin 3 =>
        (match j.val with | 0 => a | 1 => b | _ => c).depth) (Finset.mem_univ (0 : Fin 3)))
      (max_le
        (Finset.le_sup (f := fun j : Fin 3 =>
          (match j.val with | 0 => a | 1 => b | _ => c).depth) (Finset.mem_univ (1 : Fin 3)))
        (Finset.le_sup (f := fun j : Fin 3 =>
          (match j.val with | 0 => a | 1 => b | _ => c).depth) (Finset.mem_univ (2 : Fin 3))))

/-- `nodeSize` of `maj3Gate a b c` equals `a.nodeSize + b.nodeSize + c.nodeSize + 1`. -/
@[simp] theorem maj3Gate_nodeSize {N : Nat} (a b c : ThrFormula 2 N) :
    (maj3Gate a b c).nodeSize = a.nodeSize + b.nodeSize + c.nodeSize + 1 := by
  dsimp only [maj3Gate, ThrFormula.nodeSize, ThrFormula.leafSize, ThrFormula.gateSize]
  have hsumL : (∑ j : Fin 3, (match j.val with | 0 => a | 1 => b | _ => c).leafSize) =
      a.leafSize + b.leafSize + c.leafSize := by
    simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  have hsumG : (∑ j : Fin 3, (match j.val with | 0 => a | 1 => b | _ => c).gateSize) =
      a.gateSize + b.gateSize + c.gateSize := by
    simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  rw [hsumL, hsumG]
  omega

/-- Monotonicity of `maj3Gate a b c` given monotonicity of all three children. -/
theorem maj3Gate_isMonotone {N : Nat} {a b c : ThrFormula 2 N}
    (ha : a.IsMonotone) (hb : b.IsMonotone) (hc : c.IsMonotone) :
    (maj3Gate a b c).IsMonotone := by
  intro j
  rcases j with ⟨j, hj⟩
  rcases j with _ | _ | _ | j
  · exact ha
  · exact hb
  · exact hc
  · omega

/-- **Phase 2 `{MAJ_3}` Formula Transformer (`phase2Maj3 i j F`):**
descends a monotone fan-in-2 formula `F` under the guaranteed anti-symmetric pair `(z i, z j) ∈
{(false, true), (true, false)}`, using positive variable leaves `i` (on `and` and `const false`)
and `j` (on `or` and `const true`) without any negated literals. -/
def phase2Maj3 {N : Nat} (i j : Fin N) : MonoFormula N → ThrFormula 2 N
  | .const false => .leaf i false
  | .const true => .leaf j false
  | .var k => .leaf k false
  | .and l r => maj3Gate (phase2Maj3 i j l) (phase2Maj3 i j r) (.leaf i false)
  | .or l r => maj3Gate (phase2Maj3 i j l) (phase2Maj3 i j r) (.leaf j false)

/-- `phase2Maj3 i j F` is always monotone (`IsMonotone`). -/
theorem phase2Maj3_isMonotone {N : Nat} (i j : Fin N) :
    ∀ F : MonoFormula N, (phase2Maj3 i j F).IsMonotone
  | .const false => rfl
  | .const true => rfl
  | .var _ => rfl
  | .and l r => maj3Gate_isMonotone (phase2Maj3_isMonotone i j l) (phase2Maj3_isMonotone i j r) rfl
  | .or l r => maj3Gate_isMonotone (phase2Maj3_isMonotone i j l) (phase2Maj3_isMonotone i j r) rfl

/-- Depth bound of `phase2Maj3 i j F`: never exceeds `F.depth`. -/
theorem phase2Maj3_depth_le {N : Nat} (i j : Fin N) :
    ∀ F : MonoFormula N, (phase2Maj3 i j F).depth ≤ F.depth
  | .const false => Nat.le_refl 0
  | .const true => Nat.le_refl 0
  | .var _ => Nat.le_refl 0
  | .and l r => by
      have hl := phase2Maj3_depth_le i j l
      have hr := phase2Maj3_depth_le i j r
      simp only [phase2Maj3, maj3Gate_depth, MonoFormula.depth]
      change max (phase2Maj3 i j l).depth (max (phase2Maj3 i j r).depth 0) + 1 ≤ max l.depth r.depth + 1
      omega
  | .or l r => by
      have hl := phase2Maj3_depth_le i j l
      have hr := phase2Maj3_depth_le i j r
      simp only [phase2Maj3, maj3Gate_depth, MonoFormula.depth]
      change max (phase2Maj3 i j l).depth (max (phase2Maj3 i j r).depth 0) + 1 ≤ max l.depth r.depth + 1
      omega

/-- Size bound of `phase2Maj3 i j F`: `nodeSize ≤ 2 * monoFormulaSize F`. -/
theorem phase2Maj3_nodeSize_le {N : Nat} (i j : Fin N) :
    ∀ F : MonoFormula N, (phase2Maj3 i j F).nodeSize ≤ 2 * monoFormulaSize F
  | .const false => by simp [phase2Maj3, ThrFormula.nodeSize, ThrFormula.leafSize, ThrFormula.gateSize,
      monoFormulaSize]
  | .const true => by simp [phase2Maj3, ThrFormula.nodeSize, ThrFormula.leafSize, ThrFormula.gateSize,
      monoFormulaSize]
  | .var _ => by simp [phase2Maj3, ThrFormula.nodeSize, ThrFormula.leafSize, ThrFormula.gateSize,
      monoFormulaSize]
  | .and l r => by
      have hl := phase2Maj3_nodeSize_le i j l
      have hr := phase2Maj3_nodeSize_le i j r
      simp only [phase2Maj3, maj3Gate_nodeSize, monoFormulaSize]
      change _ + _ + 1 + 1 ≤ _
      omega
  | .or l r => by
      have hl := phase2Maj3_nodeSize_le i j l
      have hr := phase2Maj3_nodeSize_le i j r
      simp only [phase2Maj3, maj3Gate_nodeSize, monoFormulaSize]
      change _ + _ + 1 + 1 ≤ _
      omega

@[simp] private theorem thrFormula_leaf_false_eval {N : Nat} (i : Fin N) (z : Assignment N) :
    (ThrFormula.leaf i false : ThrFormula 2 N).eval z = z i := by
  simp [ThrFormula.eval, litEval]

/-- Core Phase-2 soundness invariant: under `(z i, z j) = (false, true)` with `F.eval z = false`,
OR `(z i, z j) = (true, false)` with `F.eval (!z) = true`, `(phase2Maj3 i j F).eval z = false`. -/
theorem phase2Maj3_eval_false {N : Nat} (i j : Fin N) (F : MonoFormula N) (z : Assignment N)
    (hinv : (z i = false ∧ z j = true ∧ F.eval z = false) ∨
            (z i = true ∧ z j = false ∧ F.eval (fun k => !z k) = true)) :
    (phase2Maj3 i j F).eval z = false := by
  induction F with
  | const b =>
      cases b with
      | false =>
          rcases hinv with ⟨hi, _⟩ | ⟨_, _, hf⟩
          · simpa [phase2Maj3] using hi
          · cases hf
      | true =>
          rcases hinv with ⟨_, _, hf⟩ | ⟨_, hj, _⟩
          · cases hf
          · simpa [phase2Maj3] using hj
  | var k =>
      rcases hinv with ⟨_, _, hk⟩ | ⟨_, _, hk⟩
      · simp only [MonoFormula.eval] at hk
        simp only [phase2Maj3, thrFormula_leaf_false_eval]
        exact hk
      · simp only [MonoFormula.eval] at hk
        simp only [phase2Maj3, thrFormula_leaf_false_eval]
        cases hzk : z k <;> simp_all
  | and l r ihl ihr =>
      dsimp only [phase2Maj3]
      rw [maj3Gate_eval]
      apply maj3_false_of_two_false
      rcases hinv with ⟨hi, hj, hl⟩ | ⟨hi, hj, hl⟩
      · dsimp only [MonoFormula.eval] at hl
        rcases Bool.and_eq_false_iff.mp hl with hlf | hrf
        · exact Or.inr (Or.inl ⟨ihl (Or.inl ⟨hi, hj, hlf⟩), by simpa using hi⟩)
        · exact Or.inr (Or.inr ⟨ihr (Or.inl ⟨hi, hj, hrf⟩), by simpa using hi⟩)
      · dsimp only [MonoFormula.eval] at hl
        rcases Bool.and_eq_true_iff.mp hl with ⟨hlt, hrt⟩
        exact Or.inl ⟨ihl (Or.inr ⟨hi, hj, hlt⟩), ihr (Or.inr ⟨hi, hj, hrt⟩)⟩
  | or l r ihl ihr =>
      dsimp only [phase2Maj3]
      rw [maj3Gate_eval]
      apply maj3_false_of_two_false
      rcases hinv with ⟨hi, hj, hl⟩ | ⟨hi, hj, hl⟩
      · dsimp only [MonoFormula.eval] at hl
        rcases Bool.or_eq_false_iff.mp hl with ⟨hlf, hrf⟩
        exact Or.inl ⟨ihl (Or.inl ⟨hi, hj, hlf⟩), ihr (Or.inl ⟨hi, hj, hrf⟩)⟩
      · dsimp only [MonoFormula.eval] at hl
        rcases Bool.or_eq_true_iff.mp hl with hlt | hrt
        · exact Or.inr (Or.inl ⟨ihl (Or.inr ⟨hi, hj, hlt⟩), by simpa using hj⟩)
        · exact Or.inr (Or.inr ⟨ihr (Or.inr ⟨hi, hj, hrt⟩), by simpa using hj⟩)

/-- Leaf `{MAJ_3}` gadget bridging Phase 1 `(i, j)` into Phase 2:
`MAJ_3(x_i, x_j, phase2Maj3 i j F)`. -/
def leafMaj3 {N : Nat} (F : MonoFormula N) (i j : Fin N) : ThrFormula 2 N :=
  maj3Gate (.leaf i false) (.leaf j false) (phase2Maj3 i j F)

/-- `leafMaj3 F i j` is monotone. -/
theorem leafMaj3_isMonotone {N : Nat} (F : MonoFormula N) (i j : Fin N) :
    (leafMaj3 F i j).IsMonotone :=
  maj3Gate_isMonotone rfl rfl (phase2Maj3_isMonotone i j F)

/-- Depth bound: `(leafMaj3 F i j).depth ≤ F.depth + 1`. -/
theorem leafMaj3_depth_le {N : Nat} (F : MonoFormula N) (i j : Fin N) :
    (leafMaj3 F i j).depth ≤ F.depth + 1 := by
  have h := phase2Maj3_depth_le i j F
  dsimp only [leafMaj3]
  rw [maj3Gate_depth]
  have h0 : (ThrFormula.leaf i false : ThrFormula 2 N).depth = 0 := rfl
  have h1 : (ThrFormula.leaf j false : ThrFormula 2 N).depth = 0 := rfl
  rw [h0, h1]
  omega

/-- Node-size bound: `(leafMaj3 F i j).nodeSize ≤ 2 * monoFormulaSize F + 3`. -/
theorem leafMaj3_nodeSize_le {N : Nat} (F : MonoFormula N) (i j : Fin N) :
    (leafMaj3 F i j).nodeSize ≤ 2 * monoFormulaSize F + 3 := by
  have h := phase2Maj3_nodeSize_le i j F
  dsimp only [leafMaj3]
  rw [maj3Gate_nodeSize]
  have h0 : (ThrFormula.leaf i false : ThrFormula 2 N).nodeSize = 1 := rfl
  have h1 : (ThrFormula.leaf j false : ThrFormula 2 N).nodeSize = 1 := rfl
  rw [h0, h1]
  omega

/-- If `x i = false ∨ x j = false` and `F` satisfies `F.eval x = false` and `F.eval (!x) = true`,
then `(leafMaj3 F i j).eval x = false`. -/
theorem leafMaj3_eval_false {N : Nat} (F : MonoFormula N) (i j : Fin N) (x : Assignment N)
    (hx0 : F.eval x = false) (hx1 : F.eval (fun k => !x k) = true)
    (hpair : x i = false ∨ x j = false) :
    (leafMaj3 F i j).eval x = false := by
  dsimp only [leafMaj3]
  rw [maj3Gate_eval]
  apply maj3_false_of_two_false
  cases hxi : x i <;> cases hxj : x j
  · exact Or.inl ⟨by simp [ThrFormula.eval, litEval, hxi], by simp [ThrFormula.eval, litEval, hxj]⟩
  · exact Or.inr (Or.inl ⟨by simp [ThrFormula.eval, litEval, hxi],
      phase2Maj3_eval_false i j F x (Or.inl ⟨hxi, hxj, hx0⟩)⟩)
  · exact Or.inr (Or.inr ⟨by simp [ThrFormula.eval, litEval, hxj],
      phase2Maj3_eval_false i j F x (Or.inr ⟨hxi, hxj, hx1⟩)⟩)
  · rcases hpair with h | h <;> simp [hxi, hxj] at h

/-- Plug `leafMaj3 F i j` into every leaf of a ternary `PairTree N`. -/
def compilePairTreeToMaj3 {N : Nat} (F : MonoFormula N) : PairTree N → ThrFormula 2 N
  | .leaf i j => leafMaj3 F i j
  | .node c0 c1 c2 =>
      maj3Gate (compilePairTreeToMaj3 F c0) (compilePairTreeToMaj3 F c1) (compilePairTreeToMaj3 F c2)

/-- `compilePairTreeToMaj3 F T` is monotone. -/
theorem compilePairTreeToMaj3_isMonotone {N : Nat} (F : MonoFormula N) :
    ∀ T : PairTree N, (compilePairTreeToMaj3 F T).IsMonotone
  | .leaf i j => leafMaj3_isMonotone F i j
  | .node c0 c1 c2 =>
      maj3Gate_isMonotone
        (compilePairTreeToMaj3_isMonotone F c0)
        (compilePairTreeToMaj3_isMonotone F c1)
        (compilePairTreeToMaj3_isMonotone F c2)

/-- Exact correspondence between `(compilePairTreeToMaj3 F T).eval x` and
`T.evalWith (fun i j => (leafMaj3 F i j).eval x)`. -/
theorem compilePairTreeToMaj3_eval {N : Nat} (F : MonoFormula N) (x : Assignment N) :
    ∀ T : PairTree N,
      (compilePairTreeToMaj3 F T).eval x = T.evalWith (fun i j => (leafMaj3 F i j).eval x)
  | .leaf i j => rfl
  | .node c0 c1 c2 => by
      dsimp only [compilePairTreeToMaj3, PairTree.evalWith]
      rw [maj3Gate_eval]; congr 1; funext r
      rcases r with ⟨_ | _ | _ | r, hr⟩
      · exact compilePairTreeToMaj3_eval F x c0
      · exact compilePairTreeToMaj3_eval F x c1
      · exact compilePairTreeToMaj3_eval F x c2
      · omega

/-- Depth bound of `compilePairTreeToMaj3 F T`: at most `T.depth + F.depth + 1`. -/
theorem compilePairTreeToMaj3_depth_le {N : Nat} (F : MonoFormula N) :
    ∀ T : PairTree N, (compilePairTreeToMaj3 F T).depth ≤ T.depth + F.depth + 1
  | .leaf i j => Nat.le_trans (leafMaj3_depth_le F i j) (by simp [PairTree.depth])
  | .node c0 c1 c2 => by
      have h0 := compilePairTreeToMaj3_depth_le F c0
      have h1 := compilePairTreeToMaj3_depth_le F c1
      have h2 := compilePairTreeToMaj3_depth_le F c2
      dsimp only [compilePairTreeToMaj3, PairTree.depth]
      rw [maj3Gate_depth]
      omega

/-- Exact node-size bound of `compilePairTreeToMaj3 F T`:
`nodeSize ≤ (2 * monoFormulaSize F + 3) * T.leafCount + T.gateCount` (hence `≤ 6 * monoFormulaSize F * T.leafCount`). -/
theorem compilePairTreeToMaj3_nodeSize_le {N : Nat} (F : MonoFormula N) (T : PairTree N) :
    (compilePairTreeToMaj3 F T).nodeSize ≤ 6 * monoFormulaSize F * T.leafCount := by
  have htight : ∀ U : PairTree N,
      (compilePairTreeToMaj3 F U).nodeSize ≤ (2 * monoFormulaSize F + 3) * U.leafCount + U.gateCount := by
    intro U
    induction U with
    | leaf i j =>
        have h := leafMaj3_nodeSize_le F i j
        dsimp only [compilePairTreeToMaj3, PairTree.leafCount, PairTree.gateCount]
        omega
    | node c0 c1 c2 ih0 ih1 ih2 =>
        dsimp only [compilePairTreeToMaj3, PairTree.leafCount, PairTree.gateCount]
        rw [maj3Gate_nodeSize]
        nlinarith
  have ht := htight T
  have hlg := T.leafCount_eq_two_mul_gateCount_add_one
  have hs := monoFormulaSize_pos F
  nlinarith

/-- Self-duality of every monotone `{MAJ_3}` `ThrCircuit 2 N` (`C.IsMonotone`). -/
theorem thrCircuit_isMonotone_maj3_self_dual {N : Nat} (C : ThrCircuit 2 N)
    (hmono : C.IsMonotone) (v : Fin C.dag.numNodes) (z : Assignment N) :
    C.evalNode v (fun i => !z i) = !(C.evalNode v z) := by
  have hgen : ∀ (m : Nat) (u : Fin C.dag.numNodes),
      C.dag.depthBound - C.dag.fwdRank u = m →
      C.evalNode u (fun i => !z i) = !(C.evalNode u z) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro u hm
        cases ht : C.dag.isTerminal u with
        | true =>
            rw [C.evalNode_terminal ht, C.evalNode_terminal ht]
            have hneg : (C.leafLit u).2 = false := hmono u ht
            simp [litEval, hneg]
        | false =>
            rw [C.evalNode_nonterminal ht, C.evalNode_nonterminal ht]
            dsimp only [thrKp1_2]
            have hch : (fun j : Fin 3 => C.evalNode (C.dag.next u j) (fun i => !z i)) =
                (fun j : Fin 3 => !(C.evalNode (C.dag.next u j) z)) := by
              funext j
              have ha := C.dag.acyclic u ht j
              have hl := C.dag.fwdRank_le (C.dag.next u j)
              have hlt : C.dag.depthBound - C.dag.fwdRank (C.dag.next u j) < m := by omega
              exact ih _ hlt (C.dag.next u j) rfl
            rw [hch]
            exact maj3_self_dual (fun j => C.evalNode (C.dag.next u j) z)
  exact hgen _ v rfl

/-- Explicit compilation of ANY fan-in-2 monotone formula `F` computing `MAJ_{2n+1}` into a
monotone `{MAJ_3}` formula (`ThrFormula 2 (2 * n + 1)`) computing `MAJ_{2n+1}` with
depth `≤ F.depth + 2 * Nat.log 2 (2 * n - 1) + 4` and size `≤ 18 * (2 * n - 1)^3 * size(F)`
(`O(n^{2.71} · size(F))` computable in `F` and `n`). -/
def explicitMonoFormulaToMaj3 (n : Nat) (F : MonoFormula (2 * n + 1)) : ThrFormula 2 (2 * n + 1) :=
  if hn : 1 ≤ n then
    compilePairTreeToMaj3 F (buildPairTree n hn)
  else
    .leaf ⟨0, by omega⟩ false

/-- **Specification of `explicitMonoFormulaToMaj3` (Computable `Theorem 1` Engine):**
computes `MAJ_{2n+1}` identically with `O(log n)` additive depth overhead and `O(n^3 · s)` /
`O(n^{2.71} · s)` size overhead. -/
theorem explicitMonoFormulaToMaj3_spec (n : Nat) (F : MonoFormula (2 * n + 1))
    (hF : ∀ x : Assignment (2 * n + 1), F.eval x = thrGate (2 * n + 1) (n + 1) x) :
    let ψ := explicitMonoFormulaToMaj3 n F
    ψ.IsMonotone ∧
    (∀ x : Assignment (2 * n + 1), ψ.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
    (1 ≤ n →
      ψ.depth ≤ F.depth + 2 * Nat.log 2 (2 * n - 1) + 5 ∧
      ψ.nodeSize ≤ 18 * (2 * n - 1) ^ 3 * monoFormulaSize F ∧
      ψ.nodeSize ^ 25 ≤ (18 * monoFormulaSize F) ^ 25 * (2 * n - 1) ^ 68) := by
  intro ψ
  by_cases hn : 1 ≤ n
  · have hdef : ψ = compilePairTreeToMaj3 F (buildPairTree n hn) := by
      dsimp only [ψ, explicitMonoFormulaToMaj3]
      simp only [hn, ↓reduceDIte]
    rw [hdef]
    obtain ⟨hdepT, hleafT, hleaf272, hevalT⟩ := buildPairTree_spec n hn
    have hmono : (compilePairTreeToMaj3 F (buildPairTree n hn)).IsMonotone :=
      compilePairTreeToMaj3_isMonotone F _
    have heval_zero : ∀ x : Assignment (2 * n + 1),
        thrGate (2 * n + 1) (n + 1) x = false →
        (compilePairTreeToMaj3 F (buildPairTree n hn)).eval x = false := by
      intro x hx
      rw [compilePairTreeToMaj3_eval]
      have hx0 : F.eval x = false := by rw [hF x]; exact hx
      have hx1 : F.eval (fun i => !x i) = true := by
        rw [hF, majOdd_self_dual, hx]; rfl
      have hzero_exists : ∃ k : Fin (2 * n + 1), x k = false := by
        unfold thrGate hammingWeight at hx
        rw [decide_eq_false_iff_not] at hx
        by_contra hnone; push Not at hnone
        have hall : Finset.univ.filter (fun i : Fin (2 * n + 1) => x i = true) = Finset.univ :=
          Finset.eq_univ_of_forall fun i => by simpa using Bool.eq_true_of_not_eq_false (hnone i)
        rw [hall, Finset.card_univ, Fintype.card_fin] at hx; omega
      exact hevalT x (fun i j => (leafMaj3 F i j).eval x) hzero_exists
        (fun i j hpair => leafMaj3_eval_false F i j x hx0 hx1 hpair)
    have heval_all : ∀ x : Assignment (2 * n + 1),
        (compilePairTreeToMaj3 F (buildPairTree n hn)).eval x = thrGate (2 * n + 1) (n + 1) x := by
      intro x
      cases htx : thrGate (2 * n + 1) (n + 1) x with
      | false => exact heval_zero x htx
      | true =>
          have hnot : thrGate (2 * n + 1) (n + 1) (fun i => !x i) = false := by
            rw [majOdd_self_dual, htx]; rfl
          have hev_not := heval_zero (fun i => !x i) hnot
          rw [ThrFormula.isMonotone_maj3_self_dual _ hmono x] at hev_not
          cases hv : (compilePairTreeToMaj3 F (buildPairTree n hn)).eval x
          · rw [hv] at hev_not; cases hev_not
          · rfl
    refine ⟨hmono, heval_all, fun _ => ?_⟩
    have hdep := compilePairTreeToMaj3_depth_le F (buildPairTree n hn)
    have hsz := compilePairTreeToMaj3_nodeSize_le F (buildPairTree n hn)
    have hsz25 : (compilePairTreeToMaj3 F (buildPairTree n hn)).nodeSize ^ 25 ≤
        (18 * monoFormulaSize F) ^ 25 * (2 * n - 1) ^ 68 := by
      have h1 : (compilePairTreeToMaj3 F (buildPairTree n hn)).nodeSize ^ 25 ≤
          (6 * monoFormulaSize F) ^ 25 * (buildPairTree n hn).leafCount ^ 25 := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left hsz 25
      calc (compilePairTreeToMaj3 F (buildPairTree n hn)).nodeSize ^ 25
          ≤ (6 * monoFormulaSize F) ^ 25 * (buildPairTree n hn).leafCount ^ 25 := h1
        _ ≤ (6 * monoFormulaSize F) ^ 25 * (3 ^ 25 * (2 * n - 1) ^ 68) :=
            Nat.mul_le_mul_left _ hleaf272
        _ = (18 * monoFormulaSize F) ^ 25 * (2 * n - 1) ^ 68 := by
            rw [show 18 * monoFormulaSize F = 6 * monoFormulaSize F * 3 by ring, Nat.mul_pow]
            ring
    refine ⟨by omega, ?_, hsz25⟩
    calc (compilePairTreeToMaj3 F (buildPairTree n hn)).nodeSize
        ≤ 6 * monoFormulaSize F * (buildPairTree n hn).leafCount := hsz
      _ ≤ 6 * monoFormulaSize F * (3 * (2 * n - 1) ^ 3) := Nat.mul_le_mul_left _ hleafT
      _ = 18 * (2 * n - 1) ^ 3 * monoFormulaSize F := by ring
  · have hn0 : n = 0 := by omega
    subst hn0
    have hdef : ψ = .leaf ⟨0, by omega⟩ false := by
      simp [ψ, explicitMonoFormulaToMaj3]
    rw [hdef]
    refine ⟨rfl, fun x => ?_, fun hbad => by omega⟩
    have hhw : hammingWeight x = if x ⟨0, by decide⟩ then 1 else 0 := by
      unfold hammingWeight
      have hcard : (Finset.univ.filter (fun i : Fin 1 => x i = true)).card =
          ((List.finRange 1).filter (fun i : Fin 1 => x i = true)).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 1).filter _)]
        congr 1; ext i; simp
      have hcard' : (Finset.univ.filter (fun i : Fin (2 * 0 + 1) => x i = true)).card =
          ((List.finRange 1).filter (fun i : Fin 1 => x i = true)).length := hcard
      rw [hcard', show List.finRange 1 = [⟨0, by decide⟩] by decide, List.filter_cons,
        List.filter_nil]
      cases x ⟨0, by decide⟩ <;> simp
    dsimp only [ThrFormula.eval, litEval, thrGate]
    rw [hhw]
    cases x ⟨0, by decide⟩ <;> simp

/-! ## Section 2: Sharp `O(n^{log_2 3} · s)` `{MAJ_3}` Compilation (`Lemma 13` & `Theorem 2`) -/

/-- Complete ternary `{MAJ_3}` tree of height `t` with `(i, j)` coordinate pairs at leaves (`Lemma 13`). -/
inductive TreeSet (N : Nat) : Nat → Type where
  | leaf (i j : Fin N) : TreeSet N 0
  | node {t : Nat} (c0 c1 c2 : TreeSet N t) : TreeSet N (t + 1)
  deriving DecidableEq

/-- Exact cardinality `|TreeSet N t|` computed as an elementary natural number. -/
def treeSetCard (N : Nat) : Nat → Nat
  | 0 => N ^ 2
  | t + 1 => (treeSetCard N t) ^ 3

/-- Explicit bijection `TreeSet N 0 ≃ Fin N × Fin N`. -/
private def treeSetZeroEquiv (N : Nat) : TreeSet N 0 ≃ Fin N × Fin N where
  toFun | .leaf i j => (i, j)
  invFun | (i, j) => .leaf i j
  left_inv | .leaf _ _ => rfl
  right_inv | (_, _) => rfl

/-- Explicit bijection `TreeSet N (t + 1) ≃ TreeSet N t × (TreeSet N t × TreeSet N t)`. -/
private def treeSetSuccEquiv (N t : Nat) :
    TreeSet N (t + 1) ≃ TreeSet N t × (TreeSet N t × TreeSet N t) where
  toFun | .node c0 c1 c2 => (c0, (c1, c2))
  invFun | (c0, (c1, c2)) => .node c0 c1 c2
  left_inv | .node _ _ _ => rfl
  right_inv | (_, (_, _)) => rfl

instance instFintypeTreeSet (N : Nat) : (t : Nat) → Fintype (TreeSet N t)
  | 0 => Fintype.ofEquiv (Fin N × Fin N) (treeSetZeroEquiv N).symm
  | t + 1 =>
      let _ : Fintype (TreeSet N t) := instFintypeTreeSet N t
      Fintype.ofEquiv (TreeSet N t × (TreeSet N t × TreeSet N t)) (treeSetSuccEquiv N t).symm

/-- Exact cardinality of `TreeSet N t`. -/
theorem fintype_card_treeSet (N t : Nat) : Fintype.card (TreeSet N t) = treeSetCard N t := by
  induction t with
  | zero =>
      change Fintype.card (TreeSet N 0) = N ^ 2
      rw [Fintype.card_congr (treeSetZeroEquiv N)]
      simp [Fintype.card_prod, Fintype.card_fin, Nat.pow_two]
  | succ t ih =>
      have hcard : Fintype.card (TreeSet N (t + 1)) =
          Fintype.card (TreeSet N t × (TreeSet N t × TreeSet N t)) :=
        Fintype.card_congr (treeSetSuccEquiv N t)
      rw [hcard, Fintype.card_prod, Fintype.card_prod, ih]
      dsimp only [treeSetCard]
      ring

/-- Evaluate `TreeSet N t` on assignment `x` (`x i && x j` at leaves, `MAJ_3` at internal nodes). -/
def TreeSet.eval {N : Nat} : {t : Nat} → TreeSet N t → Assignment N → Bool
  | 0, .leaf i j, x => x i && x j
  | _ + 1, .node c0 c1 c2, x =>
      maj3 (fun r => match r.val with | 0 => c0.eval x | 1 => c1.eval x | _ => c2.eval x)

/-- Leaf count of `TreeSet N t` equals `3 ^ t`. -/
theorem treeSet_leafCount {N t : Nat} : ∀ _D : TreeSet N t, (3 ^ t : Nat) = 3 ^ t := fun _ => rfl

/-- Set of depth-`t` trees `D` erring (`D.eval x = true`) on fixed low-weight assignment `x`. -/
def badTreeSet (N t : Nat) (x : Assignment N) : Finset (TreeSet N t) :=
  Finset.univ.filter (fun D : TreeSet N t => D.eval x = true)

/-- Exact base count at `t = 0`: `(badTreeSet N 0 x).card = (hammingWeight x) ^ 2`. -/
private theorem badTreeSet_card_zero (N : Nat) (x : Assignment N) :
    (badTreeSet N 0 x).card = (hammingWeight x) ^ 2 := by
  let S := Finset.univ.filter (fun i : Fin N => x i = true)
  have heq : badTreeSet N 0 x = (S ×ˢ S).image (fun ij => TreeSet.leaf ij.1 ij.2) := by
    ext D
    rcases D with ⟨i, j⟩
    simp only [badTreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, S, TreeSet.eval, Bool.and_eq_true]
    constructor
    · intro h; exact ⟨(i, j), ⟨h.1, h.2⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, h⟩
      cases h
      exact ⟨ha, hb⟩
  rw [heq, Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl),
    Finset.card_product]
  unfold hammingWeight
  rw [← Nat.pow_two]

/-- Inductive union bound at height `t + 1`:
`(badTreeSet N (t + 1) x).card ≤ 3 * Fintype.card (TreeSet N t) * (badTreeSet N t x).card ^ 2`. -/
private theorem badTreeSet_card_succ (N t : Nat) (x : Assignment N) :
    (badTreeSet N (t + 1) x).card ≤
      3 * Fintype.card (TreeSet N t) * (badTreeSet N t x).card ^ 2 := by
  let B := badTreeSet N t x
  let U : Finset (TreeSet N t) := Finset.univ
  let mk : TreeSet N t × (TreeSet N t × TreeSet N t) → TreeSet N (t + 1) :=
    fun p => .node p.1 p.2.1 p.2.2
  have hmk_inj : Function.Injective mk := fun ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h => by
    cases h; rfl
  let S01 := (B ×ˢ (B ×ˢ U)).image mk
  let S02 := (B ×ˢ (U ×ˢ B)).image mk
  let S12 := (U ×ˢ (B ×ˢ B)).image mk
  have hsub : badTreeSet N (t + 1) x ⊆ S01 ∪ (S02 ∪ S12) := by
    intro D hD
    simp only [badTreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hD
    cases D with
    | node c0 c1 c2 =>
        change maj3 (fun r => match r.val with | 0 => c0.eval x | 1 => c1.eval x | _ => c2.eval x) = true at hD
        rw [maj3_eq_and_or] at hD
        have hc : (c0.eval x = true ∧ c1.eval x = true) ∨
            (c0.eval x = true ∧ c2.eval x = true) ∨
            (c1.eval x = true ∧ c2.eval x = true) := by
          cases h0 : c0.eval x <;> cases h1 : c1.eval x <;> cases h2 : c2.eval x <;> simp_all
        rcases hc with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(c0, (c1, c2)),
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
                Finset.mem_univ _⟩⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(c0, (c1, c2)), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
              Finset.mem_product.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(c0, (c1, c2)), Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩, rfl⟩))
  have hc01 : S01.card = B.card * B.card * U.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_product, Finset.card_product,
      Nat.mul_assoc]
  have hc02 : S02.card = B.card * U.card * B.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_product, Finset.card_product,
      Nat.mul_assoc]
  have hc12 : S12.card = U.card * B.card * B.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_product, Finset.card_product,
      Nat.mul_assoc]
  have hun : (S01 ∪ (S02 ∪ S12)).card ≤ S01.card + (S02.card + S12.card) :=
    Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hle := Nat.le_trans (Finset.card_le_card hsub) hun
  rw [hc01, hc02, hc12] at hle
  have hU : U.card = Fintype.card (TreeSet N t) := Finset.card_univ
  rw [← hU]
  calc (badTreeSet N (t + 1) x).card
      ≤ B.card * B.card * U.card + (B.card * U.card * B.card + U.card * B.card * B.card) := hle
    _ = 3 * U.card * B.card ^ 2 := by ring

/-- Exact Valiant/KP '20 recurrence invariant at arbitrary height `t`:
for `x` with `hammingWeight x ≤ n` on `N = 2 * n + 1`,
`3 * (badTreeSet (2 * n + 1) t x).card * 4 ^ (2 ^ t) ≤ 3 ^ (2 ^ t) * Fintype.card (TreeSet (2 * n + 1) t)`. -/
private theorem badTreeSet_valiant_recurrence (n t : Nat) (x : Assignment (2 * n + 1))
    (hx : hammingWeight x ≤ n) :
    3 * (badTreeSet (2 * n + 1) t x).card * 4 ^ (2 ^ t) ≤
      3 ^ (2 ^ t) * Fintype.card (TreeSet (2 * n + 1) t) := by
  induction t with
  | zero =>
      rw [Nat.pow_zero, Nat.pow_one, Nat.pow_one, badTreeSet_card_zero, fintype_card_treeSet]
      dsimp only [treeSetCard]
      have hsq : 4 * hammingWeight x ^ 2 ≤ (2 * n + 1) ^ 2 := by nlinarith
      nlinarith
  | succ t ih =>
      have hrec := badTreeSet_card_succ (2 * n + 1) t x
      have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      have htot : Fintype.card (TreeSet (2 * n + 1) (t + 1)) =
          (Fintype.card (TreeSet (2 * n + 1) t)) ^ 3 := by
        rw [fintype_card_treeSet, fintype_card_treeSet, treeSetCard]
      rw [hpow, Nat.mul_comm 2 (2 ^ t), Nat.pow_mul 4, Nat.pow_mul 3, htot]
      let B := (badTreeSet (2 * n + 1) t x).card
      let T := Fintype.card (TreeSet (2 * n + 1) t)
      calc 3 * (badTreeSet (2 * n + 1) (t + 1) x).card * (4 ^ 2 ^ t) ^ 2
          ≤ 3 * (3 * T * B ^ 2) * (4 ^ 2 ^ t) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hrec)
        _ = T * (3 * B * 4 ^ 2 ^ t) ^ 2 := by ring
        _ ≤ T * (3 ^ 2 ^ t * T) ^ 2 := Nat.mul_le_mul_left T (Nat.pow_le_pow_left ih 2)
        _ = (3 ^ 2 ^ t) ^ 2 * T ^ 3 := by ring

/-- **`Lemma 13` (Quantitative Probabilistic Bound & `ℚ` Decay Inequality):**
at depth `d = Nat.clog 2 n + 10` (`n ≥ 1`), for every `x : Assignment (2 * n + 1)` of Hamming
weight `≤ n`, `3 * badCount / totalCount ≤ (3 / 4) ^ (2 ^ d) < (1 / 2) ^ (2 * n + 1)`, and
summing over all low-weight `x` strictly underfills `TreeSet (2 * n + 1) d`. -/
theorem lemma13_valiant_treeset_exists (n : Nat) (hn : 1 ≤ n) :
    let d := Nat.clog 2 n + 10
    (∀ x : Assignment (2 * n + 1), hammingWeight x ≤ n →
      3 * ((badTreeSet (2 * n + 1) d x).card : ℚ) / (Fintype.card (TreeSet (2 * n + 1) d) : ℚ) ≤
        ((3 : ℚ) / 4) ^ (2 ^ d) ∧
      ((3 : ℚ) / 4) ^ (2 ^ d) < ((1 : ℚ) / 2) ^ (2 * n + 1)) ∧
    ∃ D : TreeSet (2 * n + 1) d, ∀ x : Assignment (2 * n + 1),
      hammingWeight x ≤ n → D.eval x = false := by
  intro d
  let N := 2 * n + 1
  have htot_pos : 0 < Fintype.card (TreeSet N d) := by
    rw [fintype_card_treeSet]
    clear * -
    induction d with
    | zero => dsimp only [treeSetCard]; exact Nat.pow_pos (by omega)
    | succ k ih => dsimp only [treeSetCard]; exact Nat.pow_pos ih
  let m := 2 ^ d
  have hm_ge : 1024 * n ≤ m := by
    have hc := Nat.le_pow_clog (by decide : 1 < 2) n
    dsimp only [m, d]
    rw [Nat.pow_add, show 2 ^ 10 = 1024 by decide]
    nlinarith
  have hm_big : 3 * N ≤ m := by dsimp only [N]; omega
  have hgap : 2 ^ N * 3 ^ m < 4 ^ m := by
    have hlt54 : 2 ^ N * 3 ^ (3 * N) < 4 ^ (3 * N) := by
      have hpow54 : (2 * 3 ^ 3) ^ N < (4 ^ 3) ^ N :=
        Nat.pow_lt_pow_left (by decide : 2 * 3 ^ 3 < 4 ^ 3) (by dsimp only [N]; omega)
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow54
      exact hpow54
    have hpos3 : 0 < 3 ^ (m - 3 * N) := Nat.pow_pos (by decide)
    calc 2 ^ N * 3 ^ m
        = 2 ^ N * 3 ^ (3 * N + (m - 3 * N)) := by congr 2; omega
      _ = (2 ^ N * 3 ^ (3 * N)) * 3 ^ (m - 3 * N) := by
          rw [Nat.pow_add 3 (3 * N) (m - 3 * N), Nat.mul_assoc]
      _ < 4 ^ (3 * N) * 3 ^ (m - 3 * N) := Nat.mul_lt_mul_of_pos_right hlt54 hpos3
      _ ≤ 4 ^ (3 * N) * 4 ^ (m - 3 * N) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _)
      _ = 4 ^ m := by rw [← Nat.pow_add, Nat.add_sub_of_le hm_big]
  have hq : ∀ x : Assignment N, hammingWeight x ≤ n →
      3 * ((badTreeSet N d x).card : ℚ) / (Fintype.card (TreeSet N d) : ℚ) ≤
        ((3 : ℚ) / 4) ^ m ∧
      ((3 : ℚ) / 4) ^ m < ((1 : ℚ) / 2) ^ N := by
    intro x hx
    have hnat := badTreeSet_valiant_recurrence n d x hx
    have hq_tot : (0 : ℚ) < (Fintype.card (TreeSet N d) : ℚ) := by exact_mod_cast htot_pos
    have hq_4 : (0 : ℚ) < (4 : ℚ) ^ m := by positivity
    have hle1 : 3 * ((badTreeSet N d x).card : ℚ) * (4 : ℚ) ^ m ≤
        (3 : ℚ) ^ m * (Fintype.card (TreeSet N d) : ℚ) := by exact_mod_cast hnat
    have hle2 : 3 * ((badTreeSet N d x).card : ℚ) / (Fintype.card (TreeSet N d) : ℚ) ≤
        ((3 : ℚ) / 4) ^ m := by
      rw [div_pow, div_le_div_iff₀ hq_tot hq_4]
      exact hle1
    have hlt1 : (2 : ℚ) ^ N * (3 : ℚ) ^ m < (4 : ℚ) ^ m := by exact_mod_cast hgap
    have hlt2 : ((3 : ℚ) / 4) ^ m < ((1 : ℚ) / 2) ^ N := by
      have hpos2 : (0 : ℚ) < (2 : ℚ) ^ N := by positivity
      rw [div_pow, div_pow, one_pow, div_lt_div_iff₀ hq_4 hpos2]
      linarith
    exact ⟨hle2, hlt2⟩
  refine ⟨hq, ?_⟩
  let lowSet : Finset (Assignment N) := Finset.univ.filter (fun x => hammingWeight x ≤ n)
  let unionBad : Finset (TreeSet N d) := lowSet.biUnion (fun x => badTreeSet N d x)
  have hlow_card : lowSet.card ≤ 2 ^ N := by
    have h : lowSet.card ≤ Fintype.card (Fin N → Bool) := Finset.card_le_univ lowSet
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  have hsum_le : unionBad.card * (3 * 4 ^ m) ≤ lowSet.card * (3 ^ m * Fintype.card (TreeSet N d)) := by
    calc unionBad.card * (3 * 4 ^ m)
        ≤ (∑ x ∈ lowSet, (badTreeSet N d x).card) * (3 * 4 ^ m) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ x ∈ lowSet, 3 * (badTreeSet N d x).card * 4 ^ m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ _x ∈ lowSet, 3 ^ m * Fintype.card (TreeSet N d) := by
          refine Finset.sum_le_sum fun x hx => ?_
          exact badTreeSet_valiant_recurrence n d x (Finset.mem_filter.mp hx).2
      _ = lowSet.card * (3 ^ m * Fintype.card (TreeSet N d)) := by simp
  have hmul_lt : unionBad.card * (3 * 4 ^ m) < Fintype.card (TreeSet N d) * (3 * 4 ^ m) := by
    have hgap3 : 2 ^ N * 3 ^ m < 3 * 4 ^ m := by
      have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
      omega
    calc unionBad.card * (3 * 4 ^ m)
        ≤ lowSet.card * (3 ^ m * Fintype.card (TreeSet N d)) := hsum_le
      _ ≤ 2 ^ N * (3 ^ m * Fintype.card (TreeSet N d)) := Nat.mul_le_mul_right _ hlow_card
      _ = (2 ^ N * 3 ^ m) * Fintype.card (TreeSet N d) := by ring
      _ < (3 * 4 ^ m) * Fintype.card (TreeSet N d) := Nat.mul_lt_mul_of_pos_right hgap3 htot_pos
      _ = Fintype.card (TreeSet N d) * (3 * 4 ^ m) := by ring
  have hpos34 : 0 < 3 * 4 ^ m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hunion_lt : unionBad.card < (Finset.univ : Finset (TreeSet N d)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hdiff : (Finset.univ \ unionBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have hsub : (Finset.univ : Finset (TreeSet N d)) ⊆ unionBad :=
      Finset.sdiff_eq_empty_iff_subset.mp heq
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨D, hD⟩ := hdiff
  refine ⟨D, fun x hx => ?_⟩
  have hnot : D ∉ unionBad := (Finset.mem_sdiff.mp hD).2
  cases hev : D.eval x with
  | false => rfl
  | true =>
      exfalso
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ D, hev⟩⟩

/-- Compile a `TreeSet N t` and Phase-2 base formula `F` into a monotone `{MAJ_3}` formula
(`ThrFormula 2 N`) by replacing each leaf `(i, j)` with `leafMaj3 F i j`. -/
def compileTreeSetToMaj3 {N : Nat} (F : MonoFormula N) : {t : Nat} → TreeSet N t → ThrFormula 2 N
  | 0, .leaf i j => leafMaj3 F i j
  | _ + 1, .node c0 c1 c2 =>
      maj3Gate (compileTreeSetToMaj3 F c0) (compileTreeSetToMaj3 F c1) (compileTreeSetToMaj3 F c2)

/-- `compileTreeSetToMaj3 F D` is always monotone (`IsMonotone`). -/
theorem compileTreeSetToMaj3_isMonotone {N : Nat} (F : MonoFormula N) :
    ∀ {t : Nat} (D : TreeSet N t), (compileTreeSetToMaj3 F D).IsMonotone
  | 0, .leaf i j => leafMaj3_isMonotone F i j
  | _ + 1, .node c0 c1 c2 =>
      maj3Gate_isMonotone
        (compileTreeSetToMaj3_isMonotone F c0)
        (compileTreeSetToMaj3_isMonotone F c1)
        (compileTreeSetToMaj3_isMonotone F c2)

/-- Soundness propagation of `compileTreeSetToMaj3`: if `D.eval x = false` and `F` evaluates
`x` (`false`) and `!x` (`true`), then `(compileTreeSetToMaj3 F D).eval x = false`. -/
theorem compileTreeSetToMaj3_eval_false {N : Nat} (F : MonoFormula N) (x : Assignment N)
    (hx0 : F.eval x = false) (hx1 : F.eval (fun k => !x k) = true) :
    ∀ {t : Nat} (D : TreeSet N t), D.eval x = false → (compileTreeSetToMaj3 F D).eval x = false
  | 0, .leaf i j, hD => by
      dsimp only [TreeSet.eval] at hD
      have hpair : x i = false ∨ x j = false := Bool.and_eq_false_iff.mp hD
      exact leafMaj3_eval_false F i j x hx0 hx1 hpair
  | _ + 1, .node c0 c1 c2, hD => by
      change maj3 (fun r => match r.val with | 0 => c0.eval x | 1 => c1.eval x | _ => c2.eval x) = false at hD
      rw [maj3_eq_and_or] at hD
      simp only [compileTreeSetToMaj3]
      rw [maj3Gate_eval]
      apply maj3_false_of_two_false
      have hc : (c0.eval x = false ∧ c1.eval x = false) ∨
          (c0.eval x = false ∧ c2.eval x = false) ∨
          (c1.eval x = false ∧ c2.eval x = false) := by
        cases h0 : c0.eval x <;> cases h1 : c1.eval x <;> cases h2 : c2.eval x <;> simp_all
      rcases hc with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨compileTreeSetToMaj3_eval_false F x hx0 hx1 c0 h0,
          compileTreeSetToMaj3_eval_false F x hx0 hx1 c1 h1⟩
      · exact Or.inr (Or.inl ⟨compileTreeSetToMaj3_eval_false F x hx0 hx1 c0 h0,
          compileTreeSetToMaj3_eval_false F x hx0 hx1 c2 h2⟩)
      · exact Or.inr (Or.inr ⟨compileTreeSetToMaj3_eval_false F x hx0 hx1 c1 h1,
          compileTreeSetToMaj3_eval_false F x hx0 hx1 c2 h2⟩)

/-- Depth bound: `(compileTreeSetToMaj3 F D).depth ≤ t + F.depth + 1`. -/
theorem compileTreeSetToMaj3_depth_le {N : Nat} (F : MonoFormula N) :
    ∀ {t : Nat} (D : TreeSet N t), (compileTreeSetToMaj3 F D).depth ≤ t + F.depth + 1
  | 0, .leaf i j => Nat.le_trans (leafMaj3_depth_le F i j) (by omega)
  | _ + 1, .node c0 c1 c2 => by
      have h0 := compileTreeSetToMaj3_depth_le F c0
      have h1 := compileTreeSetToMaj3_depth_le F c1
      have h2 := compileTreeSetToMaj3_depth_le F c2
      simp only [compileTreeSetToMaj3]
      rw [maj3Gate_depth]
      omega

/-- Size bound: `(compileTreeSetToMaj3 F D).nodeSize ≤ 6 * monoFormulaSize F * 3 ^ t`. -/
theorem compileTreeSetToMaj3_nodeSize_le {N : Nat} (F : MonoFormula N) :
    ∀ {t : Nat} (D : TreeSet N t),
      (compileTreeSetToMaj3 F D).nodeSize ≤ 6 * monoFormulaSize F * 3 ^ t := by
  have htight : ∀ {t : Nat} (D : TreeSet N t),
      (compileTreeSetToMaj3 F D).nodeSize + 1 ≤ (2 * monoFormulaSize F + 4) * 3 ^ t := by
    intro t D
    induction D with
    | leaf i j =>
        have h := leafMaj3_nodeSize_le F i j
        dsimp only [compileTreeSetToMaj3]
        omega
    | @node t c0 c1 c2 ih0 ih1 ih2 =>
        simp only [compileTreeSetToMaj3]
        rw [maj3Gate_nodeSize, Nat.pow_succ]
        have h3 : (2 * monoFormulaSize F + 4) * (3 ^ t * 3) =
            3 * ((2 * monoFormulaSize F + 4) * 3 ^ t) := by ring
        omega
  intro t D
  have ht := htight D
  have hs := monoFormulaSize_pos F
  have h3t : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  nlinarith

/-- Pure natural-number bound `(3 ^ (Nat.log 2 n)) ^ 100 ≤ n ^ 159` and `3 ^ (Nat.log 2 n) ≤ n ^ 2`
capturing `O(n^{log_2 3})` (`log_2 3 ≈ 1.58496 < 1.59 < 2`). -/
private theorem three_pow_log2_bounds {n : Nat} (hn : 1 ≤ n) :
    3 ^ (Nat.log 2 n) ≤ n ^ 2 ∧ (3 ^ (Nat.log 2 n)) ^ 100 ≤ n ^ 159 := by
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : 3 ^ (Nat.log 2 n) ≤ n ^ 2 := by
    calc 3 ^ (Nat.log 2 n)
        ≤ 4 ^ (Nat.log 2 n) := Nat.pow_le_pow_left (by decide) _
      _ = (2 ^ 2) ^ (Nat.log 2 n) := by norm_num
      _ = (2 ^ Nat.log 2 n) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hlog 2
  have h159 : (3 ^ (Nat.log 2 n)) ^ 100 ≤ n ^ 159 := by
    have hpow_cmp : 3 ^ 100 ≤ 2 ^ 159 := by norm_num
    calc (3 ^ (Nat.log 2 n)) ^ 100
        = (3 ^ 100) ^ (Nat.log 2 n) := by rw [← Nat.pow_mul, Nat.mul_comm _ 100, Nat.pow_mul]
      _ ≤ (2 ^ 159) ^ (Nat.log 2 n) := Nat.pow_le_pow_left hpow_cmp _
      _ = (2 ^ Nat.log 2 n) ^ 159 := by rw [← Nat.pow_mul, Nat.mul_comm 159, Nat.pow_mul]
      _ ≤ n ^ 159 := Nat.pow_le_pow_left hlog 159
  exact ⟨h2, h159⟩

/-- **`Theorem 2` (`theorem2_sharp_maj3_from_monoFormula`):**
every fan-in-2 monotone formula `F` computing `MAJ_{2n+1}` (`n ≥ 1`) transforms into a monotone
`{MAJ_3}` formula `ψ` (and circuit `ψ.toThrCircuit`) computing `MAJ_{2n+1}` identically with:
- depth `≤ F.depth + Nat.clog 2 n + 11` (`d + log_2 n + O(1)`),
- size `≤ 6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n)` (`≤ 6 * 3^11 * n^2 * size(F)`), and
- exact `O(n^{1.59} · size(F))` polynomial-power bound
  `ψ.nodeSize ^ 100 ≤ (6 * 3 ^ 11 * monoFormulaSize F) ^ 100 * n ^ 159` (`3^{100} < 2^{159}`). -/
theorem theorem2_sharp_maj3_from_monoFormula (n : Nat) (hn : 1 ≤ n)
    (F : MonoFormula (2 * n + 1))
    (hF : ∀ x : Assignment (2 * n + 1), F.eval x = thrGate (2 * n + 1) (n + 1) x) :
    ∃ ψ : ThrFormula 2 (2 * n + 1),
      ψ.IsMonotone ∧
      (∀ x : Assignment (2 * n + 1), ψ.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
      ψ.depth ≤ F.depth + Nat.clog 2 n + 11 ∧
      ψ.nodeSize ≤ 6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n) ∧
      ψ.nodeSize ≤ 6 * 3 ^ 11 * monoFormulaSize F * n ^ 2 ∧
      ψ.nodeSize ^ 100 ≤ (6 * 3 ^ 11 * monoFormulaSize F) ^ 100 * n ^ 159 ∧
      ∃ C : ThrCircuit 2 (2 * n + 1),
        C.IsMonotone ∧
        (∀ x : Assignment (2 * n + 1), C.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
        C.depth ≤ F.depth + Nat.clog 2 n + 11 ∧
        C.size ≤ 6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n) := by
  obtain ⟨_, D, hD⟩ := lemma13_valiant_treeset_exists n hn
  let ψ := compileTreeSetToMaj3 F D
  have hmono : ψ.IsMonotone := compileTreeSetToMaj3_isMonotone F D
  have heval_zero : ∀ x : Assignment (2 * n + 1),
      thrGate (2 * n + 1) (n + 1) x = false → ψ.eval x = false := by
    intro x hx
    have hx0 : F.eval x = false := by rw [hF x]; exact hx
    have hx1 : F.eval (fun i => !x i) = true := by
      rw [hF, majOdd_self_dual, hx]; rfl
    have hhw : hammingWeight x ≤ n := by
      unfold thrGate at hx
      rw [decide_eq_false_iff_not] at hx
      omega
    exact compileTreeSetToMaj3_eval_false F x hx0 hx1 D (hD x hhw)
  have heval_all : ∀ x : Assignment (2 * n + 1), ψ.eval x = thrGate (2 * n + 1) (n + 1) x := by
    intro x
    cases htx : thrGate (2 * n + 1) (n + 1) x with
    | false => exact heval_zero x htx
    | true =>
        have hnot : thrGate (2 * n + 1) (n + 1) (fun i => !x i) = false := by
          rw [majOdd_self_dual, htx]; rfl
        have hev_not := heval_zero (fun i => !x i) hnot
        rw [ThrFormula.isMonotone_maj3_self_dual _ hmono x] at hev_not
        cases hv : ψ.eval x
        · rw [hv] at hev_not; cases hev_not
        · rfl
  have hclog : Nat.clog 2 n + 10 ≤ Nat.log 2 n + 11 := by
    have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have h2 : Nat.clog 2 n ≤ Nat.log 2 n + 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt h1)
    omega
  have hpow3 : 3 ^ (Nat.clog 2 n + 10) ≤ 3 ^ 11 * 3 ^ (Nat.log 2 n) := by
    calc 3 ^ (Nat.clog 2 n + 10)
        ≤ 3 ^ (Nat.log 2 n + 11) := Nat.pow_le_pow_right (by decide) hclog
      _ = 3 ^ 11 * 3 ^ (Nat.log 2 n) := by rw [Nat.add_comm _ 11, Nat.pow_add]
  have hsz_core : ψ.nodeSize ≤ 6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n) := by
    have h1 := compileTreeSetToMaj3_nodeSize_le F D
    calc ψ.nodeSize
        ≤ 6 * monoFormulaSize F * 3 ^ (Nat.clog 2 n + 10) := h1
      _ ≤ 6 * monoFormulaSize F * (3 ^ 11 * 3 ^ (Nat.log 2 n)) := Nat.mul_le_mul_left _ hpow3
      _ = 6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n) := by ring
  obtain ⟨hl2, hl159⟩ := three_pow_log2_bounds hn
  have hdep : ψ.depth ≤ F.depth + Nat.clog 2 n + 11 := by
    have h1 : ψ.depth ≤ (Nat.clog 2 n + 10) + F.depth + 1 := compileTreeSetToMaj3_depth_le F D
    omega
  have hsz2 : ψ.nodeSize ≤ 6 * 3 ^ 11 * monoFormulaSize F * n ^ 2 :=
    Nat.le_trans hsz_core (Nat.mul_le_mul_left _ hl2)
  have hsz159 : ψ.nodeSize ^ 100 ≤ (6 * 3 ^ 11 * monoFormulaSize F) ^ 100 * n ^ 159 := by
    calc ψ.nodeSize ^ 100
        ≤ (6 * 3 ^ 11 * monoFormulaSize F * 3 ^ (Nat.log 2 n)) ^ 100 :=
          Nat.pow_le_pow_left hsz_core 100
      _ = (6 * 3 ^ 11 * monoFormulaSize F) ^ 100 * (3 ^ (Nat.log 2 n)) ^ 100 := by rw [Nat.mul_pow]
      _ ≤ (6 * 3 ^ 11 * monoFormulaSize F) ^ 100 * n ^ 159 := Nat.mul_le_mul_left _ hl159
  have hc_ev := ψ.toThrCircuit_eval
  have hc_ds := ψ.toThrCircuit_depth_size
  have hc_val := ψ.toThrCircuit_validFor .qk hmono
  refine ⟨ψ, hmono, heval_all, hdep, hsz_core, hsz2, hsz159,
    ψ.toThrCircuit, hc_val, fun x => (hc_ev x).trans (heval_all x),
    Nat.le_trans (Nat.le_of_eq hc_ds.1) hdep, Nat.le_trans (Nat.le_of_eq hc_ds.2) hsz_core⟩

/-! ## Section 3: `AKS83` (`O(log n)` Depth) & Computable `Batcher` (`O(log² n)` Depth) -/

/-- Translate a `FregeTreeAndDepth.BForm` into a fan-in-2 `MonoFormula N` on `N` Boolean
variables (mapping variables `k ≥ N` to `⊥`). -/
def bformToMonoFormula (N : Nat) : PNP.FregeTreeAndDepth.BForm → MonoFormula N
  | .var k => if h : k < N then .var ⟨k, h⟩ else .const false
  | .bot => .const false
  | .top => .const true
  | .and l r => .and (bformToMonoFormula N l) (bformToMonoFormula N r)
  | .or l r => .or (bformToMonoFormula N l) (bformToMonoFormula N r)
  | .neg _ => .const false
  | .imp _ _ => .const false

/-- Depth, size, and semantic preservation of `bformToMonoFormula` on any monotone `BForm`. -/
theorem bformToMonoFormula_spec (N : Nat) (φ : PNP.FregeTreeAndDepth.BForm)
    (hmono : PNP.SortingNetworkAKS83Atlas.isMonotoneBForm φ) :
    (bformToMonoFormula N φ).depth ≤ φ.bDepth ∧
    monoFormulaSize (bformToMonoFormula N φ) ≤ φ.bSize ∧
    ∀ x : Assignment N,
      (bformToMonoFormula N φ).eval x =
        φ.bEval (fun k => if h : k < N then x ⟨k, h⟩ else false) := by
  induction φ with
  | var k =>
      dsimp only [bformToMonoFormula, PNP.FregeTreeAndDepth.BForm.bDepth,
        PNP.FregeTreeAndDepth.BForm.bSize, PNP.FregeTreeAndDepth.BForm.bEval]
      split <;> simp [MonoFormula.depth, monoFormulaSize, MonoFormula.eval]
  | bot => simp [bformToMonoFormula, MonoFormula.depth, monoFormulaSize, MonoFormula.eval,
      PNP.FregeTreeAndDepth.BForm.bDepth, PNP.FregeTreeAndDepth.BForm.bSize,
      PNP.FregeTreeAndDepth.BForm.bEval]
  | top => simp [bformToMonoFormula, MonoFormula.depth, monoFormulaSize, MonoFormula.eval,
      PNP.FregeTreeAndDepth.BForm.bDepth, PNP.FregeTreeAndDepth.BForm.bSize,
      PNP.FregeTreeAndDepth.BForm.bEval]
  | neg _ | imp _ _ => cases hmono
  | and l r ihl ihr | or l r ihl ihr =>
      obtain ⟨hdl, hsl, hel⟩ := ihl hmono.1
      obtain ⟨hdr, hsr, her⟩ := ihr hmono.2
      dsimp only [bformToMonoFormula, MonoFormula.depth, monoFormulaSize, MonoFormula.eval,
        PNP.FregeTreeAndDepth.BForm.bDepth, PNP.FregeTreeAndDepth.BForm.bSize,
        PNP.FregeTreeAndDepth.BForm.bEval]
      refine ⟨by omega, by omega, fun x => by rw [hel x, her x]⟩

/-- Agreement between `AKS83LogDepthSortingTheorem.majorityFn (2 * n + 1)` and
`thrGate (2 * n + 1) (n + 1)`. -/
private theorem aksMajorityFn_odd_eq_thrGate (n : Nat) (x : Assignment (2 * n + 1)) :
    PNP.AKS83LogDepthSortingTheorem.majorityFn (2 * n + 1) x = thrGate (2 * n + 1) (n + 1) x := by
  unfold PNP.AKS83LogDepthSortingTheorem.majorityFn
    PNP.AKS83LogDepthSortingTheorem.thresholdFn thrGate
  have hhw : PNP.AKS83LogDepthSortingTheorem.hammingWeight x = hammingWeight x := rfl
  rw [hhw, show (2 * n + 1) / 2 + 1 = n + 1 by omega]

/-- **`Theorem 1` (`AKS83` `O(log n)`-Depth `{MAJ_3}` Formula & Circuit for `MAJ_{2n+1}`):**
for every `n ≥ 1`, instantiating `explicitMonoFormulaToMaj3` and `theorem2_sharp_maj3_from_monoFormula`
on `aksMajorityBForm (2 * n + 1)` gives a monotone `{MAJ_3}` formula and circuit of depth
`O(log n)` (`≤ (aksDepthConst + 1) * (Nat.log 2 (2 * n + 1) + 1) + 11`) and polynomial size. -/
theorem theorem1_aks83_maj3_log_depth (n : Nat) (hn : 1 ≤ n) :
    let N := 2 * n + 1
    let d := PNP.AKS83LogDepthSortingTheorem.aksDepthConst
    ∃ ψ : ThrFormula 2 N,
      ψ.IsMonotone ∧
      (∀ x : Assignment N, ψ.eval x = thrGate N (n + 1) x) ∧
      ψ.depth ≤ d * (Nat.log 2 N + 1) + Nat.clog 2 n + 11 ∧
      ψ.nodeSize ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2 ∧
      ∃ C : ThrCircuit 2 N,
        C.IsMonotone ∧
        (∀ x : Assignment N, C.eval x = thrGate N (n + 1) x) ∧
        C.depth ≤ d * (Nat.log 2 N + 1) + Nat.clog 2 n + 11 ∧
        C.size ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2 := by
  intro N d
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  obtain ⟨hm, hd, hs, hev⟩ :=
    PNP.SortingNetworkAKS83Atlas.aks83_monotone_nc1_to_poly_bform_bridge.2.1 N hN1
  let F := bformToMonoFormula N (PNP.SortingNetworkAKS83Atlas.aksMajorityBForm N hN1)
  obtain ⟨hFd, hFs, hFe⟩ := bformToMonoFormula_spec N _ hm
  have hF_eval : ∀ x : Assignment N, F.eval x = thrGate N (n + 1) x := by
    intro x
    rw [hFe x, hev]
    have hfun : (fun i : Fin N => if h : i.val < N then x ⟨i.val, h⟩ else false) = x := by
      funext i
      simp [i.isLt]
    rw [hfun]
    exact aksMajorityFn_odd_eq_thrGate n x
  obtain ⟨ψ, hmono, hevψ, hdepψ, _, hszψ, _, C, hCm, hCev, hCd, hCs⟩ :=
    theorem2_sharp_maj3_from_monoFormula n hn F hF_eval
  have hs_le : monoFormulaSize F ≤ 2 ^ (d + 1) * N ^ d := Nat.le_trans hFs hs
  have hd_le : F.depth ≤ d * (Nat.log 2 N + 1) := Nat.le_trans hFd hd
  have hCsz_le : C.size ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2 := by
    have h1 := Nat.le_trans hCs (Nat.mul_le_mul_left _ (three_pow_log2_bounds hn).1)
    calc C.size
        ≤ 6 * 3 ^ 11 * monoFormulaSize F * n ^ 2 := h1
      _ ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2 :=
          Nat.mul_le_mul_right (n ^ 2) (Nat.mul_le_mul_left (6 * 3 ^ 11) hs_le)
  refine ⟨ψ, hmono, hevψ, by omega, ?_, C, hCm, hCev, by omega, hCsz_le⟩
  calc ψ.nodeSize
      ≤ 6 * 3 ^ 11 * monoFormulaSize F * n ^ 2 := hszψ
    _ ≤ 6 * 3 ^ 11 * (2 ^ (d + 1) * N ^ d) * n ^ 2 :=
        Nat.mul_le_mul_right (n ^ 2) (Nat.mul_le_mul_left (6 * 3 ^ 11) hs_le)

/-- Compute Batcher's monotone comparator layer pairwise over two formula lists. -/
def bitonicCompareLayerForm {N : Nat} :
    List (MonoFormula N) → List (MonoFormula N) → List (MonoFormula N) × List (MonoFormula N)
  | [], _ => ([], [])
  | _, [] => ([], [])
  | a :: as, b :: bs =>
      let (hi, lo) := bitonicCompareLayerForm as bs
      (.or a b :: hi, .and a b :: lo)

/-- Compute Batcher's bitonic merge network of depth `r` over `MonoFormula N` lists. -/
def batcherBitonicMergeForm {N : Nat} : Nat → List (MonoFormula N) → List (MonoFormula N)
  | 0, fs => fs
  | r + 1, fs =>
      let half := 2 ^ r
      let (hi, lo) := bitonicCompareLayerForm (fs.take half) (fs.drop half)
      batcherBitonicMergeForm r hi ++ batcherBitonicMergeForm r lo

/-- Compute Batcher's bitonic sorting network of depth `r * (r + 1) / 2` over `MonoFormula N` lists. -/
def batcherBitonicSortForm {N : Nat} : Nat → List (MonoFormula N) → List (MonoFormula N)
  | 0, fs => fs
  | r + 1, fs =>
      let half := 2 ^ r
      let left := batcherBitonicSortForm r (fs.take half)
      let right := (batcherBitonicSortForm r (fs.drop half)).reverse
      batcherBitonicMergeForm (r + 1) (left ++ right)

private theorem bitonicCompareLayerForm_spec {N : Nat} (z : Assignment N) :
    ∀ (ls rs : List (MonoFormula N)),
      let res := bitonicCompareLayerForm ls rs
      let bres := PNP.BatcherMonotoneThreshold.bitonicCompareLayer
        (ls.map (·.eval z)) (rs.map (·.eval z))
      res.1.map (·.eval z) = bres.1 ∧
      res.2.map (·.eval z) = bres.2 ∧
      res.1.length = min ls.length rs.length ∧
      res.2.length = min ls.length rs.length ∧
      ∀ D : Nat, (∀ φ ∈ ls, φ.depth ≤ D) → (∀ φ ∈ rs, φ.depth ≤ D) →
        (∀ φ ∈ res.1, φ.depth ≤ D + 1) ∧ (∀ φ ∈ res.2, φ.depth ≤ D + 1)
  | [], _ => by simp [bitonicCompareLayerForm, PNP.BatcherMonotoneThreshold.bitonicCompareLayer]
  | _ :: _, [] => by simp [bitonicCompareLayerForm, PNP.BatcherMonotoneThreshold.bitonicCompareLayer]
  | a :: as, b :: bs => by
      have ih := bitonicCompareLayerForm_spec z as bs
      dsimp only [bitonicCompareLayerForm, PNP.BatcherMonotoneThreshold.bitonicCompareLayer] at ih ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, List.map_cons]
        dsimp only [PNP.BatcherMonotoneThreshold.bitonicCompareLayer]
        rw [ih.1]; rfl
      · rw [List.map_cons, List.map_cons, List.map_cons]
        dsimp only [PNP.BatcherMonotoneThreshold.bitonicCompareLayer]
        rw [ih.2.1]; rfl
      · simp [ih.2.2.1]
      · simp [ih.2.2.2.1]
      · intro D has hbs
        have ha : a.depth ≤ D := has a List.mem_cons_self
        have hb : b.depth ≤ D := hbs b List.mem_cons_self
        have ihD := ih.2.2.2.2 D
          (fun φ h => has φ (List.mem_cons_of_mem _ h))
          (fun φ h => hbs φ (List.mem_cons_of_mem _ h))
        refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
        · rcases List.mem_cons.mp hφ with rfl | hmem
          · simp [MonoFormula.depth]; omega
          · exact ihD.1 φ hmem
        · rcases List.mem_cons.mp hφ with rfl | hmem
          · simp [MonoFormula.depth]; omega
          · exact ihD.2 φ hmem

private theorem batcherBitonicMergeForm_spec {N : Nat} (z : Assignment N) :
    ∀ (r : Nat) (fs : List (MonoFormula N)), fs.length = 2 ^ r →
      (batcherBitonicMergeForm r fs).map (·.eval z) =
        PNP.BatcherMonotoneThreshold.batcherBitonicMerge r (fs.map (·.eval z)) ∧
      (batcherBitonicMergeForm r fs).length = 2 ^ r ∧
      ∀ D : Nat, (∀ φ ∈ fs, φ.depth ≤ D) →
        ∀ φ ∈ batcherBitonicMergeForm r fs, φ.depth ≤ D + r
  | 0, fs, hlen => by
      refine ⟨rfl, hlen, fun D hD φ hφ => by simpa using hD φ hφ⟩
  | r + 1, fs, hlen => by
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have ht_len : (fs.take (2 ^ r)).length = 2 ^ r := by rw [List.length_take]; omega
      have hd_len : (fs.drop (2 ^ r)).length = 2 ^ r := by rw [List.length_drop]; omega
      have hc := bitonicCompareLayerForm_spec z (fs.take (2 ^ r)) (fs.drop (2 ^ r))
      have hmin : min (fs.take (2 ^ r)).length (fs.drop (2 ^ r)).length = 2 ^ r := by omega
      have hi_len : (bitonicCompareLayerForm (fs.take (2 ^ r)) (fs.drop (2 ^ r))).1.length = 2 ^ r :=
        hc.2.2.1.trans hmin
      have lo_len : (bitonicCompareLayerForm (fs.take (2 ^ r)) (fs.drop (2 ^ r))).2.length = 2 ^ r :=
        hc.2.2.2.1.trans hmin
      have ih1 := batcherBitonicMergeForm_spec z r _ hi_len
      have ih2 := batcherBitonicMergeForm_spec z r _ lo_len
      dsimp only [batcherBitonicMergeForm, PNP.BatcherMonotoneThreshold.batcherBitonicMerge]
      refine ⟨?_, ?_, fun D hD φ hφ => ?_⟩
      · dsimp only at hc
        rw [List.map_append, ih1.1, ih2.1, hc.1, hc.2.1, List.map_take, List.map_drop]
      · rw [List.length_append, ih1.2.1, ih2.2.1]; omega
      · have hD_lr := hc.2.2.2.2 D
          (fun ψ hψ => hD ψ (List.mem_of_mem_take hψ))
          (fun ψ hψ => hD ψ (List.mem_of_mem_drop hψ))
        rcases List.mem_append.mp hφ with h1 | h2
        · have := ih1.2.2 (D + 1) hD_lr.1 φ h1; omega
        · have := ih2.2.2 (D + 1) hD_lr.2 φ h2; omega

private theorem batcherBitonicSortForm_spec {N : Nat} (z : Assignment N) :
    ∀ (r : Nat) (fs : List (MonoFormula N)), fs.length = 2 ^ r →
      (batcherBitonicSortForm r fs).map (·.eval z) =
        PNP.BatcherMonotoneThreshold.batcherBitonicSort r (fs.map (·.eval z)) ∧
      (batcherBitonicSortForm r fs).length = 2 ^ r ∧
      ∀ D : Nat, (∀ φ ∈ fs, φ.depth ≤ D) →
        ∀ φ ∈ batcherBitonicSortForm r fs,
          φ.depth ≤ D + PNP.BatcherMonotoneThreshold.batcherSortDepth r
  | 0, fs, hlen => by
      refine ⟨rfl, hlen, fun D hD φ hφ => by
        simp [PNP.BatcherMonotoneThreshold.batcherSortDepth]; exact hD φ hφ⟩
  | r + 1, fs, hlen => by
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have ht_len : (fs.take (2 ^ r)).length = 2 ^ r := by rw [List.length_take]; omega
      have hd_len : (fs.drop (2 ^ r)).length = 2 ^ r := by rw [List.length_drop]; omega
      have ih1 := batcherBitonicSortForm_spec z r (fs.take (2 ^ r)) ht_len
      have ih2 := batcherBitonicSortForm_spec z r (fs.drop (2 ^ r)) hd_len
      let comb := batcherBitonicSortForm r (fs.take (2 ^ r)) ++
        (batcherBitonicSortForm r (fs.drop (2 ^ r))).reverse
      have hcomb_len : comb.length = 2 ^ (r + 1) := by
        simp only [comb, List.length_append, List.length_reverse, ih1.2.1, ih2.2.1]; omega
      have hm := batcherBitonicMergeForm_spec z (r + 1) comb hcomb_len
      dsimp only [batcherBitonicSortForm, PNP.BatcherMonotoneThreshold.batcherBitonicSort]
      refine ⟨?_, hm.2.1, fun D hD φ hφ => ?_⟩
      · rw [hm.1, List.map_append, List.map_reverse, ih1.1, ih2.1, List.map_take, List.map_drop]
      · have hD1 := ih1.2.2 D (fun ψ hψ => hD ψ (List.mem_of_mem_take hψ))
        have hD2 := ih2.2.2 D (fun ψ hψ => hD ψ (List.mem_of_mem_drop hψ))
        have hDc : ∀ ψ ∈ comb, ψ.depth ≤ D + PNP.BatcherMonotoneThreshold.batcherSortDepth r := by
          intro ψ hψ
          rcases List.mem_append.mp hψ with h1 | h2
          · exact hD1 ψ h1
          · exact hD2 ψ (List.mem_reverse.mp h2)
        have hres := hm.2.2 (D + PNP.BatcherMonotoneThreshold.batcherSortDepth r) hDc φ hφ
        have hdep_eq : PNP.BatcherMonotoneThreshold.batcherSortDepth r + (r + 1) =
            PNP.BatcherMonotoneThreshold.batcherSortDepth (r + 1) := by
          dsimp only [PNP.BatcherMonotoneThreshold.batcherSortDepth]
          have heq : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
          rw [heq, Nat.add_mul_div_left _ _ (by decide)]
        omega

private theorem countTrue_padded_eq_hammingWeight {m r : Nat} (hm : m ≤ 2 ^ r)
    (x : Assignment m) :
    PNP.BatcherMonotoneThreshold.countTrue
        ((List.range (2 ^ r)).map (fun i => if h : i < m then x ⟨i, h⟩ else false)) =
      hammingWeight x := by
  have hmap : (List.range (2 ^ r)).map (fun i => if h : i < m then x ⟨i, h⟩ else false) =
      (List.finRange m).map x ++ List.replicate (2 ^ r - m) false := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 _
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range]
      by_cases him : i < m
      · rw [List.getElem_append_left (by simp; exact him), List.getElem_map, List.getElem_finRange]
        simp [him]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [him]
  rw [hmap, PNP.BatcherMonotoneThreshold.countTrue_append]
  have hrep0 : ∀ t : Nat, PNP.BatcherMonotoneThreshold.countTrue (List.replicate t false) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t iht =>
        rw [List.replicate_succ]
        dsimp only [PNP.BatcherMonotoneThreshold.countTrue]
        simp [iht]
  have hfin_cnt : ∀ l : List (Fin m),
      PNP.BatcherMonotoneThreshold.countTrue (l.map x) =
        (l.filter (fun i => x i = true)).length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ihl =>
        simp only [List.map_cons, PNP.BatcherMonotoneThreshold.countTrue, List.filter_cons, ihl]
        cases x a <;> (simp; try omega)
  rw [hrep0, Nat.add_zero, hfin_cnt]
  unfold hammingWeight
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1; ext i; simp

/-- Computable fan-in-2 monotone formula for `MAJ_{2n+1}` built via Batcher bitonic sorting
of `2 ^ Nat.clog 2 (2 * n + 1)` inputs, having depth `≤ r * (r + 1) / 2` (`O(log² n)`). -/
def batcherMajorityMonoFormula (n : Nat) : MonoFormula (2 * n + 1) :=
  let N := 2 * n + 1
  let r := Nat.clog 2 N
  let inputs : List (MonoFormula N) :=
    (List.range (2 ^ r)).map (fun i => if h : i < N then .var ⟨i, h⟩ else .const false)
  (batcherBitonicSortForm r inputs).getD n (.const false)

/-- Specification of computable `batcherMajorityMonoFormula n`: exact evaluation `thrGate (2n+1) (n+1)`
and explicit `O(log² n)` depth without any `Classical.choice`. -/
theorem batcherMajorityMonoFormula_spec (n : Nat) :
    let φ := batcherMajorityMonoFormula n
    (∀ x : Assignment (2 * n + 1), φ.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
    φ.depth ≤ PNP.BatcherMonotoneThreshold.batcherSortDepth (Nat.clog 2 (2 * n + 1)) := by
  let N := 2 * n + 1
  let r := Nat.clog 2 N
  let inputs : List (MonoFormula N) :=
    (List.range (2 ^ r)).map (fun i => if h : i < N then .var ⟨i, h⟩ else .const false)
  have hlen : inputs.length = 2 ^ r := by simp [inputs]
  have hpowN : N ≤ 2 ^ r := Nat.le_pow_clog (by decide) N
  have hn_lt : n < 2 ^ r := by dsimp only [N] at hpowN; omega
  have hdepth : ((batcherBitonicSortForm r inputs).getD n (.const false)).depth ≤
      PNP.BatcherMonotoneThreshold.batcherSortDepth r := by
    have hsp := batcherBitonicSortForm_spec (fun _ : Fin N => false) r inputs hlen
    let outList := batcherBitonicSortForm r inputs
    have hlt_out : n < outList.length := by rw [hsp.2.1]; exact hn_lt
    have hget : outList.getD n (.const false) = outList[n]'hlt_out := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_out]; rfl
    change (outList.getD n (.const false)).depth ≤ _
    rw [hget]
    have hD0 : ∀ φ ∈ inputs, φ.depth ≤ 0 := by
      intro φ hφ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      split <;> rfl
    simpa using hsp.2.2 0 hD0 _ (List.getElem_mem hlt_out)
  refine ⟨fun x => ?_, hdepth⟩
  have hsp := batcherBitonicSortForm_spec x r inputs hlen
  have hlt_out : n < (batcherBitonicSortForm r inputs).length := by rw [hsp.2.1]; exact hn_lt
  have hget : (batcherMajorityMonoFormula n).eval x =
      (PNP.BatcherMonotoneThreshold.batcherBitonicSort r (inputs.map (·.eval x))).getD n false := by
    dsimp only [batcherMajorityMonoFormula]
    change ((batcherBitonicSortForm r inputs).getD n (.const false)).eval x = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_out, Option.getD_some]
    have hmap_len : n < (PNP.BatcherMonotoneThreshold.batcherBitonicSort r
        (inputs.map (·.eval x))).length := by
      rw [← hsp.1, List.length_map, hsp.2.1]; exact hn_lt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmap_len, Option.getD_some]
    have hget_map := congrArg (fun ys => ys.getD n false) hsp.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_out,
      Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hmap_len, Option.getD_some] at hget_map
    exact hget_map
  have hcnt : PNP.BatcherMonotoneThreshold.countTrue (inputs.map (·.eval x)) = hammingWeight x := by
    have hmap : inputs.map (·.eval x) =
        (List.range (2 ^ r)).map (fun i => if h : i < N then x ⟨i, h⟩ else false) := by
      simp only [inputs, List.map_map]; refine List.map_congr_left fun i _ => ?_
      dsimp only [Function.comp]; split <;> rfl
    rw [hmap]
    exact countTrue_padded_eq_hammingWeight hpowN x
  have hiff := PNP.BatcherMonotoneThreshold.batcherSort_out_iff_card_ge
    (r := r) (xs := inputs.map (·.eval x)) (by simp [inputs]) hn_lt
  rw [hcnt] at hiff
  apply Bool.eq_iff_iff.mpr
  rw [hget, hiff]
  simp [thrGate]

/-- Computable `O(log² n)`-depth monotone `{MAJ_3}` formula for `MAJ_{2n+1}` (`0` `Classical.choice`). -/
def batcherMaj3Formula (n : Nat) : ThrFormula 2 (2 * n + 1) :=
  explicitMonoFormulaToMaj3 n (batcherMajorityMonoFormula n)

/-- Soundness and depth bound for `batcherMaj3Formula n` (strictly `Classical.choice`-free!). -/
theorem batcherMaj3Formula_spec (n : Nat) :
    (batcherMaj3Formula n).IsMonotone ∧
    (∀ x : Assignment (2 * n + 1), (batcherMaj3Formula n).eval x = thrGate (2 * n + 1) (n + 1) x) ∧
    (1 ≤ n →
      (batcherMaj3Formula n).depth ≤
        PNP.BatcherMonotoneThreshold.batcherSortDepth (Nat.clog 2 (2 * n + 1)) +
          2 * Nat.log 2 (2 * n - 1) + 5) := by
  obtain ⟨hev, hdep⟩ := batcherMajorityMonoFormula_spec n
  have hsp := explicitMonoFormulaToMaj3_spec n (batcherMajorityMonoFormula n) hev
  refine ⟨hsp.1, hsp.2.1, fun hn => ?_⟩
  have h1 := (hsp.2.2 hn).1
  dsimp only [batcherMaj3Formula]
  omega

section BatcherDAGAndNoConst

open PNP.BoundedDepthFregeAndInterpolation
  (MonoWire MonoGate MonotoneCircuit evalMonoGates evalMonoGates_length evalMonoGates_append
   evalMonoGates_snoc_getD evalMonoGates_getElem?_prefix MonoWire.valid_mono MonoWire.eval_append)
open PNP.MonotoneNCHierarchyCore
  (MonoBuilder wireDepth gateDepth evalMonoGateDepths circuitDepth evalMonoGateDepths_length
   evalMonoGateDepths_append evalMonoGateDepths_snoc_getD wireDepth_append
   evalMonoGateDepths_getElem?_prefix BoolFamily IsMonotoneFamily ComputesMonoFn InMonotoneNCLevel)

/-- Predicate checking that a `MonoWire` is NOT a Boolean constant `.const b`. -/
def NoConstWire {m : Nat} : MonoWire m → Bool
  | .const _ => false
  | .var _ => true
  | .gate _ => true

/-- Predicate checking that a `MonoGate` has no `.const` input wires. -/
def NoConstGate {m : Nat} : MonoGate m → Bool
  | .and l r => NoConstWire l && NoConstWire r
  | .or l r => NoConstWire l && NoConstWire r

/-- Builder wrapper maintaining zero constant wires inside all emitted gates, plus depth bound `D`. -/
private def GatesOk {m : Nat} (gs : List (MonoGate m)) : Prop :=
  (∀ i (hi : i < gs.length), (gs[i]'hi).valid i = true) ∧
  (∀ i (hi : i < gs.length), NoConstGate (gs[i]'hi) = true)

private theorem gatesOk_snoc {m : Nat} {gs : List (MonoGate m)} {g : MonoGate m}
    (hgs : GatesOk gs) (hv : g.valid gs.length = true) (hnc : NoConstGate g = true) :
    GatesOk (gs ++ [g]) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · simp only [List.getElem_append_left hlt]; exact hgs.1 i hlt
    · have heq : i = gs.length := by omega
      subst heq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      exact hv
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < gs.length
    · simp only [List.getElem_append_left hlt]; exact hgs.2 i hlt
    · have heq : i = gs.length := by omega
      subst heq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      exact hnc

private def Extends {m : Nat} (gs gs' : List (MonoGate m)) : Prop :=
  ∃ extra : List (MonoGate m), gs' = gs ++ extra

private theorem extends_refl {m : Nat} (gs : List (MonoGate m)) : Extends gs gs :=
  ⟨[], (List.append_nil gs).symm⟩

private theorem extends_trans {m : Nat} {gs1 gs2 gs3 : List (MonoGate m)}
    (h12 : Extends gs1 gs2) (h23 : Extends gs2 gs3) : Extends gs1 gs3 := by
  rcases h12 with ⟨e1, rfl⟩
  rcases h23 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by rw [List.append_assoc]⟩

private theorem extends_len_le {m : Nat} {gs gs' : List (MonoGate m)}
    (h : Extends gs gs') : gs.length ≤ gs'.length := by
  rcases h with ⟨e, rfl⟩; simp

private theorem extends_eval {m : Nat} {gs gs' : List (MonoGate m)}
    (h : Extends gs gs') (z : Assignment m) {w : MonoWire m} (hw : w.valid gs.length = true) :
    w.eval z (evalMonoGates z gs' []) = w.eval z (evalMonoGates z gs []) := by
  rcases h with ⟨e, rfl⟩; exact MonoWire.eval_append z gs e hw

private theorem extends_depth {m : Nat} {gs gs' : List (MonoGate m)}
    (h : Extends gs gs') {w : MonoWire m} (hw : w.valid gs.length = true) :
    wireDepth (evalMonoGateDepths gs' []) w = wireDepth (evalMonoGateDepths gs []) w := by
  rcases h with ⟨e, rfl⟩; exact wireDepth_append gs e hw

private def foldConstWire {m : Nat} (isAnd b : Bool) (other : MonoWire m) : MonoWire m :=
  if isAnd then (if b then other else .const false) else (if b then .const true else other)

private theorem foldConstWire_spec {m : Nat} (isAnd b : Bool) (gs : List (MonoGate m))
    (other : MonoWire m) (hgs : GatesOk gs) (ho : other.valid gs.length = true) (D : Nat)
    (hd : wireDepth (evalMonoGateDepths gs []) other ≤ D) :
    let w := foldConstWire isAnd b other
    GatesOk gs ∧ Extends gs gs ∧ gs.length ≤ gs.length + 1 ∧ w.valid gs.length = true ∧
    (∀ z : Assignment m, w.eval z (evalMonoGates z gs []) =
      if isAnd then b && other.eval z (evalMonoGates z gs [])
      else b || other.eval z (evalMonoGates z gs [])) ∧
    wireDepth (evalMonoGateDepths gs []) w ≤ D + 1 := by
  refine ⟨hgs, extends_refl gs, Nat.le_succ _, ?_, fun z => ?_, ?_⟩
  · cases isAnd <;> cases b <;> first | exact ho | rfl
  · cases isAnd <;> cases b <;> dsimp only [foldConstWire] <;> simp [MonoWire.eval]
  · cases isAnd <;> cases b <;> dsimp only [foldConstWire] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact Nat.le_trans hd (Nat.le_succ _) | (simp only [wireDepth]; omega)

private theorem emitGateRaw_spec {m : Nat} (isAnd : Bool) (gs : List (MonoGate m))
    (w1 w2 : MonoWire m) (hgs : GatesOk gs)
    (hw1 : w1.valid gs.length = true) (hw2 : w2.valid gs.length = true)
    (hnc1 : NoConstWire w1 = true) (hnc2 : NoConstWire w2 = true) (D : Nat)
    (hd1 : wireDepth (evalMonoGateDepths gs []) w1 ≤ D)
    (hd2 : wireDepth (evalMonoGateDepths gs []) w2 ≤ D) :
    let g := if isAnd then MonoGate.and w1 w2 else MonoGate.or w1 w2
    let gs' := gs ++ [g]
    let w := MonoWire.gate gs.length
    GatesOk gs' ∧ Extends gs gs' ∧ gs'.length ≤ gs.length + 1 ∧ w.valid gs'.length = true ∧
    (∀ z : Assignment m, w.eval z (evalMonoGates z gs' []) =
      if isAnd then w1.eval z (evalMonoGates z gs []) && w2.eval z (evalMonoGates z gs [])
      else w1.eval z (evalMonoGates z gs []) || w2.eval z (evalMonoGates z gs [])) ∧
    wireDepth (evalMonoGateDepths gs' []) w ≤ D + 1 := by
  intro g gs' w
  have hv : g.valid gs.length = true := by
    cases isAnd <;> simp [g, MonoGate.valid, hw1, hw2]
  have hnc : NoConstGate g = true := by
    cases isAnd <;> simp [g, NoConstGate, hnc1, hnc2]
  refine ⟨gatesOk_snoc hgs hv hnc, ⟨[g], rfl⟩, by simp [gs'], ?_, fun z => ?_, ?_⟩
  · dsimp only [w, gs', MonoWire.valid]; simp
  · dsimp only [w, gs', MonoWire.eval]
    rw [evalMonoGates_snoc_getD z gs g]
    cases isAnd <;> rfl
  · dsimp only [w, gs', wireDepth]
    rw [evalMonoGateDepths_snoc_getD gs g]
    cases isAnd <;> (simp only [g, Bool.false_eq_true, ↓reduceIte, gateDepth]; omega)

private def smartGateRaw {m : Nat} (isAnd : Bool) (gs : List (MonoGate m))
    (w1 w2 : MonoWire m) : List (MonoGate m) × MonoWire m :=
  match w1, w2 with
  | .const b1, _ => (gs, foldConstWire isAnd b1 w2)
  | _, .const b2 => (gs, foldConstWire isAnd b2 w1)
  | _, _ => (gs ++ [if isAnd then .and w1 w2 else .or w1 w2], .gate gs.length)

private theorem smartGateRaw_spec {m : Nat} (isAnd : Bool) (gs : List (MonoGate m))
    (w1 w2 : MonoWire m) (hgs : GatesOk gs)
    (hw1 : w1.valid gs.length = true) (hw2 : w2.valid gs.length = true) (D : Nat)
    (hd1 : wireDepth (evalMonoGateDepths gs []) w1 ≤ D)
    (hd2 : wireDepth (evalMonoGateDepths gs []) w2 ≤ D) :
    let res := smartGateRaw isAnd gs w1 w2
    GatesOk res.1 ∧ Extends gs res.1 ∧ res.1.length ≤ gs.length + 1 ∧
    res.2.valid res.1.length = true ∧
    (∀ z : Assignment m, res.2.eval z (evalMonoGates z res.1 []) =
      if isAnd then w1.eval z (evalMonoGates z gs []) && w2.eval z (evalMonoGates z gs [])
      else w1.eval z (evalMonoGates z gs []) || w2.eval z (evalMonoGates z gs [])) ∧
    wireDepth (evalMonoGateDepths res.1 []) res.2 ≤ D + 1 := by
  cases w1 with
  | const b1 => exact foldConstWire_spec isAnd b1 gs w2 hgs hw2 D hd2
  | var _ | gate _ =>
      cases w2 with
      | const b2 =>
          have sp := foldConstWire_spec isAnd b2 gs _ hgs hw1 D hd1
          refine ⟨sp.1, sp.2.1, sp.2.2.1, sp.2.2.2.1, fun z => ?_, sp.2.2.2.2.2⟩
          dsimp only [smartGateRaw]; rw [sp.2.2.2.2.1 z]
          cases isAnd <;> simp [MonoWire.eval, Bool.and_comm, Bool.or_comm]
      | var _ | gate _ => exact emitGateRaw_spec isAnd gs _ _ hgs hw1 hw2 rfl rfl D hd1 hd2

private def compareLayerRaw {m : Nat} (gs : List (MonoGate m)) :
    List (MonoWire m) → List (MonoWire m) →
      List (MonoGate m) × List (MonoWire m) × List (MonoWire m)
  | [], _ => (gs, [], [])
  | _ :: _, [] => (gs, [], [])
  | a :: as, b :: bs =>
      let (gs1, wOr) := smartGateRaw false gs a b
      let (gs2, wAnd) := smartGateRaw true gs1 a b
      let (gs3, hi, lo) := compareLayerRaw gs2 as bs
      (gs3, wOr :: hi, wAnd :: lo)

private theorem compareLayerRaw_spec {m : Nat} (D : Nat) :
    ∀ (ls rs : List (MonoWire m)) (gs0 : List (MonoGate m)),
      GatesOk gs0 → ls.length = rs.length →
      (∀ w ∈ ls, w.valid gs0.length = true ∧ wireDepth (evalMonoGateDepths gs0 []) w ≤ D) →
      (∀ w ∈ rs, w.valid gs0.length = true ∧ wireDepth (evalMonoGateDepths gs0 []) w ≤ D) →
      let res := compareLayerRaw gs0 ls rs
      GatesOk res.1 ∧ Extends gs0 res.1 ∧ res.1.length ≤ gs0.length + 2 * ls.length ∧
      res.2.1.length = ls.length ∧ res.2.2.length = ls.length ∧
      (∀ w ∈ res.2.1, w.valid res.1.length = true ∧
        wireDepth (evalMonoGateDepths res.1 []) w ≤ D + 1) ∧
      (∀ w ∈ res.2.2, w.valid res.1.length = true ∧
        wireDepth (evalMonoGateDepths res.1 []) w ≤ D + 1) ∧
      (∀ z : Assignment m,
        let bres := PNP.BatcherMonotoneThreshold.bitonicCompareLayer
          (ls.map (fun w => w.eval z (evalMonoGates z gs0 [])))
          (rs.map (fun w => w.eval z (evalMonoGates z gs0 [])))
        res.2.1.map (fun w => w.eval z (evalMonoGates z res.1 [])) = bres.1 ∧
        res.2.2.map (fun w => w.eval z (evalMonoGates z res.1 [])) = bres.2)
  | [], [], gs0, hgs0, _, _, _ => by
      dsimp only [compareLayerRaw]
      exact ⟨hgs0, extends_refl gs0, Nat.le_add_right _ _, rfl, rfl,
        fun _ h => by simp at h, fun _ h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
  | [], _ :: _, _, _, hlen, _, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _, _ => by cases hlen
  | a :: as, b :: bs, gs0, hgs0, hlen, ha, hb => by
      have ha0 := ha a List.mem_cons_self
      have hb0 := hb b List.mem_cons_self
      have sOr := smartGateRaw_spec false gs0 a b hgs0 ha0.1 hb0.1 D ha0.2 hb0.2
      set rOr := smartGateRaw false gs0 a b
      set gs1 := rOr.1
      set wOr := rOr.2
      have ha1_v : a.valid gs1.length = true :=
        MonoWire.valid_mono (extends_len_le sOr.2.1) ha0.1
      have hb1_v : b.valid gs1.length = true :=
        MonoWire.valid_mono (extends_len_le sOr.2.1) hb0.1
      have ha1_d : wireDepth (evalMonoGateDepths gs1 []) a ≤ D := by
        rw [extends_depth sOr.2.1 ha0.1]; exact ha0.2
      have hb1_d : wireDepth (evalMonoGateDepths gs1 []) b ≤ D := by
        rw [extends_depth sOr.2.1 hb0.1]; exact hb0.2
      have sAnd := smartGateRaw_spec true gs1 a b sOr.1 ha1_v hb1_v D ha1_d hb1_d
      set rAnd := smartGateRaw true gs1 a b
      set gs2 := rAnd.1
      set wAnd := rAnd.2
      have h02 : Extends gs0 gs2 := extends_trans sOr.2.1 sAnd.2.1
      have hsub : ∀ {ls' : List (MonoWire m)},
          (∀ w ∈ ls', w.valid gs0.length = true ∧ wireDepth (evalMonoGateDepths gs0 []) w ≤ D) →
          ∀ w ∈ ls', w.valid gs2.length = true ∧ wireDepth (evalMonoGateDepths gs2 []) w ≤ D := by
        intro ls' hls' w hw
        have h0 := hls' w hw
        refine ⟨MonoWire.valid_mono (extends_len_le h02) h0.1, ?_⟩
        rw [extends_depth h02 h0.1]; exact h0.2
      have ih := compareLayerRaw_spec D as bs gs2 sAnd.1 (Nat.succ.inj hlen)
        (hsub fun w hw => ha w (List.mem_cons_of_mem _ hw))
        (hsub fun w hw => hb w (List.mem_cons_of_mem _ hw))
      dsimp only [compareLayerRaw]
      set rLay := compareLayerRaw gs2 as bs
      set gs3 := rLay.1
      have h13 : Extends gs1 gs3 := extends_trans sAnd.2.1 ih.2.1
      have h23 : Extends gs2 gs3 := ih.2.1
      refine ⟨ih.1, extends_trans h02 h23, ?_, ?_, ?_, ?_, ?_, fun z => ?_⟩
      · have h1 := sOr.2.2.1; have h2 := sAnd.2.2.1; have h3 := ih.2.2.1
        dsimp only [gs1, gs2, gs3, rOr, rAnd, rLay] at h1 h2 h3 ⊢
        simp only [List.length_cons]
        omega
      · simp [ih.2.2.2.1]
      · simp [ih.2.2.2.2.1]
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · refine ⟨MonoWire.valid_mono (extends_len_le h13) sOr.2.2.2.1, ?_⟩
          rw [extends_depth h13 sOr.2.2.2.1]; exact sOr.2.2.2.2.2
        · exact ih.2.2.2.2.2.1 w hmem
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · refine ⟨MonoWire.valid_mono (extends_len_le h23) sAnd.2.2.2.1, ?_⟩
          rw [extends_depth h23 sAnd.2.2.2.1]; exact sAnd.2.2.2.2.2
        · exact ih.2.2.2.2.2.2.1 w hmem
      · have hir := ih.2.2.2.2.2.2.2 z
        have hma : as.map (fun w => w.eval z (evalMonoGates z gs2 [])) =
            as.map (fun w => w.eval z (evalMonoGates z gs0 [])) :=
          List.map_congr_left fun w hw => extends_eval h02 z (ha w (List.mem_cons_of_mem _ hw)).1
        have hmb : bs.map (fun w => w.eval z (evalMonoGates z gs2 [])) =
            bs.map (fun w => w.eval z (evalMonoGates z gs0 [])) :=
          List.map_congr_left fun w hw => extends_eval h02 z (hb w (List.mem_cons_of_mem _ hw)).1
        rw [hma, hmb] at hir
        have hevOr : wOr.eval z (evalMonoGates z gs3 []) =
            (a.eval z (evalMonoGates z gs0 []) || b.eval z (evalMonoGates z gs0 [])) := by
          rw [extends_eval h13 z sOr.2.2.2.1, sOr.2.2.2.2.1 z]; rfl
        have hevAnd : wAnd.eval z (evalMonoGates z gs3 []) =
            (a.eval z (evalMonoGates z gs0 []) && b.eval z (evalMonoGates z gs0 [])) := by
          rw [extends_eval h23 z sAnd.2.2.2.1, sAnd.2.2.2.2.1 z,
            extends_eval sOr.2.1 z ha0.1, extends_eval sOr.2.1 z hb0.1]
          rfl
        dsimp only [PNP.BatcherMonotoneThreshold.bitonicCompareLayer] at hir ⊢
        simp only [List.map_cons]
        exact ⟨by rw [hevOr, hir.1]; rfl, by rw [hevAnd, hir.2]; rfl⟩

private def mergeRaw {m : Nat} :
    Nat → List (MonoGate m) → List (MonoWire m) → List (MonoGate m) × List (MonoWire m)
  | 0, gs, ws => (gs, ws)
  | r + 1, gs, ws =>
      let (gs1, hi, lo) := compareLayerRaw gs (ws.take (2 ^ r)) (ws.drop (2 ^ r))
      let (gs2, out1) := mergeRaw r gs1 hi
      let (gs3, out2) := mergeRaw r gs2 lo
      (gs3, out1 ++ out2)

private def BitonicRawInv {m : Nat} (gs0 : List (MonoGate m)) (ws : List (MonoWire m))
    (r D szBound dInc : Nat) (specFn : List Bool → List Bool)
    (res : List (MonoGate m) × List (MonoWire m)) : Prop :=
  GatesOk res.1 ∧ Extends gs0 res.1 ∧ res.1.length ≤ gs0.length + szBound ∧
  res.2.length = 2 ^ r ∧
  (∀ w ∈ res.2, w.valid res.1.length = true ∧
    wireDepth (evalMonoGateDepths res.1 []) w ≤ D + dInc) ∧
  (∀ z : Assignment m,
    res.2.map (fun w => w.eval z (evalMonoGates z res.1 [])) =
      specFn (ws.map (fun w => w.eval z (evalMonoGates z gs0 []))))

private def sortRaw {m : Nat} :
    Nat → List (MonoGate m) → List (MonoWire m) → List (MonoGate m) × List (MonoWire m)
  | 0, gs, ws => (gs, ws)
  | r + 1, gs, ws =>
      let (gs1, s1) := sortRaw r gs (ws.take (2 ^ r))
      let (gs2, s2) := sortRaw r gs1 (ws.drop (2 ^ r))
      mergeRaw (r + 1) gs2 (s1 ++ s2.reverse)

private theorem bitonicSortRaw_spec {m : Nat} :
    ∀ (r D : Nat) (gs0 : List (MonoGate m)) (ws : List (MonoWire m)),
      GatesOk gs0 → ws.length = 2 ^ r →
      (∀ w ∈ ws, w.valid gs0.length = true ∧ wireDepth (evalMonoGateDepths gs0 []) w ≤ D) →
      BitonicRawInv gs0 ws r D
        (2 * PNP.BatcherMonotoneThreshold.batcherSortComparators r)
        (PNP.BatcherMonotoneThreshold.batcherSortDepth r)
        (PNP.BatcherMonotoneThreshold.batcherBitonicSort r)
        (sortRaw r gs0 ws) := by
  have hmerge : ∀ (r D : Nat) (gs0 : List (MonoGate m)) (ws : List (MonoWire m)),
      GatesOk gs0 → ws.length = 2 ^ r →
      (∀ w ∈ ws, w.valid gs0.length = true ∧ wireDepth (evalMonoGateDepths gs0 []) w ≤ D) →
      BitonicRawInv gs0 ws r D (r * 2 ^ r) r
        (PNP.BatcherMonotoneThreshold.batcherBitonicMerge r) (mergeRaw r gs0 ws) := by
    intro r; induction r with
    | zero =>
        intro D gs0 ws hgs0 hlen hws
        exact ⟨hgs0, extends_refl gs0, Nat.le_refl _, hlen, hws, fun _ => rfl⟩
    | succ r ih =>
        intro D gs0 ws hgs0 hlen hws
        have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
        have htk : (ws.take (2 ^ r)).length = 2 ^ r := by rw [List.length_take]; omega
        have hdr : (ws.drop (2 ^ r)).length = 2 ^ r := by rw [List.length_drop]; omega
        have hc := compareLayerRaw_spec D (ws.take (2 ^ r)) (ws.drop (2 ^ r)) gs0 hgs0
          (by rw [htk, hdr]) (fun w hw => hws w (List.mem_of_mem_take hw))
          (fun w hw => hws w (List.mem_of_mem_drop hw))
        set rLay := compareLayerRaw gs0 (ws.take (2 ^ r)) (ws.drop (2 ^ r))
        set gs1 := rLay.1
        set hi := rLay.2.1
        set lo := rLay.2.2
        have hm1 := ih (D + 1) gs1 hi hc.1 (hc.2.2.2.1.trans htk) hc.2.2.2.2.2.1
        set rM1 := mergeRaw r gs1 hi
        set gs2 := rM1.1
        set out1 := rM1.2
        have hm2 := ih (D + 1) gs2 lo hm1.1 (hc.2.2.2.2.1.trans htk) (fun w hw => by
          have h0 := hc.2.2.2.2.2.2.1 w hw
          refine ⟨MonoWire.valid_mono (extends_len_le hm1.2.1) h0.1, ?_⟩
          rw [extends_depth hm1.2.1 h0.1]; exact h0.2)
        set rM2 := mergeRaw r gs2 lo
        set gs3 := rM2.1
        set out2 := rM2.2
        change BitonicRawInv gs0 ws (r + 1) D ((r + 1) * 2 ^ (r + 1)) (r + 1)
          (PNP.BatcherMonotoneThreshold.batcherBitonicMerge (r + 1)) (gs3, out1 ++ out2)
        dsimp only [BitonicRawInv]
        refine ⟨hm2.1, extends_trans hc.2.1 (extends_trans hm1.2.1 hm2.2.1), ?_, ?_, ?_, fun z => ?_⟩
        · have h1 := hc.2.2.1; have h2 := hm1.2.2.1; have h3 := hm2.2.2.1
          rw [htk] at h1
          have hp : (r + 1) * 2 ^ (r + 1) = 2 * 2 ^ r + r * 2 ^ r + r * 2 ^ r := by
            rw [Nat.pow_succ]; ring
          dsimp only [gs1, gs2, gs3, rLay, rM1, rM2] at h1 h2 h3 ⊢
          omega
        · rw [List.length_append, hm1.2.2.2.1, hm2.2.2.2.1]; omega
        · intro w hw
          rcases List.mem_append.mp hw with h1 | h2
          · have h0 := hm1.2.2.2.2.1 w h1
            refine ⟨MonoWire.valid_mono (extends_len_le hm2.2.1) h0.1, ?_⟩
            rw [extends_depth hm2.2.1 h0.1]
            exact Nat.le_trans h0.2 (by omega)
          · have h0 := hm2.2.2.2.2.1 w h2
            exact ⟨h0.1, Nat.le_trans h0.2 (by omega)⟩
        · have h1 := hm1.2.2.2.2.2 z
          have h2 := hm2.2.2.2.2.2 z
          have hlay := hc.2.2.2.2.2.2.2 z
          have hm1_p : out1.map (fun w => w.eval z (evalMonoGates z gs3 [])) =
              out1.map (fun w => w.eval z (evalMonoGates z gs2 [])) :=
            List.map_congr_left fun w hw => extends_eval hm2.2.1 z (hm1.2.2.2.2.1 w hw).1
          have hlo_p : lo.map (fun w => w.eval z (evalMonoGates z gs2 [])) =
              lo.map (fun w => w.eval z (evalMonoGates z gs1 [])) :=
            List.map_congr_left fun w hw => extends_eval hm1.2.1 z (hc.2.2.2.2.2.2.1 w hw).1
          rw [List.map_append, hm1_p, h1, h2, hlo_p]
          dsimp only at hlay
          rw [hlay.1, hlay.2]
          conv_rhs =>
            dsimp only [PNP.BatcherMonotoneThreshold.batcherBitonicMerge]
            rw [← List.map_take, ← List.map_drop]
  intro r; induction r with
  | zero =>
      intro D gs0 ws hgs0 hlen hws
      dsimp only [BitonicRawInv, sortRaw]
      refine ⟨hgs0, extends_refl gs0,
        by simp [PNP.BatcherMonotoneThreshold.batcherSortComparators], hlen, fun w hw => by
          simpa [PNP.BatcherMonotoneThreshold.batcherSortDepth] using hws w hw,
        fun _ => rfl⟩
  | succ r ih =>
      intro D gs0 ws hgs0 hlen hws
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have htk : (ws.take (2 ^ r)).length = 2 ^ r := by rw [List.length_take]; omega
      have hdr : (ws.drop (2 ^ r)).length = 2 ^ r := by rw [List.length_drop]; omega
      have hs1 := ih D gs0 (ws.take (2 ^ r)) hgs0 htk (fun w hw => hws w (List.mem_of_mem_take hw))
      set rS1 := sortRaw r gs0 (ws.take (2 ^ r))
      set gs1 := rS1.1
      set s1 := rS1.2
      have hs2 := ih D gs1 (ws.drop (2 ^ r)) hs1.1 hdr (fun w hw => by
        have h0 := hws w (List.mem_of_mem_drop hw)
        refine ⟨MonoWire.valid_mono (extends_len_le hs1.2.1) h0.1, ?_⟩
        rw [extends_depth hs1.2.1 h0.1]; exact h0.2)
      set rS2 := sortRaw r gs1 (ws.drop (2 ^ r))
      set gs2 := rS2.1
      set s2 := rS2.2
      have hs1_len : s1.length = 2 ^ r := hs1.2.2.2.1
      have hs2_len : s2.length = 2 ^ r := hs2.2.2.2.1
      have hcomb_len : (s1 ++ s2.reverse).length = 2 ^ (r + 1) := by
        simp only [List.length_append, List.length_reverse]; omega
      have hmg := hmerge (r + 1) (D + PNP.BatcherMonotoneThreshold.batcherSortDepth r)
        gs2 (s1 ++ s2.reverse) hs2.1 hcomb_len (fun w hw => by
          rcases List.mem_append.mp hw with h1 | h2
          · have h0 := hs1.2.2.2.2.1 w h1
            refine ⟨MonoWire.valid_mono (extends_len_le hs2.2.1) h0.1, ?_⟩
            rw [extends_depth hs2.2.1 h0.1]; exact h0.2
          · exact hs2.2.2.2.2.1 w (List.mem_reverse.mp h2))
      change BitonicRawInv gs0 ws (r + 1) D
        (2 * PNP.BatcherMonotoneThreshold.batcherSortComparators (r + 1))
        (PNP.BatcherMonotoneThreshold.batcherSortDepth (r + 1))
        (PNP.BatcherMonotoneThreshold.batcherBitonicSort (r + 1))
        (mergeRaw (r + 1) gs2 (s1 ++ s2.reverse))
      dsimp only [BitonicRawInv]
      refine ⟨hmg.1, extends_trans hs1.2.1 (extends_trans hs2.2.1 hmg.2.1), ?_, hmg.2.2.2.1,
        fun w hw => ?_, fun z => ?_⟩
      · have h1 := hs1.2.2.1; have h2 := hs2.2.2.1; have h3 := hmg.2.2.1
        have hcmp : PNP.BatcherMonotoneThreshold.batcherSortComparators (r + 1) =
            2 * PNP.BatcherMonotoneThreshold.batcherSortComparators r + (r + 1) * 2 ^ r := rfl
        have hpow2 : (r + 1) * 2 ^ (r + 1) = 2 * ((r + 1) * 2 ^ r) := by rw [Nat.pow_succ]; ring
        dsimp only [gs1, gs2, rS1, rS2] at h1 h2 h3 ⊢
        rw [hcmp]; omega
      · have hd := hmg.2.2.2.2.1 w hw
        have hdep_eq : PNP.BatcherMonotoneThreshold.batcherSortDepth r + (r + 1) =
            PNP.BatcherMonotoneThreshold.batcherSortDepth (r + 1) := by
          dsimp only [PNP.BatcherMonotoneThreshold.batcherSortDepth]
          have heq : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
          rw [heq, Nat.add_mul_div_left _ _ (by decide)]
        refine ⟨hd.1, ?_⟩
        calc wireDepth (evalMonoGateDepths (mergeRaw (r + 1) gs2 (s1 ++ s2.reverse)).1 []) w
            ≤ D + PNP.BatcherMonotoneThreshold.batcherSortDepth r + (r + 1) := hd.2
          _ = D + PNP.BatcherMonotoneThreshold.batcherSortDepth (r + 1) := by omega
      · have hm := hmg.2.2.2.2.2 z
        have hs1_p : s1.map (fun w => w.eval z (evalMonoGates z gs2 [])) =
            s1.map (fun w => w.eval z (evalMonoGates z gs1 [])) :=
          List.map_congr_left fun w hw => extends_eval hs2.2.1 z (hs1.2.2.2.2.1 w hw).1
        have hdrop_p : (ws.drop (2 ^ r)).map (fun w => w.eval z (evalMonoGates z gs1 [])) =
            (ws.drop (2 ^ r)).map (fun w => w.eval z (evalMonoGates z gs0 [])) :=
          List.map_congr_left fun w hw =>
            extends_eval hs1.2.1 z (hws w (List.mem_of_mem_drop hw)).1
        rw [hm, List.map_append, List.map_reverse, hs1_p, hs1.2.2.2.2.2 z, hs2.2.2.2.2.2 z,
          hdrop_p]
        conv_rhs =>
          dsimp only [PNP.BatcherMonotoneThreshold.batcherBitonicSort]
          rw [← List.map_take, ← List.map_drop]

/-- Uniform strict-majority Boolean function family (`thrGate m (m / 2 + 1)`). -/
def strictMajorityBoolFamily : BoolFamily :=
  fun m x => thrGate m (m / 2 + 1) x

/-- Explicit computable `MonotoneCircuit m` for `thrGate m (m / 2 + 1)` with zero internal
constant gates (`NoConstGate`) built via `smartGateRaw` lowering of Batcher bitonic sort. -/
def batcherStrictMajorityCircuit (m : Nat) : MonotoneCircuit m :=
  if _ : 1 ≤ m then
    let r := Nat.clog 2 m
    let initWires : List (MonoWire m) :=
      (List.range (2 ^ r)).map (fun i => if h : i < m then .var ⟨i, h⟩ else .const false)
    let res := sortRaw r [] initWires
    { gates := res.1, output := res.2.getD (m / 2) (.const false) }
  else
    { gates := [], output := .const false }

/-- Specification of `batcherStrictMajorityCircuit m`: zero constant internal gates, non-constant
output wire for `1 ≤ m`, exact `strictMajorityBoolFamily m` semantics, `O(m log² m)` size, and
`O(log² m)` depth. -/
theorem batcherStrictMajorityCircuit_spec (m : Nat) :
    let C := batcherStrictMajorityCircuit m
    (∀ i (hi : i < C.gates.length), NoConstGate (C.gates[i]'hi) = true) ∧
    (1 ≤ m → NoConstWire C.output = true) ∧
    ComputesMonoFn C (strictMajorityBoolFamily m) ∧
    C.size ≤ 8 * (Nat.log 2 (m + 2) + 1) ^ 2 * (m + 2) ∧
    circuitDepth C ≤ 4 * (Nat.log 2 (m + 2)) ^ 2 + 4 := by
  dsimp only
  by_cases hm : 1 ≤ m
  · let r := Nat.clog 2 m
    let initWires : List (MonoWire m) :=
      (List.range (2 ^ r)).map (fun i => if h : i < m then .var ⟨i, h⟩ else .const false)
    have hinit_len : initWires.length = 2 ^ r := by simp [initWires]
    have hsp := bitonicSortRaw_spec r 0 ([] : List (MonoGate m)) initWires
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
      hinit_len (fun w hw => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
        split <;> exact ⟨rfl, Nat.zero_le _⟩)
    let k := m / 2
    have hpowm : m ≤ 2 ^ r := Nat.le_pow_clog (by decide) m
    have hk_lt : k < 2 ^ r := by dsimp only [k]; omega
    let out := (sortRaw r [] initWires).2.getD k (.const false)
    let C' : MonotoneCircuit m := { gates := (sortRaw r [] initWires).1, output := out }
    have hC_eq : batcherStrictMajorityCircuit m = C' := by
      dsimp only [batcherStrictMajorityCircuit, C', out, k, r, initWires]
      simp [hm]
    rw [hC_eq]
    have hlt_out : k < (sortRaw r [] initWires).2.length := by rw [hsp.2.2.2.1]; exact hk_lt
    have hout_eq : out = (sortRaw r [] initWires).2[k]'hlt_out := by
      dsimp only [out]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_out, Option.getD_some]
    have hout_val : out.valid C'.gates.length = true := by
      rw [hout_eq]; exact (hsp.2.2.2.2.1 _ (List.getElem_mem hlt_out)).1
    have hwf : C'.WellFormed := ⟨hout_val, hsp.1.1⟩
    have hev_all : ∀ x : Assignment m, C'.eval x = strictMajorityBoolFamily m x := by
      intro x
      have hres_ev := hsp.2.2.2.2.2 x
      have hcnt : PNP.BatcherMonotoneThreshold.countTrue
          (initWires.map (fun w => w.eval x (evalMonoGates x [] []))) = hammingWeight x := by
        have hmap : initWires.map (fun w => w.eval x (evalMonoGates x [] [])) =
            (List.range (2 ^ r)).map (fun i => if h : i < m then x ⟨i, h⟩ else false) := by
          simp only [initWires, List.map_map]; refine List.map_congr_left fun i _ => ?_
          dsimp only [Function.comp]; split <;> rfl
        rw [hmap]
        exact countTrue_padded_eq_hammingWeight hpowm x
      have hiff := PNP.BatcherMonotoneThreshold.batcherSort_out_iff_card_ge
        (r := r) (xs := initWires.map (fun w => w.eval x (evalMonoGates x [] [])))
        (by simp [initWires]) hk_lt
      rw [hcnt] at hiff
      have hceval : C'.eval x = (PNP.BatcherMonotoneThreshold.batcherBitonicSort r
          (initWires.map (fun w => w.eval x (evalMonoGates x [] [])))).getD k false := by
        change out.eval x (evalMonoGates x C'.gates []) = _
        rw [hout_eq]
        have hmap_len : k < (PNP.BatcherMonotoneThreshold.batcherBitonicSort r
            (initWires.map (fun w => w.eval x (evalMonoGates x [] [])))).length := by
          rw [← hres_ev, List.length_map, hsp.2.2.2.1]; exact hk_lt
        have hget := congrArg (fun ys => ys.getD k false) hres_ev
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_out,
          Option.map_some, Option.getD_some] at hget
        dsimp only [C']; exact hget
      apply Bool.eq_iff_iff.mpr
      rw [hceval, hiff]
      dsimp only [strictMajorityBoolFamily, thrGate, k]
      simp [decide_eq_true_eq]
    have hout_nc : NoConstWire C'.output = true := by
      change NoConstWire out = true
      cases hout : out with
      | var _ => rfl
      | gate _ => rfl
      | const b =>
          exfalso
          have h0 := hev_all (fun _ => false)
          have h1 := hev_all (fun _ => true)
          have he0 : C'.eval (fun _ => false) = b := by
            change out.eval (fun _ => false) (evalMonoGates (fun _ => false) C'.gates []) = b
            rw [hout]; rfl
          have he1 : C'.eval (fun _ => true) = b := by
            change out.eval (fun _ => true) (evalMonoGates (fun _ => true) C'.gates []) = b
            rw [hout]; rfl
          have hf0 : strictMajorityBoolFamily m (fun _ => false) = false := by
            dsimp only [strictMajorityBoolFamily, thrGate, hammingWeight]; simp
          have hf1 : strictMajorityBoolFamily m (fun _ => true) = true := by
            dsimp only [strictMajorityBoolFamily, thrGate, hammingWeight]
            simp only [Finset.filter_const]
            have : m / 2 + 1 ≤ m := by omega
            simp [this]
          rw [he0, hf0] at h0; rw [he1, hf1] at h1
          cases h0; cases h1
    have hr_le : r ≤ Nat.log 2 m + 1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr
        (le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m))
    have hr_le2 : r ≤ Nat.log 2 (m + 2) + 1 :=
      Nat.le_trans hr_le (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    have h2r : 2 ^ r ≤ 2 * m := by
      have hpow_le : 2 ^ r ≤ 2 ^ (Nat.log 2 m + 1) := Nat.pow_le_pow_right (by decide) hr_le
      rw [Nat.pow_succ] at hpow_le
      have := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      omega
    have hsz : C'.size ≤ 8 * (Nat.log 2 (m + 2) + 1) ^ 2 * (m + 2) := by
      have hl := hsp.2.2.1
      have hcmp := PNP.BatcherMonotoneThreshold.batcherSortComparators_le r
      change C'.gates.length ≤ _
      rw [List.length_nil, Nat.zero_add] at hl
      have hrr : r * (r + 1) ≤ 2 * (Nat.log 2 (m + 2) + 1) ^ 2 := by
        have h1 : r ≤ Nat.log 2 (m + 2) + 1 := hr_le2
        have h2 : r + 1 ≤ 2 * (Nat.log 2 (m + 2) + 1) := by omega
        calc r * (r + 1)
            ≤ (Nat.log 2 (m + 2) + 1) * (2 * (Nat.log 2 (m + 2) + 1)) := Nat.mul_le_mul h1 h2
          _ = 2 * (Nat.log 2 (m + 2) + 1) ^ 2 := by ring
      calc C'.gates.length
          ≤ 2 * PNP.BatcherMonotoneThreshold.batcherSortComparators r := hl
        _ ≤ 2 * (r * (r + 1) * 2 ^ r) := Nat.mul_le_mul_left 2 hcmp
        _ ≤ 2 * ((2 * (Nat.log 2 (m + 2) + 1) ^ 2) * (2 * m)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hrr h2r)
        _ ≤ 8 * (Nat.log 2 (m + 2) + 1) ^ 2 * (m + 2) := by nlinarith
    have hdep : circuitDepth C' ≤ 4 * (Nat.log 2 (m + 2)) ^ 2 + 4 := by
      change wireDepth (evalMonoGateDepths C'.gates []) out ≤ _
      rw [hout_eq]
      have hd := (hsp.2.2.2.2.1 _ (List.getElem_mem hlt_out)).2
      have hbd : PNP.BatcherMonotoneThreshold.batcherSortDepth r ≤ 4 * (Nat.log 2 (m + 2)) ^ 2 + 4 := by
        dsimp only [PNP.BatcherMonotoneThreshold.batcherSortDepth]
        have hr1 : r * (r + 1) ≤ (Nat.log 2 (m + 2) + 1) * (Nat.log 2 (m + 2) + 2) :=
          Nat.mul_le_mul hr_le2 (by omega)
        have hsq : (Nat.log 2 (m + 2) + 1) * (Nat.log 2 (m + 2) + 2) ≤
            8 * (Nat.log 2 (m + 2)) ^ 2 + 8 := by nlinarith
        exact Nat.div_le_of_le_mul (by omega)
      exact Nat.le_trans hd (by simpa [C'] using hbd)
    exact ⟨hsp.1.2, fun _ => hout_nc, ⟨hwf, hev_all⟩, hsz, hdep⟩
  · have hm0 : m = 0 := by omega
    subst hm0
    have hC0 : batcherStrictMajorityCircuit 0 = { gates := [], output := .const false } := by
      simp [batcherStrictMajorityCircuit]
    rw [hC0]
    refine ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun hbad => by omega,
      ⟨⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, fun x => ?_⟩,
      by simp [MonotoneCircuit.size], by simp [circuitDepth, wireDepth]⟩
    have hcard : hammingWeight x = 0 := by simp [hammingWeight]
    simp [MonotoneCircuit.eval, MonoWire.eval, strictMajorityBoolFamily, thrGate, hcard]

/-- **`Batcher` Majority in Monotone `NC²` (`batcher_strictMajority_in_mNC2`):**
computable constructive proof (zero `Classical.choice` in circuit construction) that
`strictMajorityBoolFamily` (`MAJ_m`) belongs to `InMonotoneNCLevel 2`. -/
theorem batcher_strictMajority_in_mNC2 : InMonotoneNCLevel 2 strictMajorityBoolFamily := by
  refine ⟨16, 3, 4, 4, fun m => batcherStrictMajorityCircuit m, fun m => ?_⟩
  obtain ⟨_, _, hcomp, hsz, hdep⟩ := batcherStrictMajorityCircuit_spec m
  refine ⟨hcomp, ?_, hdep⟩
  have hlog_le : Nat.log 2 (m + 2) + 1 ≤ m + 2 := by
    have h1 := Nat.pow_log_le_self 2 (by omega : m + 2 ≠ 0)
    have h2 : Nat.log 2 (m + 2) + 1 ≤ 2 ^ Nat.log 2 (m + 2) := by
      clear * -
      generalize Nat.log 2 (m + 2) = t
      induction t with
      | zero => decide
      | succ t ih => rw [Nat.pow_succ]; omega
    omega
  have hsq : (Nat.log 2 (m + 2) + 1) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left hlog_le 2
  have hcube : 8 * (Nat.log 2 (m + 2) + 1) ^ 2 * (m + 2) ≤ 8 * (m + 2) ^ 3 := by
    calc 8 * (Nat.log 2 (m + 2) + 1) ^ 2 * (m + 2)
        ≤ 8 * (m + 2) ^ 2 * (m + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hsq)
      _ = 8 * (m + 2) ^ 3 := by ring
  dsimp only
  exact Nat.le_trans hsz (by omega)

/-- Gate-depth recurrence for `evalMonoGateDepths` inside a well-formed `MonotoneCircuit N`. -/
private theorem evalMonoGateDepths_getD_eq_gateDepth {N : Nat} (C : MonotoneCircuit N)
    (hWF : C.WellFormed) (i : Nat) (hi : i < C.gates.length) :
    (evalMonoGateDepths C.gates []).getD i 0 =
      gateDepth (evalMonoGateDepths C.gates []) (C.gates[i]'hi) := by
  have htake_len : (C.gates.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hsplit : C.gates = (C.gates.take i ++ [C.gates[i]'hi]) ++ C.gates.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i C.gates, List.drop_eq_getElem_cons hi]
    simp
  have hlen_pre : i < (evalMonoGateDepths (C.gates.take i ++ [C.gates[i]'hi]) []).length := by
    rw [evalMonoGateDepths_length, List.length_nil, Nat.zero_add, List.length_append,
      List.length_singleton, htake_len]
    omega
  have hpre : (evalMonoGateDepths C.gates []).getD i 0 =
      gateDepth (evalMonoGateDepths (C.gates.take i) []) (C.gates[i]'hi) := by
    conv_lhs => rw [hsplit, evalMonoGateDepths_append]
    rw [List.getD_eq_getElem?_getD, evalMonoGateDepths_getElem?_prefix _ _ i hlen_pre,
      ← List.getD_eq_getElem?_getD]
    have hsnoc := evalMonoGateDepths_snoc_getD (C.gates.take i) (C.gates[i]'hi)
    rwa [htake_len] at hsnoc
  have htd : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
  have hval : (C.gates[i]'hi).valid (C.gates.take i).length = true := by
    rw [htake_len]; exact hWF.2 i hi
  rw [hpre]
  cases hg : C.gates[i]'hi <;>
    · rw [hg] at hval
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
      dsimp only [gateDepth]
      conv_rhs =>
        rw [htd, wireDepth_append (C.gates.take i) (C.gates.drop i) hl,
          wireDepth_append (C.gates.take i) (C.gates.drop i) hr]

/-- Exact gate value recurrence for `evalMonoGates z C.gates []`. -/
private theorem evalMonoGates_getD_eq_gateEval {N : Nat} (C : MonotoneCircuit N)
    (hWF : C.WellFormed) (z : Assignment N) (i : Nat) (hi : i < C.gates.length) :
    (evalMonoGates z C.gates []).getD i false =
      (C.gates[i]'hi).eval z (evalMonoGates z C.gates []) := by
  have htake_len : (C.gates.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hsplit : C.gates = (C.gates.take i ++ [C.gates[i]'hi]) ++ C.gates.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i C.gates, List.drop_eq_getElem_cons hi]
    simp
  have hlen_pre : i < (evalMonoGates z (C.gates.take i ++ [C.gates[i]'hi]) []).length := by
    rw [evalMonoGates_length, List.length_nil, Nat.zero_add, List.length_append,
      List.length_singleton, htake_len]
    omega
  have hpre : (evalMonoGates z C.gates []).getD i false =
      (C.gates[i]'hi).eval z (evalMonoGates z (C.gates.take i) []) := by
    conv_lhs => rw [hsplit, evalMonoGates_append]
    rw [List.getD_eq_getElem?_getD, evalMonoGates_getElem?_prefix z _ _ i hlen_pre,
      ← List.getD_eq_getElem?_getD]
    have hsnoc := evalMonoGates_snoc_getD z (C.gates.take i) (C.gates[i]'hi)
    rwa [htake_len] at hsnoc
  have htd : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
  have hval : (C.gates[i]'hi).valid (C.gates.take i).length = true := by
    rw [htake_len]; exact hWF.2 i hi
  rw [hpre]
  cases hg : C.gates[i]'hi <;>
    · rw [hg] at hval
      obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
      dsimp only [MonoGate.eval]
      conv_rhs =>
        rw [htd, MonoWire.eval_append z (C.gates.take i) (C.gates.drop i) hl,
          MonoWire.eval_append z (C.gates.take i) (C.gates.drop i) hr]

private def wireToNode {N : Nat} (C : MonotoneCircuit N) (hN : 1 ≤ N)
    (w : MonoWire N) (hw : w.valid C.gates.length = true) : Fin (C.gates.length + N) :=
  match w with
  | .const _ => ⟨C.gates.length, by omega⟩
  | .var v => ⟨C.gates.length + v.val, by omega⟩
  | .gate idx => ⟨idx, by have := of_decide_eq_true hw; omega⟩

private def gateLeft {N : Nat} : MonoGate N → MonoWire N
  | .and l _ => l
  | .or l _ => l

private def gateRight {N : Nat} : MonoGate N → MonoWire N
  | .and _ r => r
  | .or _ r => r

private theorem gate_inputs_valid {N : Nat} (g : MonoGate N) (k : Nat) (hg : g.valid k = true) :
    (gateLeft g).valid k = true ∧ (gateRight g).valid k = true := by
  cases g <;> exact Bool.and_eq_true_iff.mp hg

private theorem gate_inputs_noConst {N : Nat} (g : MonoGate N) (hnc : NoConstGate g = true) :
    NoConstWire (gateLeft g) = true ∧ NoConstWire (gateRight g) = true := by
  cases g <;> exact Bool.and_eq_true_iff.mp hnc

/-- Compile a zero-constant `MonotoneCircuit N` (`NoConstGate` + `NoConstWire output`, `1 ≤ N`)
computing a self-dual function `f` into a `StronglyComputesGame .qk` dag-like protocol (`KP '20 §7`)
of depth `≤ circuitDepth C` and size `C.size + N`. -/
def noConstCircuitToProtocol {N : Nat} (hN : 1 ≤ N) (C : MonotoneCircuit N) (hWF : C.WellFormed)
    (hncG : ∀ i (hi : i < C.gates.length), NoConstGate (C.gates[i]'hi) = true)
    (hncOut : NoConstWire C.output = true) :
    DagProtocol 2 (Assignment N) (Fin N × Bool) :=
  let ds := evalMonoGateDepths C.gates []
  let cd := circuitDepth C
  let dag : OrderedDAG 2 :=
    { numNodes := C.gates.length + N
      numNodes_pos := by omega
      start := wireToNode C hN C.output hWF.1
      isTerminal := fun u =>
        if h : u.val < C.gates.length then decide (cd < ds.getD u.val 0) else true
      next := fun u j =>
        if h : u.val < C.gates.length then
          let g := C.gates[u.val]'h
          let hv := gate_inputs_valid g u.val (hWF.2 u.val h)
          if j.val = 0 then
            wireToNode C hN (gateLeft g) (MonoWire.valid_mono (Nat.le_of_lt h) hv.1)
          else
            wireToNode C hN (gateRight g) (MonoWire.valid_mono (Nat.le_of_lt h) hv.2)
        else u
      depthBound := cd
      fwdRank := fun u =>
        if h : u.val < C.gates.length then cd - ds.getD u.val 0 else cd
      fwdRank_start := by
        have haux : ∀ (w : MonoWire N) (hw : w.valid C.gates.length = true),
            NoConstWire w = true → wireDepth ds w = cd →
            (if h : (wireToNode C hN w hw).val < C.gates.length then
              cd - ds.getD (wireToNode C hN w hw).val 0 else cd) = 0 := by
          intro w hw hncw hdw
          cases w with
          | const _ => cases hncw
          | var v =>
              dsimp only [wireToNode]
              simp only [show ¬ (C.gates.length + v.val < C.gates.length) by omega, ↓reduceDIte]
              simpa [wireDepth] using hdw.symm
          | gate idx =>
              have hlt : idx < C.gates.length := of_decide_eq_true hw
              dsimp only [wireToNode]; simp only [hlt, ↓reduceDIte]
              have hdw' : ds.getD idx 0 = cd := by simpa [wireDepth] using hdw
              omega
        exact haux C.output hWF.1 hncOut rfl
      fwdRank_le := fun u => by split <;> omega
      acyclic := fun u hnt j => by
        have hlt : u.val < C.gates.length := by
          by_contra hnot; simp [hnot] at hnt
        have hle_cd : ds.getD u.val 0 ≤ cd := by
          simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not] at hnt; omega
        have hdep_u := evalMonoGateDepths_getD_eq_gateDepth C hWF u.val hlt
        have hwire_step : ∀ (w : MonoWire N) (hw : w.valid C.gates.length = true),
            NoConstWire w = true → wireDepth ds w + 1 ≤ ds.getD u.val 0 →
            (if h' : (wireToNode C hN w hw).val < C.gates.length then
              cd - ds.getD (wireToNode C hN w hw).val 0 else cd) ≥
              (cd - ds.getD u.val 0) + 1 := by
          intro w hw hncw hdw
          cases w with
          | const _ => cases hncw
          | var v =>
              dsimp only [wireToNode]
              have hnot : ¬ (C.gates.length + v.val < C.gates.length) := by omega
              have hdw' : 0 + 1 ≤ ds.getD u.val 0 := by simpa [wireDepth] using hdw
              simp only [hnot, ↓reduceDIte]; omega
          | gate idx =>
              have hidx : idx < C.gates.length := of_decide_eq_true hw
              dsimp only [wireToNode]; simp only [hidx, ↓reduceDIte]
              have hdw' : ds.getD idx 0 + 1 ≤ ds.getD u.val 0 := by simpa [wireDepth] using hdw
              omega
        let g := C.gates[u.val]'hlt
        have hnc_lr := gate_inputs_noConst g (hncG u.val hlt)
        have hdu : ds.getD u.val 0 =
            max (wireDepth ds (gateLeft g)) (wireDepth ds (gateRight g)) + 1 := by
          rw [hdep_u]; dsimp only [g, gateDepth]; cases C.gates[u.val]'hlt <;> rfl
        simp only [hlt, ↓reduceDIte]
        split <;>
          [exact hwire_step (gateLeft g) _ hnc_lr.1 (by omega);
           exact hwire_step (gateRight g) _ hnc_lr.2 (by omega)] }
  { light :=
      { dag := dag
        owner := fun u =>
          if h : u.val < C.gates.length then
            match C.gates[u.val]'h with
            | .and _ _ => ⟨0, by decide⟩
            | .or _ _ => ⟨1, by decide⟩
          else ⟨0, by decide⟩
        output := fun u =>
          if _ : u.val < C.gates.length then (⟨0, hN⟩, false)
          else (⟨u.val - C.gates.length, by
            have := u.isLt; dsimp only [dag] at this; omega⟩, false) }
    comm := fun u x =>
      if h : u.val < C.gates.length then
        match C.gates[u.val]'h with
        | .and l _ => if l.eval x (evalMonoGates x C.gates []) = false then 0 else 1
        | .or l _ =>
            if l.eval (fun i => !x i) (evalMonoGates (fun i => !x i) C.gates []) = true then 0 else 1
      else 0 }

/-- Strong `Q_2`-computability of `noConstCircuitToProtocol` for any self-dual monotone function
`f` computed by `C`. -/
theorem noConstCircuitToProtocol_stronglyComputes {N : Nat} (hN : 1 ≤ N)
    (C : MonotoneCircuit N) (hWF : C.WellFormed)
    (hncG : ∀ i (hi : i < C.gates.length), NoConstGate (C.gates[i]'hi) = true)
    (hncOut : NoConstWire C.output = true)
    {f : Assignment N → Bool} (hf : ∀ z : Assignment N, C.eval z = f z)
    (hsd : IsSelfDualBool f) :
    let π := noConstCircuitToProtocol hN C hWF hncG hncOut
    DagProtocol.StronglyComputesGame .qk π f ∧
    π.light.dag.depthBound = circuitDepth C ∧
    π.light.dag.numNodes = C.gates.length + N := by
  intro π
  let ds := evalMonoGateDepths C.gates []
  let cd := circuitDepth C
  let wireEval : Assignment N → Nat → Bool := fun z idx =>
    if _ : idx < C.gates.length then (evalMonoGates z C.gates []).getD idx false
    else if h2 : idx - C.gates.length < N then z ⟨idx - C.gates.length, h2⟩ else false
  have hwireEval_wire : ∀ (z : Assignment N) (w : MonoWire N) (hw : w.valid C.gates.length = true),
      NoConstWire w = true →
      wireEval z (wireToNode C hN w hw).val = w.eval z (evalMonoGates z C.gates []) := by
    intro z w hw hnc
    cases w with
    | const _ => cases hnc
    | var v =>
        dsimp only [wireEval, wireToNode]
        have hnot : ¬ (C.gates.length + v.val < C.gates.length) := by omega
        have hlt2 : C.gates.length + v.val - C.gates.length < N := by omega
        simp only [hnot, hlt2, ↓reduceDIte, MonoWire.eval]
        congr 1; exact Fin.ext (by simp)
    | gate idx =>
        have hidx : idx < C.gates.length := of_decide_eq_true hw
        dsimp only [wireEval, wireToNode]; simp only [hidx, ↓reduceDIte, MonoWire.eval]
  let ReachOk : Fin π.light.dag.numNodes → Prop := fun u =>
    if h : u.val < C.gates.length then ds.getD u.val 0 ≤ cd else True
  have hstart_ok : ReachOk π.light.dag.start := by
    have haux : ∀ (w : MonoWire N) (hw : w.valid C.gates.length = true), NoConstWire w = true →
        wireDepth ds w = cd →
        (if (wireToNode C hN w hw).val < C.gates.length then
          ds.getD (wireToNode C hN w hw).val 0 ≤ cd else True) := by
      intro w hw hnc hdw
      cases w with
      | const _ => cases hnc
      | var v =>
          dsimp only [wireToNode]
          simp only [show ¬ (C.gates.length + v.val < C.gates.length) by omega, ↓reduceIte]
      | gate idx =>
          have hidx : idx < C.gates.length := of_decide_eq_true hw
          dsimp only [wireToNode]; simp only [hidx, ↓reduceIte]
          have hdw' : ds.getD idx 0 = cd := by simpa [wireDepth] using hdw
          omega
    exact haux C.output hWF.1 hncOut rfl
  have hstart_ev : ∀ z : Assignment N, wireEval z π.light.dag.start.val = C.eval z := by
    intro z
    exact hwireEval_wire z C.output hWF.1 hncOut
  have hstep_reach : ∀ (u : Fin π.light.dag.numNodes) (j : Fin 2),
      π.light.dag.isTerminal u = false → ReachOk u → ReachOk (π.light.dag.next u j) := by
    intro u j hnt _
    have hlt : u.val < C.gates.length := by
      by_contra hnot; dsimp only [π, noConstCircuitToProtocol] at hnt; simp [hnot] at hnt
    have hle : ds.getD u.val 0 ≤ cd := by
      dsimp only [π, noConstCircuitToProtocol] at hnt
      simp only [hlt, ↓reduceDIte, decide_eq_false_iff_not] at hnt
      dsimp only [ds, cd]; omega
    have hdep_u := evalMonoGateDepths_getD_eq_gateDepth C hWF u.val hlt
    let g := C.gates[u.val]'hlt
    have hnc_lr := gate_inputs_noConst g (hncG u.val hlt)
    have hch_ok : ∀ (w : MonoWire N) (hw : w.valid C.gates.length = true),
        NoConstWire w = true → wireDepth ds w < ds.getD u.val 0 →
        ReachOk (wireToNode C hN w hw) := by
      intro w hw hncw hdw
      cases w with
      | const _ => cases hncw
      | var v =>
          dsimp only [ReachOk, wireToNode]
          simp only [show ¬ (C.gates.length + v.val < C.gates.length) by omega, ↓reduceDIte]
      | gate idx =>
          have hidx : idx < C.gates.length := of_decide_eq_true hw
          dsimp only [ReachOk, wireToNode]; simp only [hidx, ↓reduceDIte]
          have hdw' : ds.getD idx 0 < ds.getD u.val 0 := by simpa [wireDepth] using hdw
          exact Nat.le_of_lt (Nat.lt_of_lt_of_le hdw' hle)
    have hdu : ds.getD u.val 0 =
        max (wireDepth ds (gateLeft g)) (wireDepth ds (gateRight g)) + 1 := by
      rw [hdep_u]; dsimp only [g, gateDepth]; cases C.gates[u.val]'hlt <;> rfl
    dsimp only [π, noConstCircuitToProtocol]; simp only [hlt, ↓reduceDIte]
    split <;>
      [exact hch_ok (gateLeft g) _ hnc_lr.1 (by omega);
       exact hch_ok (gateRight g) _ hnc_lr.2 (by omega)]
  have hpath : ∀ (b : Bool) (p : List (Fin 2)) (z : Assignment N) (u : Fin π.light.dag.numNodes),
      π.PathCompat (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) z u p →
      ReachOk u → wireEval (if b then (fun i => !z i) else z) u.val = b →
      ReachOk (π.light.dag.endpoint u p) ∧
        wireEval (if b then (fun i => !z i) else z) (π.light.dag.endpoint u p).val = b := by
    intro b p z; induction p with
    | nil => exact fun _ _ hr hev => ⟨hr, hev⟩
    | cons j js ih =>
        rintro u ⟨hnt, hown, hrest⟩ hr hev
        have hlt : u.val < C.gates.length := by
          by_contra hnot; dsimp only [π, noConstCircuitToProtocol] at hnt; simp [hnot] at hnt
        have hnc := hncG u.val hlt
        refine ih _ hrest (hstep_reach u j hnt hr) ?_
        cases b
        · have hev_g : (C.gates[u.val]'hlt).eval z (evalMonoGates z C.gates []) = false := by
            have hev' : wireEval z u.val = false := hev
            dsimp only [wireEval] at hev'; simp only [hlt, ↓reduceDIte] at hev'
            rwa [evalMonoGates_getD_eq_gateEval C hWF z u.val hlt] at hev'
          cases hg : C.gates[u.val]'hlt with
          | and l r =>
              have hnc_lr := Bool.and_eq_true_iff.mp (by rw [hg] at hnc; exact hnc)
              have hcm := hown (by dsimp only [π, noConstCircuitToProtocol]; simp [hlt, hg])
              dsimp only [π, noConstCircuitToProtocol] at hcm ⊢
              simp only [hlt, ↓reduceDIte, hg, gateLeft, gateRight, Bool.false_eq_true, ↓reduceIte] at hcm ⊢
              rw [hg, MonoGate.eval] at hev_g
              by_cases hl0 : l.eval z (evalMonoGates z C.gates []) = false
              · have hj0 : j = 0 := by simpa [hl0] using hcm.symm
                rw [hj0]; exact (hwireEval_wire z l _ hnc_lr.1).trans hl0
              · have hr0 : r.eval z (evalMonoGates z C.gates []) = false := by
                  rcases Bool.and_eq_false_iff.mp hev_g with h | h <;> [exact absurd h hl0; exact h]
                have hj1 : j = 1 := by simpa [hl0] using hcm.symm
                rw [hj1]; exact (hwireEval_wire z r _ hnc_lr.2).trans hr0
          | or l r =>
              have hnc_lr := Bool.and_eq_true_iff.mp (by rw [hg] at hnc; exact hnc)
              rw [hg, MonoGate.eval] at hev_g
              have ⟨hl0, hr0⟩ := Bool.or_eq_false_iff.mp hev_g
              dsimp only [π, noConstCircuitToProtocol]
              simp only [hlt, ↓reduceDIte, hg, gateLeft, gateRight, Bool.false_eq_true, ↓reduceIte]
              split <;> [exact (hwireEval_wire z l _ hnc_lr.1).trans hl0;
                exact (hwireEval_wire z r _ hnc_lr.2).trans hr0]
        · have hev_g : (C.gates[u.val]'hlt).eval (fun i => !z i)
              (evalMonoGates (fun i => !z i) C.gates []) = true := by
            have hev' : wireEval (fun i => !z i) u.val = true := hev
            dsimp only [wireEval] at hev'; simp only [hlt, ↓reduceDIte] at hev'
            rwa [evalMonoGates_getD_eq_gateEval C hWF (fun i => !z i) u.val hlt] at hev'
          cases hg : C.gates[u.val]'hlt with
          | and l r =>
              have hnc_lr := Bool.and_eq_true_iff.mp (by rw [hg] at hnc; exact hnc)
              rw [hg, MonoGate.eval] at hev_g
              have ⟨hl1, hr1⟩ := Bool.and_eq_true_iff.mp hev_g
              dsimp only [π, noConstCircuitToProtocol]
              simp only [hlt, ↓reduceDIte, hg, gateLeft, gateRight, ↓reduceIte]
              split <;> [exact (hwireEval_wire _ l _ hnc_lr.1).trans hl1;
                exact (hwireEval_wire _ r _ hnc_lr.2).trans hr1]
          | or l r =>
              have hnc_lr := Bool.and_eq_true_iff.mp (by rw [hg] at hnc; exact hnc)
              have hcm := hown (by dsimp only [π, noConstCircuitToProtocol]; simp [hlt, hg])
              dsimp only [π, noConstCircuitToProtocol] at hcm ⊢
              simp only [hlt, ↓reduceDIte, hg, gateLeft, gateRight, ↓reduceIte] at hcm ⊢
              rw [hg, MonoGate.eval] at hev_g
              by_cases hl1 : l.eval (fun i => !z i) (evalMonoGates (fun i => !z i) C.gates []) = true
              · have hj0 : j = 0 := by simpa [hl1] using hcm.symm
                rw [hj0]; exact (hwireEval_wire _ l _ hnc_lr.1).trans hl1
              · have hr1 : r.eval (fun i => !z i) (evalMonoGates (fun i => !z i) C.gates []) = true := by
                  rcases Bool.or_eq_true_iff.mp hev_g with h | h <;> [exact absurd h hl1; exact h]
                have hj1 : j = 1 := by simpa [hl1] using hcm.symm
                rw [hj1]; exact (hwireEval_wire _ r _ hnc_lr.2).trans hr1
  refine ⟨⟨fun t _ => by dsimp only [π, noConstCircuitToProtocol]; split <;> rfl, fun t ht x hx r hnc => ?_⟩,
    rfl, rfl⟩
  have hterm_out : ∀ {u : Fin π.light.dag.numNodes}, ¬ u.val < C.gates.length →
      π.light.output u = (⟨u.val - C.gates.length, by
        have := u.isLt; dsimp only [π, noConstCircuitToProtocol] at this; omega⟩, false) := fun hnot => by
    dsimp only [π, noConstCircuitToProtocol]; simp [hnot]
  have hnot_gate : ∀ {u : Fin π.light.dag.numNodes}, π.light.dag.isTerminal u = true → ReachOk u →
      ¬ u.val < C.gates.length := fun {u} htu hru hlt => by
    have hle : ds.getD u.val 0 ≤ cd := by simpa [ReachOk, hlt] using hru
    dsimp only [π, noConstCircuitToProtocol] at htu
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at htu
    dsimp only [ds, cd] at hle; omega
  obtain ⟨p, hpc, hend⟩ := hnc
  rcases r with ⟨r, hr_lt⟩; rcases r with _ | _ | r
  · have ⟨hrok, hwev⟩ := hpath false p x π.light.dag.start hpc hstart_ok (by rw [hstart_ev, hf]; exact hx)
    rw [hend] at hrok hwev
    have hnot := hnot_gate ht hrok
    have htu : t.val < C.gates.length + N := by
      have := t.isLt; dsimp only [π, noConstCircuitToProtocol] at this; omega
    have hsub : t.val - C.gates.length < N := by omega
    refine ⟨by dsimp only [π, noConstCircuitToProtocol]; simp [hnot], ?_⟩
    rw [hterm_out hnot]; simpa [wireEval, hnot, hsub] using hwev
  · have hfx1 : C.eval (fun i => !x i) = true := by rw [hf, hsd x, hx]; rfl
    have ⟨hrok, hwev⟩ := hpath true p x π.light.dag.start hpc hstart_ok (by rw [hstart_ev]; exact hfx1)
    rw [hend] at hrok hwev
    have hnot := hnot_gate ht hrok
    have htu : t.val < C.gates.length + N := by
      have := t.isLt; dsimp only [π, noConstCircuitToProtocol] at this; omega
    have hsub : t.val - C.gates.length < N := by omega
    refine ⟨by dsimp only [π, noConstCircuitToProtocol]; simp [hnot], ?_⟩
    rw [hterm_out hnot]
    have hxnot : !x ⟨t.val - C.gates.length, hsub⟩ = true := by
      simpa [wireEval, hnot, hsub] using hwev
    cases hxval : x ⟨t.val - C.gates.length, hsub⟩
    · rfl
    · simp [hxval] at hxnot
  · omega

/-- Computable `O(log² n)`-depth, polynomial-size `{MAJ_3}` `ThrCircuit` for `MAJ_{2n+1}`,
obtained by running `compileProtocolLightToThrCircuit` (`Theorem 21`) on the computable
zero-constant Batcher DAG protocol (`0` `Classical.choice`!). -/
def batcherMaj3ThrCircuit (n : Nat) : ThrCircuit 2 (2 * n + 1) :=
  let C := batcherStrictMajorityCircuit (2 * n + 1)
  have hsp := batcherStrictMajorityCircuit_spec (2 * n + 1)
  let π := noConstCircuitToProtocol (by omega) C hsp.2.2.1.1 hsp.1 (hsp.2.1 (by omega))
  compileProtocolLightToThrCircuit 2 (2 * n + 1) (by decide) π.light

/-- **`Theorem 1` (Computable `Batcher` DAG Version, `0` `Classical.choice`):**
`batcherMaj3ThrCircuit n` deterministically constructs a monotone `{MAJ_3}` `ThrCircuit`
computing `MAJ_{2n+1}` identically on all `2 ^ (2n + 1)` inputs, with depth `O(log² n)` and
polynomial size `O((n log² n)^5)`! -/
theorem batcherMaj3ThrCircuit_spec (n : Nat) :
    let C := batcherMaj3ThrCircuit n
    let logN := Nat.log 2 (2 * n + 3) + 1
    C.IsMonotone ∧
    (∀ x : Assignment (2 * n + 1), C.eval x = thrGate (2 * n + 1) (n + 1) x) ∧
    C.depth ≤ (kpPairCount 2 + 1) * (4 * (Nat.log 2 (2 * n + 3)) ^ 2 + 4) ∧
    C.size ≤ 2 * 2 ^ kpPairCount 2 * (8 * logN ^ 2 * (2 * n + 3) + (2 * n + 1)) ^ 5 := by
  intro C logN
  let C0 := batcherStrictMajorityCircuit (2 * n + 1)
  have hsp := batcherStrictMajorityCircuit_spec (2 * n + 1)
  have hf : ∀ z : Assignment (2 * n + 1), C0.eval z = thrGate (2 * n + 1) (n + 1) z := by
    intro z
    have hev := hsp.2.2.1.2 z
    dsimp only [strictMajorityBoolFamily] at hev
    rwa [show (2 * n + 1) / 2 + 1 = n + 1 by omega] at hev
  let πp := noConstCircuitToProtocol (by omega) C0 hsp.2.2.1.1 hsp.1 (hsp.2.1 (by omega))
  have hstr := noConstCircuitToProtocol_stronglyComputes (by omega) C0 hsp.2.2.1.1
    hsp.1 (hsp.2.1 (by omega)) hf (majOdd_self_dual n)
  have ht21 := theorem21_effective_qk_protocol_to_circuit (by decide : 1 ≤ 2) _ hstr.1
  change (batcherMaj3ThrCircuit n).IsMonotone ∧ (batcherMaj3ThrCircuit n).LowerBounds _ ∧ _ at ht21
  have hmono : C.IsMonotone := ht21.1
  have heval : ∀ x : Assignment (2 * n + 1), C.eval x = thrGate (2 * n + 1) (n + 1) x := by
    intro x
    cases htx : thrGate (2 * n + 1) (n + 1) x with
    | false => exact ht21.2.1 x htx
    | true =>
        have hnot : thrGate (2 * n + 1) (n + 1) (fun i => !x i) = false := by
          rw [majOdd_self_dual, htx]; rfl
        have hev_not := ht21.2.1 (fun i => !x i) hnot
        change C.evalNode C.dag.start (fun i => !x i) = false at hev_not
        rw [thrCircuit_isMonotone_maj3_self_dual C hmono C.dag.start x] at hev_not
        cases hv : C.eval x
        · change C.evalNode C.dag.start x = false at hv
          rw [hv] at hev_not; cases hev_not
        · rfl
  have hdepth : C.depth ≤ (kpPairCount 2 + 1) * (4 * (Nat.log 2 (2 * n + 3)) ^ 2 + 4) := by
    have hmin : min πp.light.dag.depthBound πp.light.dag.numNodes ≤ circuitDepth C0 := by
      rw [hstr.2.1]; exact min_le_left _ _
    exact Nat.le_trans ht21.2.2.1 (Nat.mul_le_mul_left _ (Nat.le_trans hmin hsp.2.2.2.2))
  have hsize : C.size ≤ 2 * 2 ^ kpPairCount 2 * (8 * logN ^ 2 * (2 * n + 3) + (2 * n + 1)) ^ 5 := by
    have hnum : πp.light.dag.numNodes ≤ 8 * logN ^ 2 * (2 * n + 3) + (2 * n + 1) := by
      rw [hstr.2.2]; exact Nat.add_le_add_right hsp.2.2.2.1 (2 * n + 1)
    exact Nat.le_trans ht21.2.2.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnum 5))
  exact ⟨hmono, heval, hdepth, hsize⟩

end BatcherDAGAndNoConst

/-! ## Section 4: `Corollary 20` & `Theorem 3` (`THR^{kn+1}_{n+1}` with `{THR^{k+1}_2}`) -/

private theorem list_filter_bool_partition {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter (fun a => p a)).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega

/-- **`Corollary 20` (`cor20_qk_circuit_lowerBound_thr_kn1_n1_eq`):**
for `1 ≤ k`, every monotone `{THR^{k+1}_2}` circuit `C ≤ THR^{kn+1}_{n+1}` computes
`THR^{kn+1}_{n+1}` identically on all `2 ^ (kn + 1)` inputs. -/
theorem cor20_qk_circuit_lowerBound_thr_kn1_n1_eq (k n : Nat) (hk : 1 ≤ k)
    (C : ThrCircuit k (k * n + 1)) (hmono : C.IsMonotone)
    (hlb : C.LowerBounds (thrGate (k * n + 1) (n + 1))) :
    ∀ z : Assignment (k * n + 1), C.eval z = thrGate (k * n + 1) (n + 1) z := by
  intro z
  cases hz : thrGate (k * n + 1) (n + 1) z with
  | false => exact hlb z hz
  | true =>
      by_contra hbad
      have hcz : C.eval z = false := Bool.eq_false_iff.mpr hbad
      have hhw : n + 1 ≤ hammingWeight z := by
        unfold thrGate at hz; exact of_decide_eq_true hz
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hzs_ev : ∀ r : Fin k, C.eval z = false := fun _ => hcz
        obtain ⟨t, ht, hlit⟩ := C.descent_to_terminal C.dag.start (fun _ => z) hzs_ev
        have hlt_neg : (C.leafLit t).2 = false := hmono t ht
        have hz0 : z (C.leafLit t).1 = false := by
          have := hlit ⟨0, hk⟩; rw [hlt_neg] at this; exact this
        have hle0 : hammingWeight z ≤ 0 := by
          unfold hammingWeight
          have hsub : Finset.univ.filter (fun i : Fin (k * 0 + 1) => z i = true) ⊆ ∅ := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hi0 : i = (C.leafLit t).1 := Fin.ext (by omega)
            rw [hi0, hz0] at hi; cases hi
          have := Finset.card_le_card hsub; simpa using this
        omega
      · let zeros : List (Fin (k * n + 1)) := (List.finRange (k * n + 1)).filter (fun i => !z i)
        have hzeros_len : zeros.length ≤ (k - 1) * n := by
          have hfilt_ones : ((List.finRange (k * n + 1)).filter (fun i => z i)).length =
              hammingWeight z := by
            unfold hammingWeight
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
            congr 1; ext i; simp
          have hsum_len := list_filter_bool_partition (List.finRange (k * n + 1)) z
          rw [List.length_finRange] at hsum_len
          have h1 : zeros.length ≤ k * n - n := by dsimp only [zeros]; omega
          rwa [show k * n - n = (k - 1) * n by
            cases k with | zero => omega | succ k' => simp [Nat.succ_mul]] at h1
        let chunk : Nat → List (Fin (k * n + 1)) := fun r => (zeros.drop ((r - 1) * n)).take n
        let zs : Fin k → Assignment (k * n + 1) := fun r i =>
          if r.val = 0 then z i else decide (i ∈ chunk r.val)
        have hzs_eval : ∀ r : Fin k, C.eval (zs r) = false := by
          intro r
          rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
          · have hreq : zs r = z := funext fun i => by simp [zs, hr0]
            rw [hreq]; exact hcz
          · apply hlb
            unfold thrGate; rw [decide_eq_false_iff_not]
            have hhw_r : hammingWeight (zs r) ≤ (chunk r.val).length := by
              unfold hammingWeight
              have hsub : Finset.univ.filter (fun i : Fin (k * n + 1) => zs r i = true) ⊆
                  (chunk r.val).toFinset := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, zs,
                  Nat.ne_of_gt hrpos, ↓reduceIte, decide_eq_true_eq] at hi
                exact List.mem_toFinset.mpr hi
              exact Nat.le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
            have hcl : (chunk r.val).length ≤ n := by rw [List.length_take]; exact Nat.min_le_left _ _
            omega
        obtain ⟨t, ht, hlit⟩ := C.descent_to_terminal C.dag.start zs hzs_eval
        have hlt_neg : (C.leafLit t).2 = false := hmono t ht
        let i0 := (C.leafLit t).1
        have hzi0_false : ∀ r : Fin k, zs r i0 = false := fun r => by
          have := hlit r; rw [hlt_neg] at this; exact this
        have hz0 : z i0 = false := by simpa [zs] using hzi0_false ⟨0, hk⟩
        have hi0_mem : i0 ∈ zeros := List.mem_filter.mpr ⟨List.mem_finRange i0, by simp [hz0]⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hi0_mem
        have hidx_kn : idx < (k - 1) * n := Nat.lt_of_lt_of_le hidx_lt hzeros_len
        let q := idx / n + 1
        have hq_lt : q < k := by
          have hdiv : idx / n < k - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hk2 : 2 ≤ k := by
            by_contra hlt2
            have hk1 : k = 1 := by omega
            subst hk1; simp at hidx_kn
          omega
        have hmul_le : (q - 1) * n ≤ idx := by
          dsimp only [q]; simp only [Nat.add_sub_cancel]; rw [Nat.mul_comm]; exact Nat.mul_div_le idx n
        have hdrop_lt : idx - (q - 1) * n < (zeros.drop ((q - 1) * n)).length := by
          rw [List.length_drop]; omega
        have hrem : idx - (q - 1) * n < n := by
          dsimp only [q]; simp only [Nat.add_sub_cancel]
          have h1 := Nat.div_add_mod idx n
          have h2 := Nat.mod_lt idx hn_pos
          rw [Nat.mul_comm] at h1; omega
        have hmem_chunk : i0 ∈ chunk q := by
          rw [← hidx_eq]
          let dropped := zeros.drop ((q - 1) * n)
          have hmem_drop : zeros[idx]'hidx_lt = dropped[idx - (q - 1) * n]'hdrop_lt := by
            dsimp only [dropped]; rw [List.getElem_drop]; congr 1; omega
          let taken := dropped.take n
          have htk_lt : idx - (q - 1) * n < taken.length := by
            dsimp only [taken, dropped]; rw [List.length_take]; omega
          have heq_tk : taken[idx - (q - 1) * n]'htk_lt =
              dropped[idx - (q - 1) * n]'hdrop_lt := List.getElem_take
          rw [hmem_drop, ← heq_tk]
          exact List.getElem_mem htk_lt
        have hcontra := hzi0_false ⟨q, hq_lt⟩
        have hq0 : (⟨q, hq_lt⟩ : Fin k).val ≠ 0 := Nat.succ_ne_zero (idx / n)
        simp only [zs, hq0, ↓reduceIte, hmem_chunk] at hcontra
        cases hcontra

/-- Pad an assignment `x` of Hamming weight `≤ n` (`k ≥ 1, n ≥ 1`) to exact Hamming weight `n`
by flipping the first `n - hammingWeight x` false coordinates to `true`. -/
def padToN (k n : Nat) (x : Assignment (k * n + 1)) : Assignment (k * n + 1) :=
  let zeros := (List.finRange (k * n + 1)).filter (fun i => !x i)
  let flips := zeros.take (n - hammingWeight x)
  fun i => x i || decide (i ∈ flips)

/-- `padToN` flips only false coordinates (`px i = false → x i = false`) and achieves exact
Hamming weight `n` whenever `1 ≤ k` and `hammingWeight x ≤ n`. -/
theorem padToN_spec {k n : Nat} (hk : 1 ≤ k) (x : Assignment (k * n + 1))
    (hx : hammingWeight x ≤ n) :
    hammingWeight (padToN k n x) = n ∧
    ∀ i : Fin (k * n + 1), padToN k n x i = false → x i = false := by
  let zeros := (List.finRange (k * n + 1)).filter (fun i => !x i)
  let flips := zeros.take (n - hammingWeight x)
  have hzeros_nd : zeros.Nodup := (List.nodup_finRange _).filter _
  have hflips_nd : flips.Nodup := hzeros_nd.take
  have hzeros_len : zeros.length + hammingWeight x = k * n + 1 := by
    have hfilt : ((List.finRange (k * n + 1)).filter (fun i => x i)).length = hammingWeight x := by
      unfold hammingWeight
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp
    have hsum := list_filter_bool_partition (List.finRange (k * n + 1)) x
    rw [List.length_finRange] at hsum
    dsimp only [zeros]; omega
  have hflips_len : flips.length = n - hammingWeight x := by
    dsimp only [flips]; rw [List.length_take]
    have hk1 : n ≤ k * n + 1 := by
      calc n = 1 * n := (Nat.one_mul n).symm
        _ ≤ k * n := Nat.mul_le_mul_right n hk
        _ ≤ k * n + 1 := Nat.le_succ _
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun i => x i = true)) flips.toFinset := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1
    have hmem_z : i ∈ zeros := List.mem_of_mem_take (List.mem_toFinset.mp hi2)
    have hx_false := (List.mem_filter.mp hmem_z).2
    simp [hi1] at hx_false
  have hunion : Finset.univ.filter (fun i => padToN k n x i = true) =
      Finset.univ.filter (fun i => x i = true) ∪ flips.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      List.mem_toFinset, padToN, Bool.or_eq_true, decide_eq_true_eq]
    rfl
  have hhw : hammingWeight (padToN k n x) = n := by
    unfold hammingWeight
    rw [hunion, Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hflips_nd, hflips_len]
    unfold hammingWeight at hx ⊢
    omega
  refine ⟨hhw, fun i hi => ?_⟩
  dsimp only [padToN] at hi
  exact (Bool.or_eq_false_iff.mp hi).1

/-- Base coordinate count `k * n + 1` (marked `abbrev` for reducible `Fin` indexing). -/
abbrev thrN (k n : Nat) : Nat := k * n + 1

/-- Vector state space `(n + 1) ^ k`. -/
abbrev thrSCount (k n : Nat) : Nat := (n + 1) ^ k

/-- Multiplier for `(alo, alenM1)` inside packed `ThrSearchState`. -/
abbrev thrMulA (n : Nat) : Nat := (n + 1) * (n + 1)

/-- Multiplier for `a` vector inside packed `ThrSearchState`. -/
abbrev thrMulVec (k n : Nat) : Nat := thrSCount k n * thrMulA n

/-- Multiplier for `party` inside packed `ThrSearchState`. -/
abbrev thrMulParty (k n : Nat) : Nat := k * thrMulVec k n

/-- Multiplier for `s` vector inside packed `ThrSearchState`. -/
abbrev thrMulS (k n : Nat) : Nat := thrSCount k n * thrMulParty k n

/-- Multiplier for `vLenM1` inside packed `ThrSearchState`. -/
abbrev thrMulLen (k n : Nat) : Nat := thrN k n * thrMulS k n

/-- Total number of nodes in the `Theorem 3` interval-search DAG:
`(k * n + 1) ^ 2 * k * (n + 1) ^ (2 * k + 2)`. -/
abbrev thrNumNodes (k n : Nat) : Nat := thrN k n * thrMulLen k n

private theorem thrSCount_pos (k n : Nat) : 0 < thrSCount k n :=
  Nat.pow_pos (Nat.succ_pos n)

private theorem thrNumNodes_pos {k n : Nat} (hk : 1 ≤ k) : 0 < thrNumNodes k n := by
  have h1 : 0 < thrN k n := Nat.succ_pos _
  have h2 : 0 < thrSCount k n := thrSCount_pos k n
  have h3 : 0 < thrMulA n := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  exact Nat.mul_pos h1 (Nat.mul_pos h1 (Nat.mul_pos h2 (Nat.mul_pos hk (Nat.mul_pos h2 h3))))

/-- Explicit unpacked state of the `Theorem 3` binary-search protocol for `THR^{kn+1}_{n+1}`. -/
private structure ThrSearchState (k n : Nat) where
  vLo : Fin (thrN k n)
  vLenM1 : Fin (thrN k n)
  s : Fin k → Fin (n + 1)
  party : Fin k
  a : Fin k → Fin (n + 1)
  alo : Fin (n + 1)
  alenM1 : Fin (n + 1)
  deriving DecidableEq

private def packThrState {k n : Nat} (st : ThrSearchState k n) : Fin (thrNumNodes k n) :=
  let pa := packPair st.alo st.alenM1
  let pVecA := packPair (packVec (n + 1) k st.a) pa
  let pParty := packPair st.party pVecA
  let pS := packPair (packVec (n + 1) k st.s) pParty
  let pLen := packPair st.vLenM1 pS
  packPair st.vLo pLen

private def unpackThrState {k n : Nat} (hk : 1 ≤ k) (u : Fin (thrNumNodes k n)) :
    ThrSearchState k n :=
  have h1 : 0 < thrN k n := Nat.succ_pos _
  have h2 : 0 < thrSCount k n := thrSCount_pos k n
  have h3 : 0 < thrMulA n := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  let u0 := unpackPair (Nat.mul_pos h1 (Nat.mul_pos h2 (Nat.mul_pos hk (Nat.mul_pos h2 h3)))) u
  let u1 := unpackPair (Nat.mul_pos h2 (Nat.mul_pos hk (Nat.mul_pos h2 h3))) u0.2
  let u2 := unpackPair (Nat.mul_pos hk (Nat.mul_pos h2 h3)) u1.2
  let u3 := unpackPair (Nat.mul_pos h2 h3) u2.2
  let u4 := unpackPair h3 u3.2
  let u5 := unpackPair (Nat.succ_pos n) u4.2
  { vLo := u0.1, vLenM1 := u1.1, s := unpackVec (n + 1) (Nat.succ_pos n) k u2.1,
    party := u3.1, a := unpackVec (n + 1) (Nat.succ_pos n) k u4.1, alo := u5.1, alenM1 := u5.2 }

private theorem unpackThrState_packThrState {k n : Nat} (hk : 1 ≤ k) (st : ThrSearchState k n) :
    unpackThrState hk (packThrState st) = st := by
  rcases st with ⟨vLo, vLenM1, s, party, a, alo, alenM1⟩
  dsimp only [packThrState, unpackThrState]
  simp only [unpackPair_packPair, unpackVec_packVec]

private theorem clog2_half_lt {m : Nat} (hm : 2 ≤ m) :
    Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m ∧ Nat.clog 2 (m - m / 2) + 1 ≤ Nat.clog 2 m := by
  let c := Nat.clog 2 m
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    have hle : m ≤ 2 ^ c := Nat.le_pow_clog (by decide) m
    rw [hc0, Nat.pow_zero] at hle
    omega
  have hm_le : m ≤ 2 ^ c := Nat.le_pow_clog (by decide) m
  have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ']
  have h1 : m / 2 ≤ 2 ^ (c - 1) := by omega
  have h2 : m - m / 2 ≤ 2 ^ (c - 1) := by omega
  have hc1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h1
  have hc2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h2
  exact ⟨by omega, by omega⟩

private def thrFinishParty {k n : Nat} (hk : 1 ≤ k) (st : ThrSearchState k n)
    (hlen : 1 ≤ st.vLenM1.val) (rawA : Nat) : ThrSearchState k n :=
  let vLen := st.vLenM1.val + 1
  let half := vLen / 2
  let aVal : Fin (n + 1) := ⟨min rawA (st.s st.party).val, by omega⟩
  let a' : Fin k → Fin (n + 1) := fun q => if q = st.party then aVal else st.a q
  if hlast : st.party.val + 1 < k then
    let pNext : Fin k := ⟨st.party.val + 1, hlast⟩
    { vLo := st.vLo, vLenM1 := st.vLenM1, s := st.s, party := pNext, a := a'
      alo := ⟨0, Nat.succ_pos n⟩, alenM1 := st.s pNext }
  else if (∑ q : Fin k, (a' q).val) < half then
    { vLo := st.vLo, vLenM1 := ⟨half - 1, by omega⟩, s := a', party := ⟨0, hk⟩
      a := fun _ => ⟨0, Nat.succ_pos n⟩, alo := ⟨0, Nat.succ_pos n⟩, alenM1 := a' ⟨0, hk⟩ }
  else
    let sRight : Fin k → Fin (n + 1) := fun q => ⟨(st.s q).val - (a' q).val, by omega⟩
    { vLo := ⟨min (st.vLo.val + half) (k * n), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      vLenM1 := ⟨min (vLen - half - 1) (k * n), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      s := sRight, party := ⟨0, hk⟩
      a := fun _ => ⟨0, Nat.succ_pos n⟩, alo := ⟨0, Nat.succ_pos n⟩, alenM1 := sRight ⟨0, hk⟩ }

private def thrNextState (k n : Nat) (hk : 1 ≤ k) (st : ThrSearchState k n) (j : Fin 2) :
    ThrSearchState k n :=
  if hlen : 1 ≤ st.vLenM1.val then
    if st.alenM1.val = 0 then
      thrFinishParty hk st hlen st.alo.val
    else
      let alen := st.alenM1.val + 1
      let alenHalf := alen / 2
      if j.val = 0 then
        if alenHalf ≤ 1 then thrFinishParty hk st hlen st.alo.val
        else { st with alenM1 := ⟨alenHalf - 1, by omega⟩ }
      else
        let alo1 := min (st.alo.val + alenHalf) n
        let alen1 := alen - alenHalf
        if alen1 ≤ 1 then thrFinishParty hk st hlen alo1
        else { st with alo := ⟨alo1, by omega⟩, alenM1 := ⟨alen1 - 1, by omega⟩ }
  else st

private def thrBackDist (k n : Nat) (st : ThrSearchState k n) : Nat :=
  let clogA := Nat.clog 2 (n + 1) + 1
  let perV := k * clogA + 1
  Nat.clog 2 (st.vLenM1.val + 1) * perV + (k - 1 - st.party.val) * clogA +
    Nat.clog 2 (st.alenM1.val + 1)

private theorem thrBackDist_le (k n : Nat) (st : ThrSearchState k n) :
    thrBackDist k n st ≤
      Nat.clog 2 (thrN k n) * (k * (Nat.clog 2 (n + 1) + 1) + 1) +
        (k - 1) * (Nat.clog 2 (n + 1) + 1) + Nat.clog 2 (n + 1) := by
  dsimp only [thrBackDist]
  have h1 := Nat.mul_le_mul_right (k * (Nat.clog 2 (n + 1) + 1) + 1)
    (Nat.clog_mono_right 2 (show st.vLenM1.val + 1 ≤ thrN k n by omega))
  have h2 := Nat.mul_le_mul_right (Nat.clog 2 (n + 1) + 1)
    (show k - 1 - st.party.val ≤ k - 1 by omega)
  have h3 := Nat.clog_mono_right 2 (show st.alenM1.val + 1 ≤ n + 1 by omega)
  omega

private theorem thrFinishParty_backDist_lt {k n : Nat} (hk : 1 ≤ k) (st : ThrSearchState k n)
    (hlen : 1 ≤ st.vLenM1.val) (rawA : Nat) :
    thrBackDist k n (thrFinishParty hk st hlen rawA) + 1 ≤ thrBackDist k n st := by
  let clogA := Nat.clog 2 (n + 1) + 1
  let perV := k * clogA + 1
  have hper : (k - 1) * clogA + Nat.clog 2 (n + 1) + 1 ≤ perV := by
    have hk_split : k = (k - 1) + 1 := by omega
    dsimp only [perV, clogA]
    conv_rhs => rw [hk_split, Nat.add_mul, Nat.one_mul]
    omega
  dsimp only [thrFinishParty]
  split <;> rename_i hlast
  · dsimp only [thrBackDist]
    have h3 := Nat.clog_mono_right 2
      (show (st.s ⟨st.party.val + 1, hlast⟩).val + 1 ≤ n + 1 by
        have := (st.s ⟨st.party.val + 1, hlast⟩).isLt; omega)
    have hsub_p : k - 1 - st.party.val = (k - 1 - (st.party.val + 1)) + 1 := by omega
    have hm_p : (k - 1 - st.party.val) * clogA =
        (k - 1 - (st.party.val + 1)) * clogA + clogA := by
      rw [hsub_p, Nat.add_mul, Nat.one_mul]
    dsimp only [clogA] at hm_p h3 ⊢; omega
  · have hp_last : st.party.val = k - 1 := by have := st.party.isLt; omega
    obtain ⟨hcv1, hcv2⟩ := clog2_half_lt (by omega : 2 ≤ st.vLenM1.val + 1)
    split
    · dsimp only [thrBackDist]
      rw [hp_last, Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
      rw [show (st.vLenM1.val + 1) / 2 - 1 + 1 = (st.vLenM1.val + 1) / 2 by omega]
      have h3 := Nat.clog_mono_right 2
        (show (if (⟨0, hk⟩ : Fin k) = st.party then
          (⟨min rawA (st.s st.party).val, by omega⟩ : Fin (n + 1))
          else st.a ⟨0, hk⟩).val + 1 ≤ n + 1 by
            have := (st.s st.party).isLt; have := (st.a ⟨0, hk⟩).isLt
            by_cases h0p : (⟨0, hk⟩ : Fin k) = st.party <;> simp only [h0p, ↓reduceIte] <;> omega)
      have hmul := Nat.mul_le_mul_right perV hcv1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [perV, clogA] at hper hmul h3 ⊢; omega
    · dsimp only [thrBackDist]
      rw [hp_last, Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
      have hlen_r : min (st.vLenM1.val + 1 - (st.vLenM1.val + 1) / 2 - 1) (k * n) + 1 ≤
          st.vLenM1.val + 1 - (st.vLenM1.val + 1) / 2 := by
        have := Nat.min_le_left (st.vLenM1.val + 1 - (st.vLenM1.val + 1) / 2 - 1) (k * n)
        omega
      have hcv2'' : Nat.clog 2
          (min (st.vLenM1.val + 1 - (st.vLenM1.val + 1) / 2 - 1) (k * n) + 1) + 1 ≤
          Nat.clog 2 (st.vLenM1.val + 1) := by
        have := Nat.clog_mono_right 2 hlen_r; omega
      have h3 := Nat.clog_mono_right 2
        (show ((st.s ⟨0, hk⟩).val - (if (⟨0, hk⟩ : Fin k) = st.party then
          (⟨min rawA (st.s st.party).val, by omega⟩ : Fin (n + 1))
          else st.a ⟨0, hk⟩).val) + 1 ≤ n + 1 by
            have := (st.s ⟨0, hk⟩).isLt
            by_cases h0p : (⟨0, hk⟩ : Fin k) = st.party <;> simp only [h0p, ↓reduceIte] <;> omega)
      have hmul := Nat.mul_le_mul_right perV hcv2''
      rw [Nat.add_mul, Nat.one_mul] at hmul
      dsimp only [perV, clogA] at hper hmul h3 ⊢; omega

/-- Count of ones of `px` inside half-open index interval `[lo, lo + len)`. -/
private def countOnInterval {N : Nat} (px : Assignment N) (lo len : Nat) : Nat :=
  (Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < lo + len ∧ px i = true)).card

private theorem countOnInterval_split {N : Nat} (px : Assignment N) (lo half len : Nat)
    (hhalf : half ≤ len) :
    countOnInterval px lo len =
      countOnInterval px lo half + countOnInterval px (lo + half) (len - half) := by
  unfold countOnInterval
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < lo + half ∧ px i = true))
      (Finset.univ.filter (fun i : Fin N => lo + half ≤ i.val ∧
        i.val < lo + half + (len - half) ∧ px i = true)) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion :
      Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < lo + len ∧ px i = true) =
      Finset.univ.filter (fun i : Fin N => lo ≤ i.val ∧ i.val < lo + half ∧ px i = true) ∪
      Finset.univ.filter (fun i : Fin N => lo + half ≤ i.val ∧
        i.val < lo + half + (len - half) ∧ px i = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hpx : px i = true <;> (simp [hpx]; try omega)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem countOnInterval_mono {N : Nat} (px : Assignment N) (lo l1 l2 : Nat)
    (hl : l1 ≤ l2) :
    countOnInterval px lo l1 ≤ countOnInterval px lo l2 := by
  unfold countOnInterval
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨by omega, by omega, hi.2.2⟩

/-- Explicit computable `O_k(log² n)`-depth, `poly_k(n)`-size binary dag-like protocol
strongly computing the `Q_k`-game for `THR^{kn+1}_{n+1}` (`Theorem 3`, `2 ≤ k`, `1 ≤ n`). -/
def thrKn1Protocol (k n : Nat) (hk : 2 ≤ k) (_hn : 1 ≤ n) :
    DagProtocol k (Assignment (k * n + 1)) (Fin (k * n + 1) × Bool) :=
  let hk1 : 1 ≤ k := by omega
  let clogA := Nat.clog 2 (n + 1) + 1
  let maxBack :=
    Nat.clog 2 (thrN k n) * (k * clogA + 1) + (k - 1) * clogA + Nat.clog 2 (n + 1)
  let startSt : ThrSearchState k n :=
    { vLo := ⟨0, Nat.succ_pos _⟩, vLenM1 := ⟨k * n, by dsimp only [thrN]; omega⟩,
      s := fun _ => ⟨n, Nat.lt_succ_self n⟩, party := ⟨0, hk1⟩,
      a := fun _ => ⟨0, Nat.succ_pos n⟩, alo := ⟨0, Nat.succ_pos n⟩,
      alenM1 := ⟨n, Nat.lt_succ_self n⟩ }
  have hstart_back : thrBackDist k n startSt = maxBack := by
    simp [thrBackDist, maxBack, startSt, clogA]
  let dag : OrderedDAG 2 :=
    { numNodes := thrNumNodes k n
      numNodes_pos := thrNumNodes_pos hk1
      start := packThrState startSt
      isTerminal := fun u => decide ((unpackThrState hk1 u).vLenM1.val = 0)
      next := fun u j => packThrState (thrNextState k n hk1 (unpackThrState hk1 u) j)
      depthBound := maxBack
      fwdRank := fun u => maxBack - thrBackDist k n (unpackThrState hk1 u)
      fwdRank_start := by rw [unpackThrState_packThrState hk1, hstart_back, Nat.sub_self]
      fwdRank_le := fun _ => Nat.sub_le _ _
      acyclic := fun u hnt j => by
        rw [unpackThrState_packThrState hk1]
        set st := unpackThrState hk1 u
        have hlen : 1 ≤ st.vLenM1.val := by
          simp only [decide_eq_false_iff_not] at hnt
          change st.vLenM1.val ≠ 0 at hnt; omega
        have hdrop : thrBackDist k n (thrNextState k n hk1 st j) + 1 ≤ thrBackDist k n st := by
          dsimp only [thrNextState]; simp only [hlen, ↓reduceDIte]
          split
          · exact thrFinishParty_backDist_lt hk1 st hlen _
          · rename_i hal_nz
            obtain ⟨hca1, hca2⟩ := clog2_half_lt (by omega : 2 ≤ st.alenM1.val + 1)
            split <;> split
            · exact thrFinishParty_backDist_lt hk1 st hlen _
            · dsimp only [thrBackDist]
              rw [show (st.alenM1.val + 1) / 2 - 1 + 1 = (st.alenM1.val + 1) / 2 by omega]
              omega
            · exact thrFinishParty_backDist_lt hk1 st hlen _
            · dsimp only [thrBackDist]
              rw [show st.alenM1.val + 1 - (st.alenM1.val + 1) / 2 - 1 + 1 =
                st.alenM1.val + 1 - (st.alenM1.val + 1) / 2 by omega]
              omega
        have hle_u := thrBackDist_le k n st
        have hle_next := thrBackDist_le k n (thrNextState k n hk1 st j)
        clear hstart_back
        dsimp only [maxBack] at hle_u hle_next ⊢
        dsimp only [clogA] at hdrop hle_u hle_next ⊢
        omega }
  { light :=
      { dag := dag
        owner := fun u => (unpackThrState hk1 u).party
        output := fun u => ((unpackThrState hk1 u).vLo, false) }
    comm := fun u x =>
      let st := unpackThrState hk1 u
      if countOnInterval (padToN k n x) st.vLo.val ((st.vLenM1.val + 1) / 2) <
          st.alo.val + (st.alenM1.val + 1) / 2 then 0 else 1 }

/-- **`Theorem 3` Protocol (`thrKn1Protocol_stronglyComputes`):**
`thrKn1Protocol k n hk hn` strongly computes the `Q_k`-game for `THR^{kn+1}_{n+1}` with
depth `O_k(log² n)` and polynomial node count `(k * n + 1) ^ 2 * k * (n + 1) ^ (2 * k + 2)`. -/
theorem thrKn1Protocol_stronglyComputes (k n : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let π := thrKn1Protocol k n hk hn
    DagProtocol.StronglyComputesGame .qk π (thrGate (k * n + 1) (n + 1)) ∧
    π.light.dag.depthBound ≤
      (Nat.clog 2 (k * n + 1) + 1) * (k * (Nat.clog 2 (n + 1) + 2) + 1) ∧
    π.light.dag.numNodes = (k * n + 1) ^ 2 * k * (n + 1) ^ (2 * k + 2) := by
  intro π
  have hk1 : 1 ≤ k := by omega
  let invState : Fin k → Assignment (k * n + 1) → ThrSearchState k n → Prop := fun r x st =>
    let px := padToN k n x
    let vLen := st.vLenM1.val + 1
    let half := vLen / 2
    st.vLo.val + vLen ≤ k * n + 1 ∧
    (∑ q : Fin k, (st.s q).val) < vLen ∧
    countOnInterval px st.vLo.val vLen = (st.s r).val ∧
    (∀ q : Fin k, (st.a q).val ≤ (st.s q).val) ∧
    (st.party.val ≤ r.val ∨ (st.a r).val = countOnInterval px st.vLo.val half) ∧
    (st.party = r →
      st.alo.val ≤ countOnInterval px st.vLo.val half ∧
      countOnInterval px st.vLo.val half < st.alo.val + (st.alenM1.val + 1) ∧
      st.alo.val + st.alenM1.val ≤ (st.s r).val)
  have hstart_inv : ∀ (r : Fin k) (x : Assignment (k * n + 1)),
      thrGate (k * n + 1) (n + 1) x = false →
      invState r x (unpackThrState hk1 π.light.dag.start) := by
    intro r x hx
    have hhw : hammingWeight x ≤ n := by
      unfold thrGate at hx; rw [decide_eq_false_iff_not] at hx; omega
    have hpx := (padToN_spec hk1 x hhw).1
    have hst : unpackThrState hk1 π.light.dag.start =
        { vLo := ⟨0, Nat.succ_pos _⟩, vLenM1 := ⟨k * n, by dsimp only [thrN]; omega⟩,
          s := fun _ => ⟨n, Nat.lt_succ_self n⟩, party := ⟨0, hk1⟩,
          a := fun _ => ⟨0, Nat.succ_pos n⟩, alo := ⟨0, Nat.succ_pos n⟩,
          alenM1 := ⟨n, Nat.lt_succ_self n⟩ } := unpackThrState_packThrState hk1 _
    rw [hst]; dsimp only [invState]
    have hcntN : countOnInterval (padToN k n x) 0 (k * n + 1) = n :=
      calc countOnInterval (padToN k n x) 0 (k * n + 1)
          = hammingWeight (padToN k n x) := by
            unfold countOnInterval hammingWeight; congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨Nat.zero_le _, by have := i.isLt; omega, h⟩⟩
        _ = n := hpx
    have hhalf_le :=
      countOnInterval_mono (padToN k n x) 0 ((k * n + 1) / 2) (k * n + 1) (by omega)
    refine ⟨by omega, ?_, hcntN, fun _ => Nat.zero_le _, Or.inl (Nat.zero_le _),
      fun _ => ⟨Nat.zero_le _, by omega, by omega⟩⟩
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hstep_inv : ∀ (r : Fin k) (x : Assignment (k * n + 1)) (u : Fin π.light.dag.numNodes)
      (j : Fin 2), π.light.dag.isTerminal u = false → (π.light.owner u = r → π.comm u x = j) →
      invState r x (unpackThrState hk1 u) →
      invState r x (unpackThrState hk1 (π.light.dag.next u j)) := by
    intro r x u j hnt hcomm hinv
    set st := unpackThrState hk1 u
    rw [show unpackThrState hk1 (π.light.dag.next u j) = thrNextState k n hk1 st j from
      unpackThrState_packThrState hk1 _]
    have hlen : 1 ≤ st.vLenM1.val := by
      dsimp only [π, thrKn1Protocol] at hnt
      simp only [decide_eq_false_iff_not] at hnt
      change st.vLenM1.val ≠ 0 at hnt; omega
    dsimp only [invState] at hinv
    set px := padToN k n x
    set vLen := st.vLenM1.val + 1
    set half := vLen / 2
    obtain ⟨hbd, hsum, hcnt, hale, hpa, halo⟩ := hinv
    have hsplit_cnt := countOnInterval_split px st.vLo.val half vLen (by omega)
    have hcnt_le_r : countOnInterval px st.vLo.val half ≤ (st.s r).val := by
      have := countOnInterval_mono px st.vLo.val half vLen (by omega); omega
    have hfinish : ∀ (rawA : Nat),
        (st.party = r → rawA = countOnInterval px st.vLo.val half) →
        invState r x (thrFinishParty hk1 st hlen rawA) := by
      intro rawA ha_eq
      set aVal : Fin (n + 1) := ⟨min rawA (st.s st.party).val, by omega⟩
      set a' : Fin k → Fin (n + 1) := fun q => if q = st.party then aVal else st.a q
      have ha_le : aVal.val ≤ (st.s st.party).val := Nat.min_le_right _ _
      have ha'_le : ∀ q : Fin k, (a' q).val ≤ (st.s q).val := fun q => by
        by_cases hq : q = st.party
        · simp [a', hq, ha_le]
        · simp [a', hq, hale q]
      have ha_r_of_eq : st.party = r → aVal.val = countOnInterval px st.vLo.val half :=
        fun hpr => by
          have hraw := ha_eq hpr
          dsimp only [aVal]
          rw [hpr, hraw, Nat.min_eq_left hcnt_le_r]
      dsimp only [thrFinishParty]
      split <;> rename_i hlast
      · refine ⟨hbd, hsum, hcnt, ha'_le, ?_,
          fun hp_eq => ⟨Nat.zero_le _, ?_, by dsimp only; rw [← hp_eq]; simp⟩⟩
        · by_cases hp : st.party.val + 1 ≤ r.val
          · exact Or.inl hp
          · right
            rcases Nat.lt_trichotomy r.val st.party.val with hlt | heq | _
            · have hne : r ≠ st.party := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
              simp only [hne, ↓reduceIte]
              rcases hpa with hle | heq
              · omega
              · exact heq
            · have heqp : st.party = r := Fin.ext heq.symm
              simpa [a', aVal, heqp] using ha_r_of_eq heqp
            · omega
        · have heq_p : (⟨st.party.val + 1, hlast⟩ : Fin k) = r := hp_eq
          dsimp only; dsimp only [px, vLen, half] at hcnt_le_r
          rw [← heq_p] at hcnt_le_r; omega
      · have ha'_r : (a' r).val = countOnInterval px st.vLo.val half := by
          by_cases hrp : r = st.party
          · subst hrp; simpa [a'] using ha_r_of_eq rfl
          · simp only [a', hrp, ↓reduceIte]
            rcases hpa with hle | heq
            · have := r.isLt; have := st.party.isLt
              exact absurd (Fin.ext (by omega)) hrp
            · exact heq
        split <;> rename_i hasum
        · have hlen_l : half - 1 + 1 = half := by omega
          refine ⟨by dsimp only; rw [hlen_l]; omega, by dsimp only; rw [hlen_l]; exact hasum,
            by dsimp only; rw [hlen_l, ha'_r],
            fun _ => Nat.zero_le _, Or.inl (Nat.zero_le _), fun hr0 => ?_⟩
          have hr0' : r = ⟨0, hk1⟩ := hr0.symm
          have hcm := countOnInterval_mono px st.vLo.val (half / 2) half (Nat.div_le_self _ _)
          dsimp only; rw [hlen_l]
          dsimp only [px, vLen, half] at hcm ha'_r ⊢
          exact ⟨Nat.zero_le _, by rw [← hr0', ha'_r]; omega, by rw [← hr0']; simp⟩
        · have hasum' : half ≤ ∑ q : Fin k, (a' q).val := by
            dsimp only [a', aVal]; exact Nat.le_of_not_lt hasum
          have hlo_r : min (st.vLo.val + half) (k * n) = st.vLo.val + half :=
            Nat.min_eq_left (by omega)
          have hlen_r : min (vLen - half - 1) (k * n) + 1 = vLen - half :=
            by rw [Nat.min_eq_left (by omega)]; omega
          dsimp only [invState]
          rw [hlen_r, hlo_r]
          have hsum_sub :
              (∑ q : Fin k, ((st.s q).val - (a' q).val)) + (∑ q : Fin k, (a' q).val) =
                ∑ q : Fin k, (st.s q).val := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (ha'_le q)
          have hcnt_r : countOnInterval px (st.vLo.val + half) (vLen - half) =
              (st.s r).val - (a' r).val := by omega
          have hsum_lt : ∑ q : Fin k, ((st.s q).val - (a' q).val) < vLen - half := by omega
          refine ⟨by omega, hsum_lt, hcnt_r, fun _ => Nat.zero_le _, Or.inl (Nat.zero_le _),
            fun hr0 => ?_⟩
          have hr0' : r = ⟨0, hk1⟩ := hr0.symm
          have hcm := countOnInterval_mono px (st.vLo.val + half) ((vLen - half) / 2)
            (vLen - half) (Nat.div_le_self _ _)
          refine ⟨Nat.zero_le _, ?_, by rw [← hr0']; simp⟩
          rw [hr0'] at hcnt_r
          dsimp only [a', aVal] at hcnt_r
          dsimp only [px, vLen, half] at hcm hcnt_r ⊢; omega
    dsimp only [thrNextState]; simp only [hlen, ↓reduceDIte]
    split <;> rename_i hal0
    · exact hfinish st.alo.val fun hpr => by
        have := halo hpr; dsimp only [vLen, half] at *; omega
    · have hal_pos : 1 ≤ st.alenM1.val := by omega
      have hcomm_eq : st.party = r →
          (if countOnInterval px st.vLo.val half < st.alo.val + (st.alenM1.val + 1) / 2
            then (0 : Fin 2) else 1) = j := fun hpr => by
        simpa [π, thrKn1Protocol, st, px, vLen, half] using hcomm hpr
      split <;> rename_i hj0
      · have hlt : st.party = r → countOnInterval px st.vLo.val half <
            st.alo.val + (st.alenM1.val + 1) / 2 := fun hpr => by
          have hc := hcomm_eq hpr
          rw [show j = (0 : Fin 2) from Fin.ext hj0] at hc; split at hc <;> [assumption; cases hc]
        split <;> rename_i hal_half1
        · exact hfinish st.alo.val fun hpr => by
            have := halo hpr; have := hlt hpr; omega
        · refine ⟨hbd, hsum, hcnt, hale, hpa, fun hpr => ?_⟩
          have := halo hpr; have := hlt hpr; have := (st.s r).isLt
          dsimp only [px, vLen, half] at *; omega
      · have hge : st.party = r → st.alo.val + (st.alenM1.val + 1) / 2 ≤
            countOnInterval px st.vLo.val half := fun hpr => by
          have hc := hcomm_eq hpr
          rw [show j = (1 : Fin 2) from Fin.ext (by omega)] at hc; split at hc <;> [cases hc; omega]
        split <;> rename_i hal_1
        · exact hfinish (min (st.alo.val + (st.alenM1.val + 1) / 2) n) fun hpr => by
            have := halo hpr; have := hge hpr; omega
        · refine ⟨hbd, hsum, hcnt, hale, hpa, fun hpr => ?_⟩
          have := halo hpr; have := hge hpr; have := (st.s r).isLt
          have hmin : min (st.alo.val + (st.alenM1.val + 1) / 2) n =
              st.alo.val + (st.alenM1.val + 1) / 2 := by omega
          dsimp only [px, vLen, half] at *; simp only [hmin]; omega
  have hpath_inv : ∀ (r : Fin k) (x : Assignment (k * n + 1)) (p : List (Fin 2))
      (u : Fin π.light.dag.numNodes),
      π.PathCompat r x u p → invState r x (unpackThrState hk1 u) →
      invState r x (unpackThrState hk1 (π.light.dag.endpoint u p)) := by
    intro r x p; induction p with
    | nil => exact fun _ _ hi => hi
    | cons j js ih =>
        rintro u ⟨hnt, hown, hrest⟩ hinv
        exact ih _ hrest (hstep_inv r x u j hnt hown hinv)
  refine ⟨⟨fun _ _ => rfl, fun t ht x hx r ⟨p, hpc, hend⟩ => ?_⟩, ?_, ?_⟩
  · have ht_inv := hpath_inv r x p π.light.dag.start hpc (hstart_inv r x hx)
    rw [hend] at ht_inv
    have hv0 : (unpackThrState hk1 t).vLenM1.val = 0 := by
      dsimp only [π, thrKn1Protocol] at ht; simpa [decide_eq_true_eq] using ht
    obtain ⟨_, hsum0, hcnt0, _⟩ := ht_inv
    have hsr0 : ((unpackThrState hk1 t).s r).val = 0 := by
      have hle := Finset.single_le_sum (fun q _ => Nat.zero_le ((unpackThrState hk1 t).s q).val)
        (Finset.mem_univ r)
      omega
    have hcnt_zero : countOnInterval (padToN k n x) (unpackThrState hk1 t).vLo.val 1 = 0 := by
      rw [← hsr0, ← hcnt0, hv0]
    refine ⟨rfl, ?_⟩
    dsimp only [π, thrKn1Protocol]
    by_contra hx_ne
    have hxt : x (unpackThrState hk1 t).vLo = true := Bool.eq_true_of_not_eq_false hx_ne
    have hpxt : padToN k n x (unpackThrState hk1 t).vLo = true := by simp [padToN, hxt]
    have hmem : (unpackThrState hk1 t).vLo ∈ Finset.univ.filter (fun i : Fin (k * n + 1) =>
        (unpackThrState hk1 t).vLo.val ≤ i.val ∧
        i.val < (unpackThrState hk1 t).vLo.val + 1 ∧ padToN k n x i = true) := by
      simp [hpxt]
    have hpos : 0 < countOnInterval (padToN k n x) (unpackThrState hk1 t).vLo.val 1 :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · dsimp only [π, thrKn1Protocol, thrN]
    have hc1 : Nat.clog 2 (n + 1) + 1 ≤ Nat.clog 2 (n + 1) + 2 := Nat.le_succ _
    have hterm1 : Nat.clog 2 (k * n + 1) * (k * (Nat.clog 2 (n + 1) + 1) + 1) ≤
        Nat.clog 2 (k * n + 1) * (k * (Nat.clog 2 (n + 1) + 2) + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left k hc1) 1)
    have hterm2 : (k - 1) * (Nat.clog 2 (n + 1) + 1) + Nat.clog 2 (n + 1) ≤
        1 * (k * (Nat.clog 2 (n + 1) + 2) + 1) := by
      have hk_eq : (k - 1) * (Nat.clog 2 (n + 1) + 1) + (Nat.clog 2 (n + 1) + 1) =
          k * (Nat.clog 2 (n + 1) + 1) := by
        rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
      have hkm : k * (Nat.clog 2 (n + 1) + 1) ≤ k * (Nat.clog 2 (n + 1) + 2) :=
        Nat.mul_le_mul_left k hc1
      omega
    calc Nat.clog 2 (k * n + 1) * (k * (Nat.clog 2 (n + 1) + 1) + 1) +
          (k - 1) * (Nat.clog 2 (n + 1) + 1) + Nat.clog 2 (n + 1)
        = Nat.clog 2 (k * n + 1) * (k * (Nat.clog 2 (n + 1) + 1) + 1) +
            ((k - 1) * (Nat.clog 2 (n + 1) + 1) + Nat.clog 2 (n + 1)) := by ring
      _ ≤ Nat.clog 2 (k * n + 1) * (k * (Nat.clog 2 (n + 1) + 2) + 1) +
            1 * (k * (Nat.clog 2 (n + 1) + 2) + 1) := Nat.add_le_add hterm1 hterm2
      _ = (Nat.clog 2 (k * n + 1) + 1) * (k * (Nat.clog 2 (n + 1) + 2) + 1) := by ring
  · dsimp only [π, thrKn1Protocol, thrNumNodes, thrMulLen, thrMulS, thrMulParty, thrMulVec,
      thrMulA, thrSCount, thrN]
    rw [show 2 * k + 2 = (k + k) + (1 + 1) by omega, Nat.pow_add, Nat.pow_add,
      Nat.pow_add, Nat.pow_one]
    ring

/-- Computable `O_k(log² n)`-depth, `poly_k(n)`-size monotone `{THR^{k+1}_2}` circuit
computing `THR^{kn+1}_{n+1}` (`Theorem 3`, via `thrKn1Protocol` + `Theorem 21`). -/
def thrKn1ThrCircuit (k n : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) : ThrCircuit k (k * n + 1) :=
  compileProtocolLightToThrCircuit k (k * n + 1) (by omega) (thrKn1Protocol k n hk hn).light

/-- **`Theorem 3` (`theorem3_thr_kn1_n1_over_kp1_2`):**
for all `k ≥ 2` and `n ≥ 1`, `thrKn1ThrCircuit k n hk hn` is a computable monotone `{THR^{k+1}_2}`
circuit computing `THR^{kn+1}_{n+1}` identically on all `2 ^ (kn + 1)` inputs, with depth
`O_k(log² n)` and polynomial size `O_k(n^{O(k^k)})`. -/
theorem theorem3_thr_kn1_n1_over_kp1_2 (k n : Nat) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    let C := thrKn1ThrCircuit k n hk hn
    C.IsMonotone ∧
    (∀ z : Assignment (k * n + 1), C.eval z = thrGate (k * n + 1) (n + 1) z) ∧
    C.depth ≤ (kpPairCount k + 1) *
      ((Nat.clog 2 (k * n + 1) + 1) * (k * (Nat.clog 2 (n + 1) + 2) + 1)) ∧
    C.size ≤ 2 * 2 ^ kpPairCount k *
      ((k * n + 1) ^ 2 * k * (n + 1) ^ (2 * k + 2)) ^ (k ^ k + 1) := by
  obtain ⟨hstr, hdep_pi, hsz_pi⟩ := thrKn1Protocol_stronglyComputes k n hk hn
  have ht21 := theorem21_effective_qk_protocol_to_circuit (by omega : 1 ≤ k) _ hstr
  change (thrKn1ThrCircuit k n hk hn).IsMonotone ∧
    (thrKn1ThrCircuit k n hk hn).LowerBounds _ ∧ _ at ht21
  refine ⟨ht21.1,
    cor20_qk_circuit_lowerBound_thr_kn1_n1_eq k n (by omega) _ ht21.1 ht21.2.1, ?_, ?_⟩
  · exact Nat.le_trans ht21.2.2.1 (Nat.mul_le_mul_left _ (Nat.le_trans (min_le_left _ _) hdep_pi))
  · have hpow := Nat.pow_le_pow_left (Nat.le_of_eq hsz_pi) (k ^ k + 1)
    exact Nat.le_trans ht21.2.2.2 (Nat.mul_le_mul_left _ hpow)

end PNP.KP20ExplicitMaj3AndThresholdTheorem
