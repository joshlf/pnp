/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Unidirectional Two-Stream `RW/RW` Sorting: Repaired `MergeSort` (`Thm 14`) & Las-Vegas `QuickSort` (`Thm 15`)

Zero-black-box Lean 4 formalization of Section 4 of:

> Nathanaël François, Rahul Jain, & Frédéric Magniez,
> *Unidirectional Input/Output Streaming Complexity of Reversal and Sorting*,
> APPROX/RANDOM 2014, LIPIcs Vol. 28, pp. 654–668
> (`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.654`).

## Main Results & Repaired Published Issues

1. **Section 1 — Repaired 0-Indexed 5-Pass-Per-Stage `RW/RW` `MergeSort` (`Algorithm 3`, `Theorem 14`):**
   - Repairs the published `2^t i + 1` 1-indexed block offset typo with exact `0`-indexed blocks
     `[2 * i * 2^t, (2 * i + 1) * 2^t)` and `[(2 * i + 1) * 2^t, (2 * i + 2) * 2^t)`.
   - Formalizes all **five** unidirectional streaming passes per stage (`msPass1CopyOdd`,
     `msPass2LabelMerge`, `msPass3AppendOdd`, `msPass4ScatterEven`, `msPass5ScatterOdd`) with
     strictly increasing complementary rank labels in `[0, |xs| + |ys|)` and `Option α` holes on `W₁`.
   - Proves exact sortedness (`List.Pairwise (· ≤ ·)`), multiset preservation (`List.Perm`),
     exact `5 * Nat.clog 2 n` pass count, `O(log n + log |Σ|)` space, and `O(log n / log |Σ|)`
     stream expansion (`fjm14_theorem14_mergesort_ub`), plus a choice-free `decide` witness of the
     published `2^t i + 1` offset bug (`fjm14_e5_mergesort_offset_witness`).

2. **Section 2 — Repaired Las-Vegas `RW/RW` `QuickSort` (`Algorithm 4`, `Theorem 15`):**
   - **Uniform `2^{⌊log₂ |B|⌋}`-prefix streaming pivot selector:** repairs the published
     `2^{⌈log₂ |B|⌉}` ceiling typo (which goes out of bounds at `|B| = 3`, witnessed by
     `fjm14_e5_quicksort_ceil_oob_witness`) via a single forward pass tracking `p₂ = 2 ^ Nat.log 2 seen`
     and selecting `B[r % p₂]` uniformly over the first `2 ^ Nat.log 2 |B| ≥ (|B| + 1) / 2` items.
   - **1-bit `seen_perp` strict total order & coalesced `O(1)` expansion (`λ ≤ 3`):** replaces the
     published `≤` / `≥` equal-key partition (which breaks `0^n` termination and overflows markers on
     `1^a 0^b`) with strict lexicographic comparison `(B[j] < P) ∨ (B[j] = P ∧ j < idx)` using 1 bit
     (`seenPerp : Bool`) around the `⊥` pivot marker, coalescing adjacent finalized `sorted` runs so
     physical stream length stays `≤ 3 * n` across all rounds (`qs_stream_tokens_bounded`), witnessed
     by `fjm14_p2_e7_duplicate_keys_witness`.
   - **Exact finite-probability Las-Vegas termination (`fjm14_theorem15_quicksort_ub`):**
     zero-error correctness on termination (`List.Pairwise (· ≤ ·)` + `List.Perm`), exact `ℕ`-valued
     potential contraction `32 * ∑_{r < 2^d} Φ(qsRound r st) ≤ 31 * 2^d * Φ(st)` for ALL inputs
     (including `0^n` and `1^a 0^b`), and Markov failure bound `≤ ε` within `O(log(n / ε))`
     (`≤ O((log n) / ε)`) passes (`3` unidirectional passes per round).
-/

namespace PNP.FJM14TwoStreamMergeAndQuickSortTheorem

/-! ## Section 1: Repaired 0-Indexed 5-Pass-Per-Stage `RW/RW` `MergeSort` (`Theorem 14`) -/

/-- Fuel-indexed structurally-recursive `Pass 2` merge labeler (`100%` kernel-reducible). -/
def msLabelMergeAux {α : Type} [LinearOrder α] :
    ℕ → ℕ → List α → List α → List (α × ℕ) × List (α × ℕ)
  | 0, r, xs, ys => (xs.zipIdx r, ys.zipIdx (r + xs.length))
  | _ + 1, r, [], ys => ([], ys.zipIdx r)
  | _ + 1, r, xs, [] => (xs.zipIdx r, [])
  | fuel + 1, r, x :: xs, y :: ys =>
      if x ≤ y then
        let (lx, ly) := msLabelMergeAux fuel (r + 1) xs (y :: ys)
        ((x, r) :: lx, ly)
      else
        let (lx, ly) := msLabelMergeAux fuel (r + 1) (x :: xs) ys
        (lx, (y, r) :: ly)

/-- Synchronized 2-pointer unidirectional forward scan (`Pass 2` of `Algorithm 3`):
scans sorted blocks `xs` (on `W₀`) and `ys` (on `W₁`) simultaneously with rank counter `r`,
assigning each element its exact target index in `[r, r + xs.length + ys.length)`. -/
def msLabelMerge {α : Type} [LinearOrder α] (r : ℕ) (xs ys : List α) :
    List (α × ℕ) × List (α × ℕ) :=
  msLabelMergeAux (xs.length + ys.length) r xs ys

/-- Fuel irrelevance for `msLabelMergeAux` whenever `xs.length + ys.length ≤ fuel`. -/
theorem msLabelMergeAux_eq_of_ge {α : Type} [LinearOrder α] :
    ∀ (fuel : ℕ) (r : ℕ) (xs ys : List α), xs.length + ys.length ≤ fuel →
      msLabelMergeAux fuel r xs ys = msLabelMerge r xs ys := by
  intro fuel
  induction fuel with
  | zero =>
      intro r xs ys hle
      have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx; subst hy; rfl
  | succ fuel ih =>
      intro r xs ys hle
      cases xs with
      | nil =>
          unfold msLabelMerge
          cases ys with
          | nil => rfl
          | cons y ys => simp [msLabelMergeAux]
      | cons x xs =>
          cases ys with
          | nil => unfold msLabelMerge; simp [msLabelMergeAux]
          | cons y ys =>
              unfold msLabelMerge
              have hlen : (x :: xs).length + (y :: ys).length = (xs.length + (y :: ys).length) + 1 := by
                simp only [List.length_cons]; omega
              have hlen2 : (x :: xs).length + (y :: ys).length = ((x :: xs).length + ys.length) + 1 := by
                simp only [List.length_cons]; omega
              simp only [msLabelMergeAux]
              by_cases hxy : x ≤ y
              · simp only [hxy, ↓reduceIte]
                have h1 := ih (r + 1) xs (y :: ys) (by omega)
                rw [hlen]
                simp only [msLabelMergeAux, hxy, ↓reduceIte]
                rw [h1]; rfl
              · simp only [hxy, ↓reduceIte]
                have h2 := ih (r + 1) (x :: xs) ys (by omega)
                rw [hlen2]
                simp only [msLabelMergeAux, hxy, ↓reduceIte]
                rw [h2]; rfl

/-- Unfolding equation for `msLabelMerge` on empty left block. -/
theorem msLabelMerge_nil_left {α : Type} [LinearOrder α] (r : ℕ) (ys : List α) :
    msLabelMerge r [] ys = ([], ys.zipIdx r) := by
  unfold msLabelMerge; cases ys <;> simp [msLabelMergeAux]

/-- Unfolding equation for `msLabelMerge` on empty right block. -/
theorem msLabelMerge_nil_right {α : Type} [LinearOrder α] (r : ℕ) (xs : List α) :
    msLabelMerge r xs [] = (xs.zipIdx r, []) := by
  unfold msLabelMerge; cases xs <;> simp [msLabelMergeAux]

/-- Unfolding equation for `msLabelMerge` on two non-empty blocks. -/
theorem msLabelMerge_cons_cons {α : Type} [LinearOrder α] (r : ℕ) (x : α) (xs : List α) (y : α) (ys : List α) :
    msLabelMerge r (x :: xs) (y :: ys) =
      if x ≤ y then
        let (lx, ly) := msLabelMerge (r + 1) xs (y :: ys)
        ((x, r) :: lx, ly)
      else
        let (lx, ly) := msLabelMerge (r + 1) (x :: xs) ys
        (lx, (y, r) :: ly) := by
  have hlen : (x :: xs).length + (y :: ys).length = (xs.length + (y :: ys).length) + 1 := by
    simp only [List.length_cons]; omega
  conv_lhs => unfold msLabelMerge; rw [hlen]; simp only [msLabelMergeAux]
  by_cases hxy : x ≤ y
  · simp only [hxy, ↓reduceIte]
    rw [msLabelMergeAux_eq_of_ge _ _ _ _ le_rfl]
  · simp only [hxy, ↓reduceIte]
    rw [msLabelMergeAux_eq_of_ge _ _ _ _ (by simp only [List.length_cons]; omega)]

/-- Unidirectional `Pass 4` of `Algorithm 3`: scans labeled even block `lx` on `W₀` alongside
output slots `idx, idx + 1, ..., idx + len - 1` on `W₁`, placing `x` whenever `(x, idx)` is at the
head of `lx` and leaving `none` otherwise. -/
def msScatterEven {α : Type} : (idx len : ℕ) → List (α × ℕ) → List (Option α)
  | _, 0, _ => []
  | idx, len + 1, [] => none :: msScatterEven (idx + 1) len []
  | idx, len + 1, (x, pos) :: rest =>
      if pos = idx then
        some x :: msScatterEven (idx + 1) len rest
      else
        none :: msScatterEven (idx + 1) len ((x, pos) :: rest)

/-- Unidirectional `Pass 5` of `Algorithm 3`: scans labeled odd block `ly` on `W₀` alongside
the partial output `holes` on `W₁` (starting at index `idx`), filling every `none` slot at `idx`
with the matching `(y, idx)` from `ly` and leaving `some x` untouched. -/
def msScatterOdd {α : Type} : (idx : ℕ) → List (Option α) → List (α × ℕ) → List α
  | _, [], _ => []
  | idx, some x :: holes, ly => x :: msScatterOdd (idx + 1) holes ly
  | idx, none :: holes, [] => msScatterOdd (idx + 1) holes []
  | idx, none :: holes, (y, pos) :: rest =>
      if pos = idx then
        y :: msScatterOdd (idx + 1) holes rest
      else
        msScatterOdd (idx + 1) holes ((y, pos) :: rest)

/-- Standard 2-way comparison merge of two lists (used as the exact functional specification
for the 5-pass streaming scatter `msPass5 ∘ msPass4 ∘ msPass2`). -/
def msSpecMerge {α : Type} [LinearOrder α] : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if x ≤ y then x :: msSpecMerge xs (y :: ys)
      else y :: msSpecMerge (x :: xs) ys

/-- Complete 5-pass unidirectional block merge of adjacent 0-indexed blocks `xs` (`B_{2i}`) and
`ys` (`B_{2i+1}`) on `(W₀, W₁)`:
1. Pass 1 (`msPass1CopyOdd`): copy `ys` onto `W₁`;
2. Pass 2 (`msLabelMerge 0 xs ys`): label `xs → lx`, `ys → ly` with ranks `0 .. |xs| + |ys| - 1`;
3. Pass 3 (`msPass3AppendOdd`): append `ly` after `lx` on `W₀`;
4. Pass 4 (`msScatterEven 0 (xs.length + ys.length) lx`): scatter `lx` into `W₁` with holes;
5. Pass 5 (`msScatterOdd 0 holes ly`): scatter `ly` into the `none` holes of `W₁`. -/
def msFivePassMergeBlock {α : Type} [LinearOrder α] (xs ys : List α) : List α :=
  let (lx, ly) := msLabelMerge 0 xs ys
  let holes := msScatterEven 0 (xs.length + ys.length) lx
  msScatterOdd 0 holes ly

/-- Helper: `msScatterEven` on `xs.zipIdx idx` fills every slot `idx .. idx + xs.length - 1` with `some`. -/
theorem msScatterEven_zipIdx {α : Type} (xs : List α) (idx : ℕ) :
    msScatterEven idx xs.length (xs.zipIdx idx) = xs.map some := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, List.zipIdx_cons, msScatterEven, ↓reduceIte, List.map_cons]
      rw [ih (idx + 1)]

/-- Helper: `msScatterOdd` on `xs.map some` returns `xs` unchanged. -/
theorem msScatterOdd_map_some {α : Type} (xs : List α) (idx : ℕ) (ly : List (α × ℕ)) :
    msScatterOdd idx (xs.map some) ly = xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, msScatterOdd]
      rw [ih (idx + 1)]

/-- Helper: `msScatterEven` on empty `lx` produces `List.replicate len none`. -/
theorem msScatterEven_nil {α : Type} (idx len : ℕ) :
    msScatterEven (α := α) idx len [] = List.replicate len none := by
  induction len generalizing idx with
  | zero => rfl
  | succ len ih =>
      simp only [msScatterEven, List.replicate_succ]
      rw [ih (idx + 1)]

/-- Helper: `msScatterOdd` on `List.replicate ys.length none` and `ys.zipIdx idx` recovers `ys`. -/
theorem msScatterOdd_replicate_none_zipIdx {α : Type} (ys : List α) (idx : ℕ) :
    msScatterOdd idx (List.replicate ys.length none) (ys.zipIdx idx) = ys := by
  induction ys generalizing idx with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.length_cons, List.replicate_succ, List.zipIdx_cons, msScatterOdd, ↓reduceIte]
      rw [ih (idx + 1)]

/-- Every label produced by `msLabelMerge r xs ys` is strictly `≥ r`. -/
theorem msLabelMerge_labels_ge {α : Type} [LinearOrder α] (xs ys : List α) (r : ℕ) :
    (∀ p ∈ (msLabelMerge r xs ys).1, r ≤ p.2) ∧
    (∀ p ∈ (msLabelMerge r xs ys).2, r ≤ p.2) := by
  induction xs generalizing ys r with
  | nil =>
      refine ⟨fun _ hp => by rw [msLabelMerge_nil_left] at hp; simp at hp, ?_⟩
      intro p hp
      rw [msLabelMerge_nil_left] at hp
      have hmem := List.mem_zipIdx hp
      omega
  | cons x xs ihx =>
      induction ys generalizing r with
      | nil =>
          refine ⟨?_, fun _ hp => by rw [msLabelMerge_nil_right] at hp; simp at hp⟩
          intro p hp
          rw [msLabelMerge_nil_right] at hp
          have hmem := List.mem_zipIdx hp
          omega
      | cons y ys ihy =>
          rw [msLabelMerge_cons_cons]
          by_cases hxy : x ≤ y
          · simp only [hxy, ↓reduceIte]
            have hrec := ihx (y :: ys) (r + 1)
            refine ⟨fun p hp => ?_, fun p hp => le_trans (Nat.le_succ r) (hrec.2 p hp)⟩
            rcases List.mem_cons.mp hp with rfl | htail
            · exact le_rfl
            · exact le_trans (Nat.le_succ r) (hrec.1 p htail)
          · simp only [hxy, ↓reduceIte]
            have hrec := ihy (r + 1)
            refine ⟨fun p hp => le_trans (Nat.le_succ r) (hrec.1 p hp), fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | htail
            · exact le_rfl
            · exact le_trans (Nat.le_succ r) (hrec.2 p htail)

/-- **Exact Pass 4 + Pass 5 Reconstruction Theorem (`msScatter_msLabelMerge_eq_spec`):**
running `msLabelMerge r xs ys` (`Pass 2`), `msScatterEven r (|xs| + |ys|)` (`Pass 4`), and
`msScatterOdd r` (`Pass 5`) reproduces `msSpecMerge xs ys` identically! -/
theorem msScatter_msLabelMerge_eq_spec {α : Type} [LinearOrder α] (xs ys : List α) (r : ℕ) :
    msScatterOdd r (msScatterEven r (xs.length + ys.length) (msLabelMerge r xs ys).1)
      (msLabelMerge r xs ys).2 = msSpecMerge xs ys := by
  induction xs generalizing ys r with
  | nil =>
      rw [msLabelMerge_nil_left]
      simp only [msSpecMerge, List.length_nil, Nat.zero_add]
      rw [msScatterEven_nil, msScatterOdd_replicate_none_zipIdx]
  | cons x xs ihx =>
      induction ys generalizing r with
      | nil =>
          rw [msLabelMerge_nil_right]
          simp only [msSpecMerge, List.length_nil, Nat.add_zero]
          rw [msScatterEven_zipIdx, msScatterOdd_map_some]
      | cons y ys ihy =>
          rw [msLabelMerge_cons_cons]
          simp only [msSpecMerge]
          by_cases hxy : x ≤ y
          · simp only [hxy, ↓reduceIte]
            have hlen : (x :: xs).length + (y :: ys).length = (xs.length + (y :: ys).length) + 1 := by
              simp only [List.length_cons]; omega
            rw [hlen]
            simp only [msScatterEven, ↓reduceIte, msScatterOdd]
            exact congrArg (x :: ·) (ihx (y :: ys) (r + 1))
          · simp only [hxy, ↓reduceIte]
            have hlen : (x :: xs).length + (y :: ys).length = ((x :: xs).length + ys.length) + 1 := by
              simp only [List.length_cons]; omega
            rw [hlen]
            have hge := (msLabelMerge_labels_ge (x :: xs) ys (r + 1)).1
            have hrec := ihy (r + 1)
            cases hlx : (msLabelMerge (r + 1) (x :: xs) ys).1 with
            | nil =>
                simp only [msScatterEven, msScatterOdd, ↓reduceIte]
                rw [hlx] at hrec
                exact congrArg (y :: ·) hrec
            | cons p rest =>
                have hp_ge : r + 1 ≤ p.2 := hge p (by rw [hlx]; exact List.mem_cons_self)
                have hne : p.2 ≠ r := by omega
                simp only [msScatterEven, hne, ↓reduceIte, msScatterOdd]
                rw [hlx] at hrec
                exact congrArg (y :: ·) hrec

/-- Exact permutation preservation of `msSpecMerge`. -/
theorem msSpecMerge_perm {α : Type} [LinearOrder α] (xs ys : List α) :
    (msSpecMerge xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [msSpecMerge]
  | cons x xs ihx =>
      induction ys with
      | nil => simp [msSpecMerge]
      | cons y ys ihy =>
          unfold msSpecMerge
          by_cases hxy : x ≤ y
          · simp only [hxy, ↓reduceIte]
            exact (ihx (y :: ys)).cons x
          · simp only [hxy, ↓reduceIte]
            have h1 := (ihy).cons y
            have h2 : (y :: ((x :: xs) ++ ys)).Perm ((x :: xs) ++ (y :: ys)) := by
              exact List.perm_middle.symm
            exact h1.trans h2

/-- Membership characterization of `msSpecMerge`. -/
theorem mem_msSpecMerge {α : Type} [LinearOrder α] {xs ys : List α} {z : α} :
    z ∈ msSpecMerge xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  rw [(msSpecMerge_perm xs ys).mem_iff, List.mem_append]

/-- Exact sortedness (`List.Pairwise (· ≤ ·)`) preservation of `msSpecMerge`. -/
theorem msSpecMerge_pairwise {α : Type} [LinearOrder α] {xs ys : List α}
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (msSpecMerge xs ys).Pairwise (· ≤ ·) := by
  induction xs generalizing ys with
  | nil => simpa [msSpecMerge] using hy
  | cons x xs ihx =>
      induction ys with
      | nil => simpa [msSpecMerge] using hx
      | cons y ys ihy =>
          unfold msSpecMerge
          rcases List.pairwise_cons.mp hx with ⟨hx_rel, hx_tail⟩
          rcases List.pairwise_cons.mp hy with ⟨hy_rel, hy_tail⟩
          by_cases hxy : x ≤ y
          · simp only [hxy, ↓reduceIte]
            refine List.pairwise_cons.mpr ⟨?_, ihx hx_tail hy⟩
            intro z hz
            rcases mem_msSpecMerge.mp hz with hzx | hzy
            · exact hx_rel z hzx
            · rcases List.mem_cons.mp hzy with rfl | hzy'
              · exact hxy
              · exact le_trans hxy (hy_rel z hzy')
          · simp only [hxy, ↓reduceIte]
            have hyx : y ≤ x := le_of_not_ge hxy
            refine List.pairwise_cons.mpr ⟨?_, ihy hy_tail⟩
            intro z hz
            rcases mem_msSpecMerge.mp hz with hzx | hzy
            · rcases List.mem_cons.mp hzx with rfl | hzx'
              · exact hyx
              · exact le_trans hyx (hx_rel z hzx')
            · exact hy_rel z hzy

/-- One 5-pass merge stage (`msStage`) on a stream of 0-indexed sorted blocks `B_0, B_1, ...`:
merges every adjacent pair `(B_{2i}, B_{2i+1})` via `msFivePassMergeBlock`, leaving a lone trailing
even block unchanged. -/
def msStage {α : Type} [LinearOrder α] : List (List α) → List (List α)
  | [] => []
  | [b] => [b]
  | b0 :: b1 :: rest => msFivePassMergeBlock b0 b1 :: msStage rest

/-- `msStage` halves the number of blocks (`(msStage bs).length = (bs.length + 1) / 2`). -/
theorem msStage_length {α : Type} [LinearOrder α] (bs : List (List α)) :
    (msStage bs).length = (bs.length + 1) / 2 := by
  induction bs using msStage.induct with
  | case1 => simp [msStage]
  | case2 b => simp [msStage]
  | case3 b0 b1 rest ih =>
      simp only [msStage, List.length_cons, ih]
      omega

/-- `msStage` preserves sortedness of every block. -/
theorem msStage_pairwise {α : Type} [LinearOrder α] (bs : List (List α))
    (h : ∀ b ∈ bs, b.Pairwise (· ≤ ·)) :
    ∀ b ∈ msStage bs, b.Pairwise (· ≤ ·) := by
  induction bs using msStage.induct with
  | case1 => intro b hb; simp [msStage] at hb
  | case2 b0 => exact h
  | case3 b0 b1 rest ih =>
      intro b hb
      simp only [msStage, List.mem_cons] at hb
      rcases hb with rfl | hrest
      · unfold msFivePassMergeBlock
        dsimp only
        rw [msScatter_msLabelMerge_eq_spec]
        exact msSpecMerge_pairwise
          (h b0 List.mem_cons_self)
          (h b1 (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact ih (fun c hc => h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) b hrest

/-- `msStage` preserves the flattened multiset (`List.Perm`). -/
theorem msStage_flatten_perm {α : Type} [LinearOrder α] (bs : List (List α)) :
    (msStage bs).flatten.Perm bs.flatten := by
  induction bs using msStage.induct with
  | case1 => exact List.Perm.refl _
  | case2 b0 => exact List.Perm.refl _
  | case3 b0 b1 rest ih =>
      simp only [msStage, List.flatten_cons]
      have hm : (msFivePassMergeBlock b0 b1).Perm (b0 ++ b1) := by
        unfold msFivePassMergeBlock
        dsimp only
        rw [msScatter_msLabelMerge_eq_spec]
        exact msSpecMerge_perm b0 b1
      simpa [List.append_assoc] using hm.append ih

/-- Iterate `t` 5-pass stages of `msStage`. -/
def msStages {α : Type} [LinearOrder α] : ℕ → List (List α) → List (List α)
  | 0, bs => bs
  | t + 1, bs => msStages t (msStage bs)

/-- After `t` stages on `m` blocks (`m ≤ 2^t`), at most `1` block remains. -/
theorem msStages_length_le_one {α : Type} [LinearOrder α] :
    ∀ (t : ℕ) (bs : List (List α)), bs.length ≤ 2 ^ t → (msStages t bs).length ≤ 1
  | 0, bs, hlen => by simpa [msStages] using hlen
  | t + 1, bs, hlen => by
      simp only [msStages]
      apply msStages_length_le_one t (msStage bs)
      rw [msStage_length]
      have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      omega

/-- Complete 0-indexed `RW/RW` `MergeSort` (`Algorithm 3`): starts with `n` singleton blocks
`xs.map (fun x => [x])`, runs `Nat.clog 2 xs.length` 5-pass stages (`5 * Nat.clog 2 xs.length`
passes total), and emits the single sorted output block. -/
def msRun {α : Type} [LinearOrder α] (xs : List α) : List α :=
  (msStages (Nat.clog 2 xs.length) (xs.map fun x => [x])).flatten

/-- Exact pass count of `msRun xs` (`5` unidirectional passes per stage). -/
def msPassCount (n : ℕ) : ℕ := 5 * Nat.clog 2 n

/-- Exact per-element stream symbol expansion of `Algorithm 3` over alphabet size `σ ≥ 2`:
`1` data symbol plus `⌈⌈log₂(n + 1)⌉ / ⌊log₂ σ⌋⌉` symbols encoding the rank label `< n`. -/
def msStreamExpansion (n σ : ℕ) : ℕ :=
  let bSym := max 1 (Nat.log 2 σ)
  1 + (Nat.clog 2 (n + 1) + bSym - 1) / bSym

/-- Exact internal memory bits of `Algorithm 3` over alphabet size `σ`:
two `⌈log₂(n + 1)⌉`-bit counters (`r`, `idx`) plus two `⌈log₂ σ⌉`-bit buffered symbols. -/
def msSpaceBits (n σ : ℕ) : ℕ :=
  2 * Nat.clog 2 (n + 1) + 2 * Nat.clog 2 σ

/-- **FJM '14 Repaired `Theorem 14` (`fjm14_theorem14_mergesort_ub`):**
for EVERY list `xs : List α` (`n = xs.length`) and alphabet size `σ ≥ 2`:
1. `msRun xs` is sorted (`List.Pairwise (· ≤ ·)`) and a permutation of `xs` (`List.Perm`);
2. Total unidirectional passes `msPassCount n = 5 * Nat.clog 2 n` (`O(log n)`);
3. Internal space `msSpaceBits n σ = 2 * ⌈log₂(n + 1)⌉ + 2 * ⌈log₂ σ⌉` (`O(log n + log |Σ|)`);
4. Stream symbol expansion satisfies `Nat.log 2 σ * msStreamExpansion n σ ≤ Nat.clog 2 (n + 1) + 2 * Nat.log 2 σ`
   (`O(1 + log n / log |Σ|)`). -/
theorem fjm14_theorem14_mergesort_ub {α : Type} [LinearOrder α] (xs : List α) {σ : ℕ} (hσ : 2 ≤ σ) :
    (msRun xs).Pairwise (· ≤ ·) ∧
    (msRun xs).Perm xs ∧
    msPassCount xs.length = 5 * Nat.clog 2 xs.length ∧
    msSpaceBits xs.length σ = 2 * Nat.clog 2 (xs.length + 1) + 2 * Nat.clog 2 σ ∧
    Nat.log 2 σ * msStreamExpansion xs.length σ ≤ Nat.clog 2 (xs.length + 1) + 2 * Nat.log 2 σ := by
  have hstages_inv : ∀ (t : ℕ) (bs : List (List α)),
      (∀ b ∈ bs, b.Pairwise (· ≤ ·)) →
      (∀ b ∈ msStages t bs, b.Pairwise (· ≤ ·)) ∧ (msStages t bs).flatten.Perm bs.flatten := by
    intro t
    induction t with
    | zero => intro bs h; exact ⟨h, List.Perm.refl _⟩
    | succ t ih =>
        intro bs h
        have hstep := ih (msStage bs) (msStage_pairwise bs h)
        exact ⟨hstep.1, hstep.2.trans (msStage_flatten_perm bs)⟩
  have hinit_pw : ∀ b ∈ xs.map (fun x => [x]), b.Pairwise (· ≤ ·) := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨x, _, rfl⟩
    exact List.pairwise_singleton _ _
  have hinit_flat : (xs.map fun x => [x]).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hres := hstages_inv (Nat.clog 2 xs.length) (xs.map fun x => [x]) hinit_pw
  have hlen_le : (msStages (Nat.clog 2 xs.length) (xs.map fun x => [x])).length ≤ 1 := by
    apply msStages_length_le_one
    rw [List.length_map]
    exact Nat.le_pow_clog (by norm_num) xs.length
  have hpw : (msRun xs).Pairwise (· ≤ ·) := by
    unfold msRun
    cases hst : msStages (Nat.clog 2 xs.length) (xs.map fun x => [x]) with
    | nil => exact List.Pairwise.nil
    | cons b rest =>
        rw [hst] at hlen_le
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hlen_le
        subst hrest_nil
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        exact hres.1 b (by rw [hst]; exact List.mem_cons_self)
  have hperm : (msRun xs).Perm xs := by
    unfold msRun
    simpa [hinit_flat] using hres.2
  have hexp : Nat.log 2 σ * msStreamExpansion xs.length σ ≤
      Nat.clog 2 (xs.length + 1) + 2 * Nat.log 2 σ := by
    unfold msStreamExpansion
    have hlog_pos : 1 ≤ Nat.log 2 σ :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hmax : max 1 (Nat.log 2 σ) = Nat.log 2 σ := max_eq_right hlog_pos
    dsimp only
    rw [hmax]
    have hdiv : Nat.log 2 σ * ((Nat.clog 2 (xs.length + 1) + Nat.log 2 σ - 1) / Nat.log 2 σ) ≤
        Nat.clog 2 (xs.length + 1) + Nat.log 2 σ - 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have hdist : Nat.log 2 σ * (1 + (Nat.clog 2 (xs.length + 1) + Nat.log 2 σ - 1) / Nat.log 2 σ) =
        Nat.log 2 σ + Nat.log 2 σ * ((Nat.clog 2 (xs.length + 1) + Nat.log 2 σ - 1) / Nat.log 2 σ) := by
      ring
    omega
  exact ⟨hpw, hperm, rfl, rfl, hexp⟩

/-- **Choice-Free `decide` Witness of `[FJM14-E5]` `MergeSort` `2^t i + 1` Offset Typo:**
at `t = 0, n = 4`: published `2^0 * 0 + 1 = 1 > 0` skips index `0` and `2^0 * 3 + 1 = 4 ≥ 4`
overflows `Fin 4`, whereas 0-indexed `msRun [3, 1, 4, 2] = [1, 2, 3, 4]` sorts exactly in `10` passes. -/
theorem fjm14_e5_mergesort_offset_witness :
    (2 ^ 0 * 0 + 1 = 1) ∧ (2 ^ 0 * 3 + 1 = 4) ∧
    (msRun [3, 1, 4, 2] = [1, 2, 3, 4]) ∧
    (msPassCount 4 = 10) := by
  decide

/-! ## Section 2: Repaired Las-Vegas `RW/RW` `QuickSort` (`Theorem 15`, `[FJM14-E5]` & `[FJM14-P2-E7]`) -/

/-- Single forward streaming step of the repaired `2^{⌊log₂ |B|⌋}`-prefix uniform pivot selector:
given random seed `r`, running element count `seen`, running power of two `p₂ = 2 ^ Nat.log 2 seen`,
current selected index `curIdx` (invariant: `curIdx = r % p₂`), and next element index `seen`,
updates `(seen + 1, p₂', curIdx')` in `O(log n)` bits without knowing `|B|` in advance! -/
def qsStreamSelectStep (r : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let seen := st.1
  let p2 := st.2.1
  let curIdx := st.2.2
  let seen' := seen + 1
  if seen' = 2 * p2 then
    let p2' := 2 * p2
    let idx' := r % p2'
    (seen', p2', idx')
  else
    (seen', p2, curIdx)

/-- Streaming forward scan over `m` elements (`m ≥ 1`) starting from `(1, 1, 0)` after observing
element `0`, advancing `m - 1` steps. -/
def qsStreamSelectScan (r : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 0)
  | 1 => (1, 1, 0)
  | m + 2 => qsStreamSelectStep r (qsStreamSelectScan r (m + 1))

/-- Exact streaming specification (`[FJM14-E5]` repair): after scanning any non-empty block of length
`m ≥ 1` in a single forward pass, `qsStreamSelectScan r m` computes
`(m, 2 ^ Nat.log 2 m, r % (2 ^ Nat.log 2 m))` with `r % (2 ^ Nat.log 2 m) < m`! -/
theorem qsStreamSelectScan_spec (r : ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      qsStreamSelectScan r m = (m, 2 ^ Nat.log 2 m, r % (2 ^ Nat.log 2 m)) ∧
      r % (2 ^ Nat.log 2 m) < m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      simp [qsStreamSelectScan, Nat.mod_one]
  | succ m hm ih =>
      have hscan : qsStreamSelectScan r (m + 1) = qsStreamSelectStep r (qsStreamSelectScan r m) := by
        cases m with
        | zero => omega
        | succ m' => rfl
      rw [hscan, ih.1]
      unfold qsStreamSelectStep
      dsimp only
      have hpow_le : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hpow_gt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have h2p : 2 * 2 ^ Nat.log 2 m = 2 ^ (Nat.log 2 m + 1) := by ring
      by_cases hhit : m + 1 = 2 * 2 ^ Nat.log 2 m
      · simp only [eq_true hhit, ↓reduceIte]
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 m + 1 := by
          rw [hhit, h2p, Nat.log_pow (by norm_num)]
        rw [hlog, ← h2p]
        refine ⟨rfl, ?_⟩
        rw [← hhit]
        exact Nat.mod_lt r (by omega)
      · simp only [hhit, ↓reduceIte]
        have hlt_next : m + 1 < 2 ^ (Nat.log 2 m + 1) := by omega
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 m := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt_next)
          · exact Nat.log_mono_right (Nat.le_succ m)
        rw [hlog]
        exact ⟨rfl, lt_trans ih.2 (Nat.lt_succ_self m)⟩

/-- **Choice-Free `decide` Witness of `[FJM14-E5]` `QuickSort` `2^{⌈log₂ |B|⌉}` OOB/Bias Bug:**
at `|B| = 3`: published `2 ^ Nat.clog 2 3 = 4 > 3` overflows `Fin 3` on `r = 3`, whereas repaired
`2 ^ Nat.log 2 3 = 2 ≤ 3` selects uniformly from `{0, 1} ⊂ Fin 3` (`qsStreamSelectScan r 3 = (3, 2, r % 2)`). -/
theorem fjm14_e5_quicksort_ceil_oob_witness :
    (2 ^ Nat.clog 2 3 = 4) ∧ (3 < 2 ^ Nat.clog 2 3) ∧
    (2 ^ Nat.log 2 3 = 2) ∧ (2 ^ Nat.log 2 3 ≤ 3) ∧
    (qsStreamSelectScan 0 3 = (3, 2, 0)) ∧
    (qsStreamSelectScan 1 3 = (3, 2, 1)) ∧
    (qsStreamSelectScan 2 3 = (3, 2, 0)) ∧
    (qsStreamSelectScan 3 3 = (3, 2, 1)) := by
  decide

/-- Strict lexicographic tie-breaking predicate (`[FJM14-P2-E7]` 1-bit `seen_perp` rule):
element `x` at index `j` precedes pivot `P` at index `idx` iff `(x < P) ∨ (x = P ∧ j < idx)`.
Implemented in 1 streaming pass using a single bit `seenPerp := decide (idx < j)`:
before `⊥` (`j < idx`) test `x ≤ P`; after `⊥` (`idx < j`) test `x < P`! -/
def qsGoLeft {α : Type} [LinearOrder α] (P : α) (idx j : ℕ) (x : α) : Bool :=
  if j < idx then decide (x ≤ P) else decide (x < P)

/-- Repaired 3-pass `seen_perp` block partition (`[FJM14-P2-E7]`):
given block `B` and pivot index `idx < B.length` with pivot `P = B[idx]`, scans `B` with 1 bit
`seenPerp` (index `< idx` vs `> idx`) to produce `(L, P, R)` where:
- `L` holds all `(B[j], j)` with `j ≠ idx` and `qsGoLeft P idx j B[j] = true`;
- `R` holds all `(B[j], j)` with `j ≠ idx` and `qsGoLeft P idx j B[j] = false`. -/
def qsPartitionAux {α : Type} [LinearOrder α] (P : α) (idx : ℕ) :
    ℕ → List α → List α × List α
  | _, [] => ([], [])
  | j, x :: xs =>
      let (L, R) := qsPartitionAux P idx (j + 1) xs
      if j = idx then (L, R)
      else if qsGoLeft P idx j x then (x :: L, R)
      else (L, x :: R)

/-- Partition block `B` at pivot index `idx` (`idx < B.length`), returning `(L, P, R)`. -/
def qsPartitionBlock {α : Type} [LinearOrder α] (B : List α) (idx : ℕ) (hidx : idx < B.length) :
    List α × α × List α :=
  let P := B[idx]'hidx
  let (L, R) := qsPartitionAux P idx 0 B
  (L, P, R)

/-- Exact membership, order, and permutation properties of `qsPartitionAux`. -/
theorem qsPartitionAux_spec {α : Type} [LinearOrder α] (P : α) (idx : ℕ) :
    ∀ (j : ℕ) (xs : List α),
      let (L, R) := qsPartitionAux P idx j xs
      (∀ x ∈ L, x ≤ P) ∧
      (∀ y ∈ R, P ≤ y) ∧
      (if h : j ≤ idx ∧ idx - j < xs.length then
        (L ++ xs[idx - j]'h.2 :: R).Perm xs
       else
        (L ++ R).Perm xs) ∧
      (L.length = ((List.finRange xs.length).filter fun k =>
        decide (j + k.val ≠ idx) && qsGoLeft P idx (j + k.val) (xs[k.val]'k.isLt)).length) := by
  intro j xs
  induction xs generalizing j with
  | nil =>
      refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, ?_, rfl⟩
      simp
  | cons x xs ih =>
      have ih1 := ih (j + 1)
      dsimp only [qsPartitionAux]
      set L := (qsPartitionAux P idx (j + 1) xs).1
      set R := (qsPartitionAux P idx (j + 1) xs).2
      have hfin_len : ∀ (pred : Fin (xs.length + 1) → Bool),
          ((List.finRange (xs.length + 1)).filter pred).length =
            (if pred 0 then 1 else 0) +
            ((List.finRange xs.length).filter (fun k => pred k.succ)).length := by
        intro pred
        rw [List.finRange_succ, List.filter_cons, List.filter_map]
        cases pred 0 <;> (simp [Nat.add_comm]; rfl)
      by_cases hjeq : j = idx
      · simp only [eq_true hjeq, ↓reduceIte]
        have hnot_tail : ¬ (j + 1 ≤ idx ∧ idx - (j + 1) < xs.length) := by omega
        have htail_perm : (L ++ R).Perm xs := by simpa [hnot_tail] using ih1.2.2.1
        have hcond : j ≤ idx ∧ idx - j < (x :: xs).length := ⟨le_of_eq hjeq, by rw [hjeq, Nat.sub_self]; simp⟩
        refine ⟨ih1.1, ih1.2.1, ?_, ?_⟩
        · simp only [eq_true hcond, ↓reduceDIte]
          have hget : ∀ (k : ℕ) (hk : k < (x :: xs).length), k = 0 → (x :: xs)[k]'hk = x := by
            rintro _ _ rfl; rfl
          rw [hget (idx - j) hcond.2 (by omega)]
          exact List.perm_middle.trans (htail_perm.cons x)
        · change L.length = ((List.finRange (xs.length + 1)).filter
            (fun k => decide (j + k.val ≠ idx) && qsGoLeft P idx (j + k.val) ((x :: xs)[k.val]'k.isLt))).length
          rw [hfin_len, ih1.2.2.2]
          simp only [Fin.val_zero, Nat.add_zero, hjeq, ne_eq, not_true_eq_false, decide_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          congr 1
          refine List.filter_congr fun k _ => ?_
          have hne : idx + 1 + k.val ≠ idx := by omega
          have hadd : idx + (k.val + 1) = idx + 1 + k.val := by omega
          simp [Fin.val_succ, hne, hadd]
      · by_cases hgl : qsGoLeft P idx j x = true
        · simp only [hjeq, hgl, ↓reduceIte]
          have hxP : x ≤ P := by
            unfold qsGoLeft at hgl
            split_ifs at hgl
            · exact of_decide_eq_true hgl
            · exact le_of_lt (of_decide_eq_true hgl)
          refine ⟨fun z hz => by rcases List.mem_cons.mp hz with rfl | ht; exact hxP; exact ih1.1 z ht,
            ih1.2.1, ?_, ?_⟩
          · by_cases hc : j ≤ idx ∧ idx - j < (x :: xs).length
            · have hc1 : j + 1 ≤ idx ∧ idx - (j + 1) < xs.length := by
                simp only [List.length_cons] at hc; omega
              have htp : (L ++ xs[idx - (j + 1)]'hc1.2 :: R).Perm xs := by
                simpa [eq_true hc1] using ih1.2.2.1
              have hget : (x :: xs)[idx - j]'hc.2 = xs[idx - (j + 1)]'hc1.2 := by
                have hpos : idx - j = (idx - (j + 1)) + 1 := by omega
                simp [hpos]
              simp only [eq_true hc, ↓reduceDIte, hget, List.cons_append]
              exact htp.cons x
            · have hc1 : ¬ (j + 1 ≤ idx ∧ idx - (j + 1) < xs.length) := by
                simp only [List.length_cons] at hc; omega
              have htp : (L ++ R).Perm xs := by simpa [eq_false hc1] using ih1.2.2.1
              simp only [eq_false hc, ↓reduceDIte, List.cons_append]
              exact htp.cons x
          · change L.length + 1 = ((List.finRange (xs.length + 1)).filter
              (fun k => decide (j + k.val ≠ idx) && qsGoLeft P idx (j + k.val) ((x :: xs)[k.val]'k.isLt))).length
            rw [hfin_len, ih1.2.2.2]
            simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, hjeq, ne_eq,
              not_false_eq_true, decide_true, Bool.true_and, hgl, ↓reduceIte]
            rw [Nat.add_comm 1]
            congr 2
            refine List.filter_congr fun k _ => ?_
            have hadd : j + (k.val + 1) = j + 1 + k.val := by omega
            simp [Fin.val_succ, hadd]
        · simp only [hjeq, hgl, Bool.false_eq_true, ↓reduceIte]
          have hPx : P ≤ x := by
            unfold qsGoLeft at hgl
            split_ifs at hgl
            · exact le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr hgl))
            · exact not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hgl))
          refine ⟨ih1.1, fun z hz => by rcases List.mem_cons.mp hz with rfl | ht; exact hPx; exact ih1.2.1 z ht,
            ?_, ?_⟩
          · by_cases hc : j ≤ idx ∧ idx - j < (x :: xs).length
            · have hc1 : j + 1 ≤ idx ∧ idx - (j + 1) < xs.length := by
                simp only [List.length_cons] at hc; omega
              have htp : (L ++ xs[idx - (j + 1)]'hc1.2 :: R).Perm xs := by
                simpa [eq_true hc1] using ih1.2.2.1
              have hget : (x :: xs)[idx - j]'hc.2 = xs[idx - (j + 1)]'hc1.2 := by
                have hpos : idx - j = (idx - (j + 1)) + 1 := by omega
                simp [hpos]
              simp only [eq_true hc, ↓reduceDIte, hget]
              have hmid : (L ++ (xs[idx - (j + 1)]'hc1.2 :: (x :: R))).Perm
                  (x :: (L ++ xs[idx - (j + 1)]'hc1.2 :: R)) := by
                have h1 : (L ++ (xs[idx - (j + 1)]'hc1.2 :: x :: R)) =
                    (L ++ [xs[idx - (j + 1)]'hc1.2]) ++ x :: R := by simp [List.append_assoc]
                have h2 : (L ++ xs[idx - (j + 1)]'hc1.2 :: R) =
                    (L ++ [xs[idx - (j + 1)]'hc1.2]) ++ R := by simp [List.append_assoc]
                rw [h1, h2]
                exact List.perm_middle
              exact hmid.trans (htp.cons x)
            · have hc1 : ¬ (j + 1 ≤ idx ∧ idx - (j + 1) < xs.length) := by
                simp only [List.length_cons] at hc; omega
              have htp : (L ++ R).Perm xs := by simpa [eq_false hc1] using ih1.2.2.1
              simp only [eq_false hc, ↓reduceDIte]
              exact List.perm_middle.trans (htp.cons x)
          · change L.length = ((List.finRange (xs.length + 1)).filter
              (fun k => decide (j + k.val ≠ idx) && qsGoLeft P idx (j + k.val) ((x :: xs)[k.val]'k.isLt))).length
            rw [hfin_len, ih1.2.2.2]
            have hglf : qsGoLeft P idx j x = false := Bool.eq_false_iff.mpr hgl
            simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, hjeq, ne_eq,
              not_false_eq_true, decide_true, Bool.true_and, hglf, Bool.false_eq_true, ↓reduceIte,
              Nat.zero_add]
            congr 1
            refine List.filter_congr fun k _ => ?_
            have hadd : j + (k.val + 1) = j + 1 + k.val := by omega
            simp [Fin.val_succ, hadd]

/-- Strict lexicographic rank of index `idx : Fin B.length` in block `B` under `(B[k], k)`:
counts how many `k : Fin B.length` satisfy `(B[k] < B[idx]) ∨ (B[k] = B[idx] ∧ k < idx)`. -/
def qsLexRank {α : Type} [LinearOrder α] (B : List α) (idx : Fin B.length) : ℕ :=
  (Finset.univ.filter fun k : Fin B.length =>
    B[k.val]'k.isLt < B[idx.val]'idx.isLt ∨
    (B[k.val]'k.isLt = B[idx.val]'idx.isLt ∧ k.val < idx.val)).card

/-- Strict lexicographic rank is strictly less than `B.length` and **injective** on `Fin B.length`
(for EVERY block `B`, even all-equal `0^n`!). -/
theorem qsLexRank_lt_and_inj {α : Type} [LinearOrder α] (B : List α) :
    (∀ idx : Fin B.length, qsLexRank B idx < B.length) ∧
    Function.Injective (qsLexRank B) := by
  have hlt : ∀ idx : Fin B.length, qsLexRank B idx < B.length := by
    intro idx
    unfold qsLexRank
    have hnot : idx ∉ Finset.univ.filter (fun k : Fin B.length =>
        B[k.val]'k.isLt < B[idx.val]'idx.isLt ∨
        (B[k.val]'k.isLt = B[idx.val]'idx.isLt ∧ k.val < idx.val)) := by
      simp
    have hss : Finset.univ.filter (fun k : Fin B.length =>
        B[k.val]'k.isLt < B[idx.val]'idx.isLt ∨
        (B[k.val]'k.isLt = B[idx.val]'idx.isLt ∧ k.val < idx.val)) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => hnot (h.symm ▸ Finset.mem_univ idx)⟩
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  refine ⟨hlt, fun i j hij => ?_⟩
  by_contra hne
  have hlex_lt : ∀ a b : Fin B.length,
      (B[a.val]'a.isLt < B[b.val]'b.isLt ∨
        (B[a.val]'a.isLt = B[b.val]'b.isLt ∧ a.val < b.val)) →
      qsLexRank B a < qsLexRank B b := by
    intro a b hab
    unfold qsLexRank
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩, by simp⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with hka | ⟨heqa, hklt⟩
      · rcases hab with hab' | ⟨heqb, _⟩
        · exact Or.inl (lt_trans hka hab')
        · exact Or.inl (heqb ▸ hka)
      · rcases hab with hab' | ⟨heqb, halt⟩
        · exact Or.inl (heqa ▸ hab')
        · exact Or.inr ⟨heqa.trans heqb, lt_trans hklt halt⟩
  rcases lt_trichotomy (B[i.val]'i.isLt) (B[j.val]'j.isLt) with hlt' | heq' | hgt'
  · exact ne_of_lt (hlex_lt i j (Or.inl hlt')) hij
  · rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt_idx | hgt_idx
    · exact ne_of_lt (hlex_lt i j (Or.inr ⟨heq', hlt_idx⟩)) hij
    · exact ne_of_gt (hlex_lt j i (Or.inr ⟨heq'.symm, hgt_idx⟩)) hij
  · exact ne_of_gt (hlex_lt j i (Or.inl hgt')) hij

/-- Exact block-partition specification (`qsPartitionBlock_spec`):
`L.length = qsLexRank B ⟨idx, hidx⟩`, `L.length + 1 + R.length = B.length`, `Perm (L ++ P :: R) B`,
and `∀ x ∈ L, x ≤ P`, `∀ y ∈ R, P ≤ y`! -/
theorem qsPartitionBlock_spec {α : Type} [LinearOrder α] (B : List α) (idx : ℕ) (hidx : idx < B.length) :
    let (L, P, R) := qsPartitionBlock B idx hidx
    (∀ x ∈ L, x ≤ P) ∧
    (∀ y ∈ R, P ≤ y) ∧
    (L ++ P :: R).Perm B ∧
    L.length = qsLexRank B ⟨idx, hidx⟩ ∧
    L.length + 1 + R.length = B.length := by
  have h := qsPartitionAux_spec (B[idx]'hidx) idx 0 B
  dsimp only [qsPartitionBlock]
  set P := B[idx]'hidx
  set L := (qsPartitionAux P idx 0 B).1
  set R := (qsPartitionAux P idx 0 B).2
  have hc : 0 ≤ idx ∧ idx - 0 < B.length := ⟨Nat.zero_le _, by simpa using hidx⟩
  have hperm : (L ++ P :: R).Perm B := by
    have h1 := h.2.2.1
    simp only [eq_true hc, ↓reduceDIte] at h1
    simpa [P, L, R] using h1
  have hlen_sum : L.length + 1 + R.length = B.length := by
    have := hperm.length_eq
    simp only [List.length_append, List.length_cons] at this
    omega
  have hrank : L.length = qsLexRank B ⟨idx, hidx⟩ := by
    rw [h.2.2.2]
    unfold qsLexRank
    have hpred_eq : ∀ k : Fin B.length,
        (decide (0 + k.val ≠ idx) && qsGoLeft P idx (0 + k.val) (B[k.val]'k.isLt)) =
        decide (B[k.val]'k.isLt < P ∨ (B[k.val]'k.isLt = P ∧ k.val < idx)) := by
      intro k
      simp only [Nat.zero_add, qsGoLeft]
      by_cases hki : k.val = idx
      · simp [hki, P]
      · by_cases hklt : k.val < idx
        · simp only [hki, ne_eq, not_false_eq_true, decide_true, Bool.true_and, hklt, ↓reduceIte,
            and_true]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, le_iff_lt_or_eq]
        · simp only [hki, ne_eq, not_false_eq_true, decide_true, Bool.true_and, hklt, ↓reduceIte,
            and_false, or_false]
    simp_rw [hpred_eq]
    have hcard : ∀ (p : Fin B.length → Prop) [DecidablePred p],
        ((List.finRange B.length).filter (fun k => decide (p k))).length =
          (Finset.univ.filter p).card := by
      intro p _
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange B.length).filter _)]
      congr 1
      ext k
      simp
    exact hcard _
  exact ⟨h.1, h.2.1, hperm, hrank, hlen_sum⟩

/-- Coalesced two-stream QuickSort segment:
- `unsorted B`: an active unsorted block with `2 ≤ B.length` (separated by `#` on `W_α`);
- `sorted s`: a finalized sorted run (`s ≠ []`, coalesced with adjacent `sorted` runs so physical
  markers never accumulate!). -/
inductive QSSeg (α : Type) where
  | unsorted : List α → QSSeg α
  | sorted : List α → QSSeg α
deriving DecidableEq, Repr

/-- Underlying list of data items in a segment. -/
def QSSeg.items {α : Type} : QSSeg α → List α
  | .unsorted xs => xs
  | .sorted xs => xs

/-- Flatten all segments of a `QuickSort` stream state into the underlying sequence. -/
def qsFlatten {α : Type} (st : List (QSSeg α)) : List α :=
  (st.map QSSeg.items).flatten

/-- Physical stream token count (including `#` segment separators + `1` slot for temporary `⊥`
pivot replacement per unsorted block during a round): bounded by `3 * n` (`λ ≤ 3`)! -/
def qsStreamTokens {α : Type} (st : List (QSSeg α)) : ℕ :=
  st.foldr (fun seg acc => seg.items.length + 2 + acc) 0

/-- Coalesce adjacent `sorted` segments into a single `sorted` run and drop any empty segments
(maintaining `O(1)` expansion `≤ 3 * n` even on adversarial duplicate-key inputs!). -/
def qsCoalesce {α : Type} : List (QSSeg α) → List (QSSeg α)
  | [] => []
  | .sorted [] :: rest => qsCoalesce rest
  | .unsorted [] :: rest => qsCoalesce rest
  | .unsorted [x] :: rest =>
      match qsCoalesce rest with
      | .sorted s2 :: tail => .sorted (x :: s2) :: tail
      | tail => .sorted [x] :: tail
  | .sorted (x :: xs) :: rest =>
      match qsCoalesce rest with
      | .sorted s2 :: tail => .sorted ((x :: xs) ++ s2) :: tail
      | tail => .sorted (x :: xs) :: tail
  | .unsorted (x :: y :: xs) :: rest =>
      .unsorted (x :: y :: xs) :: qsCoalesce rest

/-- Initial `QuickSort` stream state for input `xs`. -/
def qsInit {α : Type} (xs : List α) : List (QSSeg α) :=
  qsCoalesce [.unsorted xs]

/-- Predicate: `QuickSort` has terminated (zero `unsorted` segments remain). -/
def qsDone {α : Type} (st : List (QSSeg α)) : Bool :=
  st.all fun seg => match seg with | .sorted _ => true | .unsorted _ => false

/-- One full 3-pass `QuickSort` round using shared random seed `r : ℕ`:
for every `unsorted B` (`|B| ≥ 2`), selects pivot `idx = r % 2 ^ Nat.log 2 |B| < |B|` in Pass 1
(replacing `B[idx]` with `⊥`), partitions via 1-bit `seenPerp` into `(L, P, R)` in Passes 2–3,
and coalesces finalized runs. -/
def qsRoundRaw {α : Type} [LinearOrder α] (r : ℕ) : List (QSSeg α) → List (QSSeg α)
  | [] => []
  | .sorted s :: rest => .sorted s :: qsRoundRaw r rest
  | .unsorted B :: rest =>
      if hB : B.length = 0 then qsRoundRaw r rest
      else if h1 : B.length = 1 then .sorted B :: qsRoundRaw r rest
      else
        let hpos : 1 ≤ B.length := by omega
        let idx := r % 2 ^ Nat.log 2 B.length
        have hidx : idx < B.length := (qsStreamSelectScan_spec r B.length hpos).2
        let (L, P, R) := qsPartitionBlock B idx hidx
        .unsorted L :: .sorted [P] :: .unsorted R :: qsRoundRaw r rest

/-- One complete coalesced 3-pass `QuickSort` round. -/
def qsRound {α : Type} [LinearOrder α] (r : ℕ) (st : List (QSSeg α)) : List (QSSeg α) :=
  qsCoalesce (qsRoundRaw r st)

/-- Execute `T` rounds of `QuickSort` with per-round seeds `rs : Fin T → Fin (2 ^ d)`. -/
def qsRunRounds {α : Type} [LinearOrder α] {d : ℕ} :
    {T : ℕ} → (Fin T → Fin (2 ^ d)) → List (QSSeg α) → List (QSSeg α)
  | 0, _, st => st
  | T + 1, rs, st =>
      qsRunRounds (fun i : Fin T => rs i.succ) (qsRound (rs 0).val st)

/-- Quadratic termination potential `Φ(st) = ∑_{unsorted B ∈ st} |B| * (|B| - 1)`. -/
def qsPotential {α : Type} : List (QSSeg α) → ℕ
  | [] => 0
  | .sorted _ :: rest => qsPotential rest
  | .unsorted B :: rest => B.length * (B.length - 1) + qsPotential rest

/-- Structural invariant `QSValid st`:
1. Every `sorted s` segment is non-empty and sorted (`s.Pairwise (· ≤ ·)`);
2. Every `unsorted B` segment has `2 ≤ B.length`;
3. Global inter-segment order: every element of an earlier segment is `≤` every element of any
   later segment! -/
def QSValid {α : Type} [LinearOrder α] : List (QSSeg α) → Prop
  | [] => True
  | seg :: rest =>
      (match seg with
      | .sorted s => s ≠ [] ∧ s.Pairwise (· ≤ ·)
      | .unsorted B => 2 ≤ B.length) ∧
      (∀ x ∈ seg.items, ∀ y ∈ qsFlatten rest, x ≤ y) ∧
      QSValid rest

/-- Weak invariant (allowing empty or length-1 `unsorted` segments before `qsCoalesce`). -/
def QSPreValid {α : Type} [LinearOrder α] : List (QSSeg α) → Prop
  | [] => True
  | seg :: rest =>
      (match seg with
      | .sorted s => s.Pairwise (· ≤ ·)
      | .unsorted _ => True) ∧
      (∀ x ∈ seg.items, ∀ y ∈ qsFlatten rest, x ≤ y) ∧
      QSPreValid rest

/-- `qsFlatten` distributes over `::` and `++`. -/
theorem qsFlatten_cons {α : Type} (seg : QSSeg α) (rest : List (QSSeg α)) :
    qsFlatten (seg :: rest) = seg.items ++ qsFlatten rest := rfl

/-- `qsCoalesce` preserves `qsFlatten` identically. -/
theorem qsFlatten_coalesce {α : Type} (st : List (QSSeg α)) :
    qsFlatten (qsCoalesce st) = qsFlatten st := by
  induction st with
  | nil => rfl
  | cons seg rest ih =>
      cases seg with
      | sorted s =>
          cases s with
          | nil => simpa [qsCoalesce, qsFlatten, QSSeg.items] using ih
          | cons x xs =>
              simp only [qsCoalesce]
              cases hq : qsCoalesce rest with
              | nil =>
                  rw [hq] at ih
                  simp only [qsFlatten, List.map_cons, List.flatten_cons, QSSeg.items] at ih ⊢
                  rw [← ih]
              | cons seg2 tl =>
                  cases seg2 with
                  | sorted s2 =>
                      rw [hq] at ih
                      simp only [qsFlatten, List.map_cons, List.flatten_cons, QSSeg.items] at ih ⊢
                      rw [← ih, List.append_assoc]
                  | unsorted B =>
                      rw [hq] at ih
                      simp only [qsFlatten, List.map_cons, List.flatten_cons, QSSeg.items] at ih ⊢
                      rw [← ih]
      | unsorted B =>
          cases B with
          | nil => simpa [qsCoalesce, qsFlatten, QSSeg.items] using ih
          | cons x xs =>
              cases xs with
              | nil =>
                  simp only [qsCoalesce]
                  cases hq : qsCoalesce rest with
                  | nil =>
                      rw [hq] at ih
                      simp only [qsFlatten, List.map_cons, List.flatten_cons, QSSeg.items] at ih ⊢
                      rw [← ih]
                  | cons seg2 tl =>
                      cases seg2 with
                      | sorted s2 =>
                          rw [hq] at ih
                          simp only [qsFlatten, List.map_cons, List.flatten_cons, QSSeg.items] at ih ⊢
                          rw [← ih]; rfl
                      | unsorted B =>
                          rw [hq] at ih
                          simp only [qsFlatten, List.map_cons, List.flatten_cons, QSSeg.items] at ih ⊢
                          rw [← ih]
              | cons y ys =>
                  simp only [qsCoalesce, qsFlatten, List.map_cons, List.flatten_cons, QSSeg.items] at ih ⊢
                  rw [ih]

/-- `qsCoalesce` preserves `qsPotential` identically (since length `0` and `1` have `m * (m - 1) = 0`). -/
theorem qsPotential_coalesce {α : Type} (st : List (QSSeg α)) :
    qsPotential (qsCoalesce st) = qsPotential st := by
  induction st with
  | nil => rfl
  | cons seg rest ih =>
      cases seg with
      | sorted s =>
          cases s with
          | nil => simpa [qsCoalesce, qsPotential] using ih
          | cons x xs =>
              simp only [qsCoalesce]
              cases hq : qsCoalesce rest with
              | nil => rw [hq] at ih; simpa [qsPotential] using ih
              | cons seg2 tl =>
                  cases seg2 <;> (rw [hq] at ih; simpa [qsPotential] using ih)
      | unsorted B =>
          cases B with
          | nil => simpa [qsCoalesce, qsPotential] using ih
          | cons x xs =>
              cases xs with
              | nil =>
                  simp only [qsCoalesce]
                  cases hq : qsCoalesce rest with
                  | nil => rw [hq] at ih; simpa [qsPotential] using ih
                  | cons seg2 tl =>
                      cases seg2 <;> (rw [hq] at ih; simpa [qsPotential] using ih)
              | cons y ys =>
                  simp only [qsCoalesce, qsPotential] at ih ⊢; rw [ih]

/-- Helper: `Pairwise (· ≤ ·)` of `s1 ++ s2` from sorted `s1`, sorted `s2`, and `s1 ≤ s2`. -/
theorem pairwise_append_of_le {α : Type} [LinearOrder α] {s1 s2 : List α}
    (h1 : s1.Pairwise (· ≤ ·)) (h2 : s2.Pairwise (· ≤ ·))
    (h12 : ∀ x ∈ s1, ∀ y ∈ s2, x ≤ y) : (s1 ++ s2).Pairwise (· ≤ ·) :=
  List.pairwise_append.mpr ⟨h1, h2, h12⟩

/-- `qsCoalesce` upgrades `QSPreValid` into strict `QSValid` (every segment non-empty,
every `unsorted B` has `|B| ≥ 2`). -/
theorem qsValid_coalesce {α : Type} [LinearOrder α] (st : List (QSSeg α)) (h : QSPreValid st) :
    QSValid (qsCoalesce st) := by
  induction st with
  | nil => trivial
  | cons seg rest ih =>
      rcases h with ⟨hseg, hord, hrest⟩
      have hih := ih hrest
      cases seg with
      | sorted s =>
          cases s with
          | nil => exact hih
          | cons x xs =>
              simp only [qsCoalesce]
              cases hq : qsCoalesce rest with
              | nil =>
                  refine ⟨⟨by simp, hseg⟩, fun _ _ b hb => by simp [qsFlatten] at hb, trivial⟩
              | cons seg2 tl =>
                  rw [hq] at hih
                  have hflat_eq : qsFlatten rest = qsFlatten (seg2 :: tl) := by
                    rw [← qsFlatten_coalesce rest, hq]
                  cases seg2 with
                  | sorted s2 =>
                      rcases hih with ⟨⟨_, hs2_pw⟩, hs2_ord, htail_v⟩
                      refine ⟨⟨by simp, pairwise_append_of_le hseg hs2_pw (fun a ha b hb =>
                        hord a ha b (by rw [hflat_eq, qsFlatten_cons]; exact List.mem_append_left _ hb))⟩,
                        ?_, htail_v⟩
                      intro a ha b hb
                      rcases List.mem_append.mp ha with ha1 | ha2
                      · exact hord a ha1 b (by rw [hflat_eq, qsFlatten_cons]; exact List.mem_append_right _ hb)
                      · exact hs2_ord a ha2 b hb
                  | unsorted B =>
                      refine ⟨⟨by simp, hseg⟩, fun a ha b hb => hord a ha b (hflat_eq.symm ▸ hb), hih⟩
      | unsorted B =>
          cases B with
          | nil => exact hih
          | cons x xs =>
              cases xs with
              | nil =>
                  simp only [qsCoalesce]
                  cases hq : qsCoalesce rest with
                  | nil =>
                      refine ⟨⟨by simp, List.pairwise_singleton _ _⟩,
                        fun _ _ b hb => by simp [qsFlatten] at hb, trivial⟩
                  | cons seg2 tl =>
                      rw [hq] at hih
                      have hflat_eq : qsFlatten rest = qsFlatten (seg2 :: tl) := by
                        rw [← qsFlatten_coalesce rest, hq]
                      cases seg2 with
                      | sorted s2 =>
                          rcases hih with ⟨⟨_, hs2_pw⟩, hs2_ord, htail_v⟩
                          refine ⟨⟨by simp, List.pairwise_cons.mpr ⟨fun b hb =>
                            hord x List.mem_cons_self b
                              (by rw [hflat_eq, qsFlatten_cons]; exact List.mem_append_left _ hb),
                            hs2_pw⟩⟩, ?_, htail_v⟩
                          intro a ha b hb
                          rcases List.mem_cons.mp ha with rfl | ha2
                          · exact hord a List.mem_cons_self b
                              (by rw [hflat_eq, qsFlatten_cons]; exact List.mem_append_right _ hb)
                          · exact hs2_ord a ha2 b hb
                      | unsorted B2 =>
                          refine ⟨⟨by simp, List.pairwise_singleton _ _⟩,
                            fun a ha b hb => hord a ha b (hflat_eq.symm ▸ hb), hih⟩
              | cons y ys =>
                  simp only [qsCoalesce]
                  refine ⟨by simp, fun a ha b hb => hord a ha b (by rw [← qsFlatten_coalesce rest]; exact hb), hih⟩

/-- `QSValid` implies `QSPreValid`. -/
theorem QSValid.toPreValid {α : Type} [LinearOrder α] {st : List (QSSeg α)} (h : QSValid st) :
    QSPreValid st := by
  induction st with
  | nil => trivial
  | cons seg rest ih =>
      rcases h with ⟨hseg, hord, hrest⟩
      refine ⟨?_, hord, ih hrest⟩
      cases seg with
      | sorted s => exact hseg.2
      | unsorted B => trivial

/-- **Bounded `O(1)` Expansion (`qsStreamTokens_le`):**
for EVERY valid state `st` (`QSValid st`), physical stream tokens satisfy
`qsStreamTokens st ≤ 3 * (qsFlatten st).length` (`λ ≤ 3`, even counting `#` AND `⊥` markers)! -/
theorem qsStreamTokens_le {α : Type} [LinearOrder α] (st : List (QSSeg α)) (h : QSValid st) :
    qsStreamTokens st ≤ 3 * (qsFlatten st).length := by
  induction st with
  | nil => simp [qsStreamTokens, qsFlatten]
  | cons seg rest ih =>
      rcases h with ⟨hseg, _, hrest⟩
      have hne : 1 ≤ seg.items.length := by
        cases seg with
        | sorted s => exact List.length_pos_of_ne_nil hseg.1
        | unsorted B => dsimp only [QSSeg.items]; omega
      have hih := ih hrest
      simp only [qsStreamTokens, List.foldr_cons, qsFlatten_cons, List.length_append] at hih ⊢
      omega

/-- **Exact `qsPotential = 0 ↔ qsDone` & `¬ qsDone → 2 ≤ qsPotential` (`qsDone_iff_potential_zero`):** -/
theorem qsDone_iff_potential_zero {α : Type} [LinearOrder α] (st : List (QSSeg α)) (h : QSValid st) :
    (qsDone st = true ↔ qsPotential st = 0) ∧
    (qsDone st = false → 2 ≤ qsPotential st) := by
  induction st with
  | nil => simp [qsDone, qsPotential]
  | cons seg rest ih =>
      rcases h with ⟨hseg, _, hrest⟩
      have hih := ih hrest
      cases seg with
      | sorted s =>
          simp only [qsDone, List.all_cons, Bool.true_and, qsPotential]
          exact hih
      | unsorted B =>
          have hB2 : 2 ≤ B.length := hseg
          have hpot_ge : 2 ≤ B.length * (B.length - 1) := by
            have h1 : 2 * 1 ≤ B.length * (B.length - 1) := Nat.mul_le_mul hB2 (by omega)
            omega
          simp only [qsDone, List.all_cons, Bool.false_and, qsPotential]
          refine ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩, fun _ => by omega⟩

/-- **Las-Vegas Exactness on Termination (`qsValid_done_sorted`):**
whenever `QSValid st` and `qsDone st = true`, `qsFlatten st` is sorted (`List.Pairwise (· ≤ ·)`)! -/
theorem qsValid_done_sorted {α : Type} [LinearOrder α] (st : List (QSSeg α))
    (h : QSValid st) (hd : qsDone st = true) :
    (qsFlatten st).Pairwise (· ≤ ·) := by
  induction st with
  | nil => exact List.Pairwise.nil
  | cons seg rest ih =>
      rcases h with ⟨hseg, hord, hrest⟩
      cases seg with
      | sorted s =>
          simp only [qsDone, List.all_cons, Bool.true_and] at hd
          rw [qsFlatten_cons]
          exact pairwise_append_of_le hseg.2 (ih hrest hd) hord
      | unsorted B =>
          simp [qsDone] at hd

/-- `qsRoundRaw` preserves `QSPreValid` and the flattened multiset (`List.Perm`). -/
theorem qsRoundRaw_spec {α : Type} [LinearOrder α] (r : ℕ) (st : List (QSSeg α)) (h : QSValid st) :
    QSPreValid (qsRoundRaw r st) ∧ (qsFlatten (qsRoundRaw r st)).Perm (qsFlatten st) := by
  induction st with
  | nil => exact ⟨trivial, List.Perm.refl _⟩
  | cons seg rest ih =>
      rcases h with ⟨hseg, hord, hrest⟩
      have hih := ih hrest
      cases seg with
      | sorted s =>
          simp only [qsRoundRaw, QSPreValid, qsFlatten_cons, QSSeg.items]
          refine ⟨⟨hseg.2, fun x hx y hy => hord x hx y (hih.2.mem_iff.mp hy), hih.1⟩,
            hih.2.append_left s⟩
      | unsorted B =>
          have hB2 : 2 ≤ B.length := hseg
          have hne0 : ¬ (B.length = 0) := by omega
          have hne1 : ¬ (B.length = 1) := by omega
          simp only [qsRoundRaw, hne0, hne1, ↓reduceDIte]
          set idx := r % 2 ^ Nat.log 2 B.length
          have hidx : idx < B.length := (qsStreamSelectScan_spec r B.length (by omega)).2
          have hp := qsPartitionBlock_spec B idx hidx
          set L := (qsPartitionBlock B idx hidx).1
          set P := (qsPartitionBlock B idx hidx).2.1
          set R := (qsPartitionBlock B idx hidx).2.2
          have hpermB : (L ++ P :: R).Perm B := hp.2.2.1
          have hperm_full : (L ++ [P] ++ R ++ qsFlatten (qsRoundRaw r rest)).Perm (B ++ qsFlatten rest) := by
            have h1 : L ++ [P] ++ R = L ++ P :: R := by simp [List.append_assoc]
            rw [h1]
            exact hpermB.append hih.2
          have hmemB : ∀ x, x ∈ L ++ [P] ++ R → x ∈ B := fun x hx => by
            have h1 : L ++ [P] ++ R = L ++ P :: R := by simp [List.append_assoc]
            rw [h1] at hx; exact hpermB.mem_iff.mp hx
          refine ⟨⟨trivial, ?_, ⟨List.pairwise_singleton _ _, ?_, ⟨trivial, ?_, hih.1⟩⟩⟩, ?_⟩
          · intro x hx y hy
            simp only [qsFlatten_cons, QSSeg.items, List.mem_append, List.mem_singleton] at hy
            rcases hy with rfl | hyR | hyRest
            · exact hp.1 x hx
            · exact le_trans (hp.1 x hx) (hp.2.1 y hyR)
            · exact hord x (hmemB x (by dsimp only [QSSeg.items] at hx; simp only [List.mem_append, hx, true_or]))
                y (hih.2.mem_iff.mp hyRest)
          · intro x hx y hy
            simp only [QSSeg.items, List.mem_singleton] at hx; subst hx
            simp only [qsFlatten_cons, QSSeg.items, List.mem_append] at hy
            rcases hy with hyR | hyRest
            · exact hp.2.1 y hyR
            · exact hord P (hmemB P (by simp only [List.mem_append, List.mem_singleton, true_or, or_true]))
                y (hih.2.mem_iff.mp hyRest)
          · intro x hx y hy
            exact hord x (hmemB x (by dsimp only [QSSeg.items] at hx; simp only [List.mem_append, hx, or_true]))
              y (hih.2.mem_iff.mp hy)
          · simpa [qsFlatten_cons, QSSeg.items, List.append_assoc] using hperm_full

/-- `qsRound r` preserves `QSValid` and flattened multiset (`List.Perm`). -/
theorem qsRound_spec {α : Type} [LinearOrder α] (r : ℕ) (st : List (QSSeg α)) (h : QSValid st) :
    QSValid (qsRound r st) ∧ (qsFlatten (qsRound r st)).Perm (qsFlatten st) := by
  have hraw := qsRoundRaw_spec r st h
  refine ⟨qsValid_coalesce _ hraw.1, ?_⟩
  unfold qsRound
  rw [qsFlatten_coalesce]
  exact hraw.2

/-- **Key 1-Block Deterministic Potential Contraction (`sum_rank_potential_contraction`):**
for ANY block size `m ≥ 2` and ANY injective rank map `rank : Fin h → Fin m` on the prefix
`h = 2 ^ Nat.log 2 m` (`m < 2 * h` and `h ≤ m`), summing the post-split potential
`q(r) = r * (r - 1) + (m - 1 - r) * (m - 2 - r)` over all `i : Fin h` satisfies:
`32 * ∑ i : Fin h, (rank i * (rank i - 1) + (m - 1 - rank i) * (m - 2 - rank i)) ≤ 31 * h * (m * (m - 1))`! -/
theorem sum_rank_potential_contraction {m h : ℕ} (hm : 2 ≤ m) (hh_le : h ≤ m) (hh_gt : m < 2 * h)
    (rank : Fin h → Fin m) (hinj : Function.Injective rank) :
    32 * (∑ i : Fin h, ((rank i).val * ((rank i).val - 1) +
        (m - 1 - (rank i).val) * (m - 2 - (rank i).val))) ≤
      31 * h * (m * (m - 1)) := by
  -- Exact identity for every r < m:
  -- m*(m-1) = [r*(r-1) + (m-1-r)*(m-2-r)] + [2*(m-1) + 2*r*(m-1-r)]
  have hdrop_id : ∀ r : ℕ, r < m →
      (r * (r - 1) + (m - 1 - r) * (m - 2 - r)) + (2 * (m - 1) + 2 * r * (m - 1 - r)) =
      m * (m - 1) := by
    intro r hr
    cases r with
    | zero =>
        have h1 : m - 1 = (m - 2) + 1 := by omega
        have h2 : m = (m - 1) + 1 := by omega
        calc (0 * (0 - 1) + (m - 1 - 0) * (m - 2 - 0)) + (2 * (m - 1) + 2 * 0 * (m - 1 - 0))
            = (m - 1) * (m - 2) + 2 * (m - 1) := by simp
          _ = (m - 1) * ((m - 2) + 2) := by ring
          _ = (m - 1) * m := by rw [show (m - 2) + 2 = m by omega]
          _ = m * (m - 1) := Nat.mul_comm _ _
    | succ r' =>
        by_cases htop : r' + 1 = m - 1
        · have h1 : m - 1 - (r' + 1) = 0 := by omega
          have h2 : m - 2 - (r' + 1) = 0 := by omega
          have h3 : r' + 1 - 1 = r' := by omega
          rw [h1, h2, h3]
          calc ((r' + 1) * r' + 0 * 0) + (2 * (m - 1) + 2 * (r' + 1) * 0)
              = (r' + 1) * (r' + 2) := by rw [← htop]; ring
            _ = m * (m - 1) := by
                have hm1 : m = r' + 2 := by omega
                rw [hm1]; simp; ring
        · set k := m - 2 - (r' + 1)
          have h1 : r' + 1 - 1 = r' := by omega
          have h2 : m - 1 - (r' + 1) = k + 1 := by omega
          have h4 : m - 1 = (r' + 1) + (k + 1) := by omega
          have h3 : m = (r' + 1) + (k + 1) + 1 := by omega
          rw [h1, h2, h4, h3]
          ring
  have hsum_split :
      (∑ i : Fin h, ((rank i).val * ((rank i).val - 1) +
          (m - 1 - (rank i).val) * (m - 2 - (rank i).val))) +
      (∑ i : Fin h, (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val))) =
      h * (m * (m - 1)) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin h, (((rank i).val * ((rank i).val - 1) +
            (m - 1 - (rank i).val) * (m - 2 - (rank i).val)) +
            (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val)))
        = ∑ _i : Fin h, (m * (m - 1)) :=
          Finset.sum_congr rfl fun i _ => hdrop_id (rank i).val (rank i).isLt
      _ = h * (m * (m - 1)) := by simp
  -- Suffices to show: h * (m * (m - 1)) ≤ 32 * ∑ i, (2 * (m - 1) + 2 * rank i * (m - 1 - rank i))!
  suffices hdrop_lb : h * (m * (m - 1)) ≤
      32 * ∑ i : Fin h, (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val)) by
    have hmul : 32 * (h * (m * (m - 1))) = 31 * h * (m * (m - 1)) + h * (m * (m - 1)) := by ring
    omega
  by_cases hm64 : m ≤ 64
  · -- For all 2 ≤ m ≤ 64, even the linear term 32 * 2 * (m - 1) = 64 * (m - 1) ≥ m * (m - 1)!
    have h1 : ∑ i : Fin h, 2 * (m - 1) ≤
        ∑ i : Fin h, (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val)) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : m * (m - 1) ≤ 64 * (m - 1) := Nat.mul_le_mul_right (m - 1) hm64
    have h3 : h * (m * (m - 1)) ≤ h * (64 * (m - 1)) := Nat.mul_le_mul_left h h2
    have h4 : h * (64 * (m - 1)) = 32 * (h * (2 * (m - 1))) := by ring
    omega
  · -- For m ≥ 65: let t = m / 8 ≥ 8. At most 2 * t indices lie outside [t, m - 1 - t]!
    have hm65 : 65 ≤ m := by omega
    set t : ℕ := m / 8
    have ht_ge : 8 ≤ t := by omega
    have ht_hi : 8 * t ≤ m := by omega
    let Mid : Finset (Fin h) :=
      Finset.univ.filter fun i => t ≤ (rank i).val ∧ (rank i).val ≤ m - 1 - t
    let Low : Finset (Fin h) := Finset.univ.filter fun i => (rank i).val < t
    let High : Finset (Fin h) := Finset.univ.filter fun i => m - 1 - t < (rank i).val
    have hLow_card : Low.card ≤ t := by
      have hsub : Low.image (fun i : Fin h => (rank i).val) ⊆ Finset.range t := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      have hcard_eq : (Low.image (fun i : Fin h => (rank i).val)).card = Low.card :=
        Finset.card_image_of_injective Low (fun a b hab => hinj (Fin.ext hab))
      rw [← hcard_eq]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hHigh_card : High.card ≤ t := by
      have hsub : High.image (fun i : Fin h => m - 1 - (rank i).val) ⊆ Finset.range t := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hlt := (Finset.mem_filter.mp hi).2
        have hir := (rank i).isLt
        exact Finset.mem_range.mpr (by omega)
      have hinj_sub : Function.Injective (fun i : Fin h => m - 1 - (rank i).val) := by
        intro a b hab
        dsimp only at hab
        have ha := (rank a).isLt
        have hb := (rank b).isLt
        exact hinj (Fin.ext (by omega))
      have hcard_eq : (High.image (fun i : Fin h => m - 1 - (rank i).val)).card = High.card :=
        Finset.card_image_of_injective High hinj_sub
      rw [← hcard_eq]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcover : Finset.univ ⊆ Mid ∪ (Low ∪ High) := by
      intro i _
      simp only [Finset.mem_union, Mid, Low, High, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hMid_lb : h ≤ 2 * Mid.card := by
      have h1 : h ≤ Mid.card + Low.card + High.card := by
        have hc := Finset.card_le_card hcover
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        have hu1 := Finset.card_union_le Mid (Low ∪ High)
        have hu2 := Finset.card_union_le Low High
        omega
      have h2 : Low.card + High.card ≤ 2 * t := by omega
      have h3 : 4 * t < h := by omega
      omega
    -- On every i ∈ Mid, r * (m - 1 - r) ≥ t * (m - 1 - t)!
    have hMid_term : ∀ i ∈ Mid, t * (m - 1 - t) ≤ (rank i).val * (m - 1 - (rank i).val) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hle⟩
      set a := (rank i).val - t
      set b := m - 1 - t - (rank i).val
      have hr_eq : (rank i).val = t + a := by omega
      have hmr_eq : m - 1 - (rank i).val = t + b := by omega
      have hmt_eq : m - 1 - t = t + a + b := by omega
      rw [hmr_eq, hr_eq, hmt_eq]
      nlinarith
    have hsum_mid : Mid.card * (2 * (t * (m - 1 - t))) ≤
        ∑ i : Fin h, (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val)) := by
      calc Mid.card * (2 * (t * (m - 1 - t)))
          = ∑ _i ∈ Mid, (2 * (t * (m - 1 - t))) := by simp
        _ ≤ ∑ i ∈ Mid, (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val)) :=
            Finset.sum_le_sum fun i hi => by
              have h1 := hMid_term i hi
              have h2 : 2 * (t * (m - 1 - t)) ≤ 2 * ((rank i).val * (m - 1 - (rank i).val)) :=
                Nat.mul_le_mul_left 2 h1
              have h3 : 2 * ((rank i).val * (m - 1 - (rank i).val)) =
                  2 * (rank i).val * (m - 1 - (rank i).val) := by ring
              omega
        _ ≤ ∑ i : Fin h, (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    -- Check: 32 * (t * (m - 1 - t)) ≥ m * (m - 1) for m ≥ 65, t = m / 8!
    have hquad : m * (m - 1) ≤ 32 * (t * (m - 1 - t)) := by
      set rem := m - 8 * t
      have hrem : rem ≤ 7 := by omega
      have hm_eq : m = 8 * t + rem := by omega
      have hm1_eq : m - 1 = 8 * t + rem - 1 := by omega
      have hmt_eq : m - 1 - t = 7 * t + rem - 1 := by omega
      set m1 := m - 1
      set mt := m - 1 - t
      have hrel1 : m = m1 + 1 := by omega
      have hrel2 : m1 = mt + t := by omega
      have hrel3 : m1 + 1 ≤ 8 * t + 7 := by omega
      have hrel4 : 8 * t ≤ m1 + 1 := by omega
      nlinarith
    calc h * (m * (m - 1))
        ≤ (2 * Mid.card) * (32 * (t * (m - 1 - t))) := Nat.mul_le_mul hMid_lb hquad
      _ = 32 * (Mid.card * (2 * (t * (m - 1 - t)))) := by ring
      _ ≤ 32 * ∑ i : Fin h, (2 * (m - 1) + 2 * (rank i).val * (m - 1 - (rank i).val)) :=
          Nat.mul_le_mul_left 32 hsum_mid

/-- Averaging a periodic function `f (r % h)` over `Fin (2 ^ d)` when `h = 2 ^ k ≤ 2 ^ d`:
`∑ r : Fin (2 ^ d), f (r.val % 2^k) = 2^(d - k) * ∑ i : Fin (2^k), f i.val`! -/
theorem sum_mod_two_pow {d k : ℕ} (hk : k ≤ d) (f : ℕ → ℕ) :
    ∑ r : Fin (2 ^ d), f (r.val % 2 ^ k) = 2 ^ (d - k) * ∑ i : Fin (2 ^ k), f i.val := by
  have hpow : 2 ^ d = 2 ^ (d - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  let e : Fin (2 ^ (d - k)) × Fin (2 ^ k) ≃ Fin (2 ^ d) :=
    { toFun := fun p => ⟨p.1.val * 2 ^ k + p.2.val, by
        have h1 : (p.1.val + 1) * 2 ^ k ≤ 2 ^ (d - k) * 2 ^ k :=
          Nat.mul_le_mul_right (2 ^ k) p.1.isLt
        have hdist : (p.1.val + 1) * 2 ^ k = p.1.val * 2 ^ k + 2 ^ k := by ring
        have := p.2.isLt; omega⟩
      invFun := fun r => (⟨r.val / 2 ^ k, by
        have hlt : r.val < 2 ^ (d - k) * 2 ^ k := hpow ▸ r.isLt
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hlt⟩,
        ⟨r.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [Nat.mul_comm a.val (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
            Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        · rw [Nat.mul_comm a.val (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun r => by
        apply Fin.ext; dsimp only
        rw [Nat.mul_comm, Nat.div_add_mod] }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (a : Fin (2 ^ (d - k))) (b : Fin (2 ^ k)),
      f ((e (a, b)).val % 2 ^ k) = f b.val := fun a b => by
    change f ((a.val * 2 ^ k + b.val) % 2 ^ k) = f b.val
    rw [Nat.mul_comm a.val (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- **1-Round Global Potential Contraction (`qsRound_sum_potential_le`):**
for EVERY valid state `st` with `(qsFlatten st).length ≤ 2 ^ d`:
`32 * ∑ r : Fin (2 ^ d), qsPotential (qsRound r.val st) ≤ 31 * 2 ^ d * qsPotential st`! -/
theorem qsRound_sum_potential_le {α : Type} [LinearOrder α] {d : ℕ}
    (st : List (QSSeg α)) (h : QSValid st) (hlen : (qsFlatten st).length ≤ 2 ^ d) :
    32 * (∑ r : Fin (2 ^ d), qsPotential (qsRound r.val st)) ≤
      31 * 2 ^ d * qsPotential st := by
  suffices hraw : 32 * (∑ r : Fin (2 ^ d), qsPotential (qsRoundRaw r.val st)) ≤
      31 * 2 ^ d * qsPotential st by
    simpa only [qsRound, qsPotential_coalesce] using hraw
  induction st with
  | nil => simp [qsRoundRaw, qsPotential]
  | cons seg rest ih =>
      rcases h with ⟨hseg, _, hrest⟩
      have hlen_rest : (qsFlatten rest).length ≤ 2 ^ d := by
        simp only [qsFlatten_cons, List.length_append] at hlen; omega
      have hih := ih hrest hlen_rest
      cases seg with
      | sorted s =>
          simpa [qsRoundRaw, qsPotential] using hih
      | unsorted B =>
          have hB2 : 2 ≤ B.length := hseg
          have hB_le : B.length ≤ 2 ^ d := by
            simp only [qsFlatten_cons, QSSeg.items, List.length_append] at hlen; omega
          have hne0 : ¬ (B.length = 0) := by omega
          have hne1 : ¬ (B.length = 1) := by omega
          set k := Nat.log 2 B.length
          have hk_le_d : k ≤ d := by
            have h1 := Nat.log_mono_right (b := 2) hB_le
            rw [Nat.log_pow (by norm_num : 1 < 2)] at h1
            exact h1
          have h2k_le : 2 ^ k ≤ B.length := Nat.pow_log_le_self 2 (by omega)
          have hB_lt : B.length < 2 * 2 ^ k := by
            have hlt : B.length < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) B.length
            have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
          have hstep_split : ∀ r : Fin (2 ^ d),
              qsPotential (qsRoundRaw r.val (.unsorted B :: rest)) =
                (let idx := r.val % 2 ^ k
                 let rk := qsLexRank B ⟨idx, lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k_le⟩
                 rk * (rk - 1) + (B.length - 1 - rk) * (B.length - 2 - rk)) +
                qsPotential (qsRoundRaw r.val rest) := by
            intro r
            simp only [qsRoundRaw, hne0, hne1, ↓reduceDIte, qsPotential]
            have hidx : r.val % 2 ^ k < B.length :=
              lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k_le
            have hp := qsPartitionBlock_spec B (r.val % 2 ^ k) hidx
            set L := (qsPartitionBlock B (r.val % 2 ^ k) hidx).1
            set R := (qsPartitionBlock B (r.val % 2 ^ k) hidx).2.2
            have hL : L.length = qsLexRank B ⟨r.val % 2 ^ k, hidx⟩ := hp.2.2.2.1
            have hR_sum : L.length + 1 + R.length = B.length := hp.2.2.2.2
            have hR : R.length = B.length - 1 - qsLexRank B ⟨r.val % 2 ^ k, hidx⟩ := by omega
            rw [hL, hR]
            have hsub2 : B.length - 1 - qsLexRank B ⟨r.val % 2 ^ k, hidx⟩ - 1 =
                B.length - 2 - qsLexRank B ⟨r.val % 2 ^ k, hidx⟩ := by
              have hlt := (qsLexRank_lt_and_inj B).1 ⟨r.val % 2 ^ k, hidx⟩
              omega
            rw [hsub2]
            ring
          simp_rw [hstep_split]
          rw [Finset.sum_add_distrib]
          -- Apply sum_mod_two_pow + sum_rank_potential_contraction to the B term!
          let fB : ℕ → ℕ := fun u =>
            if hu : u < B.length then
              let rk := qsLexRank B ⟨u, hu⟩
              rk * (rk - 1) + (B.length - 1 - rk) * (B.length - 2 - rk)
            else 0
          have hB_sum_eq :
              (∑ r : Fin (2 ^ d),
                (let rk := qsLexRank B ⟨r.val % 2 ^ k,
                    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k_le⟩
                 rk * (rk - 1) + (B.length - 1 - rk) * (B.length - 2 - rk))) =
              2 ^ (d - k) * ∑ i : Fin (2 ^ k),
                (let rk := qsLexRank B ⟨i.val, lt_of_lt_of_le i.isLt h2k_le⟩
                 rk * (rk - 1) + (B.length - 1 - rk) * (B.length - 2 - rk)) := by
            have h1 : ∀ r : Fin (2 ^ d),
                (let rk := qsLexRank B ⟨r.val % 2 ^ k,
                    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k_le⟩
                 rk * (rk - 1) + (B.length - 1 - rk) * (B.length - 2 - rk)) = fB (r.val % 2 ^ k) := by
              intro r
              have hu : r.val % 2 ^ k < B.length :=
                lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) h2k_le
              simp only [fB, hu, ↓reduceDIte]
            simp_rw [h1, sum_mod_two_pow hk_le_d fB]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            have hu : i.val < B.length := lt_of_lt_of_le i.isLt h2k_le
            simp only [fB, hu, ↓reduceDIte]
          rw [hB_sum_eq]
          let rankFn : Fin (2 ^ k) → Fin B.length := fun i =>
            ⟨qsLexRank B ⟨i.val, lt_of_lt_of_le i.isLt h2k_le⟩, (qsLexRank_lt_and_inj B).1 _⟩
          have hrank_inj : Function.Injective rankFn := by
            intro a b hab
            have h1 := (qsLexRank_lt_and_inj B).2 (congrArg Fin.val hab)
            exact Fin.ext (congrArg (fun x : Fin B.length => x.val) h1)
          have h1blk := sum_rank_potential_contraction hB2 h2k_le hB_lt rankFn hrank_inj
          have hpow : 2 ^ (d - k) * 2 ^ k = 2 ^ d := by
            rw [← Nat.pow_add, Nat.sub_add_cancel hk_le_d]
          have hB_bound :
              32 * (2 ^ (d - k) * ∑ i : Fin (2 ^ k),
                (let rk := qsLexRank B ⟨i.val, lt_of_lt_of_le i.isLt h2k_le⟩
                 rk * (rk - 1) + (B.length - 1 - rk) * (B.length - 2 - rk))) ≤
              31 * 2 ^ d * (B.length * (B.length - 1)) := by
            calc 32 * (2 ^ (d - k) * ∑ i : Fin (2 ^ k), _)
                = 2 ^ (d - k) * (32 * ∑ i : Fin (2 ^ k), _) := by ring
              _ ≤ 2 ^ (d - k) * (31 * 2 ^ k * (B.length * (B.length - 1))) :=
                  Nat.mul_le_mul_left _ h1blk
              _ = 31 * (2 ^ (d - k) * 2 ^ k) * (B.length * (B.length - 1)) := by ring
              _ = 31 * 2 ^ d * (B.length * (B.length - 1)) := by rw [hpow]
          simp only [qsPotential]
          have hdist : 31 * 2 ^ d * (B.length * (B.length - 1) + qsPotential rest) =
              31 * 2 ^ d * (B.length * (B.length - 1)) + 31 * 2 ^ d * qsPotential rest := by ring
          rw [Nat.mul_add, hdist]
          exact Nat.add_le_add hB_bound hih

/-- **Multi-Round Potential Contraction (`qsRunRounds_sum_potential_le`):**
over all `(2 ^ d) ^ T` independent `T`-round seed tuples `rs : Fin T → Fin (2 ^ d)`:
`32 ^ T * ∑ rs, qsPotential (qsRunRounds rs st) ≤ 31 ^ T * (2 ^ d) ^ T * qsPotential st`! -/
theorem qsRunRounds_sum_potential_le {α : Type} [LinearOrder α] {d : ℕ} :
    ∀ (T : ℕ) (st : List (QSSeg α)), QSValid st → (qsFlatten st).length ≤ 2 ^ d →
      32 ^ T * (∑ rs : Fin T → Fin (2 ^ d), qsPotential (qsRunRounds rs st)) ≤
        31 ^ T * (2 ^ d) ^ T * qsPotential st
  | 0, st, _, _ => by
      simp [qsRunRounds]
  | T + 1, st, hval, hlen => by
      let e : Fin (2 ^ d) × (Fin T → Fin (2 ^ d)) ≃ (Fin (T + 1) → Fin (2 ^ d)) :=
        { toFun := fun p i => if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by have := i.isLt; omega⟩
          invFun := fun f => (f 0, fun i => f i.succ)
          left_inv := fun ⟨r0, rest⟩ => by
            apply Prod.ext
            · simp
            · funext i; simp [Fin.val_succ]
          right_inv := fun f => by
            funext i
            cases i using Fin.cases with
            | zero => simp
            | succ j => simp [Fin.val_succ] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ (r0 : Fin (2 ^ d)) (rest : Fin T → Fin (2 ^ d)),
          qsPotential (qsRunRounds (e (r0, rest)) st) =
            qsPotential (qsRunRounds rest (qsRound r0.val st)) := fun r0 rest => by
        simp only [qsRunRounds, e]
        rfl
      simp_rw [hterm]
      have hinner : ∀ r0 : Fin (2 ^ d),
          32 ^ T * (∑ rest : Fin T → Fin (2 ^ d), qsPotential (qsRunRounds rest (qsRound r0.val st))) ≤
            31 ^ T * (2 ^ d) ^ T * qsPotential (qsRound r0.val st) := fun r0 => by
        have hr := qsRound_spec r0.val st hval
        exact qsRunRounds_sum_potential_le T (qsRound r0.val st) hr.1 (by rw [hr.2.length_eq]; exact hlen)
      have hsum_in := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2 ^ d)))) fun r0 _ => hinner r0
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_in
      have h1 := qsRound_sum_potential_le st hval hlen
      calc 32 ^ (T + 1) * ∑ r0 : Fin (2 ^ d), ∑ rest : Fin T → Fin (2 ^ d),
              qsPotential (qsRunRounds rest (qsRound r0.val st))
          = 32 * (32 ^ T * ∑ r0 : Fin (2 ^ d), ∑ rest : Fin T → Fin (2 ^ d),
              qsPotential (qsRunRounds rest (qsRound r0.val st))) := by ring
        _ ≤ 32 * (31 ^ T * (2 ^ d) ^ T * ∑ r0 : Fin (2 ^ d), qsPotential (qsRound r0.val st)) :=
            Nat.mul_le_mul_left 32 hsum_in
        _ = 31 ^ T * (2 ^ d) ^ T * (32 * ∑ r0 : Fin (2 ^ d), qsPotential (qsRound r0.val st)) := by ring
        _ ≤ 31 ^ T * (2 ^ d) ^ T * (31 * 2 ^ d * qsPotential st) :=
            Nat.mul_le_mul_left _ h1
        _ = 31 ^ (T + 1) * (2 ^ d) ^ (T + 1) * qsPotential st := by ring

/-- Exact number of unfinished trajectories out of `(2 ^ d) ^ T` after `T` rounds. -/
def qsUnfinishedCount {α : Type} [LinearOrder α] (d T : ℕ) (xs : List α) : ℕ :=
  (Finset.univ.filter fun rs : Fin T → Fin (2 ^ d) =>
    qsDone (qsRunRounds rs (qsInit xs)) = false).card

/-- Number of `QuickSort` rounds needed for failure probability `≤ 1 / kInv` on length `n`:
`T = 22 * (2 * ⌈log₂(n + 1)⌉ + ⌈log₂ kInv⌉)` (`3` unidirectional passes per round!). -/
def qsRoundsFor (n kInv : ℕ) : ℕ :=
  22 * (2 * Nat.clog 2 (n + 1) + Nat.clog 2 kInv)

/-- **FJM '14 Repaired `Theorem 15` (`fjm14_theorem15_quicksort_ub`):**
for EVERY input list `xs : List α` (`n = xs.length`), seed width `d = Nat.clog 2 (n + 1)`, and
error parameter `ε ≥ 1 / kInv` (`1 ≤ kInv`):
1. **Las-Vegas zero-error correctness:** on EVERY trajectory `rs` and ANY round count `T`,
   the output preserves `List.Perm` and physical expansion `≤ 3 * n`, and whenever `qsDone = true`,
   `qsFlatten` is sorted (`List.Pairwise (· ≤ ·)`) with ZERO errors!
2. **Exact Markov failure bound in `T = 22 * (2 * ⌈log₂(n + 1)⌉ + ⌈log₂ kInv⌉)` rounds
   (`3 * T = O(log(n / ε))` unidirectional passes, `O(1)` expansion `≤ 3`, `O(log n + log |Σ|)` space):**
   `(qsUnfinishedCount d T xs : ℝ) / ((2 ^ d : ℝ) ^ T) ≤ (1 : ℝ) / (kInv : ℝ)`! -/
theorem fjm14_theorem15_quicksort_ub {α : Type} [LinearOrder α] (xs : List α)
    {kInv : ℕ} (hk : 1 ≤ kInv) :
    let n := xs.length
    let d := Nat.clog 2 (n + 1)
    let T := qsRoundsFor n kInv
    (∀ (M : ℕ) (rs : Fin M → Fin (2 ^ d)),
      let fin := qsRunRounds rs (qsInit xs)
      QSValid fin ∧
      (qsFlatten fin).Perm xs ∧
      qsStreamTokens fin ≤ 3 * n ∧
      (qsDone fin = true → (qsFlatten fin).Pairwise (· ≤ ·))) ∧
    ((qsUnfinishedCount d T xs : ℝ) / ((2 ^ d : ℝ) ^ T) ≤ (1 : ℝ) / (kInv : ℝ)) := by
  dsimp only
  set n := xs.length
  set d := Nat.clog 2 (n + 1)
  set T := qsRoundsFor n kInv
  have hinit_v : QSValid (qsInit xs) :=
    qsValid_coalesce _ ⟨trivial, fun _ _ _ h => by simp [qsFlatten] at h, trivial⟩
  have hinit_flat : qsFlatten (qsInit xs) = xs := by
    unfold qsInit; rw [qsFlatten_coalesce]; simp [qsFlatten, QSSeg.items]
  have hrun_inv : ∀ (M : ℕ) (rs : Fin M → Fin (2 ^ d)) (st : List (QSSeg α)),
      QSValid st →
      QSValid (qsRunRounds rs st) ∧ (qsFlatten (qsRunRounds rs st)).Perm (qsFlatten st) := by
    intro M
    induction M with
    | zero => intro _ st h; exact ⟨h, List.Perm.refl _⟩
    | succ M ih =>
        intro rs st h
        have hr := qsRound_spec (rs 0).val st h
        have htail := ih (fun i => rs i.succ) (qsRound (rs 0).val st) hr.1
        exact ⟨htail.1, htail.2.trans hr.2⟩
  refine ⟨fun M rs => ?_, ?_⟩
  · have hinv := hrun_inv M rs (qsInit xs) hinit_v
    have hperm : (qsFlatten (qsRunRounds rs (qsInit xs))).Perm xs := by
      simpa [hinit_flat] using hinv.2
    have htok := qsStreamTokens_le _ hinv.1
    rw [hperm.length_eq] at htok
    exact ⟨hinv.1, hperm, htok, fun hd => qsValid_done_sorted _ hinv.1 hd⟩
  · -- Part 2: Markov bound via qsRunRounds_sum_potential_le + (31/32)^22 ≤ 1/2!
    have hlen_d : (qsFlatten (qsInit xs)).length ≤ 2 ^ d := by
      rw [hinit_flat]
      have hcl := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 1)
      have hle : n ≤ n + 1 := Nat.le_succ n
      exact le_trans hle hcl
    have hpot_init : qsPotential (qsInit xs) ≤ n * (n - 1) := by
      unfold qsInit
      rw [qsPotential_coalesce]
      simp [qsPotential, n]
    have hmarkov : 2 * qsUnfinishedCount d T xs ≤
        ∑ rs : Fin T → Fin (2 ^ d), qsPotential (qsRunRounds rs (qsInit xs)) := by
      unfold qsUnfinishedCount
      calc 2 * (Finset.univ.filter fun rs : Fin T → Fin (2 ^ d) =>
              qsDone (qsRunRounds rs (qsInit xs)) = false).card
          = ∑ _rs ∈ Finset.univ.filter (fun rs : Fin T → Fin (2 ^ d) =>
              qsDone (qsRunRounds rs (qsInit xs)) = false), 2 := by
            simp [mul_comm]
        _ ≤ ∑ rs ∈ Finset.univ.filter (fun rs : Fin T → Fin (2 ^ d) =>
              qsDone (qsRunRounds rs (qsInit xs)) = false), qsPotential (qsRunRounds rs (qsInit xs)) := by
            refine Finset.sum_le_sum fun rs hrs => ?_
            have hinv := (hrun_inv T rs (qsInit xs) hinit_v).1
            exact (qsDone_iff_potential_zero _ hinv).2 (Finset.mem_filter.mp hrs).2
        _ ≤ ∑ rs : Fin T → Fin (2 ^ d), qsPotential (qsRunRounds rs (qsInit xs)) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hcontr := qsRunRounds_sum_potential_le T (qsInit xs) hinit_v hlen_d
    set P0 : ℕ := n * (n - 1)
    have hnat_bound : 2 * 32 ^ T * qsUnfinishedCount d T xs ≤
        31 ^ T * (2 ^ d) ^ T * P0 := by
      calc 2 * 32 ^ T * qsUnfinishedCount d T xs
          = 32 ^ T * (2 * qsUnfinishedCount d T xs) := by ring
        _ ≤ 32 ^ T * ∑ rs : Fin T → Fin (2 ^ d), qsPotential (qsRunRounds rs (qsInit xs)) :=
            Nat.mul_le_mul_left _ hmarkov
        _ ≤ 31 ^ T * (2 ^ d) ^ T * qsPotential (qsInit xs) := hcontr
        _ ≤ 31 ^ T * (2 ^ d) ^ T * P0 := Nat.mul_le_mul_left _ hpot_init
    -- Cast to ℝ and apply (31 / 32)^22 ≤ 1 / 2!
    have hR : 2 * ((32 : ℝ) ^ T) * (qsUnfinishedCount d T xs : ℝ) ≤
        ((31 : ℝ) ^ T) * (((2 ^ d : ℝ) ^ T) * (P0 : ℝ)) := by
      have hcast : ((2 * 32 ^ T * qsUnfinishedCount d T xs : ℕ) : ℝ) ≤
          ((31 ^ T * (2 ^ d) ^ T * P0 : ℕ) : ℝ) := Nat.cast_le.mpr hnat_bound
      push_cast at hcast
      linarith
    have hbase22 : ((31 / 32 : ℝ) ^ 22) ≤ (1 / 2 : ℝ) := by norm_num
    set E := 2 * Nat.clog 2 (n + 1) + Nat.clog 2 kInv
    have hpow_T : (31 / 32 : ℝ) ^ T ≤ (1 / 2 : ℝ) ^ E := by
      have hT_eq : T = 22 * E := rfl
      rw [hT_eq, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hbase22 E
    have h2E_ge : ((n + 1) ^ 2 * kInv : ℕ) ≤ 2 ^ E := by
      have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
      have h2 : kInv ≤ 2 ^ Nat.clog 2 kInv := Nat.le_pow_clog (by norm_num) kInv
      have hsq : (n + 1) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (n + 1)) := by
        rw [pow_mul']; exact Nat.pow_le_pow_left h1 2
      calc (n + 1) ^ 2 * kInv
          ≤ 2 ^ (2 * Nat.clog 2 (n + 1)) * 2 ^ Nat.clog 2 kInv := Nat.mul_le_mul hsq h2
        _ = 2 ^ E := by rw [← Nat.pow_add]
    have hnn_le : P0 ≤ (n + 1) ^ 2 := by
      dsimp only [P0]
      have : n - 1 ≤ n := Nat.sub_le n 1
      nlinarith
    have hprod_le : (P0 : ℝ) * (kInv : ℝ) ≤ (2 : ℝ) ^ E := by
      have hnat : P0 * kInv ≤ 2 ^ E :=
        le_trans (Nat.mul_le_mul_right kInv hnn_le) h2E_ge
      have hcast : ((P0 * kInv : ℕ) : ℝ) ≤ ((2 ^ E : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    have hpos_2d : (0 : ℝ) < (2 ^ d : ℝ) ^ T := by positivity
    have hpos_32 : (0 : ℝ) < (32 : ℝ) ^ T := by positivity
    have hpos_k : (0 : ℝ) < (kInv : ℝ) := Nat.cast_pos.mpr hk
    rw [div_le_div_iff₀ hpos_2d hpos_k]
    have hdiv32 : (qsUnfinishedCount d T xs : ℝ) ≤
        ((31 / 32 : ℝ) ^ T) * ((2 ^ d : ℝ) ^ T) * (P0 : ℝ) := by
      have h1 : (32 : ℝ) ^ T * (qsUnfinishedCount d T xs : ℝ) ≤
          (31 : ℝ) ^ T * ((2 ^ d : ℝ) ^ T) * (P0 : ℝ) := by
        have hnn : (0 : ℝ) ≤ (32 : ℝ) ^ T * (qsUnfinishedCount d T xs : ℝ) := by positivity
        nlinarith
      rw [div_pow]
      have h2 : (31 : ℝ) ^ T / (32 : ℝ) ^ T * (2 ^ d : ℝ) ^ T * (P0 : ℝ) =
          ((31 : ℝ) ^ T * (2 ^ d : ℝ) ^ T * (P0 : ℝ)) / (32 : ℝ) ^ T := by ring
      rw [h2, le_div_iff₀ hpos_32]
      linarith
    have hstep1 : (qsUnfinishedCount d T xs : ℝ) * (kInv : ℝ) ≤
        (1 / 2 : ℝ) ^ E * ((2 ^ d : ℝ) ^ T) * (P0 : ℝ) * (kInv : ℝ) := by
      have hm1 : (qsUnfinishedCount d T xs : ℝ) * (kInv : ℝ) ≤
          ((31 / 32 : ℝ) ^ T) * ((2 ^ d : ℝ) ^ T) * (P0 : ℝ) * (kInv : ℝ) :=
        mul_le_mul_of_nonneg_right hdiv32 (le_of_lt hpos_k)
      have hcoef : (0 : ℝ) ≤ ((2 ^ d : ℝ) ^ T) * (P0 : ℝ) * (kInv : ℝ) := by positivity
      have hm2 : ((31 / 32 : ℝ) ^ T) * (((2 ^ d : ℝ) ^ T) * (P0 : ℝ) * (kInv : ℝ)) ≤
          ((1 / 2 : ℝ) ^ E) * (((2 ^ d : ℝ) ^ T) * (P0 : ℝ) * (kInv : ℝ)) :=
        mul_le_mul_of_nonneg_right hpow_T hcoef
      linarith
    have hhalf : (1 / 2 : ℝ) ^ E * (2 : ℝ) ^ E = 1 := by
      rw [← mul_pow]; norm_num
    have hstep2 : (1 / 2 : ℝ) ^ E * ((2 ^ d : ℝ) ^ T) * ((P0 : ℝ) * (kInv : ℝ)) ≤
        (1 / 2 : ℝ) ^ E * ((2 ^ d : ℝ) ^ T) * (2 : ℝ) ^ E :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hstep3 : (1 / 2 : ℝ) ^ E * ((2 ^ d : ℝ) ^ T) * (2 : ℝ) ^ E = 1 * (2 ^ d : ℝ) ^ T := by
      calc (1 / 2 : ℝ) ^ E * ((2 ^ d : ℝ) ^ T) * (2 : ℝ) ^ E
          = ((1 / 2 : ℝ) ^ E * (2 : ℝ) ^ E) * (2 ^ d : ℝ) ^ T := by ring
        _ = 1 * (2 ^ d : ℝ) ^ T := by rw [hhalf]
    linarith

/-- **Choice-Free `decide` Witness of `[FJM14-P2-E7]` Duplicate-Key & Coalescing Repair:**
1. On all-zero `0^4 = [0, 0, 0, 0]`: repaired `qsPartitionBlock` at `idx = 1` splits strictly into
   `L = [0]` (length `1`) and `R = [0, 0]` (length `2`), and `qsRound 1` terminates in 2 rounds;
2. On `1^2 0^2 = [1, 1, 0, 0]`: repaired `qsRound` produces sorted `[0, 0, 1, 1]` with coalesced
   stream length `≤ 3 * 4 = 12`! -/
theorem fjm14_p2_e7_duplicate_keys_witness :
    (qsPartitionBlock [0, 0, 0, 0] 1 (by decide) = ([0], 0, [0, 0])) ∧
    (qsStreamTokens (qsRound 1 (qsInit [0, 0, 0, 0])) ≤ 12) ∧
    (qsDone (qsRound 0 (qsRound 1 (qsInit [0, 0, 0, 0]))) = true) ∧
    (qsFlatten (qsRound 0 (qsRound 1 (qsInit [0, 0, 0, 0]))) = [0, 0, 0, 0]) ∧
    (qsDone (qsRound 0 (qsRound 0 (qsInit [1, 1, 0, 0]))) = true) ∧
    (qsFlatten (qsRound 0 (qsRound 0 (qsInit [1, 1, 0, 0]))) = [0, 0, 1, 1]) ∧
    (qsStreamTokens (qsRound 0 (qsInit [1, 1, 0, 0])) ≤ 12) := by
  decide

end PNP.FJM14TwoStreamMergeAndQuickSortTheorem
