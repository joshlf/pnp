/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/
import PNP.FregeTreeAndDepthCore
import PNP.SpiraFormulaBalancing
import PNP.ParisWilkieAC0FregeCore
import PNP.AC0FregePHPLowerBound
import PNP.ExtendedFregeTFNPWitnessing

/-!
# Bonet–Buss (1994) Logarithmic-Depth (`NC¹`) Frege `≡_p` Unrestricted Frege & `PHP_n` Bridge

This module completes the `TreeFrege ≡_p DAGFrege ≡_p NC¹-Frege` equivalence chain built on
`PNP.FregeTreeAndDepthCore` and `PNP.SpiraFormulaBalancing`, and bridges it to the unconditional
`AC⁰`-Frege `PHP_n` lower bounds in `PNP.AC0FregePHPLowerBound`.

## Main Results

1. **Dyadic Heavy-Path `O(log S)`-Depth Compiler & Bonet–Buss `NC¹`-Frege Simulation (`Section 1`):**
   - `dyadicBal`, `bDepth_dyadicBal_le` (`≤ 10 * Nat.log2 φ.bSize`), `bSize_dyadicBal_le`,
   - Log-depth connective homomorphisms `dagDyadicBal_{neg,and,or,imp}`,
   - `dagToLogDepthDyadic` compiling any unrestricted `DAGFregeProof φ` to `O(log S)`-depth,
   - `logDepth_dyadicBal_iff_spiraBalance`, `logDepthFrege_proves_balance_ax`,
     `logDepthFrege_proves_balance_imp`,
   - **`logDepthFrege_p_simulates_frege`**: every unrestricted `DAGFregeProof φ` compiles into
     polynomial-size `O(log S)`-depth DAG and tree-like Frege proofs of `spiraBalance φ` (and of
     `φ` itself when `φ` is shallow).
2. **Balanced CNF Encoding, Sound `CNFProofSystem`s, & Sharp `AC⁰`/`NC¹`-Frege Bridge (`Section 2`):**
   - `balOr`, `cnfToBalBForm`, `dagFregeCNFSystem`, `treeFregeCNFSystem`, `logDepthFregeCNFSystem`,
   - `php_frege_compiles_to_nc1_frege`,
   - **`frege_tree_dag_logdepth_grand_synthesis`** uniting Krajíček Theorem 4.4.8, Spira / Bonet–Buss
     balancing, `NC¹`-Frege simulation, and `AC0FregePHPLowerBound`.
-/

namespace PNP.FregeTreeAndLogDepth

open PNP.FregeTreeAndDepth
open PNP.SpiraFormulaBalancing
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregePHPKEval
open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: Dyadic Heavy-Path Balancing & `O(log S)`-Depth `NC¹`-Frege Simulation -/

/-- Dyadic rank `Nat.log2 φ.bSize` of a `BForm`. -/
def bRank (φ : BForm) : Nat := Nat.log2 φ.bSize

/-- Lower bound: `2 ^ bRank φ ≤ φ.bSize`. -/
theorem two_pow_bRank_le (φ : BForm) : 2 ^ bRank φ ≤ φ.bSize :=
  Nat.log2_self_le (by have := φ.bSize_pos; omega)

/-- Upper bound: `φ.bSize < 2 ^ (bRank φ + 1)`. -/
theorem bSize_lt_two_pow_bRank_succ (φ : BForm) : φ.bSize < 2 ^ (bRank φ + 1) :=
  Nat.lt_log2_self

/-- One step along the heavy spine of a formula of rank `k`. -/
inductive HeavyStep where
  | neg
  | andL (r : BForm)
  | andR (l : BForm)
  | orL (r : BForm)
  | orR (l : BForm)
  | impL (r : BForm)
  | impR (l : BForm)
  deriving DecidableEq, Repr

/-- Apply a `HeavyStep` wrapper to a heavy child formula. -/
def HeavyStep.apply : HeavyStep → BForm → BForm
  | .neg, x => .neg x
  | .andL r, x => .and x r
  | .andR l, x => .and l x
  | .orL r, x => .or x r
  | .orR l, x => .or l x
  | .impL r, x => .imp x r
  | .impR l, x => .imp l x

/-- Side formula size of a `HeavyStep` (`0` for `.neg`). -/
def HeavyStep.sideSize : HeavyStep → Nat
  | .neg => 0
  | .andL r | .orL r | .impL r => r.bSize
  | .andR l | .orR l | .impR l => l.bSize

/-- Unary Boolean transfer pair `(f(⊤), f(⊥))` of a `HeavyStep` using balanced side formula `bal`. -/
def HeavyStep.toPair (bal : BForm → BForm) : HeavyStep → BForm × BForm
  | .neg => (.bot, .top)
  | .andL r => (bal r, .bot)
  | .andR l => (bal l, .bot)
  | .orL r => (.top, bal r)
  | .orR l => (.top, bal l)
  | .impL r => (bal r, .top)
  | .impR l => (.top, .neg (bal l))

/-- Apply a transfer pair `(t, f)` to a formula `x`: `iteForm x t f`. -/
def pairApply (p : BForm × BForm) (x : BForm) : BForm :=
  iteForm x p.1 p.2

/-- Compose two transfer pairs: `pairApply (pairComp p₁ p₂) x` equals `pairApply p₁ (pairApply p₂ x)`. -/
def pairComp (p₁ p₂ : BForm × BForm) : BForm × BForm :=
  (iteForm p₂.1 p₁.1 p₁.2, iteForm p₂.2 p₁.1 p₁.2)

/-- Apply an optional transfer pair (`none` acts as identity). -/
def optApply : Option (BForm × BForm) → BForm → BForm
  | none, x => x
  | some p, x => pairApply p x

/-- Monoid composition on optional transfer pairs. -/
def optComp : Option (BForm × BForm) → Option (BForm × BForm) → Option (BForm × BForm)
  | none, y => y
  | x, none => x
  | some p₁, some p₂ => some (pairComp p₁ p₂)

/-- Static dyadic trie fold over coordinate-tagged transfer pairs `(hi, lo, pair)`. -/
def balChain : Nat → Nat → List (Nat × Nat × BForm × BForm) → Option (BForm × BForm)
  | 0, _, _ => none
  | b + 1, base, ps =>
      let mid := base + 2 ^ b
      let upper := ps.filter fun x => decide (mid ≤ x.2.1)
      let cross := ps.find? fun x => decide (x.2.1 < mid ∧ mid ≤ x.1)
      let lower := ps.filter fun x => decide (x.1 < mid)
      optComp (balChain b mid upper) (optComp (cross.map fun x => x.2.2) (balChain b base lower))

/-- Decompose a formula along its unique heavy spine of rank `k` (`2 ^ k ≤ child.bSize`). -/
def heavyDecomp (k : Nat) : BForm → List (Nat × Nat × HeavyStep) × BForm
  | .var n => ([], .var n)
  | .bot => ([], .bot)
  | .top => ([], .top)
  | .neg a =>
      if 2 ^ k ≤ a.bSize then
        let (st, spineLeaf) := heavyDecomp k a
        ((a.bSize + 1 - 2 ^ k, a.bSize - 2 ^ k, .neg) :: st, spineLeaf)
      else ([], .neg a)
  | .and a b =>
      if 2 ^ k ≤ a.bSize then
        let (st, spineLeaf) := heavyDecomp k a
        ((a.bSize + b.bSize + 1 - 2 ^ k, a.bSize - 2 ^ k, .andL b) :: st, spineLeaf)
      else if 2 ^ k ≤ b.bSize then
        let (st, spineLeaf) := heavyDecomp k b
        ((a.bSize + b.bSize + 1 - 2 ^ k, b.bSize - 2 ^ k, .andR a) :: st, spineLeaf)
      else ([], .and a b)
  | .or a b =>
      if 2 ^ k ≤ a.bSize then
        let (st, spineLeaf) := heavyDecomp k a
        ((a.bSize + b.bSize + 1 - 2 ^ k, a.bSize - 2 ^ k, .orL b) :: st, spineLeaf)
      else if 2 ^ k ≤ b.bSize then
        let (st, spineLeaf) := heavyDecomp k b
        ((a.bSize + b.bSize + 1 - 2 ^ k, b.bSize - 2 ^ k, .orR a) :: st, spineLeaf)
      else ([], .or a b)
  | .imp a b =>
      if 2 ^ k ≤ a.bSize then
        let (st, spineLeaf) := heavyDecomp k a
        ((a.bSize + b.bSize + 1 - 2 ^ k, a.bSize - 2 ^ k, .impL b) :: st, spineLeaf)
      else if 2 ^ k ≤ b.bSize then
        let (st, spineLeaf) := heavyDecomp k b
        ((a.bSize + b.bSize + 1 - 2 ^ k, b.bSize - 2 ^ k, .impR a) :: st, spineLeaf)
      else ([], .imp a b)

/-- Balance the bottom node of a rank-`k` heavy spine using `bal` on its `< 2^k` children. -/
def balBottom (bal : BForm → BForm) : BForm → BForm
  | .var n => .var n
  | .bot => .bot
  | .top => .top
  | .neg a => .neg (bal a)
  | .and a b => .and (bal a) (bal b)
  | .or a b => .or (bal a) (bal b)
  | .imp a b => .imp (bal a) (bal b)

/-- **Dyadic-Coordinate Heavy-Path Formula Balancer (`dyadicBalAux`):**
Defined by structural recursion on rank `k : Nat`, ensuring exact `O(log |φ|)` depth,
`O(|φ| ^ 5)` size, and `O(log |φ|)`-depth Frege homomorphism proofs for every connective. -/
def dyadicBalAux : Nat → BForm → BForm
  | 0, φ => φ
  | k + 1, φ =>
      if φ.bSize < 2 ^ (k + 1) then
        dyadicBalAux k φ
      else
        let (st, spineLeaf) := heavyDecomp (k + 1) φ
        let ps := st.map fun x => (x.1, x.2.1, x.2.2.toPair (dyadicBalAux k))
        optApply (balChain (k + 1) 0 ps) (balBottom (dyadicBalAux k) spineLeaf)

/-- Canonical dyadic balanced form `dyadicBal φ := dyadicBalAux (bRank φ) φ`. -/
def dyadicBal (φ : BForm) : BForm :=
  dyadicBalAux (bRank φ) φ

/-- Rank invariance: `dyadicBalAux k φ = dyadicBal φ` whenever `φ.bSize < 2 ^ (k + 1)`. -/
theorem dyadicBalAux_eq_dyadicBal : ∀ (k : Nat) (φ : BForm),
    φ.bSize < 2 ^ (k + 1) → dyadicBalAux k φ = dyadicBal φ
  | 0, φ, h => by
      have hr : bRank φ = 0 := by
        dsimp only [bRank]
        have hpos := φ.bSize_pos
        have : φ.bSize = 1 := by omega
        rw [this]; rfl
      dsimp only [dyadicBal]; rw [hr]
  | k + 1, φ, h => by
      by_cases hlt : φ.bSize < 2 ^ (k + 1)
      · dsimp only [dyadicBalAux]
        simp only [hlt, ↓reduceIte]
        exact dyadicBalAux_eq_dyadicBal k φ hlt
      · have hr : bRank φ = k + 1 := by
          dsimp only [bRank]
          have hge : 2 ^ (k + 1) ≤ φ.bSize := by omega
          have h1 : k + 1 ≤ Nat.log2 φ.bSize := (Nat.le_log2 (by omega)).mpr hge
          have h2 : Nat.log2 φ.bSize < k + 2 := by
            by_contra hcontra
            have hle : k + 2 ≤ Nat.log2 φ.bSize := by omega
            have hp1 : 2 ^ (k + 2) ≤ 2 ^ Nat.log2 φ.bSize := Nat.pow_le_pow_right (by omega) hle
            have hp2 : 2 ^ Nat.log2 φ.bSize ≤ φ.bSize := Nat.log2_self_le (by omega)
            have hlt2 : φ.bSize < 2 ^ (k + 2) := h
            omega
          omega
        dsimp only [dyadicBal]; rw [hr]

/-- Atomic formulas (`bSize = 1`) are fixed points of `dyadicBal`. -/
private theorem dyadicBal_of_bSize_one {φ : BForm} (h : φ.bSize = 1) : dyadicBal φ = φ := by
  rw [← dyadicBalAux_eq_dyadicBal 0 φ (by omega)]; rfl

/-- Structural invariants of `heavyDecomp k φ` when `2 ^ k ≤ φ.bSize < 2 ^ (k + 1)`. -/
private theorem heavyDecomp_invariants (k : Nat) (φ : BForm)
    (hlo : 2 ^ k ≤ φ.bSize) (hhi : φ.bSize < 2 ^ (k + 1)) :
    let (st, spineLeaf) := heavyDecomp k φ
    (∀ x ∈ st, x.2.1 < x.1 ∧ x.1 ≤ φ.bSize - 2 ^ k ∧ x.2.2.sideSize ≤ x.1 - x.2.1 - 1) ∧
    (∀ i, (hi : i + 1 < st.length) → (st[i + 1]).1 ≤ (st[i]'(by omega)).2.1) ∧
    (match spineLeaf with
     | .var _ | .bot | .top => True
     | .neg a => a.bSize < 2 ^ k
     | .and a b | .or a b | .imp a b => a.bSize < 2 ^ k ∧ b.bSize < 2 ^ k) := by
  induction φ with
  | var _ | bot | top =>
      dsimp only [heavyDecomp]
      exact ⟨(fun _ h => by cases h), (fun _ hi => by simp at hi), trivial⟩
  | neg a iha =>
      dsimp only [heavyDecomp]
      by_cases ha : 2 ^ k ≤ a.bSize
      · simp only [ha, ↓reduceIte]
        have hsz : a.bSize < 2 ^ (k + 1) := by dsimp only [BForm.bSize] at hhi; omega
        obtain ⟨hmem, hdesc, hbot⟩ := iha ha hsz
        refine ⟨?_, ?_, hbot⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · dsimp only [HeavyStep.sideSize, BForm.bSize]; omega
          · obtain ⟨a1, a2, a3⟩ := hmem x hrest
            dsimp only [BForm.bSize]; omega
        · intro i hi
          cases i with
          | zero =>
              have h0 : (heavyDecomp k a).1[0]'(by simp at hi; omega) ∈ (heavyDecomp k a).1 :=
                List.getElem_mem (by simp at hi; omega)
              have := (hmem _ h0).2.1
              simpa using this
          | succ j =>
              exact hdesc j (by simp at hi; omega)
      · simp only [ha, ↓reduceIte]
        exact ⟨(fun _ h => by cases h), (fun _ hi => by simp at hi), by omega⟩
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
      dsimp only [heavyDecomp]
      by_cases ha : 2 ^ k ≤ a.bSize
      · simp only [ha, ↓reduceIte]
        have hsz : a.bSize < 2 ^ (k + 1) := by dsimp only [BForm.bSize] at hhi; omega
        obtain ⟨hmem, hdesc, hbot⟩ := iha ha hsz
        refine ⟨?_, ?_, hbot⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · dsimp only [HeavyStep.sideSize, BForm.bSize]; omega
          · obtain ⟨a1, a2, a3⟩ := hmem x hrest
            dsimp only [BForm.bSize]; omega
        · intro i hi
          cases i with
          | zero =>
              have h0 : (heavyDecomp k a).1[0]'(by simp at hi; omega) ∈ (heavyDecomp k a).1 :=
                List.getElem_mem (by simp at hi; omega)
              have := (hmem _ h0).2.1
              simpa using this
          | succ j => exact hdesc j (by simp at hi; omega)
      · simp only [ha, ↓reduceIte]
        by_cases hb : 2 ^ k ≤ b.bSize
        · simp only [hb, ↓reduceIte]
          have hsz : b.bSize < 2 ^ (k + 1) := by dsimp only [BForm.bSize] at hhi; omega
          obtain ⟨hmem, hdesc, hbot⟩ := ihb hb hsz
          refine ⟨?_, ?_, hbot⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · dsimp only [HeavyStep.sideSize, BForm.bSize]; omega
            · obtain ⟨a1, a2, a3⟩ := hmem x hrest
              dsimp only [BForm.bSize]; omega
          · intro i hi
            cases i with
            | zero =>
                have h0 : (heavyDecomp k b).1[0]'(by simp at hi; omega) ∈ (heavyDecomp k b).1 :=
                  List.getElem_mem (by simp at hi; omega)
                have := (hmem _ h0).2.1
                simpa using this
            | succ j => exact hdesc j (by simp at hi; omega)
        · simp only [hb, ↓reduceIte]
          exact ⟨(fun _ h => by cases h), (fun _ hi => by simp at hi), ⟨by omega, by omega⟩⟩

/-- Depth and size bounds for `pairComp`. -/
private theorem pairComp_bounds (p₁ p₂ : BForm × BForm) :
    max (pairComp p₁ p₂).1.bDepth (pairComp p₁ p₂).2.bDepth ≤
      max (max p₂.1.bDepth p₂.2.bDepth + 3) (max p₁.1.bDepth p₁.2.bDepth + 2) ∧
    max ((pairComp p₁ p₂).1.bSize + 2) ((pairComp p₁ p₂).2.bSize + 2) ≤
      2 * max (p₁.1.bSize + 2) (p₁.2.bSize + 2) + 2 * max (p₂.1.bSize + 2) (p₂.2.bSize + 2) := by
  dsimp only [pairComp]
  constructor
  · have d1 : (iteForm p₂.1 p₁.1 p₁.2).bDepth ≤ max (p₂.1.bDepth + 3) (max p₁.1.bDepth p₁.2.bDepth + 2) := by
      dsimp only [iteForm, BForm.bDepth]; omega
    have d2 : (iteForm p₂.2 p₁.1 p₁.2).bDepth ≤ max (p₂.2.bDepth + 3) (max p₁.1.bDepth p₁.2.bDepth + 2) := by
      dsimp only [iteForm, BForm.bDepth]; omega
    omega
  · have s1 := bSize_iteForm p₂.1 p₁.1 p₁.2
    have s2 := bSize_iteForm p₂.2 p₁.1 p₁.2
    omega

/-- Helper: depth and size bounds for `optComp`. -/
private theorem optComp_bounds (o₁ o₂ : Option (BForm × BForm))
    {D₁ D₂ S₁ S₂ : Nat}
    (h1 : ∀ p, o₁ = some p → max p.1.bDepth p.2.bDepth ≤ D₁ ∧ max (p.1.bSize + 2) (p.2.bSize + 2) ≤ S₁)
    (h2 : ∀ p, o₂ = some p → max p.1.bDepth p.2.bDepth ≤ D₂ ∧ max (p.1.bSize + 2) (p.2.bSize + 2) ≤ S₂) :
    ∀ p, optComp o₁ o₂ = some p →
      max p.1.bDepth p.2.bDepth ≤ max (D₂ + 3) (D₁ + 2) ∧
      max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 2 * S₁ + 2 * S₂ := by
  cases o₁ with
  | none =>
      cases o₂ with
      | none => intro p hp; cases hp
      | some p₂ =>
          intro p hp; cases hp
          have hb := h2 p₂ rfl; omega
  | some p₁ =>
      cases o₂ with
      | none =>
          intro p hp; cases hp
          have hb := h1 p₁ rfl; omega
      | some p₂ =>
          intro p hp; cases hp
          have hb1 := h1 p₁ rfl; have hb2 := h2 p₂ rfl
          have hpc := pairComp_bounds p₁ p₂; omega

/-- Helper: `balChain b base ps` depth and size bounds when every pair `(hi, lo, p)` in `ps`
has `hi - lo < 2^m ⇒ depth ≤ 10*(m-1) + 1` and `sz2 ≤ 3 * 32^(m-1) + 1`. -/
private theorem balChain_bounds : ∀ (b base : Nat) (ps : List (Nat × Nat × BForm × BForm)),
    (∀ x ∈ ps, base ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < base + 2 ^ b) →
    (∀ (m : Nat) (x : Nat × Nat × BForm × BForm), x ∈ ps → x.1 - x.2.1 < 2 ^ (m + 1) →
      max x.2.2.1.bDepth x.2.2.2.bDepth ≤ 10 * m + 1 ∧
      max (x.2.2.1.bSize + 2) (x.2.2.2.bSize + 2) ≤ 3 * 32 ^ m + 1) →
    ∀ p, balChain b base ps = some p →
      max p.1.bDepth p.2.bDepth ≤ 10 * b - 2 ∧
      max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 24 * 32 ^ (b - 1)
  | 0, _, _, _, _ => fun _ hp => by cases hp
  | b + 1, base, ps, hrange, hitem => by
      dsimp only [balChain]
      let mid := base + 2 ^ b
      let upper := ps.filter fun x => decide (mid ≤ x.2.1)
      let cross := ps.find? fun x => decide (x.2.1 < mid ∧ mid ≤ x.1)
      let lower := ps.filter fun x => decide (x.1 < mid)
      have hU_rng : ∀ x ∈ upper, mid ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < mid + 2 ^ b := by
        intro x hx
        have hmem := (List.mem_filter.mp hx).1
        have hflt := of_decide_eq_true (List.mem_filter.mp hx).2
        have hr := hrange x hmem
        rw [Nat.pow_succ] at hr; dsimp only [mid]; omega
      have hL_rng : ∀ x ∈ lower, base ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < base + 2 ^ b := by
        intro x hx
        have hmem := (List.mem_filter.mp hx).1
        have hflt := of_decide_eq_true (List.mem_filter.mp hx).2
        have hr := hrange x hmem; dsimp only [mid] at hflt; omega
      have hU := balChain_bounds b mid upper hU_rng
        (fun m x hx => hitem m x (List.mem_filter.mp hx).1)
      have hL := balChain_bounds b base lower hL_rng
        (fun m x hx => hitem m x (List.mem_filter.mp hx).1)
      have hC : ∀ p, (cross.map fun x => x.2.2) = some p →
          max p.1.bDepth p.2.bDepth ≤ 10 * b + 1 ∧
          max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 3 * 32 ^ b + 1 := by
        intro p hp
        cases hcr : cross with
        | none => rw [hcr] at hp; cases hp
        | some x =>
            rw [hcr] at hp; cases hp
            have hmem := List.mem_of_find?_eq_some hcr
            have hr := hrange x hmem
            exact hitem b x hmem (by omega)
      cases b with
      | zero =>
          -- `u = none`, `l = none` since `balChain 0 = none`!
          have hu0 : balChain 0 mid upper = none := rfl
          have hl0 : balChain 0 base lower = none := rfl
          rw [hu0, hl0]
          intro p hp
          have heq : optComp none (optComp (cross.map fun x => x.2.2) none) =
              cross.map fun x => x.2.2 := by cases cross <;> rfl
          rw [heq] at hp
          have hc := hC p hp
          omega
      | succ b' =>
          have hCL := optComp_bounds (cross.map fun x => x.2.2) (balChain (b' + 1) base lower) hC hL
          have hAll := optComp_bounds (balChain (b' + 1) mid upper)
            (optComp (cross.map fun x => x.2.2) (balChain (b' + 1) base lower)) hU hCL
          intro p hp
          have hb := hAll p hp
          have hsub : b' + 1 - 1 = b' := rfl
          have hsub2 : b' + 1 + 1 - 1 = b' + 1 := rfl
          rw [hsub] at hb
          have hpow : 32 ^ (b' + 1) = 32 * 32 ^ b' := by rw [Nat.pow_succ, Nat.mul_comm]
          have hpos : 1 ≤ 32 ^ b' := Nat.pow_pos (by omega)
          rw [hsub2]; omega

/-- **Exact Depth and Polynomial Size Bounds for `dyadicBalAux`:**
For every `k` and every `φ` with `φ.bSize < 2 ^ (k + 1)`:
`(dyadicBalAux k φ).bDepth ≤ 10 * k` and `(dyadicBalAux k φ).bSize + 2 ≤ 3 * 32 ^ k`. -/
theorem dyadicBalAux_bounds : ∀ (k : Nat) (φ : BForm), φ.bSize < 2 ^ (k + 1) →
    (dyadicBalAux k φ).bDepth ≤ 10 * k ∧ (dyadicBalAux k φ).bSize + 2 ≤ 3 * 32 ^ k
  | 0, φ, h => by
      dsimp only [dyadicBalAux]
      have h1 : φ.bSize = 1 := by have := φ.bSize_pos; omega
      have h2 : φ.bDepth = 0 := by have := φ.bDepth_lt_bSize; omega
      omega
  | k + 1, φ, h => by
      dsimp only [dyadicBalAux]
      by_cases hlt : φ.bSize < 2 ^ (k + 1)
      · simp only [hlt, ↓reduceIte]
        have ih := dyadicBalAux_bounds k φ hlt
        have hpow : 32 ^ k ≤ 32 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · simp only [hlt, ↓reduceIte]
        have hge : 2 ^ (k + 1) ≤ φ.bSize := by omega
        obtain ⟨hmem, _, hbot⟩ := heavyDecomp_invariants (k + 1) φ hge h
        let st := (heavyDecomp (k + 1) φ).1
        let spineLeaf := (heavyDecomp (k + 1) φ).2
        let ps := st.map fun x => (x.1, x.2.1, x.2.2.toPair (dyadicBalAux k))
        have hB_bounds : (balBottom (dyadicBalAux k) spineLeaf).bDepth ≤ 10 * k + 1 ∧
            (balBottom (dyadicBalAux k) spineLeaf).bSize + 2 ≤ 6 * 32 ^ k := by
          dsimp only [spineLeaf]
          cases hbot_eq : (heavyDecomp (k + 1) φ).2 with
          | var _ | bot | top =>
              dsimp only [balBottom, BForm.bDepth, BForm.bSize]
              have : 1 ≤ 32 ^ k := Nat.pow_pos (by omega); omega
          | neg a =>
              rw [hbot_eq] at hbot
              have ih := dyadicBalAux_bounds k a hbot
              dsimp only [balBottom, BForm.bDepth, BForm.bSize]; omega
          | and a b | or a b | imp a b =>
              rw [hbot_eq] at hbot
              have iha := dyadicBalAux_bounds k a hbot.1
              have ihb := dyadicBalAux_bounds k b hbot.2
              dsimp only [balBottom, BForm.bDepth, BForm.bSize]; omega
        have hps_rng : ∀ x ∈ ps, 0 ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < 0 + 2 ^ (k + 1) := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have hyi := hmem y hy
          dsimp only; rw [Nat.pow_succ] at h; omega
        have hps_item : ∀ (m : Nat) (x : Nat × Nat × BForm × BForm), x ∈ ps →
            x.1 - x.2.1 < 2 ^ (m + 1) →
            max x.2.2.1.bDepth x.2.2.2.bDepth ≤ 10 * m + 1 ∧
            max (x.2.2.1.bSize + 2) (x.2.2.2.bSize + 2) ≤ 3 * 32 ^ m + 1 := by
          intro m x hx hdiff
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          dsimp only at hdiff ⊢
          have hyi := hmem y hy
          have hside_lt_k : y.2.2.sideSize < 2 ^ (k + 1) := by rw [Nat.pow_succ] at h; omega
          have hside_lt_m : y.2.2.sideSize < 2 ^ (m + 1) := by omega
          have side_b : ∀ s : BForm, s.bSize < 2 ^ (k + 1) → s.bSize < 2 ^ (m + 1) →
              (dyadicBalAux k s).bDepth ≤ 10 * m ∧ (dyadicBalAux k s).bSize + 2 ≤ 3 * 32 ^ m := by
            intro s hsk hsm
            by_cases hkm : k ≤ m
            · have h1 := dyadicBalAux_bounds k s hsk
              have hpow : 32 ^ k ≤ 32 ^ m := Nat.pow_le_pow_right (by omega) hkm
              omega
            · have hmk : m ≤ k := by omega
              have heq1 := dyadicBalAux_eq_dyadicBal k s hsk
              have heq2 := dyadicBalAux_eq_dyadicBal m s hsm
              rw [heq1, ← heq2]
              exact dyadicBalAux_bounds m s hsm
          cases hs : y.2.2 with
          | neg =>
              dsimp only [HeavyStep.toPair, BForm.bDepth, BForm.bSize]
              have : 1 ≤ 32 ^ m := Nat.pow_pos (by omega); omega
          | andL r | andR r | orL r | orR r | impL r | impR r =>
              rw [hs] at hside_lt_k hside_lt_m
              dsimp only [HeavyStep.sideSize] at hside_lt_k hside_lt_m
              have hb := side_b r hside_lt_k hside_lt_m
              dsimp only [HeavyStep.toPair, BForm.bDepth, BForm.bSize]
              have : 1 ≤ 32 ^ m := Nat.pow_pos (by omega); omega
        have hch := balChain_bounds (k + 1) 0 ps hps_rng hps_item
        cases hres : balChain (k + 1) 0 ps with
        | none =>
            dsimp only [optApply]
            dsimp only [spineLeaf] at hB_bounds
            have hpow : 32 ^ (k + 1) = 32 * 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
        | some p =>
            dsimp only [optApply, pairApply]
            have hp := hch p hres
            have hsub : k + 1 - 1 = k := rfl
            rw [hsub] at hp
            dsimp only [spineLeaf] at hB_bounds
            have hd : (iteForm (balBottom (dyadicBalAux k) (heavyDecomp (k + 1) φ).2) p.1 p.2).bDepth ≤
                max ((balBottom (dyadicBalAux k) (heavyDecomp (k + 1) φ).2).bDepth + 3)
                  (max p.1.bDepth p.2.bDepth + 2) := by
              dsimp only [iteForm, BForm.bDepth]; omega
            have hs := bSize_iteForm (balBottom (dyadicBalAux k) (heavyDecomp (k + 1) φ).2) p.1 p.2
            have hpow : 32 ^ (k + 1) = 32 * 32 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            omega

/-- **Exact Depth Bound for `dyadicBal`:** `(dyadicBal φ).bDepth ≤ 10 * Nat.log2 φ.bSize`. -/
theorem bDepth_dyadicBal_le (φ : BForm) : (dyadicBal φ).bDepth ≤ 10 * Nat.log2 φ.bSize :=
  (dyadicBalAux_bounds (bRank φ) φ (bSize_lt_two_pow_bRank_succ φ)).1

/-- **Quintic Size Bound for `dyadicBal`:** `(dyadicBal φ).bSize ≤ 3 * φ.bSize ^ 5`. -/
theorem bSize_dyadicBal_le (φ : BForm) : (dyadicBal φ).bSize ≤ 3 * φ.bSize ^ 5 := by
  dsimp only [dyadicBal]
  have h := (dyadicBalAux_bounds (bRank φ) φ (bSize_lt_two_pow_bRank_succ φ)).2
  have hpow : 32 ^ (bRank φ) ≤ φ.bSize ^ 5 := by
    have h32 : (32 : Nat) = 2 ^ 5 := rfl
    rw [h32, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (two_pow_bRank_le φ) 5
  omega

/-- Helper: `DAGFregeProof` of `optApply (optComp o₁ o₂) x ↔ optApply o₁ (optApply o₂ x)`
using at most one `tfIteCompose`. -/
private def dagOptApplyComp (o₁ o₂ : Option (BForm × BForm)) (x : BForm) :
    DAGFregeProof ((optApply (optComp o₁ o₂) x).iff (optApply o₁ (optApply o₂ x))) :=
  match o₁, o₂ with
  | none, none => dagIffRefl x
  | none, some p₂ => dagIffRefl (pairApply p₂ x)
  | some p₁, none => dagIffRefl (pairApply p₁ x)
  | some p₁, some p₂ => dagIffSymm (dagOfTree (tfIteCompose x p₁.1 p₁.2 p₂.1 p₂.2))

private theorem dagOptApplyComp_bounds (o₁ o₂ : Option (BForm × BForm)) (x : BForm)
    {D₁ D₂ S₁ S₂ : Nat}
    (h1 : ∀ p, o₁ = some p → max p.1.bDepth p.2.bDepth ≤ D₁ ∧ max p.1.bSize p.2.bSize ≤ S₁)
    (h2 : ∀ p, o₂ = some p → max p.1.bDepth p.2.bDepth ≤ D₂ ∧ max p.1.bSize p.2.bSize ≤ S₂) :
    (dagOptApplyComp o₁ o₂ x).dagSize ≤ 1005000 * (x.bSize + 2 * S₁ + 2 * S₂) + 2005000 ∧
    (dagOptApplyComp o₁ o₂ x).dagMaxDepth ≤ max x.bDepth (max D₁ D₂) + 36 := by
  cases o₁ with
  | none =>
      cases o₂ with
      | none =>
          dsimp only [dagOptApplyComp]
          exact ⟨Nat.le_trans (dagIffRefl_size x) (by omega),
                 Nat.le_trans (dagIffRefl_depth x) (by omega)⟩
      | some p₂ =>
          dsimp only [dagOptApplyComp, pairApply]
          have hb := h2 p₂ rfl
          have hs := bSize_iteForm x p₂.1 p₂.2
          have hd := bDepth_iteForm_le x p₂.1 p₂.2
          exact ⟨Nat.le_trans (dagIffRefl_size _) (by omega),
                 Nat.le_trans (dagIffRefl_depth _) (by omega)⟩
  | some p₁ =>
      cases o₂ with
      | none =>
          dsimp only [dagOptApplyComp, pairApply]
          have hb := h1 p₁ rfl
          have hs := bSize_iteForm x p₁.1 p₁.2
          have hd := bDepth_iteForm_le x p₁.1 p₁.2
          exact ⟨Nat.le_trans (dagIffRefl_size _) (by omega),
                 Nat.le_trans (dagIffRefl_depth _) (by omega)⟩
      | some p₂ =>
          dsimp only [dagOptApplyComp, optComp, optApply, pairComp, pairApply]
          have hb1 := h1 p₁ rfl; have hb2 := h2 p₂ rfl
          have hc := tfIteCompose_bounds x p₁.1 p₁.2 p₂.1 p₂.2
          constructor
          · have hsy := dagIffSymm_size (dagOfTree (tfIteCompose x p₁.1 p₁.2 p₂.1 p₂.2))
            rw [dagOfTree_size] at hsy
            have s1 := bSize_iteForm x p₂.1 p₂.2
            have s2 := bSize_iteForm (iteForm x p₂.1 p₂.2) p₁.1 p₁.2
            have s3 := bSize_iteForm p₂.1 p₁.1 p₁.2
            have s4 := bSize_iteForm p₂.2 p₁.1 p₁.2
            have s5 := bSize_iteForm x (iteForm p₂.1 p₁.1 p₁.2) (iteForm p₂.2 p₁.1 p₁.2)
            have hp1_s : p₁.1.bSize ≤ S₁ ∧ p₁.2.bSize ≤ S₁ := Nat.max_le.mp hb1.2
            have hp2_s : p₂.1.bSize ≤ S₂ ∧ p₂.2.bSize ≤ S₂ := Nat.max_le.mp hb2.2
            exact Nat.le_trans hsy (by omega)
          · have hdy := dagIffSymm_depth (dagOfTree (tfIteCompose x p₁.1 p₁.2 p₂.1 p₂.2))
            rw [dagOfTree_depth] at hdy
            have d1 := bDepth_iteForm_le x p₂.1 p₂.2
            have d2 := bDepth_iteForm_le (iteForm x p₂.1 p₂.2) p₁.1 p₁.2
            have d3 := bDepth_iteForm_le p₂.1 p₁.1 p₁.2
            have d4 := bDepth_iteForm_le p₂.2 p₁.1 p₁.2
            have d5 := bDepth_iteForm_le x (iteForm p₂.1 p₁.1 p₁.2) (iteForm p₂.2 p₁.1 p₁.2)
            let D := max x.bDepth (max D₁ D₂)
            have hD1 : x.bDepth ≤ D := Nat.le_max_left _ _
            have hD2 : D₁ ≤ D := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            have hD3 : D₂ ≤ D := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            have hp1_d : p₁.1.bDepth ≤ D ∧ p₁.2.bDepth ≤ D := Nat.max_le.mp (Nat.le_trans hb1.1 hD2)
            have hp2_d : p₂.1.bDepth ≤ D ∧ p₂.2.bDepth ≤ D := Nat.max_le.mp (Nat.le_trans hb2.1 hD3)
            have hc2 : (tfIteCompose x p₁.1 p₁.2 p₂.1 p₂.2).treeMaxDepth ≤ D + 36 := by
              have hmx : max x.bDepth
                  (max (max p₁.1.bDepth p₁.2.bDepth) (max p₂.1.bDepth p₂.2.bDepth)) ≤ D :=
                Nat.max_le.mpr ⟨hD1, Nat.max_le.mpr ⟨Nat.max_le.mpr hp1_d, Nat.max_le.mpr hp2_d⟩⟩
              exact Nat.le_trans hc.2 (Nat.add_le_add_right hmx 36)
            have hd2 : (iteForm (iteForm x p₂.1 p₂.2) p₁.1 p₁.2).bDepth ≤ D + 6 := by
              have h1' : (iteForm x p₂.1 p₂.2).bDepth ≤ D + 3 :=
                Nat.le_trans d1 (Nat.add_le_add_right
                  (Nat.max_le.mpr ⟨hD1, Nat.max_le.mpr hp2_d⟩) 3)
              exact Nat.le_trans d2 (Nat.add_le_add_right
                (Nat.max_le.mpr ⟨h1', Nat.le_trans (Nat.max_le.mpr hp1_d) (by omega)⟩) 3)
            have hd5 : (iteForm x (iteForm p₂.1 p₁.1 p₁.2) (iteForm p₂.2 p₁.1 p₁.2)).bDepth ≤
                D + 6 := by
              have h3 : (iteForm p₂.1 p₁.1 p₁.2).bDepth ≤ D + 3 :=
                Nat.le_trans d3 (Nat.add_le_add_right
                  (Nat.max_le.mpr ⟨hp2_d.1, Nat.max_le.mpr hp1_d⟩) 3)
              have h4 : (iteForm p₂.2 p₁.1 p₁.2).bDepth ≤ D + 3 :=
                Nat.le_trans d4 (Nat.add_le_add_right
                  (Nat.max_le.mpr ⟨hp2_d.2, Nat.max_le.mpr hp1_d⟩) 3)
              have h34 : max x.bDepth
                  (max (iteForm p₂.1 p₁.1 p₁.2).bDepth (iteForm p₂.2 p₁.1 p₁.2).bDepth) ≤ D + 3 :=
                Nat.max_le.mpr ⟨Nat.le_trans hD1 (by omega), Nat.max_le.mpr ⟨h3, h4⟩⟩
              exact Nat.le_trans d5 (Nat.add_le_add_right h34 3)
            exact Nat.le_trans hdy (Nat.max_le.mpr ⟨hc2,
              (Nat.add_le_add_right (Nat.max_le.mpr ⟨hd2, hd5⟩) 7).trans (by omega)⟩)

/-- Helper: `balChain b base [] = none`. -/
private theorem balChain_nil : ∀ (b base : Nat), balChain b base [] = none
  | 0, _ => rfl
  | b + 1, base => by
      dsimp only [balChain, List.filter_nil, List.find?_nil, Option.map_none]
      rw [balChain_nil b (base + 2 ^ b), balChain_nil b base]; rfl

/-- Helper: filtering a list where predicate is false on every element returns `[]`. -/
private theorem filter_eq_nil_of_forall_false {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.filter_cons, h x (List.mem_cons_self ..)]
      exact filter_eq_nil_of_forall_false p xs (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Helper: filtering a list where predicate is true on every element returns the list itself. -/
private theorem filter_eq_self_of_forall_true {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true) → l.filter p = l
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.filter_cons, h x (List.mem_cons_self ..), ↓reduceIte]
      rw [filter_eq_self_of_forall_true p xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Helper: `find?` returns `none` when predicate is false on every element. -/
private theorem find?_eq_none_of_forall_false {α : Type} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = false) → l.find? p = none
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.find?_cons, h x (List.mem_cons_self ..)]
      exact find?_eq_none_of_forall_false p xs (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **Core Dyadic Trie Cons Lemma (`dagBalChainCons`):**
Prepending a single top coordinate-tagged step `e = (hi, lo, p)` strictly above all steps in `ps`
(`∀ x ∈ ps, x.1 ≤ lo`) yields a `DAGFregeProof` of
`optApply (balChain b base (e :: ps)) x ↔ pairApply p (optApply (balChain b base ps) x)`
in `O(b)` depth-preserving steps (1 recursive call per bit `b`)! -/
private def dagBalChainCons :
    (b base : Nat) → (e : Nat × Nat × BForm × BForm) → (ps : List (Nat × Nat × BForm × BForm)) →
    base ≤ e.2.1 → e.2.1 < e.1 → e.1 < base + 2 ^ b →
    (∀ y ∈ ps, base ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1) →
    (x : BForm) →
    DAGFregeProof ((optApply (balChain b base (e :: ps)) x).iff
      (pairApply e.2.2 (optApply (balChain b base ps) x)))
  | 0, base, e, _, hlo, hlt, hhi, _, _ => absurd hhi (by omega)
  | b + 1, base, e, ps, hlo, hlt, hhi, hps, x => by
      let mid := base + 2 ^ b
      by_cases h1 : e.1 < mid
      · -- Case 1: `e.1 < mid` (entirely in `lower`; `upper = []`, `cross = none`)
        have hU_e : (e :: ps).filter (fun z => decide (mid ≤ z.2.1)) = [] :=
          filter_eq_nil_of_forall_false _ _ (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact decide_eq_false (by omega)
            · have := hps z hmem; exact decide_eq_false (by omega))
        have hC_e : (e :: ps).find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = none :=
          find?_eq_none_of_forall_false _ _ (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact decide_eq_false (by omega)
            · have := hps z hmem; exact decide_eq_false (by omega))
        have hL_e : (e :: ps).filter (fun z => decide (z.1 < mid)) = e :: ps :=
          filter_eq_self_of_forall_true _ _ (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact decide_eq_true h1
            · have := hps z hmem; exact decide_eq_true (by omega))
        have hU_p : ps.filter (fun z => decide (mid ≤ z.2.1)) = [] :=
          filter_eq_nil_of_forall_false _ _ (fun z hz => by
            have := hps z hz; exact decide_eq_false (by omega))
        have hC_p : ps.find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = none :=
          find?_eq_none_of_forall_false _ _ (fun z hz => by
            have := hps z hz; exact decide_eq_false (by omega))
        have hL_p : ps.filter (fun z => decide (z.1 < mid)) = ps :=
          filter_eq_self_of_forall_true _ _ (fun z hz => by
            have := hps z hz; exact decide_eq_true (by omega))
        have heq1 : balChain (b + 1) base (e :: ps) = balChain b base (e :: ps) := by
          dsimp only [balChain]; rw [hU_e, hC_e, hL_e, balChain_nil]; rfl
        have heq2 : balChain (b + 1) base ps = balChain b base ps := by
          dsimp only [balChain]; rw [hU_p, hC_p, hL_p, balChain_nil]; rfl
        exact dagProofCast (congrArg2 BForm.iff
          (congrArg (fun o => optApply o x) heq1.symm)
          (congrArg (fun o => pairApply e.2.2 (optApply o x)) heq2.symm))
          (dagBalChainCons b base e ps hlo hlt h1 hps x)
      · by_cases h2 : e.2.1 < mid
        · -- Case 2: `e.2.1 < mid ≤ e.1` (`e` is the unique crossing step; `upper = []`, `lower = ps`)
          have hU_e : (e :: ps).filter (fun z => decide (mid ≤ z.2.1)) = [] :=
            filter_eq_nil_of_forall_false _ _ (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact decide_eq_false (by omega)
              · have := hps z hmem; exact decide_eq_false (by omega))
          have hC_e : (e :: ps).find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = some e := by
            simp only [List.find?_cons, decide_eq_true (show e.2.1 < mid ∧ mid ≤ e.1 by omega)]
          have hL_e : (e :: ps).filter (fun z => decide (z.1 < mid)) = ps := by
            simp only [List.filter_cons, decide_eq_false h1]
            exact filter_eq_self_of_forall_true _ _ (fun z hz => by
              have := hps z hz; exact decide_eq_true (by omega))
          have hU_p : ps.filter (fun z => decide (mid ≤ z.2.1)) = [] :=
            filter_eq_nil_of_forall_false _ _ (fun z hz => by
              have := hps z hz; exact decide_eq_false (by omega))
          have hC_p : ps.find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = none :=
            find?_eq_none_of_forall_false _ _ (fun z hz => by
              have := hps z hz; exact decide_eq_false (by omega))
          have hL_p : ps.filter (fun z => decide (z.1 < mid)) = ps :=
            filter_eq_self_of_forall_true _ _ (fun z hz => by
              have := hps z hz; exact decide_eq_true (by omega))
          have heq1 : balChain (b + 1) base (e :: ps) =
              optComp (some e.2.2) (balChain b base ps) := by
            dsimp only [balChain]; rw [hU_e, hC_e, hL_e, balChain_nil]; rfl
          have heq2 : balChain (b + 1) base ps = balChain b base ps := by
            dsimp only [balChain]; rw [hU_p, hC_p, hL_p, balChain_nil]; rfl
          exact dagProofCast (congrArg2 BForm.iff
            (congrArg (fun o => optApply o x) heq1.symm)
            (congrArg (fun o => optApply (some e.2.2) (optApply o x)) heq2.symm))
            (dagOptApplyComp (some e.2.2) (balChain b base ps) x)
        · -- Case 3: `mid ≤ e.2.1` (`e` goes into `upper`; `cross` and `lower` are unchanged!)
          let upper_old := ps.filter fun z => decide (mid ≤ z.2.1)
          let cross_old := ps.find? fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)
          let lower_old := ps.filter fun z => decide (z.1 < mid)
          let rest := optComp (cross_old.map fun z => z.2.2) (balChain b base lower_old)
          have hU_e : (e :: ps).filter (fun z => decide (mid ≤ z.2.1)) = e :: upper_old := by
            simp only [List.filter_cons, decide_eq_true (show mid ≤ e.2.1 by omega), ↓reduceIte,
              upper_old]
          have hC_e : (e :: ps).find? (fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)) = cross_old := by
            simp only [List.find?_cons, decide_eq_false (show ¬(e.2.1 < mid ∧ mid ≤ e.1) by omega),
              cross_old]
          have hL_e : (e :: ps).filter (fun z => decide (z.1 < mid)) = lower_old := by
            simp only [List.filter_cons, decide_eq_false h1, Bool.false_eq_true, ↓reduceIte, lower_old]
          have heq1 : balChain (b + 1) base (e :: ps) =
              optComp (balChain b mid (e :: upper_old)) rest := by
            dsimp only [balChain]; rw [hU_e, hC_e, hL_e]
          have heq2 : balChain (b + 1) base ps =
              optComp (balChain b mid upper_old) rest := rfl
          let y := optApply rest x
          have hU_ps : ∀ z ∈ upper_old, mid ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 ≤ e.2.1 := by
            intro z hz
            have hm := (List.mem_filter.mp hz).1
            have hf := of_decide_eq_true (List.mem_filter.mp hz).2
            have hr := hps z hm; exact ⟨hf, hr.2.1, hr.2.2⟩
          have hhi' : e.1 < mid + 2 ^ b := by rw [Nat.pow_succ] at hhi; dsimp only [mid]; omega
          let pA := dagOptApplyComp (balChain b mid (e :: upper_old)) rest x
          let pB := dagBalChainCons b mid e upper_old (by omega) hlt hhi' hU_ps y
          let pC0 := dagIffSymm (dagOptApplyComp (balChain b mid upper_old) rest x)
          let pC := dagCongIteBal pC0 (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)
          let pAll := dagIffTrans (dagIffTrans pA pB) pC
          exact dagProofCast (congrArg2 BForm.iff
            (congrArg (fun o => optApply o x) heq1.symm)
            (congrArg (fun o => iteForm (optApply o x) e.2.2.1 e.2.2.2) heq2.symm)) pAll

/-- Helper: size and depth bounds for `optApply o x`. -/
private theorem optApply_bounds (o : Option (BForm × BForm)) (x : BForm) {D S : Nat}
    (ho : ∀ p, o = some p → max p.1.bDepth p.2.bDepth ≤ D ∧ max p.1.bSize p.2.bSize ≤ S) :
    (optApply o x).bSize ≤ 2 * x.bSize + 2 * S + 4 ∧
    (optApply o x).bDepth ≤ max x.bDepth D + 3 := by
  cases h : o with
  | none => dsimp only [optApply]; omega
  | some p =>
      dsimp only [optApply, pairApply]
      have hp := ho p h; have hs := bSize_iteForm x p.1 p.2; have hd := bDepth_iteForm_le x p.1 p.2
      omega

/-- Helper: distributing `+ c` across `max a b`. -/
private theorem nat_max_add_right (a b c : Nat) : max a b + c = max (a + c) (b + c) := by omega

/-- Size and depth bounds for `dagBalChainCons`. -/
private theorem dagBalChainCons_bounds :
    ∀ (b base : Nat) (e : Nat × Nat × BForm × BForm) (ps : List (Nat × Nat × BForm × BForm))
      (hlo : base ≤ e.2.1) (hlt : e.2.1 < e.1) (hhi : e.1 < base + 2 ^ b)
      (hps : ∀ y ∈ ps, base ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1)
      (_hitem : ∀ (m : Nat) (z : Nat × Nat × BForm × BForm), z ∈ e :: ps → z.1 - z.2.1 < 2 ^ (m + 1) →
        max z.2.2.1.bDepth z.2.2.2.bDepth ≤ 10 * m + 1 ∧
        max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 3 * 32 ^ m + 1)
      (x : BForm),
      (dagBalChainCons b base e ps hlo hlt hhi hps x).dagSize ≤
        10 ^ 9 * (4 ^ b * x.bSize + 256 ^ b) ∧
      (dagBalChainCons b base e ps hlo hlt hhi hps x).dagMaxDepth ≤
        max (x.bDepth + 3 * b) (13 * b) + 70
  | 0, _, _, _, hlo, hlt, hhi, _, _, _ => absurd hhi (by omega)
  | b + 1, base, e, ps, hlo, hlt, hhi, hps, hitem, x => by
      dsimp only [dagBalChainCons]
      let mid := base + 2 ^ b
      have he_item := hitem b e (List.mem_cons_self ..) (by omega)
      have hpos32 : 1 ≤ 32 ^ b := Nat.pow_pos (by omega)
      have hpos4 : 1 ≤ 4 ^ b := Nat.pow_pos (by omega)
      have hpos256 : 1 ≤ 256 ^ b := Nat.pow_pos (by omega)
      have hpow4 : 4 ^ (b + 1) = 4 * 4 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow32 : 32 ^ (b + 1) = 32 * 32 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow256 : 256 ^ (b + 1) = 256 * 256 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have h32_le_256 : 32 ^ b ≤ 256 ^ b := Nat.pow_le_pow_left (by omega) b
      have h4_32_le : 4 ^ b * 32 ^ b ≤ 256 ^ b := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) b
      split
      · rename_i h1
        rw [dagProofCast_size, dagProofCast_depth]
        have ih := dagBalChainCons_bounds b base e ps hlo hlt h1 hps hitem x
        constructor
        · have hle : 4 ^ b * x.bSize ≤ 4 ^ (b + 1) * x.bSize :=
            Nat.mul_le_mul_right x.bSize (by omega)
          omega
        · exact Nat.le_trans ih.2 (by omega)
      · rename_i h1
        split
        · rename_i h2
          rw [dagProofCast_size, dagProofCast_depth]
          have hL_rng : ∀ z ∈ ps, base ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < base + 2 ^ b := fun z hz => by
            have := hps z hz; omega
          have hch := balChain_bounds b base ps hL_rng (fun m z hz => hitem m z (List.mem_cons_of_mem e hz))
          have hcomp := dagOptApplyComp_bounds (some e.2.2) (balChain b base ps) x
            (D₁ := 10 * b + 1) (D₂ := 10 * b) (S₁ := 3 * 32 ^ b) (S₂ := 24 * 32 ^ b)
            (fun p hp => by cases hp; omega)
            (fun p hp => by
              have hb := hch p hp
              have h32m : 32 ^ (b - 1) ≤ 32 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
              omega)
          constructor
          · have hx_le : x.bSize ≤ 4 ^ (b + 1) * x.bSize :=
              Nat.le_mul_of_pos_left x.bSize (by omega)
            exact Nat.le_trans hcomp.1 (by omega)
          · exact Nat.le_trans hcomp.2 (by omega)
        · rename_i h2
          rw [dagProofCast_size, dagProofCast_depth]
          let upper_old := ps.filter fun z => decide (mid ≤ z.2.1)
          let cross_old := ps.find? fun z => decide (z.2.1 < mid ∧ mid ≤ z.1)
          let lower_old := ps.filter fun z => decide (z.1 < mid)
          let rest := optComp (cross_old.map fun z => z.2.2) (balChain b base lower_old)
          let y := optApply rest x
          have hU_ps : ∀ z ∈ upper_old, mid ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 ≤ e.2.1 := fun z hz => by
            have hm := (List.mem_filter.mp hz).1
            have hf := of_decide_eq_true (List.mem_filter.mp hz).2
            have hr := hps z hm; exact ⟨hf, hr.2.1, hr.2.2⟩
          have hhi' : e.1 < mid + 2 ^ b := by rw [Nat.pow_succ] at hhi; dsimp only [mid]; omega
          have hU_new_rng : ∀ z ∈ e :: upper_old, mid ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < mid + 2 ^ b := by
            intro z hz; rcases List.mem_cons.mp hz with rfl | hm
            · exact ⟨by omega, hlt, hhi'⟩
            · have := hU_ps z hm; omega
          have hU_old_rng : ∀ z ∈ upper_old, mid ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < mid + 2 ^ b :=
            fun z hz => hU_new_rng z (List.mem_cons_of_mem e hz)
          have hU_item : ∀ (m : Nat) (z : Nat × Nat × BForm × BForm), z ∈ e :: upper_old →
              z.1 - z.2.1 < 2 ^ (m + 1) →
              max z.2.2.1.bDepth z.2.2.2.bDepth ≤ 10 * m + 1 ∧
              max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 3 * 32 ^ m + 1 := by
            intro m z hz
            rcases List.mem_cons.mp hz with rfl | hm
            · exact hitem m z (List.mem_cons_self ..)
            · exact hitem m z (List.mem_cons_of_mem e (List.mem_filter.mp hm).1)
          have hL_rng : ∀ z ∈ lower_old, base ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < base + 2 ^ b := fun z hz => by
            have hm := (List.mem_filter.mp hz).1
            have hf := of_decide_eq_true (List.mem_filter.mp hz).2
            have hr := hps z hm; dsimp only [mid] at hf; omega
          have hUnew := balChain_bounds b mid (e :: upper_old) hU_new_rng hU_item
          have hUold := balChain_bounds b mid upper_old hU_old_rng
            (fun m z hz => hU_item m z (List.mem_cons_of_mem e hz))
          have hLold := balChain_bounds b base lower_old hL_rng
            (fun m z hz => hitem m z (List.mem_cons_of_mem e (List.mem_filter.mp hz).1))
          have hCold : ∀ p, (cross_old.map fun z => z.2.2) = some p →
              max p.1.bDepth p.2.bDepth ≤ 10 * b + 1 ∧
              max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 3 * 32 ^ b + 1 := by
            intro p hp
            cases hcr : cross_old with
            | none => rw [hcr] at hp; cases hp
            | some z =>
                rw [hcr] at hp; cases hp
                have hm := List.mem_of_find?_eq_some hcr
                have hr := hps z hm
                exact hitem b z (List.mem_cons_of_mem e hm) (by omega)
          have hRest : ∀ p, rest = some p →
              max p.1.bDepth p.2.bDepth ≤ 10 * b + 4 ∧
              max (p.1.bSize + 2) (p.2.bSize + 2) ≤ 56 * 32 ^ b := by
            intro p hp
            have h1 := optComp_bounds (cross_old.map fun z => z.2.2) (balChain b base lower_old)
              hCold hLold p hp
            have h32m : 32 ^ (b - 1) ≤ 32 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hUnew_simp : ∀ p, balChain b mid (e :: upper_old) = some p →
              max p.1.bDepth p.2.bDepth ≤ 10 * b ∧ max p.1.bSize p.2.bSize ≤ 24 * 32 ^ b := fun p hp => by
            have hb := hUnew p hp
            have h32m : 32 ^ (b - 1) ≤ 32 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
          have hUold_simp : ∀ p, balChain b mid upper_old = some p →
              max p.1.bDepth p.2.bDepth ≤ 10 * b ∧ max p.1.bSize p.2.bSize ≤ 24 * 32 ^ b := fun p hp => by
            have hb := hUold p hp
            have h32m : 32 ^ (b - 1) ≤ 32 ^ b := Nat.pow_le_pow_right (by omega) (by omega); omega
          have hRest_simp : ∀ p, rest = some p →
              max p.1.bDepth p.2.bDepth ≤ 10 * b + 4 ∧ max p.1.bSize p.2.bSize ≤ 56 * 32 ^ b := fun p hp => by
            have hb := hRest p hp; omega
          have hy_b := optApply_bounds rest x hRest_simp
          have hy_sz : y.bSize ≤ 2 * x.bSize + 112 * 32 ^ b + 4 := by dsimp only [y]; omega
          have hy_d : y.bDepth ≤ max x.bDepth (10 * b + 4) + 3 := hy_b.2
          have hpA := dagOptApplyComp_bounds (balChain b mid (e :: upper_old)) rest x hUnew_simp hRest_simp
          have hpB := dagBalChainCons_bounds b mid e upper_old (by omega) hlt hhi' hU_ps hU_item y
          have hpC0_raw := dagOptApplyComp_bounds (balChain b mid upper_old) rest x hUold_simp hRest_simp
          have hF1_b := optApply_bounds (optComp (balChain b mid (e :: upper_old)) rest) x
            (fun p hp => by
              have hc := optComp_bounds _ _ hUnew (fun q hq => hRest q hq) p hp
              have h32m : 32 ^ (b - 1) ≤ 32 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
              exact ⟨show max p.1.bDepth p.2.bDepth ≤ 10 * b + 7 by omega,
                     show max p.1.bSize p.2.bSize ≤ 165 * 32 ^ b by omega⟩)
          have hF2_b := optApply_bounds (balChain b mid (e :: upper_old)) y hUnew_simp
          have hF3_b := optApply_bounds (balChain b mid upper_old) y hUold_simp
          have hF4_b := optApply_bounds (optComp (balChain b mid upper_old) rest) x
            (fun p hp => by
              have hc := optComp_bounds _ _ hUold (fun q hq => hRest q hq) p hp
              have h32m : 32 ^ (b - 1) ≤ 32 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
              exact ⟨show max p.1.bDepth p.2.bDepth ≤ 10 * b + 7 by omega,
                     show max p.1.bSize p.2.bSize ≤ 165 * 32 ^ b by omega⟩)
          have hF1_sz := hF1_b.1; have hF1_d := hF1_b.2
          have hF2_sz := hF2_b.1; have hF2_d := hF2_b.2
          have hF3_sz := hF3_b.1; have hF3_d := hF3_b.2
          have hF4_sz := hF4_b.1; have hF4_d := hF4_b.2
          have hP3_sz := bSize_iteForm (optApply (balChain b mid upper_old) y) e.2.2.1 e.2.2.2
          have hP4_sz := bSize_iteForm (optApply (optComp (balChain b mid upper_old) rest) x) e.2.2.1 e.2.2.2
          have hP3_d := bDepth_iteForm_le (optApply (balChain b mid upper_old) y) e.2.2.1 e.2.2.2
          have hP4_d := bDepth_iteForm_le (optApply (optComp (balChain b mid upper_old) rest) x) e.2.2.1 e.2.2.2
          let pA := dagOptApplyComp (balChain b mid (e :: upper_old)) rest x
          let pB := dagBalChainCons b mid e upper_old (by omega) hlt hhi' hU_ps y
          let pC0 := dagIffSymm (dagOptApplyComp (balChain b mid upper_old) rest x)
          let pC := dagCongIteBal pC0 (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)
          constructor
          · have hpA1 := hpA.1; have hpB1 := hpB.1; have hpC01 := hpC0_raw.1
            clear hpA hpB hpC0_raw hF1_b hF2_b hF3_b hF4_b hP3_d hP4_d hy_b hy_d hF1_d hF2_d hF3_d hF4_d
            have hsz_C0 := dagIffSymm_size (dagOptApplyComp (balChain b mid upper_old) rest x)
            have hsz_C := (dagCongIteBal_bounds pC0 (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)).1
            have hsz_r1 := dagIffRefl_size e.2.2.1; have hsz_r2 := dagIffRefl_size e.2.2.2
            have hsz_t1 := dagIffTrans_size pA pB
            have hsz_t2 := dagIffTrans_size (dagIffTrans pA pB) pC
            dsimp only [y] at hy_sz hF2_sz hF3_sz hP3_sz
            have hP3_eq : (pairApply e.2.2 (optApply (balChain b mid upper_old) y)).bSize =
                (iteForm (optApply (balChain b mid upper_old) (optApply rest x))
                  e.2.2.1 e.2.2.2).bSize := rfl
            have h4_le_256 : 4 ^ b ≤ 256 ^ b := Nat.pow_le_pow_left (by omega) b
            have hmul_y : 4 ^ b * (optApply rest x).bSize ≤ 2 * (4 ^ b * x.bSize) + 116 * 256 ^ b := by
              have h1 := Nat.mul_le_mul_left (4 ^ b) hy_sz
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (4 ^ b) 2,
                Nat.mul_left_comm (4 ^ b) 112] at h1
              omega
            have hx_le : x.bSize ≤ 4 ^ b * x.bSize := Nat.le_mul_of_pos_left x.bSize hpos4
            have hpA_sz : pA.dagSize ≤ 10 ^ 8 * (4 ^ b * x.bSize) + 2 * 10 ^ 8 * 256 ^ b := by
              change (dagOptApplyComp (balChain b mid (e :: upper_old)) rest x).dagSize ≤ _
              omega
            have hpB_sz : pB.dagSize ≤ 2 * 10 ^ 9 * (4 ^ b * x.bSize) + 117 * 10 ^ 9 * 256 ^ b := by
              have h4y : 4 ^ b * y.bSize = 4 ^ b * (optApply rest x).bSize := rfl
              change (dagBalChainCons b mid e upper_old (by omega) hlt hhi' hU_ps y).dagSize ≤ _
              omega
            have hpC0_sz : pC0.dagSize ≤ 2 * 10 ^ 8 * (4 ^ b * x.bSize) + 3 * 10 ^ 8 * 256 ^ b := by
              change (dagIffSymm (dagOptApplyComp (balChain b mid upper_old) rest x)).dagSize ≤ _
              omega
            have he1 : e.2.2.1.bSize ≤ 3 * 32 ^ b := by
              have := (Nat.max_le.mp he_item.2).1; omega
            have he2 : e.2.2.2.bSize ≤ 3 * 32 ^ b := by
              have := (Nat.max_le.mp he_item.2).2; omega
            have hF_all : (optApply (optComp (balChain b mid (e :: upper_old)) rest) x).bSize +
                (optApply (balChain b mid (e :: upper_old)) (optApply rest x)).bSize +
                (optApply (balChain b mid upper_old) (optApply rest x)).bSize +
                (optApply (optComp (balChain b mid upper_old) rest) x).bSize +
                (iteForm (optApply (balChain b mid upper_old) (optApply rest x))
                  e.2.2.1 e.2.2.2).bSize +
                (iteForm (optApply (optComp (balChain b mid upper_old) rest) x)
                  e.2.2.1 e.2.2.2).bSize ≤
                25 * (4 ^ b * x.bSize) + 2500 * 256 ^ b := by
              omega
            have hpC_sz : pC.dagSize ≤ 5 * 10 ^ 8 * (4 ^ b * x.bSize) + 3 * 10 ^ 9 * 256 ^ b := by
              change (dagCongIteBal pC0 (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)).dagSize ≤ _
              omega
            have htot : (dagIffTrans (dagIffTrans pA pB) pC).dagSize ≤
                10 ^ 9 * (4 * (4 ^ b * x.bSize) + 256 * 256 ^ b) := by
              have ht1' : (dagIffTrans pA pB).dagSize ≤
                  25 * 10 ^ 8 * (4 ^ b * x.bSize) + 120 * 10 ^ 9 * 256 ^ b := by omega
              have hsum : (dagIffTrans pA pB).dagSize + pC.dagSize ≤
                  3 * 10 ^ 9 * (4 ^ b * x.bSize) + 125 * 10 ^ 9 * 256 ^ b :=
                Nat.le_trans (Nat.add_le_add ht1' hpC_sz) (by omega)
              exact Nat.le_trans hsz_t2
                (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hsum _) _) (by omega))
            rw [hpow4, hpow256, Nat.mul_assoc]; exact htot
          · have hpA2 := hpA.2; have hpB2 := hpB.2; have hpC02 := hpC0_raw.2
            have hd_C0 := dagIffSymm_depth (dagOptApplyComp (balChain b mid upper_old) rest x)
            have hd_C := (dagCongIteBal_bounds pC0 (dagIffRefl e.2.2.1) (dagIffRefl e.2.2.2)).2
            have hd_r1 := dagIffRefl_depth e.2.2.1; have hd_r2 := dagIffRefl_depth e.2.2.2
            have hd_t1 := dagIffTrans_depth pA pB
            have hd_t2 := dagIffTrans_depth (dagIffTrans pA pB) pC
            let M := max (x.bDepth + 3 * (b + 1)) (13 * (b + 1)) + 70
            have hMx : x.bDepth + 3 * b + 3 ≤ M - 70 := by
              have h1 : x.bDepth + 3 * (b + 1) ≤ max (x.bDepth + 3 * (b + 1)) (13 * (b + 1)) :=
                Nat.le_max_left _ _
              dsimp only [M]; rw [Nat.add_sub_cancel]; exact h1
            have hMb : 13 * b + 13 ≤ M - 70 := by
              have h1 : 13 * (b + 1) ≤ max (x.bDepth + 3 * (b + 1)) (13 * (b + 1)) :=
                Nat.le_max_right _ _
              dsimp only [M]; rw [Nat.add_sub_cancel]; exact h1
            have hM70 : 70 ≤ M := Nat.le_add_left 70 _
            have hM_sub : M - 70 + 70 = M := Nat.sub_add_cancel hM70
            have hM50 : M - 70 + 20 ≤ M - 50 := Nat.le_sub_of_add_le (by rw [Nat.add_assoc]; exact Nat.le_of_eq hM_sub)
            have hx_le_Mx : x.bDepth ≤ M - 70 :=
              Nat.le_trans (Nat.le_add_right x.bDepth (3 * b))
                (Nat.le_trans (Nat.le_add_right _ 3) hMx)
            have hx_M : x.bDepth + 10 ≤ M - 50 :=
              Nat.le_trans (Nat.add_le_add_right hx_le_Mx 10)
                (Nat.le_trans (Nat.add_le_add_left (by decide : 10 ≤ 20) _) hM50)
            have hb10_M : 10 * b + 10 ≤ M - 50 :=
              Nat.le_trans (Nat.le_trans (show 10 * b + 10 ≤ 13 * b + 13 by
                have := Nat.mul_le_mul_right b (by decide : 10 ≤ 13); exact Nat.add_le_add this (by decide)) hMb)
                (Nat.le_trans (Nat.le_add_right _ 20) hM50)
            have he1d : e.2.2.1.bDepth ≤ 10 * b + 1 := (Nat.max_le.mp he_item.1).1
            have he2d : e.2.2.2.bDepth ≤ 10 * b + 1 := (Nat.max_le.mp he_item.1).2
            have hy_x : y.bDepth + 3 * b ≤ M - 70 := by
              have h1 : y.bDepth ≤ max (x.bDepth + 3) (10 * b + 7) :=
                Nat.le_trans hy_d (Nat.le_of_eq (nat_max_add_right x.bDepth (10 * b + 4) 3))
              have h2 : max (x.bDepth + 3) (10 * b + 7) + 3 * b ≤ M - 70 := by
                rw [nat_max_add_right]
                refine Nat.max_le.mpr ⟨?_, ?_⟩
                · rw [Nat.add_right_comm]; exact hMx
                · have : 10 * b + 7 + 3 * b = 13 * b + 7 := by
                    rw [Nat.add_right_comm, ← Nat.add_mul]
                  rw [this]
                  exact Nat.le_trans (Nat.add_le_add_left (by decide : 7 ≤ 13) _) hMb
              exact Nat.le_trans (Nat.add_le_add_right h1 _) h2
            have hy_M : y.bDepth + 3 ≤ M - 50 :=
              Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) hy_x) 3)
                (Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 20) _) hM50)
            have hF1_d' : (optApply (optComp (balChain b mid (e :: upper_old)) rest) x).bDepth ≤
                M - 50 := by
              refine Nat.le_trans hF1_d ?_
              rw [nat_max_add_right]
              exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _) hx_M,
                hb10_M⟩
            have hF2_d' : (optApply (balChain b mid (e :: upper_old)) y).bDepth ≤ M - 50 := by
              refine Nat.le_trans hF2_d ?_
              rw [nat_max_add_right]
              exact Nat.max_le.mpr ⟨hy_M,
                Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _) hb10_M⟩
            have hF3_d' : (optApply (balChain b mid upper_old) y).bDepth ≤ M - 50 := by
              refine Nat.le_trans hF3_d ?_
              rw [nat_max_add_right]
              exact Nat.max_le.mpr ⟨hy_M,
                Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _) hb10_M⟩
            have hF4_d' : (optApply (optComp (balChain b mid upper_old) rest) x).bDepth ≤ M - 50 := by
              refine Nat.le_trans hF4_d ?_
              rw [nat_max_add_right]
              exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _) hx_M,
                hb10_M⟩
            have he1_M : e.2.2.1.bDepth ≤ M - 50 :=
              Nat.le_trans he1d (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 10) _) hb10_M)
            have he2_M : e.2.2.2.bDepth ≤ M - 50 :=
              Nat.le_trans he2d (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 10) _) hb10_M)
            have hM50_add : M - 50 + 50 = M := Nat.sub_add_cancel (Nat.le_trans (by decide : 50 ≤ 70) hM70)
            have hM50_19 : M - 50 + 3 + 16 ≤ M := by
              rw [Nat.add_assoc]
              exact Nat.le_trans (Nat.add_le_add_left (by decide : 3 + 16 ≤ 50) _)
                (Nat.le_of_eq hM50_add)
            have hP3_d' : (pairApply e.2.2 (optApply (balChain b mid upper_old) y)).bDepth ≤
                M - 50 + 3 := by
              dsimp only [pairApply]
              exact Nat.le_trans hP3_d
                (Nat.add_le_add_right (Nat.max_le.mpr ⟨hF3_d', Nat.max_le.mpr ⟨he1_M, he2_M⟩⟩) 3)
            have hP4_d' : (iteForm (optApply (optComp (balChain b mid upper_old) rest) x)
                e.2.2.1 e.2.2.2).bDepth ≤ M - 50 + 3 :=
              Nat.le_trans hP4_d
                (Nat.add_le_add_right (Nat.max_le.mpr ⟨hF4_d', Nat.max_le.mpr ⟨he1_M, he2_M⟩⟩) 3)
            have h_opt_M : max x.bDepth (max (10 * b) (10 * b + 4)) + 36 ≤ M := by
              have h1 : max x.bDepth (max (10 * b) (10 * b + 4)) ≤ M - 50 :=
                Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right _ 10) hx_M,
                  Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right _ 10) hb10_M,
                    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 10) _) hb10_M⟩⟩
              exact Nat.le_trans (Nat.add_le_add_right h1 36)
                (Nat.le_trans (Nat.add_le_add_left (by decide : 36 ≤ 50) _) (Nat.le_of_eq hM50_add))
            have dA : pA.dagMaxDepth ≤ M := Nat.le_trans hpA2 h_opt_M
            have dB : pB.dagMaxDepth ≤ M := by
              have h1 : max (y.bDepth + 3 * b) (13 * b) ≤ M - 70 :=
                Nat.max_le.mpr ⟨hy_x, Nat.le_trans (Nat.le_add_right _ 13) hMb⟩
              exact Nat.le_trans hpB2 (Nat.le_trans (Nat.add_le_add_right h1 70) (Nat.le_of_eq hM_sub))
            have dC0 : pC0.dagMaxDepth ≤ M := by
              have h1 : (dagOptApplyComp (balChain b mid upper_old) rest x).dagMaxDepth ≤ M :=
                Nat.le_trans hpC02 h_opt_M
              have h2 : max (optApply (optComp (balChain b mid upper_old) rest) x).bDepth
                  (optApply (balChain b mid upper_old) y).bDepth + 7 ≤ M :=
                Nat.le_trans (Nat.add_le_add_right (Nat.max_le.mpr ⟨hF4_d', hF3_d'⟩) 7)
                  (Nat.le_trans (Nat.add_le_add_left (by decide : 7 ≤ 50) _) (Nat.le_of_eq hM50_add))
              exact Nat.le_trans hd_C0 (Nat.max_le.mpr ⟨h1, h2⟩)
            have dC : pC.dagMaxDepth ≤ M := by
              have hr1 : (dagIffRefl e.2.2.1).dagMaxDepth ≤ M :=
                Nat.le_trans hd_r1 (Nat.le_trans (Nat.add_le_add_right he1_M 4)
                  (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 50) _) (Nat.le_of_eq hM50_add)))
              have hr2 : (dagIffRefl e.2.2.2).dagMaxDepth ≤ M :=
                Nat.le_trans hd_r2 (Nat.le_trans (Nat.add_le_add_right he2_M 4)
                  (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 50) _) (Nat.le_of_eq hM50_add)))
              have hrest_d : max (max (optApply (balChain b mid upper_old) y).bDepth
                  (optApply (optComp (balChain b mid upper_old) rest) x).bDepth)
                  (max (max e.2.2.1.bDepth e.2.2.1.bDepth)
                    (max e.2.2.2.bDepth e.2.2.2.bDepth)) + 28 ≤ M := by
                have hc := Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hF3_d', hF4_d'⟩,
                  Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨he1_M, he1_M⟩, Nat.max_le.mpr ⟨he2_M, he2_M⟩⟩⟩
                exact Nat.le_trans (Nat.add_le_add_right hc 28)
                  (Nat.le_trans (Nat.add_le_add_left (by decide : 28 ≤ 50) _) (Nat.le_of_eq hM50_add))
              exact Nat.le_trans hd_C
                (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨dC0, Nat.max_le.mpr ⟨hr1, hr2⟩⟩, hrest_d⟩)
            have dT1 : (dagIffTrans pA pB).dagMaxDepth ≤ M := by
              have hm := Nat.max_le.mpr ⟨Nat.le_trans hF1_d' (Nat.le_add_right _ 3),
                Nat.max_le.mpr ⟨Nat.le_trans hF2_d' (Nat.le_add_right _ 3), hP3_d'⟩⟩
              have h1 : max (optApply (optComp (balChain b mid (e :: upper_old)) rest) x).bDepth
                  (max (optApply (balChain b mid (e :: upper_old)) y).bDepth
                    (pairApply e.2.2 (optApply (balChain b mid upper_old) y)).bDepth) + 16 ≤ M :=
                Nat.le_trans (Nat.add_le_add_right hm 16) hM50_19
              exact Nat.le_trans hd_t1 (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨dA, dB⟩, h1⟩)
            have hT2 : max (optApply (optComp (balChain b mid (e :: upper_old)) rest) x).bDepth
                (max (pairApply e.2.2 (optApply (balChain b mid upper_old) y)).bDepth
                  (iteForm (optApply (optComp (balChain b mid upper_old) rest) x)
                    e.2.2.1 e.2.2.2).bDepth) + 16 ≤ M := by
              have hm := Nat.max_le.mpr ⟨Nat.le_trans hF1_d' (Nat.le_add_right _ 3),
                Nat.max_le.mpr ⟨hP3_d', hP4_d'⟩⟩
              exact Nat.le_trans (Nat.add_le_add_right hm 16) hM50_19
            exact Nat.le_trans hd_t2 (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨dT1, dC⟩, hT2⟩)

/-- Apply the top-level connective of a `HeavyStep` to `x` using `bal` on its side subformula. -/
def HeavyStep.applyForm (bal : BForm → BForm) (x : BForm) : HeavyStep → BForm
  | .neg => .neg x
  | .andL r => .and x (bal r)
  | .andR l => .and (bal l) x
  | .orL r => .or x (bal r)
  | .orR l => .or (bal l) x
  | .impL r => .imp x (bal r)
  | .impR l => .imp (bal l) x

/-- Tree-like Frege proof that a single connective agrees with its Shannon `iteForm` transfer pair. -/
private def tfStepPairIff (s : HeavyStep) (bal : BForm → BForm) (x : BForm) :
    TreeFregeProof ((s.applyForm bal x).iff (pairApply (s.toPair bal) x)) := by
  cases s with
  | neg =>
      exact tfIffIteOfCases (tfFlip (.ax (.axNegE x))) (tfWeaken x (.ax (.axBotE (.neg x))))
        (tfWeaken (.neg x) (tfWeaken (.neg x) (.ax .axTop))) (.ax (.axK (.neg x) .top))
  | andL r =>
      let y := bal r
      exact tfIffIteOfCases (tfWeaken x (.ax (.axAndER x y))) (.ax (.axAndI x y))
        (tfFlip (tfSyl (.ax (.axAndEL x y)) (tfFlip (.ax (.axNegE x)))))
        (tfWeaken (.neg x) (.ax (.axBotE (.and x y))))
  | andR l =>
      let y := bal l
      exact tfIffIteOfCases (tfWeaken x (.ax (.axAndEL y x))) (tfFlip (.ax (.axAndI y x)))
        (tfFlip (tfSyl (.ax (.axAndER y x)) (tfFlip (.ax (.axNegE x)))))
        (tfWeaken (.neg x) (.ax (.axBotE (.and y x))))
  | orL r =>
      let y := bal r
      exact tfIffIteOfCases (tfWeaken x (tfWeaken (.or x y) (.ax .axTop)))
        (tfSyl (.ax (.axOrIL x y)) (.ax (.axK (.or x y) .top)))
        (tfSyl (tfNegExFalso x y) (.mp (tfFlip (.ax (.axOrE x y y))) (tfId y)))
        (tfWeaken (.neg x) (.ax (.axOrIR x y)))
  | orR l =>
      let y := bal l
      exact tfIffIteOfCases (tfWeaken x (tfWeaken (.or y x) (.ax .axTop)))
        (tfSyl (.ax (.axOrIR y x)) (.ax (.axK (.or y x) .top)))
        (tfSyl (tfNegExFalso x y) (.mp (.ax (.axOrE y x y)) (tfId y)))
        (tfWeaken (.neg x) (.ax (.axOrIL y x)))
  | impL r =>
      let y := bal r
      exact tfIffIteOfCases (tfFlip (tfId (.imp x y))) (tfWeaken x (.ax (.axK y x)))
        (tfWeaken (.neg x) (tfWeaken (.imp x y) (.ax .axTop)))
        (tfSyl (tfNegExFalso x y) (.ax (.axK (.imp x y) .top)))
  | impR l =>
      let y := bal l
      exact tfIffIteOfCases (tfWeaken x (tfWeaken (.imp y x) (.ax .axTop)))
        (tfSyl (.ax (.axK x y)) (.ax (.axK (.imp y x) .top)))
        (tfFlip (tfLiftNeg (tfId (.imp y x))))
        (tfWeaken (.neg x) (tfNegExFalso y x))

/-- Helper: collapse 4 branch depth bounds into `tfIffIteOfCases_depth` without nested-`max` `omega`. -/
private theorem tfIffIteOfCases_depth_le {c F t f : BForm}
    {p1 : TreeFregeProof (.imp c (.imp F t))} {p2 : TreeFregeProof (.imp c (.imp t F))}
    {p3 : TreeFregeProof (.imp (.neg c) (.imp F f))} {p4 : TreeFregeProof (.imp (.neg c) (.imp f F))}
    {M : Nat} (h1 : p1.treeMaxDepth ≤ M) (h2 : p2.treeMaxDepth ≤ M)
    (h3 : p3.treeMaxDepth ≤ M) (h4 : p4.treeMaxDepth ≤ M)
    (hc : c.bDepth + 20 ≤ M) (hF : F.bDepth + 20 ≤ M)
    (ht : t.bDepth + 20 ≤ M) (hf : f.bDepth + 20 ≤ M) :
    (tfIffIteOfCases p1 p2 p3 p4).treeMaxDepth ≤ M := by
  have h5 : max (max c.bDepth F.bDepth) (max t.bDepth f.bDepth) + 20 ≤ M := by
    have hcf : max c.bDepth F.bDepth ≤ M - 20 := Nat.max_le.mpr ⟨by omega, by omega⟩
    have htf : max t.bDepth f.bDepth ≤ M - 20 := Nat.max_le.mpr ⟨by omega, by omega⟩
    have hall : max (max c.bDepth F.bDepth) (max t.bDepth f.bDepth) ≤ M - 20 :=
      Nat.max_le.mpr ⟨hcf, htf⟩
    omega
  exact Nat.le_trans (tfIffIteOfCases_depth p1 p2 p3 p4)
    (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, h2⟩, Nat.max_le.mpr ⟨h3, h4⟩⟩, h5⟩)

/-- Helper: depth bound for `.ax a` from a bound on `a.formula.bDepth`. -/
private theorem tfAx_depth_le (a : FregeAxiom) {M : Nat} (h : a.formula.bDepth ≤ M) :
    (TreeFregeProof.ax a).treeMaxDepth ≤ M := h

/-- Helper: depth bound for `tfWeaken`. -/
private theorem tfWeaken_depth_le (φ : BForm) {ψ : BForm} (π : TreeFregeProof ψ) {M : Nat}
    (hπ : π.treeMaxDepth ≤ M) (hφ : φ.bDepth + 2 ≤ M) (hψ : ψ.bDepth + 2 ≤ M) :
    (tfWeaken φ π).treeMaxDepth ≤ M := by
  have hmx : max φ.bDepth ψ.bDepth ≤ M - 2 := Nat.max_le.mpr ⟨by omega, by omega⟩
  exact Nat.le_trans (tfWeaken_depth φ π) (Nat.max_le.mpr ⟨hπ, by omega⟩)

/-- Helper: depth bound for `tfFlip`. -/
private theorem tfFlip_depth_le {φ ψ χ : BForm} (π : TreeFregeProof (.imp φ (.imp ψ χ))) {M : Nat}
    (hπ : π.treeMaxDepth ≤ M) (h1 : φ.bDepth + 7 ≤ M) (h2 : ψ.bDepth + 7 ≤ M) (h3 : χ.bDepth + 7 ≤ M) :
    (tfFlip π).treeMaxDepth ≤ M := by
  have hmx : max φ.bDepth (max ψ.bDepth χ.bDepth) ≤ M - 7 :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  exact Nat.le_trans (tfFlip_depth π) (Nat.max_le.mpr ⟨hπ, by omega⟩)

/-- Helper: depth bound for `tfSyl`. -/
private theorem tfSyl_depth_le {φ ψ χ : BForm} (p1 : TreeFregeProof (.imp φ ψ))
    (p2 : TreeFregeProof (.imp ψ χ)) {M : Nat}
    (hp1 : p1.treeMaxDepth ≤ M) (hp2 : p2.treeMaxDepth ≤ M)
    (h1 : φ.bDepth + 4 ≤ M) (h2 : ψ.bDepth + 4 ≤ M) (h3 : χ.bDepth + 4 ≤ M) :
    (tfSyl p1 p2).treeMaxDepth ≤ M := by
  have hmx : max φ.bDepth (max ψ.bDepth χ.bDepth) ≤ M - 4 :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  exact Nat.le_trans (tfSyl_depth p1 p2) (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hp1, hp2⟩, by omega⟩)

/-- Size and depth bounds for `tfStepPairIff`. -/
private theorem tfStepPairIff_bounds (s : HeavyStep) (bal : BForm → BForm) (x : BForm)
    {D S : Nat}
    (hs : max (s.toPair bal).1.bDepth (s.toPair bal).2.bDepth ≤ D ∧
          max (s.toPair bal).1.bSize (s.toPair bal).2.bSize ≤ S) :
    (tfStepPairIff s bal x).treeSize ≤ 100000 * (x.bSize + S) + 150000 ∧
    (tfStepPairIff s bal x).treeMaxDepth ≤ max x.bDepth D + 28 := by
  let M := max x.bDepth D + 28
  have hM28 : 28 ≤ M := by dsimp only [M]; omega
  have hxM : x.bDepth ≤ M - 28 := by dsimp only [M]; omega
  cases s with
  | neg =>
      dsimp only [tfStepPairIff, HeavyStep.toPair, HeavyStep.applyForm, pairApply] at hs ⊢
      constructor
      · have h0 := tfIffIteOfCases_size (tfFlip (.ax (.axNegE x)))
          (tfWeaken x (.ax (.axBotE (.neg x))))
          (tfWeaken (.neg x) (tfWeaken (.neg x) (.ax .axTop))) (.ax (.axK (.neg x) .top))
        have h1 := tfFlip_size (.ax (.axNegE x))
        have h2 := tfWeaken_size x (.ax (.axBotE (.neg x)))
        have h3 := tfWeaken_size (.neg x) (tfWeaken (.neg x) (.ax .axTop))
        have h4 := tfWeaken_size (.neg x) (.ax .axTop)
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 h4
        exact Nat.le_trans h0 (by omega)
      · exact tfIffIteOfCases_depth_le
          (tfFlip_depth_le (.ax (.axNegE x))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by omega) (by dsimp [BForm.bDepth]; omega))
          (tfWeaken_depth_le x (.ax (.axBotE (.neg x)))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfWeaken_depth_le (.neg x) _
            (tfWeaken_depth_le (.neg x) (.ax .axTop)
              (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
              (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (by omega) (by dsimp [BForm.bDepth]; omega)
          (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega)
  | andL r =>
      dsimp only [tfStepPairIff, HeavyStep.toPair, HeavyStep.applyForm, pairApply] at hs ⊢
      let y := bal r
      have hy_sz : y.bSize ≤ S := by dsimp only [y]; omega
      have hyM : y.bDepth ≤ M - 28 := by dsimp only [y, M]; omega
      constructor
      · have h0 := tfIffIteOfCases_size (tfWeaken x (.ax (.axAndER x y))) (.ax (.axAndI x y))
          (tfFlip (tfSyl (.ax (.axAndEL x y)) (tfFlip (.ax (.axNegE x)))))
          (tfWeaken (.neg x) (.ax (.axBotE (.and x y))))
        have h1 := tfWeaken_size x (.ax (.axAndER x y))
        have h2 := tfFlip_size (tfSyl (.ax (.axAndEL x y)) (tfFlip (.ax (.axNegE x))))
        have h3 := tfSyl_size (.ax (.axAndEL x y)) (tfFlip (.ax (.axNegE x)))
        have h4 := tfFlip_size (.ax (.axNegE x))
        have h5 := tfWeaken_size (.neg x) (.ax (.axBotE (.and x y)))
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 h4 h5
        exact Nat.le_trans h0 (by dsimp only [y] at hy_sz h0 h1 h2 h3 h4 h5 ⊢; omega)
      · exact tfIffIteOfCases_depth_le
          (tfWeaken_depth_le x (.ax (.axAndER x y))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfFlip_depth_le _
            (tfSyl_depth_le (.ax (.axAndEL x y)) (tfFlip (.ax (.axNegE x)))
              (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
              (tfFlip_depth_le (.ax (.axNegE x))
                (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
                (by dsimp [BForm.bDepth]; omega) (by omega) (by dsimp [BForm.bDepth]; omega))
              (by dsimp [BForm.bDepth]; omega) (by omega) (by dsimp [BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega)
            (by dsimp [BForm.bDepth]; omega))
          (tfWeaken_depth_le (.neg x) (.ax (.axBotE (.and x y)))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (by omega) (by dsimp [BForm.bDepth]; omega)
          (by omega) (by dsimp [BForm.bDepth]; omega)
  | andR l =>
      dsimp only [tfStepPairIff, HeavyStep.toPair, HeavyStep.applyForm, pairApply] at hs ⊢
      let y := bal l
      have hy_sz : y.bSize ≤ S := by dsimp only [y]; omega
      have hyM : y.bDepth ≤ M - 28 := by dsimp only [y, M]; omega
      constructor
      · have h0 := tfIffIteOfCases_size (tfWeaken x (.ax (.axAndEL y x))) (tfFlip (.ax (.axAndI y x)))
          (tfFlip (tfSyl (.ax (.axAndER y x)) (tfFlip (.ax (.axNegE x)))))
          (tfWeaken (.neg x) (.ax (.axBotE (.and y x))))
        have h1 := tfWeaken_size x (.ax (.axAndEL y x))
        have h2 := tfFlip_size (.ax (.axAndI y x))
        have h3 := tfFlip_size (tfSyl (.ax (.axAndER y x)) (tfFlip (.ax (.axNegE x))))
        have h4 := tfSyl_size (.ax (.axAndER y x)) (tfFlip (.ax (.axNegE x)))
        have h5 := tfFlip_size (.ax (.axNegE x))
        have h6 := tfWeaken_size (.neg x) (.ax (.axBotE (.and y x)))
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 h4 h5 h6
        exact Nat.le_trans h0 (by dsimp only [y] at hy_sz h0 h1 h2 h3 h4 h5 h6 ⊢; omega)
      · exact tfIffIteOfCases_depth_le
          (tfWeaken_depth_le x (.ax (.axAndEL y x))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfFlip_depth_le (.ax (.axAndI y x))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by omega) (by dsimp [BForm.bDepth]; omega))
          (tfFlip_depth_le _
            (tfSyl_depth_le (.ax (.axAndER y x)) (tfFlip (.ax (.axNegE x)))
              (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
              (tfFlip_depth_le (.ax (.axNegE x))
                (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
                (by dsimp [BForm.bDepth]; omega) (by omega) (by dsimp [BForm.bDepth]; omega))
              (by dsimp [BForm.bDepth]; omega) (by omega) (by dsimp [BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega)
            (by dsimp [BForm.bDepth]; omega))
          (tfWeaken_depth_le (.neg x) (.ax (.axBotE (.and y x)))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (by omega) (by dsimp [BForm.bDepth]; omega)
          (by omega) (by dsimp [BForm.bDepth]; omega)
  | orL r =>
      dsimp only [tfStepPairIff, HeavyStep.toPair, HeavyStep.applyForm, pairApply] at hs ⊢
      let y := bal r
      have hy_sz : y.bSize ≤ S := by dsimp only [y]; omega
      have hyM : y.bDepth ≤ M - 28 := by dsimp only [y, M]; omega
      constructor
      · have h0 := tfIffIteOfCases_size (tfWeaken x (tfWeaken (.or x y) (.ax .axTop)))
          (tfSyl (.ax (.axOrIL x y)) (.ax (.axK (.or x y) .top)))
          (tfSyl (tfNegExFalso x y) (.mp (tfFlip (.ax (.axOrE x y y))) (tfId y)))
          (tfWeaken (.neg x) (.ax (.axOrIR x y)))
        have h1 := tfWeaken_size x (tfWeaken (.or x y) (.ax .axTop))
        have h2 := tfWeaken_size (.or x y) (.ax .axTop)
        have h3 := tfSyl_size (.ax (.axOrIL x y)) (.ax (.axK (.or x y) .top))
        have h4 := tfSyl_size (tfNegExFalso x y) (.mp (tfFlip (.ax (.axOrE x y y))) (tfId y))
        have h5 := tfNegExFalso_size x y
        have h6 := tfFlip_size (.ax (.axOrE x y y))
        have h7 := tfId_size y
        have h8 := tfWeaken_size (.neg x) (.ax (.axOrIR x y))
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 h4 h5 h6 h7 h8
        exact Nat.le_trans h0 (by dsimp only [y] at hy_sz h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢; omega)
      · exact tfIffIteOfCases_depth_le
          (tfWeaken_depth_le x _
            (tfWeaken_depth_le (.or x y) (.ax .axTop)
              (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
              (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfSyl_depth_le (.ax (.axOrIL x y)) (.ax (.axK (.or x y) .top))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega))
          (tfSyl_depth_le (tfNegExFalso x y) (.mp (tfFlip (.ax (.axOrE x y y))) (tfId y))
            (Nat.le_trans (tfNegExFalso_depth x y) (by omega))
            (by
              dsimp only [TreeFregeProof.treeMaxDepth]
              exact Nat.max_le.mpr ⟨by dsimp [BForm.bDepth]; omega, Nat.max_le.mpr
                ⟨tfFlip_depth_le (.ax (.axOrE x y y))
                  (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
                  (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega)
                  (by dsimp [BForm.bDepth]; omega),
                 Nat.le_trans (tfId_depth y) (by omega)⟩⟩)
            (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega)
            (by dsimp [BForm.bDepth]; omega))
          (tfWeaken_depth_le (.neg x) (.ax (.axOrIR x y))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (by omega) (by dsimp [BForm.bDepth]; omega)
          (by dsimp [BForm.bDepth]; omega) (by omega)
  | orR l =>
      dsimp only [tfStepPairIff, HeavyStep.toPair, HeavyStep.applyForm, pairApply] at hs ⊢
      let y := bal l
      have hy_sz : (bal l).bSize ≤ S := by omega
      have hyM : (bal l).bDepth ≤ M - 28 := by dsimp only [M]; omega
      have hyM' : y.bDepth ≤ M - 28 := hyM
      constructor
      · have h0 := tfIffIteOfCases_size (tfWeaken x (tfWeaken (.or y x) (.ax .axTop)))
          (tfSyl (.ax (.axOrIR y x)) (.ax (.axK (.or y x) .top)))
          (tfSyl (tfNegExFalso x y) (.mp (.ax (.axOrE y x y)) (tfId y)))
          (tfWeaken (.neg x) (.ax (.axOrIL y x)))
        have h1 := tfWeaken_size x (tfWeaken (.or y x) (.ax .axTop))
        have h2 := tfWeaken_size (.or y x) (.ax .axTop)
        have h3 := tfSyl_size (.ax (.axOrIR y x)) (.ax (.axK (.or y x) .top))
        have h4 := tfSyl_size (tfNegExFalso x y) (.mp (.ax (.axOrE y x y)) (tfId y))
        have h5 := tfNegExFalso_size x y
        have h6 := tfId_size y
        have h7 := tfWeaken_size (.neg x) (.ax (.axOrIL y x))
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 h4 h5 h6 h7
        exact Nat.le_trans h0 (by dsimp only [y] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢; omega)
      · exact tfIffIteOfCases_depth_le
          (tfWeaken_depth_le x _
            (tfWeaken_depth_le (.or y x) (.ax .axTop)
              (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
              (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfSyl_depth_le (.ax (.axOrIR y x)) (.ax (.axK (.or y x) .top))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega))
          (tfSyl_depth_le (tfNegExFalso x y) (.mp (.ax (.axOrE y x y)) (tfId y))
            (Nat.le_trans (tfNegExFalso_depth x y) (by dsimp only [y]; omega))
            (by
              dsimp only [TreeFregeProof.treeMaxDepth]
              exact Nat.max_le.mpr ⟨by dsimp [BForm.bDepth, y]; omega, Nat.max_le.mpr
                ⟨tfAx_depth_le (.axOrE y x y) (by dsimp [FregeAxiom.formula, BForm.bDepth, y]; omega),
                 Nat.le_trans (tfId_depth y) (by dsimp only [y]; omega)⟩⟩)
            (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth, y]; omega)
            (by dsimp [BForm.bDepth, y]; omega))
          (tfWeaken_depth_le (.neg x) (.ax (.axOrIL y x))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth, y]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth, y]; omega))
          (by omega) (by dsimp [BForm.bDepth]; omega)
          (by dsimp [BForm.bDepth]; omega) (by omega)
  | impL r =>
      dsimp only [tfStepPairIff, HeavyStep.toPair, HeavyStep.applyForm, pairApply] at hs ⊢
      let y := bal r
      have hy_sz : y.bSize ≤ S := by dsimp only [y]; omega
      have hyM : y.bDepth ≤ M - 28 := by dsimp only [y, M]; omega
      constructor
      · have h0 := tfIffIteOfCases_size (tfFlip (tfId (.imp x y))) (tfWeaken x (.ax (.axK y x)))
          (tfWeaken (.neg x) (tfWeaken (.imp x y) (.ax .axTop)))
          (tfSyl (tfNegExFalso x y) (.ax (.axK (.imp x y) .top)))
        have h1 := tfFlip_size (tfId (.imp x y))
        have h2 := tfId_size (.imp x y)
        have h3 := tfWeaken_size x (.ax (.axK y x))
        have h4 := tfWeaken_size (.neg x) (tfWeaken (.imp x y) (.ax .axTop))
        have h5 := tfWeaken_size (.imp x y) (.ax .axTop)
        have h6 := tfSyl_size (tfNegExFalso x y) (.ax (.axK (.imp x y) .top))
        have h7 := tfNegExFalso_size x y
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 h4 h5 h6 h7
        exact Nat.le_trans h0 (by dsimp only [y] at hy_sz h0 h1 h2 h3 h4 h5 h6 h7 ⊢; omega)
      · exact tfIffIteOfCases_depth_le
          (tfFlip_depth_le (tfId (.imp x y))
            (Nat.le_trans (tfId_depth (.imp x y)) (by dsimp [BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by omega) (by omega))
          (tfWeaken_depth_le x (.ax (.axK y x))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfWeaken_depth_le (.neg x) _
            (tfWeaken_depth_le (.imp x y) (.ax .axTop)
              (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
              (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
          (tfSyl_depth_le (tfNegExFalso x y) (.ax (.axK (.imp x y) .top))
            (Nat.le_trans (tfNegExFalso_depth x y) (by omega))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega)
            (by dsimp [BForm.bDepth]; omega))
          (by omega) (by dsimp [BForm.bDepth]; omega)
          (by omega) (by dsimp [BForm.bDepth]; omega)
  | impR l =>
      dsimp only [tfStepPairIff, HeavyStep.toPair, HeavyStep.applyForm, pairApply] at hs ⊢
      let y := bal l
      have hy_sz : (bal l).bSize ≤ S := by dsimp only [BForm.bSize] at hs; omega
      have hyM : (bal l).bDepth ≤ M - 28 := by dsimp only [M, BForm.bDepth] at hs ⊢; omega
      have hyM' : y.bDepth ≤ M - 28 := hyM
      constructor
      · have h0 := tfIffIteOfCases_size (tfWeaken x (tfWeaken (.imp y x) (.ax .axTop)))
          (tfSyl (.ax (.axK x y)) (.ax (.axK (.imp y x) .top)))
          (tfFlip (tfLiftNeg (tfId (.imp y x))))
          (tfWeaken (.neg x) (tfNegExFalso y x))
        have h1 := tfWeaken_size x (tfWeaken (.imp y x) (.ax .axTop))
        have h2 := tfWeaken_size (.imp y x) (.ax .axTop)
        have h3 := tfSyl_size (.ax (.axK x y)) (.ax (.axK (.imp y x) .top))
        have h4 := tfFlip_size (tfLiftNeg (tfId (.imp y x)))
        have h5 := (tfLiftNeg_bounds (tfId (.imp y x))).1
        have h6 := tfId_size (.imp y x)
        have h7 := tfWeaken_size (.neg x) (tfNegExFalso y x)
        have h8 := tfNegExFalso_size y x
        dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h0 h1 h2 h3 h4 h5 h6 h7 h8
        exact Nat.le_trans h0 (by dsimp only [y] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢; omega)
      · exact tfIffIteOfCases_depth_le
          (tfWeaken_depth_le x _
            (tfWeaken_depth_le (.imp y x) (.ax .axTop)
              (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
              (by dsimp [BForm.bDepth, y]; omega)
              (by dsimp [FregeAxiom.formula, BForm.bDepth]; omega))
            (by omega) (by dsimp [FregeAxiom.formula, BForm.bDepth, y]; omega))
          (tfSyl_depth_le (.ax (.axK x y)) (.ax (.axK (.imp y x) .top))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth, y]; omega))
            (tfAx_depth_le _ (by dsimp [FregeAxiom.formula, BForm.bDepth, y]; omega))
            (by omega) (by dsimp [BForm.bDepth, y]; omega) (by dsimp [BForm.bDepth, y]; omega))
          (tfFlip_depth_le (tfLiftNeg (tfId (.imp y x)))
            (Nat.le_trans (tfLiftNeg_bounds (tfId (.imp y x))).2
              (Nat.max_le.mpr ⟨Nat.le_trans (tfId_depth (.imp y x)) (by dsimp [BForm.bDepth, y]; omega),
                by dsimp [BForm.bDepth, y]; omega⟩))
            (by dsimp [BForm.bDepth, y]; omega) (by dsimp [BForm.bDepth]; omega)
            (by dsimp [BForm.bDepth, y]; omega))
          (tfWeaken_depth_le (.neg x) (tfNegExFalso y x)
            (Nat.le_trans (tfNegExFalso_depth y x) (by dsimp only [y]; omega))
            (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth, y]; omega))
          (by omega) (by dsimp [BForm.bDepth]; omega)
          (by dsimp [BForm.bDepth]; omega) (by dsimp [BForm.bDepth]; omega)

attribute [irreducible] tfStepPairIff

/-- Helper: `s.toPair (dyadicBalAux k) = s.toPair dyadicBal` when `s.sideSize < 2 ^ (k + 1)`. -/
private theorem heavyStep_toPair_eq (k : Nat) (s : HeavyStep) (hs : s.sideSize < 2 ^ (k + 1)) :
    s.toPair (dyadicBalAux k) = s.toPair dyadicBal := by
  cases s with
  | neg => rfl
  | andL r | andR r | orL r | orR r | impL r | impR r =>
      dsimp only [HeavyStep.sideSize] at hs
      dsimp only [HeavyStep.toPair]
      rw [dyadicBalAux_eq_dyadicBal k r hs]

/-- Helper: unified heavy-step homomorphism `dyadicBal φ ↔ s.applyForm dyadicBal (dyadicBal child)`
when `child` is the heavy child of `φ` at rank `k + 1`. -/
private def dagDyadicBal_step (k : Nat) (φ child : BForm) (s : HeavyStep)
    (hφ_hi : φ.bSize < 2 ^ (k + 2)) (hch_lo : 2 ^ (k + 1) ≤ child.bSize)
    (hch_lt : child.bSize < φ.bSize) (hs_side : s.sideSize + child.bSize + 1 = φ.bSize)
    (hdecomp : heavyDecomp (k + 1) φ =
      ((φ.bSize - 2 ^ (k + 1), child.bSize - 2 ^ (k + 1), s) ::
        (heavyDecomp (k + 1) child).1, (heavyDecomp (k + 1) child).2)) :
    DAGFregeProof ((dyadicBal φ).iff (s.applyForm dyadicBal (dyadicBal child))) := by
  have hφ_ge : 2 ^ (k + 1) ≤ φ.bSize := by omega
  have hside_lt : s.sideSize < 2 ^ (k + 1) := by rw [Nat.pow_succ] at hφ_hi; omega
  have heq_φ : dyadicBal φ =
      optApply (balChain (k + 1) 0
        (((φ.bSize - 2 ^ (k + 1), child.bSize - 2 ^ (k + 1), s.toPair (dyadicBalAux k)) ::
          (heavyDecomp (k + 1) child).1.map fun z => (z.1, z.2.1, z.2.2.toPair (dyadicBalAux k)))))
        (balBottom (dyadicBalAux k) (heavyDecomp (k + 1) child).2) := by
    rw [← dyadicBalAux_eq_dyadicBal (k + 1) φ hφ_hi]
    dsimp only [dyadicBalAux]
    simp only [show ¬(φ.bSize < 2 ^ (k + 1)) by omega, ↓reduceIte, hdecomp, List.map_cons]
  have heq_ch : dyadicBal child =
      optApply (balChain (k + 1) 0
        ((heavyDecomp (k + 1) child).1.map fun z => (z.1, z.2.1, z.2.2.toPair (dyadicBalAux k))))
        (balBottom (dyadicBalAux k) (heavyDecomp (k + 1) child).2) := by
    have hch_hi : child.bSize < 2 ^ (k + 2) := by omega
    rw [← dyadicBalAux_eq_dyadicBal (k + 1) child hch_hi]
    dsimp only [dyadicBalAux]
    simp only [show ¬(child.bSize < 2 ^ (k + 1)) by omega, ↓reduceIte]
  let e : Nat × Nat × BForm × BForm :=
    (φ.bSize - 2 ^ (k + 1), child.bSize - 2 ^ (k + 1), s.toPair (dyadicBalAux k))
  let ps := (heavyDecomp (k + 1) child).1.map fun z => (z.1, z.2.1, z.2.2.toPair (dyadicBalAux k))
  let x := balBottom (dyadicBalAux k) (heavyDecomp (k + 1) child).2
  have hinv := heavyDecomp_invariants (k + 1) child hch_lo (show child.bSize < 2 ^ (k + 2) by omega)
  have hps : ∀ y ∈ ps, 0 ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hz_inv := hinv.1 z hz; dsimp only [e]; omega
  have hhi : e.1 < 0 + 2 ^ (k + 1) := by rw [Nat.pow_succ] at hφ_hi; dsimp only [e]; omega
  let p1 := dagBalChainCons (k + 1) 0 e ps (Nat.zero_le _) (by dsimp [e]; omega) hhi hps x
  have hpair_eq : e.2.2 = s.toPair dyadicBal := heavyStep_toPair_eq k s hside_lt
  have p1' : DAGFregeProof ((dyadicBal φ).iff (pairApply (s.toPair dyadicBal) (dyadicBal child))) :=
    dagProofCast (congrArg2 BForm.iff heq_φ.symm (by rw [heq_ch, ← hpair_eq])) p1
  exact dagIffTrans p1' (dagIffSymm (dagOfTree (tfStepPairIff s dyadicBal (dyadicBal child))))

/-- Size and depth bounds for `dagDyadicBal_step`. -/
private theorem dagDyadicBal_step_bounds (k : Nat) (φ child : BForm) (s : HeavyStep)
    (hφ_hi : φ.bSize < 2 ^ (k + 2)) (hch_lo : 2 ^ (k + 1) ≤ child.bSize)
    (hch_lt : child.bSize < φ.bSize) (hs_side : s.sideSize + child.bSize + 1 = φ.bSize)
    (hdecomp : heavyDecomp (k + 1) φ =
      ((φ.bSize - 2 ^ (k + 1), child.bSize - 2 ^ (k + 1), s) ::
        (heavyDecomp (k + 1) child).1, (heavyDecomp (k + 1) child).2)) :
    (dagDyadicBal_step k φ child s hφ_hi hch_lo hch_lt hs_side hdecomp).dagSize ≤
      10 ^ 10 * φ.bSize ^ 8 ∧
    (dagDyadicBal_step k φ child s hφ_hi hch_lo hch_lt hs_side hdecomp).dagMaxDepth ≤
      13 * Nat.log2 φ.bSize + 95 := by
  dsimp only [dagDyadicBal_step]
  have hφ_ge : 2 ^ (k + 1) ≤ φ.bSize := by omega
  have hside_lt : s.sideSize < 2 ^ (k + 1) := by rw [Nat.pow_succ] at hφ_hi; omega
  have hlog : k + 1 ≤ Nat.log2 φ.bSize := (Nat.le_log2 (by omega)).mpr hφ_ge
  let b := k + 1
  have h2b_le : 2 ^ b ≤ φ.bSize := hφ_ge
  have h256b_le : 256 ^ b ≤ φ.bSize ^ 8 := by
    have h256 : (256 : Nat) = 2 ^ 8 := rfl
    rw [h256, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left h2b_le 8
  have h32b_le : 32 ^ b ≤ φ.bSize ^ 5 := by
    have h32 : (32 : Nat) = 2 ^ 5 := rfl
    rw [h32, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left h2b_le 5
  have hpos_φ : 1 ≤ φ.bSize := φ.bSize_pos
  have hpow5_le8 : φ.bSize ^ 5 ≤ φ.bSize ^ 8 := Nat.pow_le_pow_right hpos_φ (by omega)
  have hch_hi : child.bSize < 2 ^ (b + 1) := by
    have : 2 ^ (b + 1) = 2 ^ (k + 2) := rfl
    rw [this]; omega
  have hinv := heavyDecomp_invariants b child hch_lo hch_hi
  let e : Nat × Nat × BForm × BForm :=
    (φ.bSize - 2 ^ b, child.bSize - 2 ^ b, s.toPair (dyadicBalAux k))
  let ps := (heavyDecomp b child).1.map fun z => (z.1, z.2.1, z.2.2.toPair (dyadicBalAux k))
  let x := balBottom (dyadicBalAux k) (heavyDecomp b child).2
  have hx_b : x.bDepth ≤ 10 * b ∧ x.bSize ≤ 6 * 32 ^ k := by
    have hbot := hinv.2.2
    cases hbeq : (heavyDecomp b child).2 with
    | var _ | bot | top =>
        dsimp only [x]; rw [hbeq]; dsimp only [balBottom, BForm.bDepth, BForm.bSize]
        have : 1 ≤ 32 ^ k := Nat.pow_pos (by omega); omega
    | neg a =>
        rw [hbeq] at hbot; dsimp only [x]; rw [hbeq]
        have ha := dyadicBalAux_bounds k a hbot
        dsimp only [balBottom, BForm.bDepth, BForm.bSize]; omega
    | and a c | or a c | imp a c =>
        rw [hbeq] at hbot; dsimp only [x]; rw [hbeq]
        have ha := dyadicBalAux_bounds k a hbot.1
        have hc := dyadicBalAux_bounds k c hbot.2
        dsimp only [balBottom, BForm.bDepth, BForm.bSize]; omega
  have hitem : ∀ (m : Nat) (z : Nat × Nat × BForm × BForm), z ∈ e :: ps → z.1 - z.2.1 < 2 ^ (m + 1) →
      max z.2.2.1.bDepth z.2.2.2.bDepth ≤ 10 * m + 1 ∧
      max (z.2.2.1.bSize + 2) (z.2.2.2.bSize + 2) ≤ 3 * 32 ^ m + 1 := by
    intro m z hz hdiff
    have step_pair_b : ∀ (st : HeavyStep), st.sideSize < 2 ^ b → st.sideSize < 2 ^ (m + 1) →
        max (st.toPair (dyadicBalAux k)).1.bDepth (st.toPair (dyadicBalAux k)).2.bDepth ≤ 10 * m + 1 ∧
        max ((st.toPair (dyadicBalAux k)).1.bSize + 2) ((st.toPair (dyadicBalAux k)).2.bSize + 2) ≤
          3 * 32 ^ m + 1 := by
      intro st hsk hsm
      have sb : ∀ r : BForm, r.bSize < 2 ^ b → r.bSize < 2 ^ (m + 1) →
          (dyadicBalAux k r).bDepth ≤ 10 * m ∧ (dyadicBalAux k r).bSize + 2 ≤ 3 * 32 ^ m := by
        intro r hrk hrm
        by_cases hkm : k ≤ m
        · have h1 := dyadicBalAux_bounds k r hrk
          have hp : 32 ^ k ≤ 32 ^ m := Nat.pow_le_pow_right (by omega) hkm; omega
        · rw [dyadicBalAux_eq_dyadicBal k r hrk, ← dyadicBalAux_eq_dyadicBal m r hrm]
          exact dyadicBalAux_bounds m r hrm
      cases st with
      | neg =>
          dsimp only [HeavyStep.toPair, BForm.bDepth, BForm.bSize]
          have : 1 ≤ 32 ^ m := Nat.pow_pos (by omega); omega
      | andL r | andR r | orL r | orR r | impL r | impR r =>
          dsimp only [HeavyStep.sideSize] at hsk hsm
          have hr := sb r hsk hsm
          dsimp only [HeavyStep.toPair, BForm.bDepth, BForm.bSize]
          have : 1 ≤ 32 ^ m := Nat.pow_pos (by omega); omega
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact step_pair_b s hside_lt (by dsimp only [e, b] at hdiff ⊢; omega)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
      dsimp only at hdiff ⊢
      have hwi := hinv.1 w hw
      exact step_pair_b w.2.2 (by dsimp only [b] at hwi ⊢; rw [Nat.pow_succ] at hφ_hi; omega) (by omega)
  have hps_rng : ∀ y ∈ ps, 0 ≤ y.2.1 ∧ y.2.1 < y.1 ∧ y.1 ≤ e.2.1 := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have := hinv.1 z hz; dsimp only [e]; omega
  have hhi : e.1 < 0 + 2 ^ b := by rw [Nat.pow_succ] at hφ_hi; dsimp only [e, b]; omega
  have hp1 := dagBalChainCons_bounds b 0 e ps (Nat.zero_le _) (by dsimp only [e, b]; omega) hhi hps_rng hitem x
  have hpair_b : max (s.toPair dyadicBal).1.bDepth (s.toPair dyadicBal).2.bDepth ≤ 10 * b + 1 ∧
      max (s.toPair dyadicBal).1.bSize (s.toPair dyadicBal).2.bSize ≤ 3 * 32 ^ b := by
    have h1 := hitem b e (List.mem_cons_self ..) (by
      rw [Nat.pow_succ]; dsimp only [e] at hhi ⊢; omega)
    dsimp only [e] at h1
    rw [heavyStep_toPair_eq k s hside_lt] at h1; omega
  have hp2 := tfStepPairIff_bounds s dyadicBal (dyadicBal child) hpair_b
  have hφ_b_sz := bSize_dyadicBal_le φ; have hφ_b_d := bDepth_dyadicBal_le φ
  have hch_b_sz := bSize_dyadicBal_le child; have hch_b_d := bDepth_dyadicBal_le child
  have hch_log : Nat.log2 child.bSize ≤ Nat.log2 φ.bSize := nat_log2_mono (by omega)
  have hch_pow5 : child.bSize ^ 5 ≤ φ.bSize ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hpa_sz := bSize_iteForm (dyadicBal child) (s.toPair dyadicBal).1 (s.toPair dyadicBal).2
  have hpa_d := bDepth_iteForm_le (dyadicBal child) (s.toPair dyadicBal).1 (s.toPair dyadicBal).2
  have happ_b : (s.applyForm dyadicBal (dyadicBal child)).bSize ≤ 6 * φ.bSize ^ 5 + 1 ∧
      (s.applyForm dyadicBal (dyadicBal child)).bDepth ≤ 10 * Nat.log2 φ.bSize + 2 := by
    cases s with
    | neg => dsimp only [HeavyStep.applyForm, BForm.bSize, BForm.bDepth]; omega
    | andL r | andR r | orL r | orR r | impL r | impR r =>
        dsimp only [HeavyStep.sideSize] at hs_side
        have hr_sz := bSize_dyadicBal_le r; have hr_d := bDepth_dyadicBal_le r
        have hr_log : Nat.log2 r.bSize ≤ Nat.log2 φ.bSize := nat_log2_mono (by omega)
        have hr_pow5 : r.bSize ^ 5 ≤ φ.bSize ^ 5 := Nat.pow_le_pow_left (by omega) 5
        dsimp only [HeavyStep.applyForm, BForm.bSize, BForm.bDepth]; omega
  have h4_32 : 4 ^ b * 32 ^ k ≤ 256 ^ b := by
    have h1 : 32 ^ k ≤ 32 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 4 ^ b * 32 ^ k ≤ 4 ^ b * 32 ^ b := Nat.mul_le_mul_left _ h1
    rw [← Nat.mul_pow] at h2
    exact Nat.le_trans h2 (Nat.pow_le_pow_left (by omega) b)
  have h4x : 4 ^ b * x.bSize ≤ 6 * 256 ^ b := by
    have h1 := Nat.mul_le_mul_left (4 ^ b) hx_b.2
    rw [Nat.mul_left_comm] at h1; omega
  have hpos8 : 1 ≤ φ.bSize ^ 8 := Nat.pow_pos hpos_φ
  have hlog_b : b ≤ Nat.log2 φ.bSize := hlog
  have ⟨hp1_sz, hp1_d⟩ := hp1
  have ⟨hp2_sz, hp2_d⟩ := hp2
  have ⟨hx_d, hx_sz⟩ := hx_b
  have ⟨happ_sz, happ_d⟩ := happ_b
  have ⟨hpair_d, hpair_sz⟩ := hpair_b
  have hpa_sz' : (pairApply (s.toPair dyadicBal) (dyadicBal child)).bSize =
      2 * (dyadicBal child).bSize + (s.toPair dyadicBal).1.bSize +
      (s.toPair dyadicBal).2.bSize + 4 := hpa_sz
  have hpa_d' : (pairApply (s.toPair dyadicBal) (dyadicBal child)).bDepth ≤
      max (dyadicBal child).bDepth
        (max (s.toPair dyadicBal).1.bDepth (s.toPair dyadicBal).2.bDepth) + 3 := hpa_d
  constructor
  · refine Nat.le_trans (dagIffTrans_size _ _) ?_
    rw [dagProofCast_size]
    have hsym := dagIffSymm_size (dagOfTree (tfStepPairIff s dyadicBal (dyadicBal child)))
    rw [dagOfTree_size] at hsym
    have h1 : (dagBalChainCons b 0 e ps (Nat.zero_le _) (by dsimp only [e, b]; omega) hhi
        hps_rng x).dagSize ≤ 7 * 10 ^ 9 * φ.bSize ^ 8 := by omega
    have h2 : (dagIffSymm (dagOfTree (tfStepPairIff s dyadicBal (dyadicBal child)))).dagSize ≤
        10 ^ 9 * φ.bSize ^ 8 := by omega
    dsimp only [b, e, ps, x] at h1
    omega
  · refine Nat.le_trans (dagIffTrans_depth _ _) ?_
    rw [dagProofCast_depth]
    have hsym := dagIffSymm_depth (dagOfTree (tfStepPairIff s dyadicBal (dyadicBal child)))
    rw [dagOfTree_depth] at hsym
    have h1 : (dagBalChainCons b 0 e ps (Nat.zero_le _) (by dsimp only [e, b]; omega) hhi
        hps_rng x).dagMaxDepth ≤ 13 * Nat.log2 φ.bSize + 70 := by omega
    have h2 : (dagIffSymm (dagOfTree (tfStepPairIff s dyadicBal (dyadicBal child)))).dagMaxDepth ≤
        13 * Nat.log2 φ.bSize + 95 := by omega
    dsimp only [b, e, ps, x] at h1
    omega

/-- Helper: `dyadicBal φ = balBottom dyadicBal φ` when all immediate children have size `< 2 ^ bRank φ`. -/
private theorem dyadicBal_eq_of_light (φ : BForm) (k : Nat) (hφ_hi : φ.bSize < 2 ^ (k + 2))
    (hφ_ge : 2 ^ (k + 1) ≤ φ.bSize) (hdecomp : heavyDecomp (k + 1) φ = ([], φ)) :
    dyadicBal φ = balBottom (dyadicBalAux k) φ := by
  rw [← dyadicBalAux_eq_dyadicBal (k + 1) φ hφ_hi]
  dsimp only [dyadicBalAux]
  simp only [show ¬(φ.bSize < 2 ^ (k + 1)) by omega, ↓reduceIte, hdecomp, List.map_nil, balChain_nil,
    optApply]

/-- Log-depth, polynomial-size DAG Frege homomorphism for negation:
`⊢ dyadicBal (¬a) ↔ ¬(dyadicBal a)`. -/
def dagDyadicBal_neg (a : BForm) :
    DAGFregeProof ((dyadicBal (.neg a)).iff (.neg (dyadicBal a))) :=
  let φ := BForm.neg a
  have hpos : 2 ≤ φ.bSize := by dsimp only [φ, BForm.bSize]; have := a.bSize_pos; omega
  have hr : 1 ≤ bRank φ := (Nat.le_log2 (by omega)).mpr hpos
  let k := bRank φ - 1
  have hge : 2 ^ (k + 1) ≤ φ.bSize := by
    have : k + 1 = bRank φ := by omega
    rw [this]; exact two_pow_bRank_le φ
  have hhi : φ.bSize < 2 ^ (k + 2) := by
    have : k + 2 = bRank φ + 1 := by omega
    rw [this]; exact bSize_lt_two_pow_bRank_succ φ
  if ha : 2 ^ (k + 1) ≤ a.bSize then
    dagDyadicBal_step k φ a .neg hhi ha (by dsimp [φ, BForm.bSize]; omega)
      (by dsimp [φ, HeavyStep.sideSize, BForm.bSize]; omega)
      (by dsimp only [φ, heavyDecomp, BForm.bSize]; simp only [ha, ↓reduceIte])
  else
    have heq : dyadicBal φ = .neg (dyadicBal a) := by
      have h1 := dyadicBal_eq_of_light φ k hhi hge
        (by dsimp only [φ, heavyDecomp]; simp only [ha, ↓reduceIte])
      dsimp only [φ, balBottom] at h1
      rw [dyadicBalAux_eq_dyadicBal k a (by omega)] at h1; exact h1
    dagProofCast (congrArg (fun u => u.iff (.neg (dyadicBal a))) heq.symm)
      (dagIffRefl (.neg (dyadicBal a)))

/-- Size and depth bounds for `dagDyadicBal_neg`. -/
theorem dagDyadicBal_neg_bounds (a : BForm) :
    (dagDyadicBal_neg a).dagSize ≤ 10 ^ 10 * (BForm.neg a).bSize ^ 8 ∧
    (dagDyadicBal_neg a).dagMaxDepth ≤ 13 * Nat.log2 (BForm.neg a).bSize + 95 := by
  dsimp only [dagDyadicBal_neg]
  by_cases ha : 2 ^ (bRank (.neg a) - 1 + 1) ≤ a.bSize
  · simp only [ha, ↓reduceDIte]
    exact dagDyadicBal_step_bounds _ _ _ _ _ _ _ _ _
  · simp only [ha, ↓reduceDIte]
    rw [dagProofCast_size, dagProofCast_depth]
    have hs := dagIffRefl_size (.neg (dyadicBal a))
    have hd := dagIffRefl_depth (.neg (dyadicBal a))
    have ha_sz := bSize_dyadicBal_le a; have ha_d := bDepth_dyadicBal_le a
    have ha_log : Nat.log2 a.bSize ≤ Nat.log2 (BForm.neg a).bSize :=
      nat_log2_mono (by dsimp [BForm.bSize]; omega)
    have hpow : a.bSize ^ 5 ≤ (BForm.neg a).bSize ^ 8 :=
      Nat.le_trans (Nat.pow_le_pow_left (by dsimp [BForm.bSize]; omega) 5)
        (Nat.pow_le_pow_right (BForm.neg a).bSize_pos (by omega))
    have hpos8 : 1 ≤ (BForm.neg a).bSize ^ 8 := Nat.pow_pos (BForm.neg a).bSize_pos
    dsimp only [BForm.bSize, BForm.bDepth] at hs hd hpow hpos8 ha_log ⊢
    exact ⟨Nat.le_trans hs (by omega), Nat.le_trans hd (by omega)⟩

/-- Log-depth, polynomial-size DAG Frege homomorphism for binary connectives (`and`, `or`, `imp`). -/
private def dagDyadicBal_bin (op : BForm → BForm → BForm) (sL sR : BForm → HeavyStep)
    (a b : BForm)
    (hsz : (op a b).bSize = a.bSize + b.bSize + 1)
    (hsideL : (sL b).sideSize = b.bSize) (hsideR : (sR a).sideSize = a.bSize)
    (happL : (sL b).applyForm dyadicBal (dyadicBal a) = op (dyadicBal a) (dyadicBal b))
    (happR : (sR a).applyForm dyadicBal (dyadicBal b) = op (dyadicBal a) (dyadicBal b))
    (hdec : ∀ k, heavyDecomp (k + 1) (op a b) =
      if 2 ^ (k + 1) ≤ a.bSize then
        ((a.bSize + b.bSize + 1 - 2 ^ (k + 1), a.bSize - 2 ^ (k + 1), sL b) ::
          (heavyDecomp (k + 1) a).1, (heavyDecomp (k + 1) a).2)
      else if 2 ^ (k + 1) ≤ b.bSize then
        ((a.bSize + b.bSize + 1 - 2 ^ (k + 1), b.bSize - 2 ^ (k + 1), sR a) ::
          (heavyDecomp (k + 1) b).1, (heavyDecomp (k + 1) b).2)
      else ([], op a b))
    (hbot : ∀ f, balBottom f (op a b) = op (f a) (f b)) :
    DAGFregeProof ((dyadicBal (op a b)).iff (op (dyadicBal a) (dyadicBal b))) :=
  let φ := op a b
  have hpos : 2 ≤ φ.bSize := by dsimp only [φ]; have := a.bSize_pos; have := b.bSize_pos; omega
  have hr : 1 ≤ bRank φ := (Nat.le_log2 (by omega)).mpr hpos
  let k := bRank φ - 1
  have hge : 2 ^ (k + 1) ≤ φ.bSize := by
    have : k + 1 = bRank φ := by omega
    rw [this]; exact two_pow_bRank_le φ
  have hhi : φ.bSize < 2 ^ (k + 2) := by
    have : k + 2 = bRank φ + 1 := by omega
    rw [this]; exact bSize_lt_two_pow_bRank_succ φ
  if ha : 2 ^ (k + 1) ≤ a.bSize then
    dagProofCast (congrArg (fun u => (dyadicBal φ).iff u) happL)
      (dagDyadicBal_step k φ a (sL b) hhi ha (by dsimp only [φ]; have := b.bSize_pos; omega)
        (by dsimp only [φ]; omega)
        (by dsimp only [φ]; rw [hdec k]; simp only [ha, ↓reduceIte, hsz]))
  else if hb : 2 ^ (k + 1) ≤ b.bSize then
    dagProofCast (congrArg (fun u => (dyadicBal φ).iff u) happR)
      (dagDyadicBal_step k φ b (sR a) hhi hb (by dsimp only [φ]; have := a.bSize_pos; omega)
        (by dsimp only [φ]; omega)
        (by dsimp only [φ]; rw [hdec k]; simp only [ha, hb, ↓reduceIte, hsz]))
  else
    have heq : dyadicBal φ = op (dyadicBal a) (dyadicBal b) := by
      have h1 := dyadicBal_eq_of_light φ k hhi hge
        (by dsimp only [φ]; rw [hdec k]; simp only [ha, hb, ↓reduceIte])
      rw [hbot, dyadicBalAux_eq_dyadicBal k a (by omega),
        dyadicBalAux_eq_dyadicBal k b (by omega)] at h1
      exact h1
    dagProofCast (congrArg (fun u => u.iff (op (dyadicBal a) (dyadicBal b))) heq.symm)
      (dagIffRefl (op (dyadicBal a) (dyadicBal b)))

/-- Size and depth bounds for `dagDyadicBal_bin`. -/
private theorem dagDyadicBal_bin_bounds (op : BForm → BForm → BForm) (sL sR : BForm → HeavyStep)
    (a b : BForm)
    (hsz : (op a b).bSize = a.bSize + b.bSize + 1)
    (hsz_op : ∀ x y, (op x y).bSize = x.bSize + y.bSize + 1)
    (hd_op : ∀ x y, (op x y).bDepth = max x.bDepth y.bDepth + 1)
    (hsideL : (sL b).sideSize = b.bSize) (hsideR : (sR a).sideSize = a.bSize)
    (happL : (sL b).applyForm dyadicBal (dyadicBal a) = op (dyadicBal a) (dyadicBal b))
    (happR : (sR a).applyForm dyadicBal (dyadicBal b) = op (dyadicBal a) (dyadicBal b))
    (hdec : ∀ k, heavyDecomp (k + 1) (op a b) =
      if 2 ^ (k + 1) ≤ a.bSize then
        ((a.bSize + b.bSize + 1 - 2 ^ (k + 1), a.bSize - 2 ^ (k + 1), sL b) ::
          (heavyDecomp (k + 1) a).1, (heavyDecomp (k + 1) a).2)
      else if 2 ^ (k + 1) ≤ b.bSize then
        ((a.bSize + b.bSize + 1 - 2 ^ (k + 1), b.bSize - 2 ^ (k + 1), sR a) ::
          (heavyDecomp (k + 1) b).1, (heavyDecomp (k + 1) b).2)
      else ([], op a b))
    (hbot : ∀ f, balBottom f (op a b) = op (f a) (f b)) :
    (dagDyadicBal_bin op sL sR a b hsz hsideL hsideR happL happR hdec hbot).dagSize ≤
      10 ^ 10 * (op a b).bSize ^ 8 ∧
    (dagDyadicBal_bin op sL sR a b hsz hsideL hsideR happL happR hdec hbot).dagMaxDepth ≤
      13 * Nat.log2 (op a b).bSize + 95 := by
  dsimp only [dagDyadicBal_bin]
  split
  · rw [dagProofCast_size, dagProofCast_depth]
    exact dagDyadicBal_step_bounds _ _ _ _ _ _ _ _ _
  · split
    · rw [dagProofCast_size, dagProofCast_depth]
      exact dagDyadicBal_step_bounds _ _ _ _ _ _ _ _ _
    · rw [dagProofCast_size, dagProofCast_depth]
      have hs := dagIffRefl_size (op (dyadicBal a) (dyadicBal b))
      have hd := dagIffRefl_depth (op (dyadicBal a) (dyadicBal b))
      rw [hsz_op] at hs; rw [hd_op] at hd
      have ha_sz := bSize_dyadicBal_le a; have hb_sz := bSize_dyadicBal_le b
      have ha_d := bDepth_dyadicBal_le a; have hb_d := bDepth_dyadicBal_le b
      have hlog_a : Nat.log2 a.bSize ≤ Nat.log2 (op a b).bSize := nat_log2_mono (by omega)
      have hlog_b : Nat.log2 b.bSize ≤ Nat.log2 (op a b).bSize := nat_log2_mono (by omega)
      have hpa : a.bSize ^ 5 ≤ (op a b).bSize ^ 8 :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) 5)
          (Nat.pow_le_pow_right (op a b).bSize_pos (by omega))
      have hpb : b.bSize ^ 5 ≤ (op a b).bSize ^ 8 :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) 5)
          (Nat.pow_le_pow_right (op a b).bSize_pos (by omega))
      have hpos : 1 ≤ (op a b).bSize ^ 8 := Nat.pow_pos (op a b).bSize_pos
      exact ⟨Nat.le_trans hs (by omega), Nat.le_trans hd (by omega)⟩

/-- Log-depth, polynomial-size DAG Frege homomorphism for conjunction:
`⊢ dyadicBal (a ∧ b) ↔ dyadicBal a ∧ dyadicBal b`. -/
def dagDyadicBal_and (a b : BForm) :
    DAGFregeProof ((dyadicBal (.and a b)).iff (.and (dyadicBal a) (dyadicBal b))) :=
  dagDyadicBal_bin BForm.and HeavyStep.andL HeavyStep.andR a b rfl rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl)

/-- Size and depth bounds for `dagDyadicBal_and`. -/
theorem dagDyadicBal_and_bounds (a b : BForm) :
    (dagDyadicBal_and a b).dagSize ≤ 10 ^ 10 * (BForm.and a b).bSize ^ 8 ∧
    (dagDyadicBal_and a b).dagMaxDepth ≤ 13 * Nat.log2 (BForm.and a b).bSize + 95 :=
  dagDyadicBal_bin_bounds BForm.and HeavyStep.andL HeavyStep.andR a b rfl (fun _ _ => rfl)
    (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- Log-depth, polynomial-size DAG Frege homomorphism for disjunction:
`⊢ dyadicBal (a ∨ b) ↔ dyadicBal a ∨ dyadicBal b`. -/
def dagDyadicBal_or (a b : BForm) :
    DAGFregeProof ((dyadicBal (.or a b)).iff (.or (dyadicBal a) (dyadicBal b))) :=
  dagDyadicBal_bin BForm.or HeavyStep.orL HeavyStep.orR a b rfl rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl)

/-- Size and depth bounds for `dagDyadicBal_or`. -/
theorem dagDyadicBal_or_bounds (a b : BForm) :
    (dagDyadicBal_or a b).dagSize ≤ 10 ^ 10 * (BForm.or a b).bSize ^ 8 ∧
    (dagDyadicBal_or a b).dagMaxDepth ≤ 13 * Nat.log2 (BForm.or a b).bSize + 95 :=
  dagDyadicBal_bin_bounds BForm.or HeavyStep.orL HeavyStep.orR a b rfl (fun _ _ => rfl)
    (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- Log-depth, polynomial-size DAG Frege homomorphism for implication:
`⊢ dyadicBal (a → b) ↔ (dyadicBal a → dyadicBal b)`. -/
def dagDyadicBal_imp (a b : BForm) :
    DAGFregeProof ((dyadicBal (.imp a b)).iff (.imp (dyadicBal a) (dyadicBal b))) :=
  dagDyadicBal_bin BForm.imp HeavyStep.impL HeavyStep.impR a b rfl rfl rfl rfl rfl
    (fun _ => rfl) (fun _ => rfl)

/-- Size and depth bounds for `dagDyadicBal_imp`. -/
theorem dagDyadicBal_imp_bounds (a b : BForm) :
    (dagDyadicBal_imp a b).dagSize ≤ 10 ^ 10 * (BForm.imp a b).bSize ^ 8 ∧
    (dagDyadicBal_imp a b).dagMaxDepth ≤ 13 * Nat.log2 (BForm.imp a b).bSize + 95 :=
  dagDyadicBal_bin_bounds BForm.imp HeavyStep.impL HeavyStep.impR a b rfl (fun _ _ => rfl)
    (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)

attribute [irreducible] dagDyadicBal_neg dagDyadicBal_and dagDyadicBal_or dagDyadicBal_imp

/-- Formula pattern for uniform structural unpacking of `dyadicBal` over arbitrary connectives. -/
private inductive BalPat where
  | leaf (φ : BForm)
  | bot
  | top
  | neg (p : BalPat)
  | and (p q : BalPat)
  | or (p q : BalPat)
  | imp (p q : BalPat)

/-- Evaluate a `BalPat` with original leaf formulas. -/
private def BalPat.eval : BalPat → BForm
  | .leaf φ => φ
  | .bot => .bot
  | .top => .top
  | .neg p => .neg p.eval
  | .and p q => .and p.eval q.eval
  | .or p q => .or p.eval q.eval
  | .imp p q => .imp p.eval q.eval

/-- Evaluate a `BalPat` with `dyadicBal` applied at every leaf. -/
private def BalPat.evalBal : BalPat → BForm
  | .leaf φ => dyadicBal φ
  | .bot => .bot
  | .top => .top
  | .neg p => .neg p.evalBal
  | .and p q => .and p.evalBal q.evalBal
  | .or p q => .or p.evalBal q.evalBal
  | .imp p q => .imp p.evalBal q.evalBal

/-- Size bound: `p.evalBal.bSize ≤ 3 * p.eval.bSize ^ 5`. -/
private theorem BalPat.evalBal_bSize_le : ∀ (p : BalPat), p.evalBal.bSize ≤ 3 * p.eval.bSize ^ 5
  | .leaf φ => bSize_dyadicBal_le φ
  | .bot => by decide
  | .top => by decide
  | .neg p => by
      have ih := p.evalBal_bSize_le
      have hpow : p.eval.bSize ^ 5 ≤ (p.eval.bSize + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have hgt : p.eval.bSize ^ 5 + 1 ≤ (p.eval.bSize + 1) ^ 5 := by
        have hp := p.eval.bSize_pos
        have : (p.eval.bSize + 1) ^ 5 = (p.eval.bSize + 1) * (p.eval.bSize + 1) ^ 4 := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have h4 : 1 ≤ (p.eval.bSize + 1) ^ 4 := Nat.pow_pos (by omega)
        have h4' : p.eval.bSize ^ 4 ≤ (p.eval.bSize + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have h5 : p.eval.bSize * p.eval.bSize ^ 4 = p.eval.bSize ^ 5 := by
          symm; rw [Nat.pow_succ, Nat.mul_comm]
        have hm := Nat.mul_le_mul_left p.eval.bSize h4'
        rw [this, Nat.add_mul, Nat.one_mul]; omega
      dsimp only [BalPat.evalBal, BalPat.eval, BForm.bSize]; omega
  | .and p q | .or p q | .imp p q => by
      have ihp := p.evalBal_bSize_le; have ihq := q.evalBal_bSize_le
      have hpos_p := p.eval.bSize_pos; have hpos_q := q.eval.bSize_pos
      have hadd : p.eval.bSize ^ 5 + q.eval.bSize ^ 5 + 1 ≤ (p.eval.bSize + q.eval.bSize + 1) ^ 5 := by
        let a := p.eval.bSize; let b := q.eval.bSize; let s := a + b + 1
        have ha4 : a ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hb4 : b ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hs4 : 1 ≤ s ^ 4 := Nat.pow_pos (by omega)
        have hma : a * a ^ 4 ≤ a * s ^ 4 := Nat.mul_le_mul_left a ha4
        have hmb : b * b ^ 4 ≤ b * s ^ 4 := Nat.mul_le_mul_left b hb4
        have ha5 : a * a ^ 4 = a ^ 5 := by symm; rw [Nat.pow_succ, Nat.mul_comm]
        have hb5 : b * b ^ 4 = b ^ 5 := by symm; rw [Nat.pow_succ, Nat.mul_comm]
        have hs5 : s ^ 5 = s * s ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
        have hsd : s * s ^ 4 = a * s ^ 4 + b * s ^ 4 + s ^ 4 := by
          dsimp only [s]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have hres : a ^ 5 + b ^ 5 + 1 ≤ s ^ 5 := by omega
        exact hres
      dsimp only [BalPat.evalBal, BalPat.eval, BForm.bSize]; omega

/-- Structural DAG Frege proof of `dyadicBal p.eval ↔ p.evalBal` for any `BalPat`. -/
private def dagDyadicBal_pat : (p : BalPat) → DAGFregeProof ((dyadicBal p.eval).iff p.evalBal)
  | .leaf φ => dagIffRefl (dyadicBal φ)
  | .bot => dagProofCast (congrArg (fun u => u.iff .bot) (dyadicBal_of_bSize_one rfl).symm)
      (dagIffRefl .bot)
  | .top => dagProofCast (congrArg (fun u => u.iff .top) (dyadicBal_of_bSize_one rfl).symm)
      (dagIffRefl .top)
  | .neg p => dagIffTrans (dagDyadicBal_neg p.eval) (dagCongNeg (dagDyadicBal_pat p))
  | .and p q =>
      dagIffTrans (dagDyadicBal_and p.eval q.eval)
        (dagCongAnd (dagDyadicBal_pat p) (dagDyadicBal_pat q))
  | .or p q =>
      dagIffTrans (dagDyadicBal_or p.eval q.eval)
        (dagCongOr (dagDyadicBal_pat p) (dagDyadicBal_pat q))
  | .imp p q =>
      dagIffTrans (dagDyadicBal_imp p.eval q.eval)
        (dagCongImp (dagDyadicBal_pat p) (dagDyadicBal_pat q))

/-- Shared binary-connective step for `dagDyadicBal_pat_bounds`. -/
private theorem dagDyadicBal_pat_bin_step (op : BForm → BForm → BForm)
    (hopSz : ∀ x y, (op x y).bSize = x.bSize + y.bSize + 1)
    (hopD : ∀ x y, (op x y).bDepth = max x.bDepth y.bDepth + 1)
    (p q : BalPat) (N D : Nat)
    (hN : p.eval.bSize + q.eval.bSize + 1 ≤ N)
    (hD1 : 13 * Nat.log2 N + 100 ≤ D)
    (hD2 : max p.evalBal.bDepth q.evalBal.bDepth + 1 ≤ D)
    (hstep : DAGFregeProof ((dyadicBal (op p.eval q.eval)).iff (op (dyadicBal p.eval) (dyadicBal q.eval))))
    (hst : hstep.dagSize ≤ 10 ^ 10 * (op p.eval q.eval).bSize ^ 8 ∧
      hstep.dagMaxDepth ≤ 13 * Nat.log2 (op p.eval q.eval).bSize + 95)
    (hcong : DAGFregeProof ((op (dyadicBal p.eval) (dyadicBal q.eval)).iff (op p.evalBal q.evalBal)))
    (hcg : hcong.dagSize ≤ (dagDyadicBal_pat p).dagSize + (dagDyadicBal_pat q).dagSize +
        100100 * ((dyadicBal p.eval).bSize + p.evalBal.bSize +
          (dyadicBal q.eval).bSize + q.evalBal.bSize) + 150100 ∧
      hcong.dagMaxDepth ≤ max (max (dagDyadicBal_pat p).dagMaxDepth (dagDyadicBal_pat q).dagMaxDepth)
        (max (max (dyadicBal p.eval).bDepth p.evalBal.bDepth)
          (max (dyadicBal q.eval).bDepth q.evalBal.bDepth) + 25))
    (ihp : (dagDyadicBal_pat p).dagSize ≤ p.eval.bSize * (2 * 10 ^ 10 * N ^ 8) ∧
      (dagDyadicBal_pat p).dagMaxDepth ≤ D + 30)
    (ihq : (dagDyadicBal_pat q).dagSize ≤ q.eval.bSize * (2 * 10 ^ 10 * N ^ 8) ∧
      (dagDyadicBal_pat q).dagMaxDepth ≤ D + 30) :
    (dagIffTrans hstep hcong).dagSize ≤ (p.eval.bSize + q.eval.bSize + 1) * (2 * 10 ^ 10 * N ^ 8) ∧
    (dagIffTrans hstep hcong).dagMaxDepth ≤ D + 30 := by
  have htr_sz := dagIffTrans_size hstep hcong
  have htr_d := dagIffTrans_depth hstep hcong
  have hpos : 1 ≤ N := Nat.le_trans p.eval.bSize_pos (by omega)
  have hpos8 : 1 ≤ N ^ 8 := Nat.pow_pos hpos
  have hlog : Nat.log2 (p.eval.bSize + q.eval.bSize + 1) ≤ Nat.log2 N := nat_log2_mono hN
  have hlogp : Nat.log2 p.eval.bSize ≤ Nat.log2 N := nat_log2_mono (by omega)
  have hlogq : Nat.log2 q.eval.bSize ≤ Nat.log2 N := nat_log2_mono (by omega)
  have hpow8 : (p.eval.bSize + q.eval.bSize + 1) ^ 8 ≤ N ^ 8 := Nat.pow_le_pow_left hN 8
  have hpow5 : (p.eval.bSize + q.eval.bSize + 1) ^ 5 ≤ N ^ 8 :=
    Nat.le_trans (Nat.pow_le_pow_left hN 5) (Nat.pow_le_pow_right hpos (by omega))
  have hpp5 : p.eval.bSize ^ 5 ≤ N ^ 8 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
  have hpq5 : q.eval.bSize ^ 5 ≤ N ^ 8 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
  have hbp_sz := bSize_dyadicBal_le p.eval; have hbp_d := bDepth_dyadicBal_le p.eval
  have hbq_sz := bSize_dyadicBal_le q.eval; have hbq_d := bDepth_dyadicBal_le q.eval
  have hbn_sz := bSize_dyadicBal_le (op p.eval q.eval)
  have hbn_d := bDepth_dyadicBal_le (op p.eval q.eval)
  have hebp := p.evalBal_bSize_le; have hebq := q.evalBal_bSize_le
  rw [hopSz] at hst hbn_sz hbn_d
  constructor
  · rw [hopSz, hopSz] at htr_sz
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans htr_sz (by omega)
  · rw [hopD, hopD] at htr_d
    have hcg2 := hcg.2; have ihp2 := ihp.2; have ihq2 := ihq.2; have hst2 := hst.2
    clear htr_sz hcg ihp ihq hst hbp_sz hbq_sz hbn_sz hebp hebq hpow8 hpow5 hpp5 hpq5 hpos8
    have hmx1 : max (dyadicBal p.eval).bDepth p.evalBal.bDepth ≤ D :=
      Nat.max_le.mpr ⟨Nat.le_trans hbp_d (by omega), by omega⟩
    have hmx2 : max (dyadicBal q.eval).bDepth q.evalBal.bDepth ≤ D :=
      Nat.max_le.mpr ⟨Nat.le_trans hbq_d (by omega), by omega⟩
    have hcg_d : hcong.dagMaxDepth ≤ D + 30 :=
      Nat.le_trans hcg2 (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨ihp2, ihq2⟩,
        (Nat.add_le_add_right (Nat.max_le.mpr ⟨hmx1, hmx2⟩) 25).trans (by omega)⟩)
    have hst_d : hstep.dagMaxDepth ≤ D + 30 := Nat.le_trans hst2 (by omega)
    have hbd1 : (dyadicBal (op p.eval q.eval)).bDepth ≤ D :=
      Nat.le_trans hbn_d (by omega)
    have hbd2 : max (dyadicBal p.eval).bDepth (dyadicBal q.eval).bDepth + 1 ≤ D := by
      have : max (dyadicBal p.eval).bDepth (dyadicBal q.eval).bDepth ≤ D - 1 :=
        Nat.max_le.mpr ⟨Nat.le_trans hbp_d (by omega), Nat.le_trans hbq_d (by omega)⟩
      omega
    have hbd3 : max p.evalBal.bDepth q.evalBal.bDepth + 1 ≤ D := hD2
    have hbd_all : max (dyadicBal (op p.eval q.eval)).bDepth
        (max (max (dyadicBal p.eval).bDepth (dyadicBal q.eval).bDepth + 1)
          (max p.evalBal.bDepth q.evalBal.bDepth + 1)) + 16 ≤ D + 30 :=
      (Nat.add_le_add_right (Nat.max_le.mpr ⟨hbd1, Nat.max_le.mpr ⟨hbd2, hbd3⟩⟩) 16).trans
        (by omega)
    exact Nat.le_trans htr_d (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hst_d, hcg_d⟩, hbd_all⟩)

/-- Uniform linear-in-`p.eval.bSize` size bound and `O(log N)` depth bound for `dagDyadicBal_pat`. -/
private theorem dagDyadicBal_pat_bounds :
    ∀ (p : BalPat) (N D : Nat),
      p.eval.bSize ≤ N →
      13 * Nat.log2 N + 100 ≤ D →
      p.evalBal.bDepth ≤ D →
      (dagDyadicBal_pat p).dagSize ≤ p.eval.bSize * (2 * 10 ^ 10 * N ^ 8) ∧
      (dagDyadicBal_pat p).dagMaxDepth ≤ D + 30
  | .leaf φ, N, D, hN, hD1, hD2 => by
      dsimp only [dagDyadicBal_pat, BalPat.eval, BalPat.evalBal] at hN hD2 ⊢
      have hs := dagIffRefl_size (dyadicBal φ); have hd := dagIffRefl_depth (dyadicBal φ)
      have hφ := bSize_dyadicBal_le φ
      have hpos : 1 ≤ N := Nat.le_trans φ.bSize_pos hN
      have hpow58 : φ.bSize ^ 5 ≤ N ^ 8 :=
        Nat.le_trans (Nat.pow_le_pow_left hN 5) (Nat.pow_le_pow_right hpos (by omega))
      have hmul : 2 * 10 ^ 10 * N ^ 8 ≤ φ.bSize * (2 * 10 ^ 10 * N ^ 8) :=
        Nat.le_mul_of_pos_left _ φ.bSize_pos
      have hpos8 : 1 ≤ N ^ 8 := Nat.pow_pos hpos
      exact ⟨Nat.le_trans hs (by omega), Nat.le_trans hd (by omega)⟩
  | .bot, N, D, hN, hD1, _ => by
      dsimp only [dagDyadicBal_pat, BalPat.eval, BalPat.evalBal, BForm.bSize] at hN ⊢
      rw [dagProofCast_size, dagProofCast_depth]
      have hs := dagIffRefl_size .bot; have hd := dagIffRefl_depth .bot
      have hpos8 : 1 ≤ N ^ 8 := Nat.pow_pos (by omega)
      dsimp only [BForm.bSize, BForm.bDepth] at hs hd
      exact ⟨Nat.le_trans hs (by omega), Nat.le_trans hd (by omega)⟩
  | .top, N, D, hN, hD1, _ => by
      dsimp only [dagDyadicBal_pat, BalPat.eval, BalPat.evalBal, BForm.bSize] at hN ⊢
      rw [dagProofCast_size, dagProofCast_depth]
      have hs := dagIffRefl_size .top; have hd := dagIffRefl_depth .top
      have hpos8 : 1 ≤ N ^ 8 := Nat.pow_pos (by omega)
      dsimp only [BForm.bSize, BForm.bDepth] at hs hd
      exact ⟨Nat.le_trans hs (by omega), Nat.le_trans hd (by omega)⟩
  | .neg p, N, D, hN, hD1, hD2 => by
      dsimp only [dagDyadicBal_pat, BalPat.eval, BalPat.evalBal, BForm.bSize, BForm.bDepth] at hN hD2 ⊢
      have ih := dagDyadicBal_pat_bounds p N D (by omega) hD1 (by omega)
      have hst := dagDyadicBal_neg_bounds p.eval
      have hcg := dagCongNeg_bounds (dagDyadicBal_pat p)
      have htr_sz := dagIffTrans_size (dagDyadicBal_neg p.eval) (dagCongNeg (dagDyadicBal_pat p))
      have htr_d := dagIffTrans_depth (dagDyadicBal_neg p.eval) (dagCongNeg (dagDyadicBal_pat p))
      have hpos : 1 ≤ N := Nat.le_trans p.eval.bSize_pos (by omega)
      have hpos8 : 1 ≤ N ^ 8 := Nat.pow_pos hpos
      have hlog : Nat.log2 (p.eval.bSize + 1) ≤ Nat.log2 N := nat_log2_mono hN
      have hlogp : Nat.log2 p.eval.bSize ≤ Nat.log2 N := nat_log2_mono (by omega)
      have hpow8 : (p.eval.bSize + 1) ^ 8 ≤ N ^ 8 := Nat.pow_le_pow_left hN 8
      have hpow5 : (p.eval.bSize + 1) ^ 5 ≤ N ^ 8 :=
        Nat.le_trans (Nat.pow_le_pow_left hN 5) (Nat.pow_le_pow_right hpos (by omega))
      have hbp_sz := bSize_dyadicBal_le p.eval; have hbp_d := bDepth_dyadicBal_le p.eval
      have hbn_sz := bSize_dyadicBal_le (.neg p.eval); have hbn_d := bDepth_dyadicBal_le (.neg p.eval)
      have heb_sz := p.evalBal_bSize_le
      have hpp5 : p.eval.bSize ^ 5 ≤ N ^ 8 :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
      constructor
      · rw [Nat.add_mul, Nat.one_mul]
        dsimp only [BForm.bSize] at hst htr_sz hbn_sz
        exact Nat.le_trans htr_sz (by omega)
      · dsimp only [BForm.bSize, BForm.bDepth] at hst htr_d hbn_d
        exact Nat.le_trans htr_d (Nat.max_le.mpr ⟨Nat.max_le.mpr
          ⟨Nat.le_trans hst.2 (by omega), Nat.le_trans hcg.2 (Nat.max_le.mpr ⟨ih.2, by omega⟩)⟩,
          by omega⟩)
  | .and p q, N, D, hN, hD1, hD2 => by
      dsimp only [dagDyadicBal_pat, BalPat.eval, BalPat.evalBal, BForm.bSize, BForm.bDepth] at hN hD2 ⊢
      exact dagDyadicBal_pat_bin_step BForm.and (fun _ _ => rfl) (fun _ _ => rfl) p q N D hN hD1 hD2
        (dagDyadicBal_and p.eval q.eval) (dagDyadicBal_and_bounds p.eval q.eval)
        (dagCongAnd (dagDyadicBal_pat p) (dagDyadicBal_pat q))
        (dagCongAnd_bounds (dagDyadicBal_pat p) (dagDyadicBal_pat q))
        (dagDyadicBal_pat_bounds p N D (by omega) hD1 (by omega))
        (dagDyadicBal_pat_bounds q N D (by omega) hD1 (by omega))
  | .or p q, N, D, hN, hD1, hD2 => by
      dsimp only [dagDyadicBal_pat, BalPat.eval, BalPat.evalBal, BForm.bSize, BForm.bDepth] at hN hD2 ⊢
      exact dagDyadicBal_pat_bin_step BForm.or (fun _ _ => rfl) (fun _ _ => rfl) p q N D hN hD1 hD2
        (dagDyadicBal_or p.eval q.eval) (dagDyadicBal_or_bounds p.eval q.eval)
        (dagCongOr (dagDyadicBal_pat p) (dagDyadicBal_pat q))
        (dagCongOr_bounds (dagDyadicBal_pat p) (dagDyadicBal_pat q))
        (dagDyadicBal_pat_bounds p N D (by omega) hD1 (by omega))
        (dagDyadicBal_pat_bounds q N D (by omega) hD1 (by omega))
  | .imp p q, N, D, hN, hD1, hD2 => by
      dsimp only [dagDyadicBal_pat, BalPat.eval, BalPat.evalBal, BForm.bSize, BForm.bDepth] at hN hD2 ⊢
      exact dagDyadicBal_pat_bin_step BForm.imp (fun _ _ => rfl) (fun _ _ => rfl) p q N D hN hD1 hD2
        (dagDyadicBal_imp p.eval q.eval) (dagDyadicBal_imp_bounds p.eval q.eval)
        (dagCongImp (dagDyadicBal_pat p) (dagDyadicBal_pat q))
        (dagCongImp_bounds (dagDyadicBal_pat p) (dagDyadicBal_pat q))
        (dagDyadicBal_pat_bounds p N D (by omega) hD1 (by omega))
        (dagDyadicBal_pat_bounds q N D (by omega) hD1 (by omega))

/-- Convert any formula into a `BalPat` whose `eval` and `evalBal` both equal the formula. -/
private def BalPat.ofBForm : BForm → BalPat
  | .var n => .leaf (.var n)
  | .bot => .bot
  | .top => .top
  | .neg a => .neg (ofBForm a)
  | .and a b => .and (ofBForm a) (ofBForm b)
  | .or a b => .or (ofBForm a) (ofBForm b)
  | .imp a b => .imp (ofBForm a) (ofBForm b)

private theorem BalPat.ofBForm_eval : ∀ φ : BForm, (BalPat.ofBForm φ).eval = φ
  | .var _ | .bot | .top => rfl
  | .neg a => congrArg BForm.neg (ofBForm_eval a)
  | .and a b => congrArg2 BForm.and (ofBForm_eval a) (ofBForm_eval b)
  | .or a b => congrArg2 BForm.or (ofBForm_eval a) (ofBForm_eval b)
  | .imp a b => congrArg2 BForm.imp (ofBForm_eval a) (ofBForm_eval b)

private theorem BalPat.ofBForm_evalBal : ∀ φ : BForm, (BalPat.ofBForm φ).evalBal = φ
  | .var _ => dyadicBal_of_bSize_one rfl
  | .bot | .top => rfl
  | .neg a => congrArg BForm.neg (ofBForm_evalBal a)
  | .and a b => congrArg2 BForm.and (ofBForm_evalBal a) (ofBForm_evalBal b)
  | .or a b => congrArg2 BForm.or (ofBForm_evalBal a) (ofBForm_evalBal b)
  | .imp a b => congrArg2 BForm.imp (ofBForm_evalBal a) (ofBForm_evalBal b)

/-- Structural `DAGFregeProof` of `dyadicBal φ ↔ φ`, whose depth stays bounded by
`max φ.bDepth (13 * Nat.log2 φ.bSize + 100) + 30`. -/
def dagDyadicBalIffSelf (φ : BForm) : DAGFregeProof ((dyadicBal φ).iff φ) :=
  dagProofCast (congrArg2 BForm.iff
    (congrArg dyadicBal (BalPat.ofBForm_eval φ)) (BalPat.ofBForm_evalBal φ))
    (dagDyadicBal_pat (BalPat.ofBForm φ))

/-- Size and depth bounds for `dagDyadicBalIffSelf`. -/
theorem dagDyadicBalIffSelf_bounds (φ : BForm) :
    (dagDyadicBalIffSelf φ).dagSize ≤ 2 * 10 ^ 10 * φ.bSize ^ 9 ∧
    (dagDyadicBalIffSelf φ).dagMaxDepth ≤ max φ.bDepth (13 * Nat.log2 φ.bSize + 100) + 30 := by
  dsimp only [dagDyadicBalIffSelf]
  rw [dagProofCast_size, dagProofCast_depth]
  have h := dagDyadicBal_pat_bounds (BalPat.ofBForm φ) φ.bSize
    (max φ.bDepth (13 * Nat.log2 φ.bSize + 100))
    (by rw [BalPat.ofBForm_eval]) (Nat.le_max_right _ _)
    (by rw [BalPat.ofBForm_evalBal]; exact Nat.le_max_left _ _)
  have hsz : (BalPat.ofBForm φ).eval.bSize = φ.bSize := congrArg BForm.bSize (BalPat.ofBForm_eval φ)
  have hpow : φ.bSize * (2 * 10 ^ 10 * φ.bSize ^ 8) = 2 * 10 ^ 10 * φ.bSize ^ 9 := by
    rw [Nat.mul_left_comm, ← Nat.pow_succ']
  exact ⟨by rw [← hpow]; rw [hsz] at h; exact h.1, h.2⟩

/-- Helper: apply `⊢ a ↔ b` forward to `⊢ a` in DAG Frege (`dagMP (dagIffMP h) pa`). -/
private def dagIffElimL {a b : BForm} (h : DAGFregeProof (a.iff b)) (pa : DAGFregeProof a) :
    DAGFregeProof b :=
  dagMP (dagIffMP h) pa

private theorem dagIffElimL_size {a b : BForm} (h : DAGFregeProof (a.iff b))
    (pa : DAGFregeProof a) :
    (dagIffElimL h pa).dagSize ≤ h.dagSize + pa.dagSize + 5 * (a.bSize + b.bSize) + 6 := by
  dsimp only [dagIffElimL]; rw [dagMP_size]
  have h1 := dagIffMP_size h; omega

private theorem dagIffElimL_depth {a b : BForm} (h : DAGFregeProof (a.iff b))
    (pa : DAGFregeProof a) :
    (dagIffElimL h pa).dagMaxDepth ≤
      max (max h.dagMaxDepth pa.dagMaxDepth) (max a.bDepth b.bDepth + 3) := by
  dsimp only [dagIffElimL]; rw [dagMP_depth]
  have h1 := dagIffMP_depth h; omega

/-- Helper: apply `⊢ a ↔ b` backward to `⊢ b` in DAG Frege (`dagMP (dagIffMPR h) pb`). -/
private def dagIffElimR {a b : BForm} (h : DAGFregeProof (a.iff b)) (pb : DAGFregeProof b) :
    DAGFregeProof a :=
  dagMP (dagIffMPR h) pb

private theorem dagIffElimR_size {a b : BForm} (h : DAGFregeProof (a.iff b))
    (pb : DAGFregeProof b) :
    (dagIffElimR h pb).dagSize ≤ h.dagSize + pb.dagSize + 5 * (a.bSize + b.bSize) + 6 := by
  dsimp only [dagIffElimR]; rw [dagMP_size]
  have h1 := dagIffMPR_size h; omega

private theorem dagIffElimR_depth {a b : BForm} (h : DAGFregeProof (a.iff b))
    (pb : DAGFregeProof b) :
    (dagIffElimR h pb).dagMaxDepth ≤
      max (max h.dagMaxDepth pb.dagMaxDepth) (max a.bDepth b.bDepth + 3) := by
  dsimp only [dagIffElimR]; rw [dagMP_depth]
  have h1 := dagIffMPR_depth h; omega

/-- Pattern associated to every Hilbert Frege axiom schema. -/
private def axiomBalPat : FregeAxiom → BalPat
  | .axK φ ψ => .imp (.leaf φ) (.imp (.leaf ψ) (.leaf φ))
  | .axS φ ψ χ =>
      .imp (.imp (.leaf φ) (.imp (.leaf ψ) (.leaf χ)))
        (.imp (.imp (.leaf φ) (.leaf ψ)) (.imp (.leaf φ) (.leaf χ)))
  | .axTop => .top
  | .axBotE φ => .imp .bot (.leaf φ)
  | .axNegI φ => .imp (.imp (.leaf φ) .bot) (.neg (.leaf φ))
  | .axNegE φ => .imp (.neg (.leaf φ)) (.imp (.leaf φ) .bot)
  | .axDNE φ => .imp (.neg (.neg (.leaf φ))) (.leaf φ)
  | .axAndI φ ψ => .imp (.leaf φ) (.imp (.leaf ψ) (.and (.leaf φ) (.leaf ψ)))
  | .axAndEL φ ψ => .imp (.and (.leaf φ) (.leaf ψ)) (.leaf φ)
  | .axAndER φ ψ => .imp (.and (.leaf φ) (.leaf ψ)) (.leaf ψ)
  | .axOrIL φ ψ => .imp (.leaf φ) (.or (.leaf φ) (.leaf ψ))
  | .axOrIR φ ψ => .imp (.leaf ψ) (.or (.leaf φ) (.leaf ψ))
  | .axOrE φ ψ χ =>
      .imp (.imp (.leaf φ) (.leaf χ))
        (.imp (.imp (.leaf ψ) (.leaf χ)) (.imp (.or (.leaf φ) (.leaf ψ)) (.leaf χ)))

/-- Apply `dyadicBal` to the schematic arguments of a `FregeAxiom`. -/
def axiomMapDyadic : FregeAxiom → FregeAxiom
  | .axK φ ψ => .axK (dyadicBal φ) (dyadicBal ψ)
  | .axS φ ψ χ => .axS (dyadicBal φ) (dyadicBal ψ) (dyadicBal χ)
  | .axTop => .axTop
  | .axBotE φ => .axBotE (dyadicBal φ)
  | .axNegI φ => .axNegI (dyadicBal φ)
  | .axNegE φ => .axNegE (dyadicBal φ)
  | .axDNE φ => .axDNE (dyadicBal φ)
  | .axAndI φ ψ => .axAndI (dyadicBal φ) (dyadicBal ψ)
  | .axAndEL φ ψ => .axAndEL (dyadicBal φ) (dyadicBal ψ)
  | .axAndER φ ψ => .axAndER (dyadicBal φ) (dyadicBal ψ)
  | .axOrIL φ ψ => .axOrIL (dyadicBal φ) (dyadicBal ψ)
  | .axOrIR φ ψ => .axOrIR (dyadicBal φ) (dyadicBal ψ)
  | .axOrE φ ψ χ => .axOrE (dyadicBal φ) (dyadicBal ψ) (dyadicBal χ)

private theorem axiomBalPat_eval (a : FregeAxiom) : (axiomBalPat a).eval = a.formula := by
  cases a <;> rfl

private theorem axiomBalPat_evalBal (a : FregeAxiom) :
    (axiomBalPat a).evalBal = (axiomMapDyadic a).formula := by
  cases a <;> rfl

private theorem axiomMapDyadic_depth_le (a : FregeAxiom) :
    (axiomMapDyadic a).formula.bDepth ≤ 10 * Nat.log2 a.formula.bSize + 4 := by
  have hsub : ∀ u : BForm, u.bSize ≤ a.formula.bSize →
      (dyadicBal u).bDepth ≤ 10 * Nat.log2 a.formula.bSize := fun u hu =>
    Nat.le_trans (bDepth_dyadicBal_le u) (Nat.mul_le_mul_left 10 (nat_log2_mono hu))
  cases a with
  | axTop => decide
  | axBotE φ | axNegI φ | axNegE φ | axDNE φ =>
      have h1 := hsub φ (by dsimp [FregeAxiom.formula, BForm.bSize]; omega)
      dsimp only [axiomMapDyadic, FregeAxiom.formula, BForm.bDepth] at h1 ⊢; omega
  | axK φ ψ | axAndI φ ψ | axAndEL φ ψ | axAndER φ ψ | axOrIL φ ψ | axOrIR φ ψ =>
      have h1 := hsub φ (by dsimp [FregeAxiom.formula, BForm.bSize]; omega)
      have h2 := hsub ψ (by dsimp [FregeAxiom.formula, BForm.bSize]; omega)
      dsimp only [axiomMapDyadic, FregeAxiom.formula, BForm.bDepth] at h1 h2 ⊢; omega
  | axS φ ψ χ | axOrE φ ψ χ =>
      have h1 := hsub φ (by dsimp [FregeAxiom.formula, BForm.bSize]; omega)
      have h2 := hsub ψ (by dsimp [FregeAxiom.formula, BForm.bSize]; omega)
      have h3 := hsub χ (by dsimp [FregeAxiom.formula, BForm.bSize]; omega)
      dsimp only [axiomMapDyadic, FregeAxiom.formula, BForm.bDepth] at h1 h2 h3 ⊢; omega

/-- Log-depth, polynomial-size DAG Frege proof of `dyadicBal a.formula` for every `FregeAxiom`. -/
def dagDyadicBal_ax (a : FregeAxiom) : DAGFregeProof (dyadicBal a.formula) :=
  let hiff : DAGFregeProof ((dyadicBal a.formula).iff (axiomMapDyadic a).formula) :=
    dagProofCast (congrArg2 BForm.iff
      (congrArg dyadicBal (axiomBalPat_eval a)) (axiomBalPat_evalBal a))
      (dagDyadicBal_pat (axiomBalPat a))
  dagIffElimR hiff (dagOfTree (.ax (axiomMapDyadic a)))

/-- Size and depth bounds for `dagDyadicBal_ax`. -/
theorem dagDyadicBal_ax_bounds (a : FregeAxiom) :
    (dagDyadicBal_ax a).dagSize ≤ 3 * 10 ^ 10 * a.formula.bSize ^ 9 ∧
    (dagDyadicBal_ax a).dagMaxDepth ≤ 13 * Nat.log2 a.formula.bSize + 140 := by
  dsimp only [dagDyadicBal_ax]
  let N := a.formula.bSize
  let D := 13 * Nat.log2 N + 100
  have hd_ax := axiomMapDyadic_depth_le a
  have hp := dagDyadicBal_pat_bounds (axiomBalPat a) N D
    (by rw [axiomBalPat_eval]) (Nat.le_refl _)
    (by rw [axiomBalPat_evalBal]; dsimp only [D, N]; omega)
  have hsz_ev : (axiomBalPat a).eval.bSize = N := congrArg BForm.bSize (axiomBalPat_eval a)
  have hpow : N * (2 * 10 ^ 10 * N ^ 8) = 2 * 10 ^ 10 * N ^ 9 := by
    rw [Nat.mul_left_comm, ← Nat.pow_succ']
  have hp1 : (dagDyadicBal_pat (axiomBalPat a)).dagSize ≤ 2 * 10 ^ 10 * N ^ 9 := by
    rw [← hpow]; rw [hsz_ev] at hp; exact hp.1
  have hp2 : (dagDyadicBal_pat (axiomBalPat a)).dagMaxDepth ≤ D + 30 := hp.2
  have hsz_ax : (axiomMapDyadic a).formula.bSize ≤ 3 * N ^ 5 := by
    rw [← axiomBalPat_evalBal]; have := (axiomBalPat a).evalBal_bSize_le
    rwa [axiomBalPat_eval] at this
  have hsz_db := bSize_dyadicBal_le a.formula
  have hd_db := bDepth_dyadicBal_le a.formula
  have hpos : 1 ≤ N := a.formula.bSize_pos
  have h59 : N ^ 5 ≤ N ^ 9 := Nat.pow_le_pow_right hpos (by omega)
  have hpos9 : 1 ≤ N ^ 9 := Nat.pow_pos hpos
  constructor
  · refine Nat.le_trans (dagIffElimR_size _ _) ?_
    rw [dagProofCast_size, dagOfTree_size]
    dsimp only [TreeFregeProof.treeSize, N] at hp1 hsz_ax h59 hpos9 ⊢; omega
  · refine Nat.le_trans (dagIffElimR_depth _ _) ?_
    rw [dagProofCast_depth, dagOfTree_depth]
    dsimp only [TreeFregeProof.treeMaxDepth, D, N] at hp2 ⊢; omega

/-- Extract verified Modus Ponens premise indices and antecedent from a valid `DAGStep.mp`. -/
private structure MPWitness (steps : List DAGStep) (k : Nat) (hk : k < steps.length)
    (i j : Nat) (concl : BForm) where
  ant : BForm
  hi : i < k
  hj : j < k
  himp : (steps[i]'(Nat.lt_trans hi hk)).formula = .imp ant concl
  hant : (steps[j]'(Nat.lt_trans hj hk)).formula = ant

private def extractMPWitness (steps : List DAGStep) (hv : DAGStepsValid steps) (k : Nat)
    (hk : k < steps.length) (i j : Nat) (concl : BForm) (hs : steps[k] = .mp i j concl) :
    MPWitness steps k hk i j concl := by
  have hval := hv k hk
  rw [hs] at hval
  dsimp only [DAGStep.isValid] at hval
  let pref := (steps.take k).map DAGStep.formula
  change (match pref[i]?, pref[j]? with
    | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl)
    | _, _ => false) = true at hval
  cases h1 : pref[i]? with
  | none => rw [h1] at hval; simp at hval
  | some f1 =>
      rw [h1] at hval
      cases h2 : pref[j]? with
      | none => rw [h2] at hval; simp at hval
      | some f2 =>
          rw [h2] at hval
          cases f1 with
          | imp ant c =>
              simp only [decide_eq_true_eq] at hval
              obtain ⟨rfl, rfl⟩ := hval
              have hlen : pref.length = k := by
                dsimp only [pref]; rw [List.length_map, List.length_take]; omega
              have hi : i < k := by
                have := (List.getElem?_eq_some_iff.mp h1).1; omega
              have hj : j < k := by
                have := (List.getElem?_eq_some_iff.mp h2).1; omega
              have himp : (steps[i]'(Nat.lt_trans hi hk)).formula = .imp ant c := by
                have := (List.getElem?_eq_some_iff.mp h1).2
                dsimp only [pref] at this
                simp only [List.getElem_map, List.getElem_take] at this; exact this
              have hant : (steps[j]'(Nat.lt_trans hj hk)).formula = ant := by
                have := (List.getElem?_eq_some_iff.mp h2).2
                dsimp only [pref] at this
                simp only [List.getElem_map, List.getElem_take] at this; exact this
              exact ⟨ant, hi, hj, himp, hant⟩
          | var _ | bot | top | neg _ | and _ _ | or _ _ => simp at hval

/-- State maintained while compiling a `DAGFregeProof` line-by-line into a log-depth
`DAGFregeProof` of `dyadicBal φ`. -/
private structure LogCompileState (steps : List DAGStep) (n : Nat) where
  builder : DAGBuilder
  idx : List Nat
  idx_len : idx.length = n
  idx_ok : ∀ (k : Nat) (hk : k < n) (hk' : k < steps.length),
    let fms := builder.steps.map DAGStep.formula
    fms[idx[k]'(by omega)]? = some (dyadicBal (steps[k]'hk').formula)
  last_ok : ∀ (_hn : 0 < n) (hn' : n - 1 < steps.length),
    ∃ hne : builder.steps ≠ [],
      (builder.steps.getLast hne).formula = dyadicBal (steps[n - 1]'hn').formula

/-- Advance `LogCompileState` by one line `steps[k] = s`. -/
private def logCompileStepAux (steps : List DAGStep) (hv : DAGStepsValid steps)
    (k : Nat) (hk : k < steps.length) (st : LogCompileState steps k)
    (s : DAGStep) (hs : steps[k] = s) : LogCompileState steps (k + 1) :=
  match s, hs with
  | .ax a, hs =>
      let p := dagDyadicBal_ax a
      let r := st.builder.appendProof p
      { builder := r.1
        idx := st.idx ++ [r.2]
        idx_len := by simp [st.idx_len]
        idx_ok := fun m hm hm' => by
          let idx' := st.idx ++ [r.2]
          let fms := r.1.steps.map DAGStep.formula
          have hlen_idx : m < idx'.length := by simp [idx', st.idx_len]; omega
          by_cases hmk : m < k
          · have hm_lt : m < st.idx.length := by rw [st.idx_len]; exact hmk
            have hget : idx'[m]'hlen_idx = st.idx[m]'hm_lt := List.getElem_append_left hm_lt
            dsimp only
            change fms[idx'[m]'hlen_idx]? = _
            rw [hget]
            dsimp only [fms, r, DAGBuilder.appendProof]
            rw [List.map_append]
            exact getElem?_append_preserve _ _ (st.idx_ok m hmk hm')
          · have hmeq : m = k := by omega
            subst hmeq
            have hget : idx'[m]'hlen_idx = r.2 := by
              dsimp only [idx']
              rw [List.getElem_append_right (by rw [st.idx_len])]; simp [st.idx_len]
            dsimp only
            change fms[idx'[m]'hlen_idx]? = _
            rw [hget, hs]; exact st.builder.appendProof_getElem? p
        last_ok := fun _ _ => by
          have hne : r.1.steps ≠ [] := by
            dsimp only [r, DAGBuilder.appendProof]
            intro h; have := List.append_eq_nil_iff.mp h
            have := List.map_eq_nil_iff.mp this.2; exact p.nonempty this
          refine ⟨hne, ?_⟩
          have hget := st.builder.appendProof_getElem? p
          have hlen : r.1.steps.length = st.builder.steps.length + p.steps.length := by
            dsimp only [r, DAGBuilder.appendProof]; simp
          have hp_pos := list_length_pos_of_ne_nil p.nonempty
          have hr_pos : 0 < r.1.steps.length := by omega
          have hr2 : r.2 = r.1.steps.length - 1 := by
            have hdef : r.2 = st.builder.steps.length + p.steps.length - 1 := rfl
            omega
          have hlt_map : r.1.steps.length - 1 < (r.1.steps.map DAGStep.formula).length := by
            rw [List.length_map]; omega
          rw [hr2, List.getElem?_eq_getElem hlt_map, List.getElem_map,
            ← List.getLast_eq_getElem hne] at hget
          have hform : (r.1.steps.getLast hne).formula = dyadicBal a.formula :=
            Option.some.inj hget
          simp only [Nat.add_sub_cancel, hs, DAGStep.formula]; exact hform }
  | .mp i j concl, hs =>
      let w := extractMPWitness steps hv k hk i j concl hs
      let pImp : DAGFregeProof
          (.imp (dyadicBal (.imp w.ant concl)) (.imp (dyadicBal w.ant) (dyadicBal concl))) :=
        dagIffMP (dagDyadicBal_imp w.ant concl)
      let r1 := st.builder.appendProof pImp
      have hi_lt : i < st.idx.length := by rw [st.idx_len]; exact w.hi
      have hj_lt : j < st.idx.length := by rw [st.idx_len]; exact w.hj
      let fms1 := r1.1.steps.map DAGStep.formula
      have hi_idx : fms1[st.idx[i]'hi_lt]? = some (dyadicBal (.imp w.ant concl)) := by
        have h0 := st.idx_ok i w.hi (Nat.lt_trans w.hi hk)
        dsimp only at h0; rw [w.himp] at h0
        dsimp only [fms1, r1, DAGBuilder.appendProof]; rw [List.map_append]
        exact getElem?_append_preserve _ _ h0
      have hj_idx : fms1[st.idx[j]'hj_lt]? = some (dyadicBal w.ant) := by
        have h0 := st.idx_ok j w.hj (Nat.lt_trans w.hj hk)
        dsimp only at h0; rw [w.hant] at h0
        dsimp only [fms1, r1, DAGBuilder.appendProof]; rw [List.map_append]
        exact getElem?_append_preserve _ _ h0
      let r2 := r1.1.pushMP r1.2 (st.idx[i]'hi_lt)
        (dyadicBal (.imp w.ant concl)) (.imp (dyadicBal w.ant) (dyadicBal concl))
        (st.builder.appendProof_getElem? pImp) hi_idx
      let fms2 := r2.1.steps.map DAGStep.formula
      have hj_idx2 : fms2[st.idx[j]'hj_lt]? = some (dyadicBal w.ant) := by
        dsimp only [fms2, r2, DAGBuilder.pushMP]; rw [List.map_append]
        exact getElem?_append_preserve _ _ hj_idx
      let r3 := r2.1.pushMP r2.2 (st.idx[j]'hj_lt) (dyadicBal w.ant) (dyadicBal concl)
        (r1.1.pushMP_getElem? _ _ _ _ _ _) hj_idx2
      { builder := r3.1
        idx := st.idx ++ [r3.2]
        idx_len := by simp [st.idx_len]
        idx_ok := fun m hm hm' => by
          let idx' := st.idx ++ [r3.2]
          let fms := r3.1.steps.map DAGStep.formula
          have hlen_idx : m < idx'.length := by simp [idx', st.idx_len]; omega
          by_cases hmk : m < k
          · have hm_lt : m < st.idx.length := by rw [st.idx_len]; exact hmk
            have hget : idx'[m]'hlen_idx = st.idx[m]'hm_lt := List.getElem_append_left hm_lt
            dsimp only
            change fms[idx'[m]'hlen_idx]? = _
            rw [hget]
            have h0 := st.idx_ok m hmk hm'
            dsimp only at h0
            dsimp only [fms, r3, r2, r1, DAGBuilder.pushMP, DAGBuilder.appendProof]
            rw [List.map_append, List.map_append, List.map_append]
            exact getElem?_append_preserve _ _ (getElem?_append_preserve _ _
              (getElem?_append_preserve _ _ h0))
          · have hmeq : m = k := by omega
            subst hmeq
            have hget : idx'[m]'hlen_idx = r3.2 := by
              dsimp only [idx']
              rw [List.getElem_append_right (by rw [st.idx_len])]; simp [st.idx_len]
            dsimp only
            change fms[idx'[m]'hlen_idx]? = _
            rw [hget, hs]; exact r2.1.pushMP_getElem? _ _ _ _ _ _
        last_ok := fun _ _ => by
          have hne : r3.1.steps ≠ [] := by dsimp only [r3, DAGBuilder.pushMP]; simp
          refine ⟨hne, ?_⟩
          dsimp only [r3, DAGBuilder.pushMP] at hne ⊢
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp only [List.getLast_singleton, Nat.add_sub_cancel, hs, DAGStep.formula] }

/-- Size and depth step bounds for `logCompileStepAux`. -/
private theorem logCompileStepAux_bounds (steps : List DAGStep) (hv : DAGStepsValid steps)
    (k : Nat) (hk : k < steps.length) (st : LogCompileState steps k)
    (s : DAGStep) (hs : steps[k] = s) (S : Nat)
    (hS : ∀ (m : Nat) (hm : m < steps.length), (steps[m]'hm).formula.bSize ≤ S) :
    (logCompileStepAux steps hv k hk st s hs).builder.size ≤
      st.builder.size + 10 ^ 11 * (S + 1) ^ 9 ∧
    (logCompileStepAux steps hv k hk st s hs).builder.maxDepth ≤
      max st.builder.maxDepth (13 * Nat.log2 (S + 1) + 145) := by
  have hposS : 1 ≤ S + 1 := Nat.succ_pos S
  have hpos9 : 1 ≤ (S + 1) ^ 9 := Nat.pow_pos hposS
  cases s with
  | ax a =>
      dsimp only [logCompileStepAux]
      have hsz := st.builder.appendProof_size (dagDyadicBal_ax a)
      have hd := st.builder.appendProof_maxDepth (dagDyadicBal_ax a)
      have hb := dagDyadicBal_ax_bounds a
      have ha_le : a.formula.bSize ≤ S + 1 := by
        have := hS k hk; rw [hs] at this; dsimp only [DAGStep.formula] at this; omega
      have hpow : a.formula.bSize ^ 9 ≤ (S + 1) ^ 9 := Nat.pow_le_pow_left ha_le 9
      have hlog : Nat.log2 a.formula.bSize ≤ Nat.log2 (S + 1) := nat_log2_mono ha_le
      exact ⟨by omega, by omega⟩
  | mp i j concl =>
      dsimp only [logCompileStepAux]
      let w := extractMPWitness steps hv k hk i j concl hs
      let pImp := dagIffMP (dagDyadicBal_imp w.ant concl)
      have hsz1 := st.builder.appendProof_size pImp
      have hd1 := st.builder.appendProof_maxDepth pImp
      have hp_sz := dagIffMP_size (dagDyadicBal_imp w.ant concl)
      have hp_d := dagIffMP_depth (dagDyadicBal_imp w.ant concl)
      have hdi := dagDyadicBal_imp_bounds w.ant concl
      have himp_le : (BForm.imp w.ant concl).bSize ≤ S + 1 := by
        have := hS i (Nat.lt_trans w.hi hk); rw [w.himp] at this; omega
      have hant_le : w.ant.bSize ≤ S + 1 := by dsimp only [BForm.bSize] at himp_le; omega
      have hconcl_le : concl.bSize ≤ S + 1 := by dsimp only [BForm.bSize] at himp_le; omega
      have hpow8 : (BForm.imp w.ant concl).bSize ^ 8 ≤ (S + 1) ^ 9 :=
        Nat.le_trans (Nat.pow_le_pow_left himp_le 8) (Nat.pow_le_pow_right hposS (by omega))
      have hpow5 : (BForm.imp w.ant concl).bSize ^ 5 ≤ (S + 1) ^ 9 :=
        Nat.le_trans (Nat.pow_le_pow_left himp_le 5) (Nat.pow_le_pow_right hposS (by omega))
      have ha5 : w.ant.bSize ^ 5 ≤ (S + 1) ^ 9 :=
        Nat.le_trans (Nat.pow_le_pow_left hant_le 5) (Nat.pow_le_pow_right hposS (by omega))
      have hc5 : concl.bSize ^ 5 ≤ (S + 1) ^ 9 :=
        Nat.le_trans (Nat.pow_le_pow_left hconcl_le 5) (Nat.pow_le_pow_right hposS (by omega))
      have hbi_sz := bSize_dyadicBal_le (.imp w.ant concl)
      have hba_sz := bSize_dyadicBal_le w.ant
      have hbc_sz := bSize_dyadicBal_le concl
      have hbi_d := bDepth_dyadicBal_le (.imp w.ant concl)
      have hba_d := bDepth_dyadicBal_le w.ant
      have hbc_d := bDepth_dyadicBal_le concl
      have hlog_i : Nat.log2 (BForm.imp w.ant concl).bSize ≤ Nat.log2 (S + 1) := nat_log2_mono himp_le
      have hlog_a : Nat.log2 w.ant.bSize ≤ Nat.log2 (S + 1) := nat_log2_mono hant_le
      have hlog_c : Nat.log2 concl.bSize ≤ Nat.log2 (S + 1) := nat_log2_mono hconcl_le
      have ⟨hdi_sz, hdi_d⟩ := hdi
      constructor
      · dsimp only [DAGBuilder.pushMP, DAGBuilder.size, pImp, w] at *
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, DAGStep.formula] at hsz1 ⊢
        dsimp only [BForm.bSize] at hp_sz ⊢
        omega
      · dsimp only [DAGBuilder.pushMP, DAGBuilder.maxDepth, pImp, w] at *
        simp only [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons,
          List.foldl_nil, DAGStep.formula] at hd1 ⊢
        dsimp only [BForm.bDepth] at hp_d ⊢
        omega

/-- Recursively compile the first `n` lines of `steps` into a `LogCompileState`. -/
private def logCompileLoop (steps : List DAGStep) (hv : DAGStepsValid steps) :
    (n : Nat) → (hn : n ≤ steps.length) → LogCompileState steps n
  | 0, _ =>
      { builder := DAGBuilder.empty, idx := [], idx_len := rfl,
        idx_ok := fun _ hk => absurd hk (Nat.not_lt_zero _),
        last_ok := fun hn => absurd hn (Nat.lt_irrefl 0) }
  | n + 1, hn =>
      logCompileStepAux steps hv n (by omega) (logCompileLoop steps hv n (by omega))
        (steps[n]'(by omega)) rfl

private theorem logCompileLoop_bounds (steps : List DAGStep) (hv : DAGStepsValid steps)
    (S : Nat) (hS : ∀ (m : Nat) (hm : m < steps.length), (steps[m]'hm).formula.bSize ≤ S) :
    ∀ (n : Nat) (hn : n ≤ steps.length),
      (logCompileLoop steps hv n hn).builder.size ≤ n * (10 ^ 11 * (S + 1) ^ 9) ∧
      (logCompileLoop steps hv n hn).builder.maxDepth ≤ 13 * Nat.log2 (S + 1) + 145
  | 0, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | n + 1, hn => by
      dsimp only [logCompileLoop]
      have ih := logCompileLoop_bounds steps hv S hS n (by omega)
      have hst := logCompileStepAux_bounds steps hv n (by omega)
        (logCompileLoop steps hv n (by omega)) (steps[n]'(by omega)) rfl S hS
      rw [Nat.add_mul, Nat.one_mul]
      exact ⟨Nat.le_trans hst.1 (by omega), Nat.le_trans hst.2 (by omega)⟩

/-- **Log-Depth Dyadic Frege Compiler (`dagToLogDepthDyadic`):**
Compiles ANY unrestricted `DAGFregeProof φ` of size `S` into a `DAGFregeProof (dyadicBal φ)`
of maximum formula depth `≤ 13 * log₂(S + 1) + 145` and total size `≤ 10 ^ 11 * (S + 1) ^ 10`. -/
def dagToLogDepthDyadic {φ : BForm} (π : DAGFregeProof φ) : DAGFregeProof (dyadicBal φ) :=
  let st := logCompileLoop π.steps π.valid π.steps.length (Nat.le_refl _)
  have hpos := list_length_pos_of_ne_nil π.nonempty
  have hlast := st.last_ok hpos (by omega)
  have hconcl : dyadicBal (π.steps[π.steps.length - 1]'(by omega)).formula = dyadicBal φ := by
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]
  st.builder.toProof hlast.1 (hlast.2.trans hconcl)

/-- Size and depth bounds for `dagToLogDepthDyadic`. -/
theorem dagToLogDepthDyadic_bounds {φ : BForm} (π : DAGFregeProof φ) :
    (dagToLogDepthDyadic π).dagSize ≤ 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
    (dagToLogDepthDyadic π).dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + 1) + 145 := by
  dsimp only [dagToLogDepthDyadic, DAGBuilder.toProof]
  have hS : ∀ (m : Nat) (hm : m < π.steps.length), (π.steps[m]'hm).formula.bSize ≤ π.dagSize :=
    fun _ hm => π.line_bSize_le_dagSize hm
  have hb := logCompileLoop_bounds π.steps π.valid π.dagSize hS π.steps.length (Nat.le_refl _)
  have hlen : π.steps.length ≤ π.dagSize + 1 := Nat.le_trans π.length_le_dagSize (Nat.le_succ _)
  have hmul : π.steps.length * (10 ^ 11 * (π.dagSize + 1) ^ 9) ≤ 10 ^ 11 * (π.dagSize + 1) ^ 10 := by
    calc π.steps.length * (10 ^ 11 * (π.dagSize + 1) ^ 9)
        ≤ (π.dagSize + 1) * (10 ^ 11 * (π.dagSize + 1) ^ 9) := Nat.mul_le_mul_right _ hlen
      _ = 10 ^ 11 * ((π.dagSize + 1) * (π.dagSize + 1) ^ 9) := Nat.mul_left_comm _ _ _
      _ = 10 ^ 11 * (π.dagSize + 1) ^ 10 := by rw [← Nat.pow_succ']
  exact ⟨Nat.le_trans hb.1 hmul, hb.2⟩

/-- Helper: logarithmic bound `Nat.log2 (C * x ^ k) ≤ k * Nat.log2 (x + 1) + Nat.log2 C + k`. -/
private theorem nat_log2_mul_le (a b : Nat) :
    Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases h : a * b = 0
  · rw [h]; exact Nat.zero_le _
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0])
    have hb : b ≠ 0 := fun h0 => h (by simp [h0])
    by_contra hgt
    have hge : Nat.log2 a + Nat.log2 b + 2 ≤ Nat.log2 (a * b) := by omega
    have hp1 : 2 ^ (Nat.log2 a + Nat.log2 b + 2) ≤ a * b :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) hge) (Nat.log2_self_le h)
    have hlt_a : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
    have hlt_b : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    have hmul : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hlt_a hlt_b
    rw [← Nat.pow_add] at hmul
    have heq : Nat.log2 a + 1 + (Nat.log2 b + 1) = Nat.log2 a + Nat.log2 b + 2 := by omega
    rw [heq] at hmul; omega

private theorem nat_log2_pow_le (x : Nat) : ∀ k : Nat, Nat.log2 (x ^ k) ≤ k * (Nat.log2 x + 1)
  | 0 => by simp only [Nat.pow_zero, Nat.zero_mul]; decide
  | k + 1 => by
      rw [Nat.pow_succ', Nat.add_mul, Nat.one_mul]
      have h1 := nat_log2_mul_le x (x ^ k)
      have ih := nat_log2_pow_le x k
      omega

attribute [irreducible] dagDyadicBal_pat dagDyadicBalIffSelf dagToLogDepthDyadic

/-- **Log-Depth Equivalence Between `dyadicBal φ` and `spiraBalance φ`:**
Constructs a `DAGFregeProof ((dyadicBal φ).iff (spiraBalance φ))` by compiling
`frege_proves_spiraBalance_iff φ` into log-depth via `dagToLogDepthDyadic`, unpacking the top-level
biconditional with `dagDyadicBal_pat`, and composing with `dagDyadicBalIffSelf (spiraBalance φ)`. -/
def logDepth_dyadicBal_iff_spiraBalance (φ : BForm) :
    DAGFregeProof ((dyadicBal φ).iff (spiraBalance φ)) :=
  let sφ := spiraBalance φ
  let p0 := dagToLogDepthDyadic (frege_proves_spiraBalance_iff φ)
  let pat : BalPat := .and (.imp (.leaf φ) (.leaf sφ)) (.imp (.leaf sφ) (.leaf φ))
  let pUnpack : DAGFregeProof ((dyadicBal (φ.iff sφ)).iff ((dyadicBal φ).iff (dyadicBal sφ))) :=
    dagDyadicBal_pat pat
  let p1 : DAGFregeProof ((dyadicBal φ).iff (dyadicBal sφ)) := dagIffElimL pUnpack p0
  dagIffTrans p1 (dagDyadicBalIffSelf sφ)

/-- Polynomial size and logarithmic depth bounds for `logDepth_dyadicBal_iff_spiraBalance`. -/
theorem logDepth_dyadicBal_iff_spiraBalance_bounds (φ : BForm) :
    (logDepth_dyadicBal_iff_spiraBalance φ).dagSize ≤ 10 ^ 115 * (φ.bSize + 1) ^ 40 ∧
    (logDepth_dyadicBal_iff_spiraBalance φ).dagMaxDepth ≤ 60 * Nat.log2 (φ.bSize + 2) + 800 := by
  dsimp only [logDepth_dyadicBal_iff_spiraBalance]
  let n := φ.bSize + 1
  let sφ := spiraBalance φ
  have hpos : 1 ≤ n := Nat.succ_pos _
  have hs_sz : sφ.bSize ≤ 6 * n ^ 4 := bSize_spiraBalance_le φ
  have hs_d : sφ.bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 := bDepth_spiraBalance_le φ
  have h0_sz : (frege_proves_spiraBalance_iff φ).dagSize ≤ 10 ^ 10 * n ^ 4 :=
    frege_proves_spiraBalance_iff_size φ
  have hp0 := dagToLogDepthDyadic_bounds (frege_proves_spiraBalance_iff φ)
  have hself := dagDyadicBalIffSelf_bounds sφ
  let pat : BalPat := .and (.imp (.leaf φ) (.leaf sφ)) (.imp (.leaf sφ) (.leaf φ))
  have hpat_sz_le : pat.eval.bSize ≤ 15 * n ^ 4 := by
    dsimp only [pat, BalPat.eval, BForm.bSize]
    have h14 : n ≤ n ^ 4 := by
      calc n = n ^ 1 := (Nat.pow_one n).symm
        _ ≤ n ^ 4 := Nat.pow_le_pow_right hpos (by omega)
    have hφn : φ.bSize + 1 = n := rfl
    omega
  have hlog_n : Nat.log2 n ≤ Nat.log2 (φ.bSize + 2) := nat_log2_mono (by omega)
  have hlog_pat : Nat.log2 (15 * n ^ 4) ≤ 4 * Nat.log2 (φ.bSize + 2) + 9 := by
    have h1 := nat_log2_mul_le 15 (n ^ 4)
    have h2 := nat_log2_pow_le n 4
    have h15 : Nat.log2 15 = 3 := by decide
    omega
  have hlog_p0 : Nat.log2 ((frege_proves_spiraBalance_iff φ).dagSize + 1) ≤
      4 * Nat.log2 (φ.bSize + 2) + 40 := by
    have hle : (frege_proves_spiraBalance_iff φ).dagSize + 1 ≤ 2 * 10 ^ 10 * n ^ 4 := by
      have : 1 ≤ n ^ 4 := Nat.pow_pos hpos; omega
    have h1 := Nat.le_trans (nat_log2_mono hle) (nat_log2_mul_le (2 * 10 ^ 10) (n ^ 4))
    have h2 := nat_log2_pow_le n 4
    have hC : Nat.log2 (2 * 10 ^ 10) ≤ 35 := by decide
    omega
  have hlog_sφ : Nat.log2 sφ.bSize ≤ 4 * Nat.log2 (φ.bSize + 2) + 8 := by
    have h1 := Nat.le_trans (nat_log2_mono hs_sz) (nat_log2_mul_le 6 (n ^ 4))
    have h2 := nat_log2_pow_le n 4
    have h6 : Nat.log2 6 = 2 := by decide
    omega
  have hpat_b := dagDyadicBal_pat_bounds pat (15 * n ^ 4) (52 * Nat.log2 (φ.bSize + 2) + 220)
    hpat_sz_le (by omega)
    (by
      dsimp only [pat, BalPat.evalBal, BForm.bDepth]
      have h1 := bDepth_dyadicBal_le φ; have h2 := bDepth_dyadicBal_le sφ
      have h3 : Nat.log2 φ.bSize ≤ Nat.log2 (φ.bSize + 2) := nat_log2_mono (by omega)
      omega)
  have hdb_φ := bSize_dyadicBal_le φ; have hdb_s := bSize_dyadicBal_le sφ
  have hdb_iff := bSize_dyadicBal_le (φ.iff sφ)
  have hdb_φ_d := bDepth_dyadicBal_le φ; have hdb_s_d := bDepth_dyadicBal_le sφ
  have hdb_iff_d := bDepth_dyadicBal_le (φ.iff sφ)
  have hlog_iff : Nat.log2 (φ.iff sφ).bSize ≤ 4 * Nat.log2 (φ.bSize + 2) + 9 :=
    Nat.le_trans (nat_log2_mono (by dsimp only [BForm.iff, BForm.bSize] at hpat_sz_le ⊢; exact hpat_sz_le))
      hlog_pat
  have hlog_φ : Nat.log2 φ.bSize ≤ Nat.log2 (φ.bSize + 2) := nat_log2_mono (by omega)
  constructor
  · have htr := dagIffTrans_size (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
      (frege_proves_spiraBalance_iff φ))) (dagDyadicBalIffSelf sφ)
    have hmp := dagIffElimL_size (dagDyadicBal_pat pat) (dagToLogDepthDyadic
      (frege_proves_spiraBalance_iff φ))
    have hp0_big : (dagToLogDepthDyadic (frege_proves_spiraBalance_iff φ)).dagSize ≤
        2 * 10 ^ 114 * n ^ 40 := by
      have h1 : (frege_proves_spiraBalance_iff φ).dagSize + 1 ≤ 2 * 10 ^ 10 * n ^ 4 := by
        have : 1 ≤ n ^ 4 := Nat.pow_pos hpos; omega
      have h2 : ((frege_proves_spiraBalance_iff φ).dagSize + 1) ^ 10 ≤
          (2 * 10 ^ 10) ^ 10 * n ^ 40 := by
        calc ((frege_proves_spiraBalance_iff φ).dagSize + 1) ^ 10
            ≤ (2 * 10 ^ 10 * n ^ 4) ^ 10 := Nat.pow_le_pow_left h1 10
          _ = (2 * 10 ^ 10) ^ 10 * (n ^ 4) ^ 10 := Nat.mul_pow _ _ _
          _ = (2 * 10 ^ 10) ^ 10 * n ^ 40 := by rw [← Nat.pow_mul]
      have h3 : 10 ^ 11 * (2 * 10 ^ 10) ^ 10 ≤ 2 * 10 ^ 114 := by decide
      calc (dagToLogDepthDyadic (frege_proves_spiraBalance_iff φ)).dagSize
          ≤ 10 ^ 11 * ((frege_proves_spiraBalance_iff φ).dagSize + 1) ^ 10 := hp0.1
        _ ≤ 10 ^ 11 * ((2 * 10 ^ 10) ^ 10 * n ^ 40) := Nat.mul_le_mul_left _ h2
        _ = (10 ^ 11 * (2 * 10 ^ 10) ^ 10) * n ^ 40 := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 * 10 ^ 114) * n ^ 40 := Nat.mul_le_mul_right _ h3
    have hpow_le : ∀ (c k : Nat), k ≤ 40 → c ≤ 10 ^ 40 → c * n ^ k ≤ 10 ^ 40 * n ^ 40 := by
      intro c k hk hc
      exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hpos hk)
    have hpat_big : (dagDyadicBal_pat pat).dagSize ≤ 10 ^ 40 * n ^ 40 := by
      have h1 : (15 * n ^ 4) ^ 8 = 15 ^ 8 * n ^ 32 := by rw [Nat.mul_pow, ← Nat.pow_mul]
      have h2 : pat.eval.bSize * (2 * 10 ^ 10 * (15 * n ^ 4) ^ 8) ≤
          (15 * n ^ 4) * (2 * 10 ^ 10 * (15 ^ 8 * n ^ 32)) := by
        rw [h1]; exact Nat.mul_le_mul_right _ hpat_sz_le
      have h3 : (15 * n ^ 4) * (2 * 10 ^ 10 * (15 ^ 8 * n ^ 32)) =
          (15 * 2 * 10 ^ 10 * 15 ^ 8) * n ^ 36 := by
        have h36 : n ^ 4 * n ^ 32 = n ^ 36 := by rw [← Nat.pow_add]
        calc (15 * n ^ 4) * (2 * 10 ^ 10 * (15 ^ 8 * n ^ 32))
            = (15 * 2 * 10 ^ 10 * 15 ^ 8) * (n ^ 4 * n ^ 32) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm]
          _ = (15 * 2 * 10 ^ 10 * 15 ^ 8) * n ^ 36 := by rw [h36]
      have hc : 15 * 2 * 10 ^ 10 * 15 ^ 8 ≤ 10 ^ 40 := by decide
      exact Nat.le_trans hpat_b.1 (Nat.le_trans h2 (by rw [h3]; exact hpow_le _ 36 (by omega) hc))
    have hself_big : (dagDyadicBalIffSelf sφ).dagSize ≤ 10 ^ 40 * n ^ 40 := by
      have h1 : sφ.bSize ^ 9 ≤ 6 ^ 9 * n ^ 36 := by
        calc sφ.bSize ^ 9 ≤ (6 * n ^ 4) ^ 9 := Nat.pow_le_pow_left hs_sz 9
          _ = 6 ^ 9 * (n ^ 4) ^ 9 := Nat.mul_pow _ _ _
          _ = 6 ^ 9 * n ^ 36 := by rw [← Nat.pow_mul]
      have h2 : 2 * 10 ^ 10 * (6 ^ 9 * n ^ 36) = (2 * 10 ^ 10 * 6 ^ 9) * n ^ 36 :=
        (Nat.mul_assoc _ _ _).symm
      have hc : 2 * 10 ^ 10 * 6 ^ 9 ≤ 10 ^ 40 := by decide
      exact Nat.le_trans hself.1 (Nat.le_trans (Nat.mul_le_mul_left _ h1)
        (by rw [h2]; exact hpow_le _ 36 (by omega) hc))
    have haux_sz : (dyadicBal φ).bSize + (dyadicBal sφ).bSize + sφ.bSize +
        (dyadicBal (φ.iff sφ)).bSize ≤ 10 ^ 40 * n ^ 40 := by
      have h1 : φ.bSize ^ 5 ≤ n ^ 40 :=
        Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
      have h2 : sφ.bSize ^ 5 ≤ 6 ^ 5 * n ^ 20 := by
        calc sφ.bSize ^ 5 ≤ (6 * n ^ 4) ^ 5 := Nat.pow_le_pow_left hs_sz 5
          _ = 6 ^ 5 * (n ^ 4) ^ 5 := Nat.mul_pow _ _ _
          _ = 6 ^ 5 * n ^ 20 := by rw [← Nat.pow_mul]
      have h3 : (φ.iff sφ).bSize ^ 5 ≤ 15 ^ 5 * n ^ 20 := by
        have hle : (φ.iff sφ).bSize ≤ 15 * n ^ 4 := hpat_sz_le
        calc (φ.iff sφ).bSize ^ 5 ≤ (15 * n ^ 4) ^ 5 := Nat.pow_le_pow_left hle 5
          _ = 15 ^ 5 * (n ^ 4) ^ 5 := Nat.mul_pow _ _ _
          _ = 15 ^ 5 * n ^ 20 := by rw [← Nat.pow_mul]
      have hn4 : n ^ 4 ≤ n ^ 40 := Nat.pow_le_pow_right hpos (by omega)
      have hn20 : n ^ 20 ≤ n ^ 40 := Nat.pow_le_pow_right hpos (by omega)
      have hpos40 : 1 ≤ n ^ 40 := Nat.pow_pos hpos
      omega
    have hpos40 : 1 ≤ n ^ 40 := Nat.pow_pos hpos
    have hn40 : n ^ 40 = (φ.bSize + 1) ^ 40 := rfl
    have hiff_db : ((dyadicBal φ).iff (dyadicBal sφ)).bSize =
        2 * (dyadicBal φ).bSize + 2 * (dyadicBal sφ).bSize + 3 := BForm.bSize_iff _ _
    have hmp' : (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
        (frege_proves_spiraBalance_iff φ))).dagSize ≤
        (dagDyadicBal_pat pat).dagSize +
        (dagToLogDepthDyadic (frege_proves_spiraBalance_iff φ)).dagSize +
        5 * ((dyadicBal (φ.iff sφ)).bSize + ((dyadicBal φ).iff (dyadicBal sφ)).bSize) + 6 := hmp
    have htr' : (dagIffTrans (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
        (frege_proves_spiraBalance_iff φ))) (dagDyadicBalIffSelf sφ)).dagSize ≤
        (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
          (frege_proves_spiraBalance_iff φ))).dagSize + (dagDyadicBalIffSelf sφ).dagSize +
        5100 * ((dyadicBal φ).bSize + (dyadicBal sφ).bSize + sφ.bSize) + 8100 := htr
    change (dagIffTrans (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
        (frege_proves_spiraBalance_iff φ))) (dagDyadicBalIffSelf sφ)).dagSize ≤ _
    omega
  · have htr := dagIffTrans_depth (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
      (frege_proves_spiraBalance_iff φ))) (dagDyadicBalIffSelf sφ)
    have hmp := dagIffElimL_depth (dagDyadicBal_pat pat) (dagToLogDepthDyadic
      (frege_proves_spiraBalance_iff φ))
    have h1 : (dagDyadicBal_pat pat).dagMaxDepth ≤ 52 * Nat.log2 (φ.bSize + 2) + 250 := hpat_b.2
    have h2 : (dagToLogDepthDyadic (frege_proves_spiraBalance_iff φ)).dagMaxDepth ≤
        52 * Nat.log2 (φ.bSize + 2) + 750 := by
      have hp0d := hp0.2; omega
    have h3 : (dagDyadicBalIffSelf sφ).dagMaxDepth ≤ 52 * Nat.log2 (φ.bSize + 2) + 250 := by
      have hsd := hself.2; omega
    have h4 : (dyadicBal φ).bDepth ≤ 10 * Nat.log2 (φ.bSize + 2) := by omega
    have h5 : (dyadicBal sφ).bDepth ≤ 40 * Nat.log2 (φ.bSize + 2) + 80 := by omega
    have h6 : (dyadicBal (φ.iff sφ)).bDepth ≤ 40 * Nat.log2 (φ.bSize + 2) + 90 := by omega
    have h7 : sφ.bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 := hs_d
    have h8 : ((dyadicBal φ).iff (dyadicBal sφ)).bDepth ≤ 40 * Nat.log2 (φ.bSize + 2) + 82 := by
      dsimp only [BForm.iff, BForm.bDepth]; omega
    have hmp_d : (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
        (frege_proves_spiraBalance_iff φ))).dagMaxDepth ≤ 52 * Nat.log2 (φ.bSize + 2) + 750 := by
      have hm1 : max (dagDyadicBal_pat pat).dagMaxDepth
          (dagToLogDepthDyadic (frege_proves_spiraBalance_iff φ)).dagMaxDepth ≤
          52 * Nat.log2 (φ.bSize + 2) + 750 := Nat.max_le.mpr ⟨by omega, h2⟩
      have hm2 : max (dyadicBal (φ.iff sφ)).bDepth ((dyadicBal φ).iff (dyadicBal sφ)).bDepth + 3 ≤
          52 * Nat.log2 (φ.bSize + 2) + 750 := by
        have := Nat.max_le.mpr ⟨h6, Nat.le_trans h8 (by omega)⟩; omega
      exact Nat.le_trans hmp (Nat.max_le.mpr ⟨hm1, hm2⟩)
    have htr_m1 : max (dagIffElimL (dagDyadicBal_pat pat) (dagToLogDepthDyadic
        (frege_proves_spiraBalance_iff φ))).dagMaxDepth (dagDyadicBalIffSelf sφ).dagMaxDepth ≤
        60 * Nat.log2 (φ.bSize + 2) + 800 :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    have htr_m2 : max (dyadicBal φ).bDepth (max (dyadicBal sφ).bDepth sφ.bDepth) + 16 ≤
        60 * Nat.log2 (φ.bSize + 2) + 800 := by
      have := Nat.max_le.mpr ⟨Nat.le_trans h4 (by omega),
        Nat.max_le.mpr ⟨h5, Nat.le_trans h7 (by omega)⟩⟩
      omega
    exact Nat.le_trans htr (Nat.max_le.mpr ⟨htr_m1, htr_m2⟩)

attribute [irreducible] logDepth_dyadicBal_iff_spiraBalance

/-- **Bonet–Buss Log-Depth Balanced Frege Axioms (`logDepthFrege_proves_balance_ax`):**
For every Hilbert Frege axiom instance `a`, `spiraBalance a.formula` has a `DAGFregeProof` of
depth `≤ 60 * log₂(|a.formula| + 2) + 820` and polynomial size `≤ 2 * 10 ^ 115 * (|a.formula| + 1) ^ 40`. -/
def logDepthFrege_proves_balance_ax (a : FregeAxiom) :
    DAGFregeProof (spiraBalance a.formula) :=
  dagIffElimL (logDepth_dyadicBal_iff_spiraBalance a.formula) (dagDyadicBal_ax a)

/-- Size and depth bounds for `logDepthFrege_proves_balance_ax`. -/
theorem logDepthFrege_proves_balance_ax_bounds (a : FregeAxiom) :
    (logDepthFrege_proves_balance_ax a).dagSize ≤ 2 * 10 ^ 115 * (a.formula.bSize + 1) ^ 40 ∧
    (logDepthFrege_proves_balance_ax a).dagMaxDepth ≤ 60 * Nat.log2 (a.formula.bSize + 2) + 820 := by
  dsimp only [logDepthFrege_proves_balance_ax]
  let n := a.formula.bSize + 1
  have hpos : 1 ≤ n := Nat.succ_pos _
  have h1 := logDepth_dyadicBal_iff_spiraBalance_bounds a.formula
  have h2 := dagDyadicBal_ax_bounds a
  have hsz_s := bSize_spiraBalance_le a.formula; have hd_s := bDepth_spiraBalance_le a.formula
  have hsz_d := bSize_dyadicBal_le a.formula; have hd_d := bDepth_dyadicBal_le a.formula
  have hlog : Nat.log2 a.formula.bSize ≤ Nat.log2 (a.formula.bSize + 2) := nat_log2_mono (by omega)
  have h940 : a.formula.bSize ^ 9 ≤ n ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 9) (Nat.pow_le_pow_right hpos (by omega))
  have h540 : a.formula.bSize ^ 5 ≤ n ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
  have h440 : n ^ 4 ≤ n ^ 40 := Nat.pow_le_pow_right hpos (by omega)
  have hpos40 : 1 ≤ n ^ 40 := Nat.pow_pos hpos
  have hn40 : n ^ 40 = (a.formula.bSize + 1) ^ 40 := rfl
  have hn4 : n ^ 4 = (a.formula.bSize + 1) ^ 4 := rfl
  constructor
  · have hm := dagIffElimL_size (logDepth_dyadicBal_iff_spiraBalance a.formula) (dagDyadicBal_ax a)
    exact Nat.le_trans hm (by omega)
  · have hm := dagIffElimL_depth (logDepth_dyadicBal_iff_spiraBalance a.formula) (dagDyadicBal_ax a)
    exact Nat.le_trans hm (by omega)

/-- **Bonet–Buss Log-Depth Modus Ponens Bridge (`logDepthFrege_proves_balance_imp`):**
`spiraBalance (A → B) → spiraBalance A → spiraBalance B` has a `DAGFregeProof` of depth
`≤ 60 * log₂(|A| + |B| + 3) + 850` and polynomial size `≤ 10 ^ 116 * (|A| + |B| + 2) ^ 40`. -/
def logDepthFrege_proves_balance_imp (A B : BForm) :
    DAGFregeProof (.imp (spiraBalance (.imp A B)) (.imp (spiraBalance A) (spiraBalance B))) :=
  let p1 := dagIffSymm (logDepth_dyadicBal_iff_spiraBalance (.imp A B))
  let p2 := dagDyadicBal_imp A B
  let p3 := dagCongImp (logDepth_dyadicBal_iff_spiraBalance A) (logDepth_dyadicBal_iff_spiraBalance B)
  let pall := dagIffTrans (dagIffTrans p1 p2) p3
  dagIffMP pall

/-- Size and depth bounds for `logDepthFrege_proves_balance_imp`. -/
theorem logDepthFrege_proves_balance_imp_bounds (A B : BForm) :
    (logDepthFrege_proves_balance_imp A B).dagSize ≤ 10 ^ 116 * (A.bSize + B.bSize + 2) ^ 40 ∧
    (logDepthFrege_proves_balance_imp A B).dagMaxDepth ≤
      60 * Nat.log2 (A.bSize + B.bSize + 3) + 850 := by
  dsimp only [logDepthFrege_proves_balance_imp]
  let m := A.bSize + B.bSize + 2
  have hpos : 1 ≤ m := by omega
  have hpos40 : 1 ≤ m ^ 40 := Nat.pow_pos hpos
  have hAB : (BForm.imp A B).bSize + 1 = m := by dsimp [BForm.bSize, m]
  have hA_le : A.bSize + 1 ≤ m := by omega
  have hB_le : B.bSize + 1 ≤ m := by omega
  have hbAB := logDepth_dyadicBal_iff_spiraBalance_bounds (.imp A B)
  have hbA := logDepth_dyadicBal_iff_spiraBalance_bounds A
  have hbB := logDepth_dyadicBal_iff_spiraBalance_bounds B
  have hdi := dagDyadicBal_imp_bounds A B
  have hA40 : (A.bSize + 1) ^ 40 ≤ m ^ 40 := Nat.pow_le_pow_left hA_le 40
  have hB40 : (B.bSize + 1) ^ 40 ≤ m ^ 40 := Nat.pow_le_pow_left hB_le 40
  have h840 : (BForm.imp A B).bSize ^ 8 ≤ m ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 8) (Nat.pow_le_pow_right hpos (by omega))
  have h540 : (BForm.imp A B).bSize ^ 5 ≤ m ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
  have hA5 : A.bSize ^ 5 ≤ m ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
  have hB5 : B.bSize ^ 5 ≤ m ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
  have h440 : m ^ 4 ≤ m ^ 40 := Nat.pow_le_pow_right hpos (by omega)
  have hA4 : (A.bSize + 1) ^ 4 ≤ m ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left hA_le 4) h440
  have hB4 : (B.bSize + 1) ^ 4 ≤ m ^ 40 :=
    Nat.le_trans (Nat.pow_le_pow_left hB_le 4) h440
  have hlogA : Nat.log2 (A.bSize + 2) ≤ Nat.log2 (A.bSize + B.bSize + 3) := nat_log2_mono (by omega)
  have hlogB : Nat.log2 (B.bSize + 2) ≤ Nat.log2 (A.bSize + B.bSize + 3) := nat_log2_mono (by omega)
  have hlogAB : Nat.log2 (BForm.imp A B).bSize ≤ Nat.log2 (A.bSize + B.bSize + 3) :=
    nat_log2_mono (by dsimp [BForm.bSize]; omega)
  have hlogA0 : Nat.log2 A.bSize ≤ Nat.log2 (A.bSize + B.bSize + 3) := nat_log2_mono (by omega)
  have hlogB0 : Nat.log2 B.bSize ≤ Nat.log2 (A.bSize + B.bSize + 3) := nat_log2_mono (by omega)
  have hsAB := bSize_spiraBalance_le (.imp A B); have hdAB := bDepth_spiraBalance_le (.imp A B)
  have hsA := bSize_spiraBalance_le A; have hdA := bDepth_spiraBalance_le A
  have hsB := bSize_spiraBalance_le B; have hdB := bDepth_spiraBalance_le B
  have hdbAB := bSize_dyadicBal_le (.imp A B); have hdbAB_d := bDepth_dyadicBal_le (.imp A B)
  have hdbA := bSize_dyadicBal_le A; have hdbA_d := bDepth_dyadicBal_le A
  have hdbB := bSize_dyadicBal_le B; have hdbB_d := bDepth_dyadicBal_le B
  let p1 := dagIffSymm (logDepth_dyadicBal_iff_spiraBalance (.imp A B))
  let p2 := dagDyadicBal_imp A B
  let p3 := dagCongImp (logDepth_dyadicBal_iff_spiraBalance A) (logDepth_dyadicBal_iff_spiraBalance B)
  have hm40 : m ^ 40 = (A.bSize + B.bSize + 2) ^ 40 := rfl
  have ⟨hbAB_sz, hbAB_d⟩ := hbAB
  have ⟨hbA_sz, hbA_d⟩ := hbA
  have ⟨hbB_sz, hbB_d⟩ := hbB
  have ⟨hdi_sz, hdi_d⟩ := hdi
  constructor
  · have hmp := dagIffMP_size (dagIffTrans (dagIffTrans p1 p2) p3)
    have ht2 := dagIffTrans_size (dagIffTrans p1 p2) p3
    have ht1 := dagIffTrans_size p1 p2
    have hp1 := dagIffSymm_size (logDepth_dyadicBal_iff_spiraBalance (.imp A B))
    have hp3 := (dagCongImp_bounds (logDepth_dyadicBal_iff_spiraBalance A)
      (logDepth_dyadicBal_iff_spiraBalance B)).1
    rw [hAB] at hbAB_sz hsAB
    dsimp only [p1, p2, p3, BForm.bSize] at hmp ht2 ht1 hp1 hp3 ⊢
    exact Nat.le_trans hmp (by omega)
  · clear hbAB_sz hbA_sz hbB_sz hdi_sz hsAB hsA hsB hdbAB hdbA hdbB hA40 hB40 h840 h540 hA5 hB5
      h440 hA4 hB4 hm40 hpos40
    have hmp := dagIffMP_depth (dagIffTrans (dagIffTrans p1 p2) p3)
    have ht2 := dagIffTrans_depth (dagIffTrans p1 p2) p3
    have ht1 := dagIffTrans_depth p1 p2
    have hp1 := dagIffSymm_depth (logDepth_dyadicBal_iff_spiraBalance (.imp A B))
    have hp3 := (dagCongImp_bounds (logDepth_dyadicBal_iff_spiraBalance A)
      (logDepth_dyadicBal_iff_spiraBalance B)).2
    have hAB2 : (BForm.imp A B).bSize + 2 = A.bSize + B.bSize + 3 := by dsimp [BForm.bSize]
    rw [hAB2] at hbAB_d hdAB
    let L := Nat.log2 (A.bSize + B.bSize + 3)
    let M := 60 * L + 850
    have h1 : (spiraBalance (.imp A B)).bDepth ≤ 6 * L + 4 := hdAB
    have h2 : (spiraBalance A).bDepth ≤ 6 * L + 4 := by dsimp only [L]; omega
    have h3 : (spiraBalance B).bDepth ≤ 6 * L + 4 := by dsimp only [L]; omega
    have h4 : (dyadicBal (.imp A B)).bDepth ≤ 10 * L := by dsimp only [L]; omega
    have h5 : (dyadicBal A).bDepth ≤ 10 * L := by dsimp only [L]; omega
    have h6 : (dyadicBal B).bDepth ≤ 10 * L := by dsimp only [L]; omega
    have h_dbimp : (BForm.imp (dyadicBal A) (dyadicBal B)).bDepth ≤ 10 * L + 1 := by
      dsimp only [BForm.bDepth]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨h5, h6⟩) 1
    have h_spimp : (BForm.imp (spiraBalance A) (spiraBalance B)).bDepth ≤ 6 * L + 5 := by
      dsimp only [BForm.bDepth]; exact Nat.add_le_add_right (Nat.max_le.mpr ⟨h2, h3⟩) 1
    have dp1 : p1.dagMaxDepth ≤ M := by
      dsimp only [p1, M, L] at *
      have hm : max (dyadicBal (.imp A B)).bDepth (spiraBalance (.imp A B)).bDepth ≤
          10 * Nat.log2 (A.bSize + B.bSize + 3) + 5 :=
        Nat.max_le.mpr ⟨Nat.le_trans h4 (by omega), Nat.le_trans h1 (by omega)⟩
      exact Nat.le_trans hp1 (Nat.max_le.mpr ⟨by omega, by omega⟩)
    have dp2 : p2.dagMaxDepth ≤ M := by dsimp only [p2, M, L] at *; omega
    have dp3 : p3.dagMaxDepth ≤ M := by
      dsimp only [p3]
      have hm1 : max (logDepth_dyadicBal_iff_spiraBalance A).dagMaxDepth
          (logDepth_dyadicBal_iff_spiraBalance B).dagMaxDepth ≤ M :=
        Nat.max_le.mpr ⟨by dsimp only [M, L]; omega, by dsimp only [M, L]; omega⟩
      have hm2 : max (max (dyadicBal A).bDepth (spiraBalance A).bDepth)
          (max (dyadicBal B).bDepth (spiraBalance B).bDepth) + 25 ≤ M := by
        have ha : max (dyadicBal A).bDepth (spiraBalance A).bDepth ≤ 10 * L + 5 :=
          Nat.max_le.mpr ⟨Nat.le_trans h5 (by omega), Nat.le_trans h2 (by omega)⟩
        have hb : max (dyadicBal B).bDepth (spiraBalance B).bDepth ≤ 10 * L + 5 :=
          Nat.max_le.mpr ⟨Nat.le_trans h6 (by omega), Nat.le_trans h3 (by omega)⟩
        have hab : max (max (dyadicBal A).bDepth (spiraBalance A).bDepth)
            (max (dyadicBal B).bDepth (spiraBalance B).bDepth) ≤ 10 * L + 5 :=
          Nat.max_le.mpr ⟨ha, hb⟩
        dsimp only [M]; omega
      exact Nat.le_trans hp3 (Nat.max_le.mpr ⟨hm1, hm2⟩)
    have dt1 : (dagIffTrans p1 p2).dagMaxDepth ≤ M := by
      have hm : max (spiraBalance (.imp A B)).bDepth
          (max (dyadicBal (.imp A B)).bDepth (BForm.imp (dyadicBal A) (dyadicBal B)).bDepth) ≤
          10 * L + 5 :=
        Nat.max_le.mpr ⟨Nat.le_trans h1 (by omega),
          Nat.max_le.mpr ⟨Nat.le_trans h4 (by omega), Nat.le_trans h_dbimp (by omega)⟩⟩
      exact Nat.le_trans ht1 (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨dp1, dp2⟩, by dsimp only [M]; omega⟩)
    have dt2 : (dagIffTrans (dagIffTrans p1 p2) p3).dagMaxDepth ≤ M := by
      have hm : max (spiraBalance (.imp A B)).bDepth
          (max (BForm.imp (dyadicBal A) (dyadicBal B)).bDepth
            (BForm.imp (spiraBalance A) (spiraBalance B)).bDepth) ≤ 10 * L + 5 :=
        Nat.max_le.mpr ⟨Nat.le_trans h1 (by omega),
          Nat.max_le.mpr ⟨Nat.le_trans h_dbimp (by omega), Nat.le_trans h_spimp (by omega)⟩⟩
      exact Nat.le_trans ht2 (Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨dt1, dp3⟩, by dsimp only [M]; omega⟩)
    have hfin : max (spiraBalance (.imp A B)).bDepth
        (BForm.imp (spiraBalance A) (spiraBalance B)).bDepth + 3 ≤ M := by
      have hm : max (spiraBalance (.imp A B)).bDepth
          (BForm.imp (spiraBalance A) (spiraBalance B)).bDepth ≤ 10 * L + 5 :=
        Nat.max_le.mpr ⟨Nat.le_trans h1 (by omega), Nat.le_trans h_spimp (by omega)⟩
      dsimp only [M]; omega
    exact Nat.le_trans hmp (Nat.max_le.mpr ⟨dt2, hfin⟩)

/-- **Theorem 3 (Bonet–Buss 1994 `NC¹`-Frege `≡_p` Unrestricted Frege — `logDepthFrege_p_simulates_frege`):**
Every unrestricted `DAGFregeProof φ` of size `S` constructively compiles into:
1. A logarithmic-depth `DAGFregeProof (spiraBalance φ)` of depth `≤ 60 * log₂(S + 2) + 820`
   and polynomial size `≤ 2 * 10 ^ 115 * (S + 1) ^ 40`;
2. Via Krajíček's Theorem 1 (`dagToTreeFrege`), a logarithmic-depth **tree-like**
   `TreeFregeProof (spiraBalance φ)` of depth `≤ 145 * log₂(S + 2) + 1700` and polynomial size;
3. For any formula `φ` (in particular any shallow CNF or `O(log S)`-depth formula), BOTH a
   `DAGFregeProof φ` of depth `≤ max φ.bDepth (13 * log₂(S + 1) + 145) + 40` and size
   `≤ 2 * 10 ^ 11 * (S + 1) ^ 10`, AND a `TreeFregeProof φ` of depth
   `≤ max φ.bDepth (13 * log₂(S + 1) + 145) + 20 * log₂(S + 2) + 160` and size
   `≤ 10 ^ 38 * (S + 1) ^ 30`! -/
theorem logDepthFrege_p_simulates_frege {φ : BForm} (π : DAGFregeProof φ) :
    (∃ π' : DAGFregeProof (spiraBalance φ),
      π'.dagSize ≤ 2 * 10 ^ 115 * (π.dagSize + 1) ^ 40 ∧
      π'.dagMaxDepth ≤ 60 * Nat.log2 (π.dagSize + 2) + 820) ∧
    (∃ τ' : TreeFregeProof (spiraBalance φ),
      τ'.treeSize ≤ (10 ^ 120) ^ 3 * (π.dagSize + 1) ^ 120 ∧
      τ'.treeMaxDepth ≤ 145 * Nat.log2 (π.dagSize + 2) + 1700) ∧
    (∃ π₀ : DAGFregeProof φ,
      π₀.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
      π₀.dagMaxDepth ≤ max φ.bDepth (13 * Nat.log2 (π.dagSize + 1) + 145) + 40) ∧
    (∃ τ₀ : TreeFregeProof φ,
      τ₀.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
      τ₀.treeMaxDepth ≤ max φ.bDepth (13 * Nat.log2 (π.dagSize + 1) + 145) +
        20 * Nat.log2 (π.dagSize + 2) + 160) := by
  let S := π.dagSize
  have hS_eq : S = π.dagSize := rfl
  have hpos : 1 ≤ S + 1 := Nat.succ_pos S
  have hφ_le : φ.bSize ≤ S := by
    have hlen := list_length_pos_of_ne_nil π.nonempty
    have h1 := π.line_bSize_le_dagSize (k := π.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq] at h1; exact h1
  have hp_d := dagToLogDepthDyadic_bounds π
  have hself := dagDyadicBalIffSelf_bounds φ
  have hsp := logDepth_dyadicBal_iff_spiraBalance_bounds φ
  have hdb_sz := bSize_dyadicBal_le φ; have hdb_d := bDepth_dyadicBal_le φ
  have hs_sz := bSize_spiraBalance_le φ; have hs_d := bDepth_spiraBalance_le φ
  have hlogφ : Nat.log2 φ.bSize ≤ Nat.log2 (S + 1) := nat_log2_mono (by omega)
  have hlogφ2 : Nat.log2 (φ.bSize + 2) ≤ Nat.log2 (S + 2) := nat_log2_mono (by omega)
  have hlogS : Nat.log2 (S + 1) ≤ Nat.log2 (S + 2) := nat_log2_mono (by omega)
  have hS10 : (S + 1) ^ 10 = (π.dagSize + 1) ^ 10 := rfl
  have hS30 : (S + 1) ^ 30 = (π.dagSize + 1) ^ 30 := rfl
  have hS40 : (S + 1) ^ 40 = (π.dagSize + 1) ^ 40 := rfl
  have hS120 : (S + 1) ^ 120 = (π.dagSize + 1) ^ 120 := rfl
  have hlogS1 : Nat.log2 (S + 1) = Nat.log2 (π.dagSize + 1) := rfl
  have hlogS2 : Nat.log2 (S + 2) = Nat.log2 (π.dagSize + 2) := rfl
  -- (1) Log-depth DAG proof of `spiraBalance φ`
  let π' : DAGFregeProof (spiraBalance φ) :=
    dagIffElimL (logDepth_dyadicBal_iff_spiraBalance φ) (dagToLogDepthDyadic π)
  have hπ'_sz : π'.dagSize ≤ 2 * 10 ^ 115 * (S + 1) ^ 40 := by
    have hm := dagIffElimL_size (logDepth_dyadicBal_iff_spiraBalance φ) (dagToLogDepthDyadic π)
    have h40 : (φ.bSize + 1) ^ 40 ≤ (S + 1) ^ 40 := Nat.pow_le_pow_left (by omega) 40
    have h10 : (S + 1) ^ 10 ≤ (S + 1) ^ 40 := Nat.pow_le_pow_right hpos (by omega)
    have h5 : φ.bSize ^ 5 ≤ (S + 1) ^ 40 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
    have h4 : (φ.bSize + 1) ^ 4 ≤ (S + 1) ^ 40 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_right hpos (by omega))
    have hpos40 : 1 ≤ (S + 1) ^ 40 := Nat.pow_pos hpos
    exact Nat.le_trans hm (by omega)
  have hπ'_d : π'.dagMaxDepth ≤ 60 * Nat.log2 (S + 2) + 820 := by
    have hm := dagIffElimL_depth (logDepth_dyadicBal_iff_spiraBalance φ) (dagToLogDepthDyadic π)
    exact Nat.le_trans hm (by omega)
  -- (2) Log-depth Tree proof of `spiraBalance φ`
  let τ' : TreeFregeProof (spiraBalance φ) := dagToTreeFrege π'
  have hτ'_sz : τ'.treeSize ≤ (10 ^ 120) ^ 3 * (S + 1) ^ 120 := by
    have h1 := treeFrege_p_simulates_dagFrege π'
    have h2 : π'.dagSize + 1 ≤ 3 * 10 ^ 115 * (S + 1) ^ 40 := by
      have : 1 ≤ (S + 1) ^ 40 := Nat.pow_pos hpos; omega
    have h3 : (π'.dagSize + 1) ^ 3 ≤ (3 * 10 ^ 115) ^ 3 * (S + 1) ^ 120 := by
      calc (π'.dagSize + 1) ^ 3 ≤ (3 * 10 ^ 115 * (S + 1) ^ 40) ^ 3 := Nat.pow_le_pow_left h2 3
        _ = (3 * 10 ^ 115) ^ 3 * ((S + 1) ^ 40) ^ 3 := Nat.mul_pow _ _ _
        _ = (3 * 10 ^ 115) ^ 3 * (S + 1) ^ 120 := by rw [← Nat.pow_mul]
    have hc : 3500 * (3 * 10 ^ 115) ^ 3 ≤ (10 ^ 120) ^ 3 := by
      have hmul : (3 * 10 ^ 115) ^ 3 = 3 ^ 3 * (10 ^ 115) ^ 3 := Nat.mul_pow _ _ _
      have hsmall : 3500 * 3 ^ 3 ≤ (10 ^ 5) ^ 3 := by decide
      have hpow : (10 ^ 5) ^ 3 * (10 ^ 115) ^ 3 = (10 ^ 120) ^ 3 := by
        rw [← Nat.mul_pow, ← Nat.pow_add]
      calc 3500 * (3 * 10 ^ 115) ^ 3
          = 3500 * (3 ^ 3 * (10 ^ 115) ^ 3) := by rw [hmul]
        _ = (3500 * 3 ^ 3) * (10 ^ 115) ^ 3 := (Nat.mul_assoc _ _ _).symm
        _ ≤ (10 ^ 5) ^ 3 * (10 ^ 115) ^ 3 := Nat.mul_le_mul_right _ hsmall
        _ = (10 ^ 120) ^ 3 := hpow
    calc τ'.treeSize ≤ 3500 * (π'.dagSize + 1) ^ 3 := h1
      _ ≤ 3500 * ((3 * 10 ^ 115) ^ 3 * (S + 1) ^ 120) := Nat.mul_le_mul_left _ h3
      _ = (3500 * (3 * 10 ^ 115) ^ 3) * (S + 1) ^ 120 := (Nat.mul_assoc _ _ _).symm
      _ ≤ (10 ^ 120) ^ 3 * (S + 1) ^ 120 := Nat.mul_le_mul_right _ hc
  have hτ'_d : τ'.treeMaxDepth ≤ 145 * Nat.log2 (S + 2) + 1700 := by
    have h1 := dagToTreeFrege_depth_le π'
    have h2 : π'.dagSize + 1 ≤ 3 * 10 ^ 115 * (S + 1) ^ 40 := by
      have : 1 ≤ (S + 1) ^ 40 := Nat.pow_pos hpos; omega
    have hlog_π' : Nat.log2 (π'.dagSize + 1) ≤ 40 * Nat.log2 (S + 2) + 425 := by
      have hle := Nat.le_trans (nat_log2_mono h2) (nat_log2_mul_le (3 * 10 ^ 115) ((S + 1) ^ 40))
      have hp := nat_log2_pow_le (S + 1) 40
      have hc : Nat.log2 (3 * 10 ^ 115) ≤ 384 := by decide
      omega
    change (dagToTreeFrege π').treeMaxDepth ≤ _
    omega
  -- (3) Log-depth DAG proof of original `φ`
  let π₀ : DAGFregeProof φ := dagIffElimL (dagDyadicBalIffSelf φ) (dagToLogDepthDyadic π)
  have hπ₀_sz : π₀.dagSize ≤ 2 * 10 ^ 11 * (S + 1) ^ 10 := by
    have hm := dagIffElimL_size (dagDyadicBalIffSelf φ) (dagToLogDepthDyadic π)
    have h9 : φ.bSize ^ 9 ≤ (S + 1) ^ 10 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) 9) (Nat.pow_le_pow_right hpos (by omega))
    have h5 : φ.bSize ^ 5 ≤ (S + 1) ^ 10 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (Nat.pow_le_pow_right hpos (by omega))
    have hpos10 : 1 ≤ (S + 1) ^ 10 := Nat.pow_pos hpos
    have hφ10 : φ.bSize ≤ (S + 1) ^ 10 := by
      have h1 : (S + 1) ^ 1 ≤ (S + 1) ^ 10 := Nat.pow_le_pow_right hpos (by omega)
      rw [Nat.pow_one] at h1; omega
    exact Nat.le_trans hm (by omega)
  have hπ₀_d : π₀.dagMaxDepth ≤ max φ.bDepth (13 * Nat.log2 (S + 1) + 145) + 40 := by
    have hm := dagIffElimL_depth (dagDyadicBalIffSelf φ) (dagToLogDepthDyadic π)
    exact Nat.le_trans hm (by omega)
  -- (4) Log-depth Tree proof of original `φ`
  let τ₀ : TreeFregeProof φ := dagToTreeFrege π₀
  have hτ₀_sz : τ₀.treeSize ≤ 10 ^ 38 * (S + 1) ^ 30 := by
    have h1 := treeFrege_p_simulates_dagFrege π₀
    have h2 : π₀.dagSize + 1 ≤ 3 * 10 ^ 11 * (S + 1) ^ 10 := by
      have : 1 ≤ (S + 1) ^ 10 := Nat.pow_pos hpos; omega
    have h3 : (π₀.dagSize + 1) ^ 3 ≤ (3 * 10 ^ 11) ^ 3 * (S + 1) ^ 30 := by
      calc (π₀.dagSize + 1) ^ 3 ≤ (3 * 10 ^ 11 * (S + 1) ^ 10) ^ 3 := Nat.pow_le_pow_left h2 3
        _ = (3 * 10 ^ 11) ^ 3 * ((S + 1) ^ 10) ^ 3 := Nat.mul_pow _ _ _
        _ = (3 * 10 ^ 11) ^ 3 * (S + 1) ^ 30 := by rw [← Nat.pow_mul]
    have hc : 3500 * (3 * 10 ^ 11) ^ 3 ≤ 10 ^ 38 := by decide
    calc τ₀.treeSize ≤ 3500 * (π₀.dagSize + 1) ^ 3 := h1
      _ ≤ 3500 * ((3 * 10 ^ 11) ^ 3 * (S + 1) ^ 30) := Nat.mul_le_mul_left _ h3
      _ = (3500 * (3 * 10 ^ 11) ^ 3) * (S + 1) ^ 30 := (Nat.mul_assoc _ _ _).symm
      _ ≤ 10 ^ 38 * (S + 1) ^ 30 := Nat.mul_le_mul_right _ hc
  have hτ₀_d : τ₀.treeMaxDepth ≤
      max φ.bDepth (13 * Nat.log2 (S + 1) + 145) + 20 * Nat.log2 (S + 2) + 160 := by
    have h1 := dagToTreeFrege_depth_le π₀
    have h2 : π₀.dagSize + 1 ≤ 3 * 10 ^ 11 * (S + 1) ^ 10 := by
      have : 1 ≤ (S + 1) ^ 10 := Nat.pow_pos hpos; omega
    have hlog_π₀ : Nat.log2 (π₀.dagSize + 1) ≤ 10 * Nat.log2 (S + 2) + 50 := by
      have hle := Nat.le_trans (nat_log2_mono h2) (nat_log2_mul_le (3 * 10 ^ 11) ((S + 1) ^ 10))
      have hp := nat_log2_pow_le (S + 1) 10
      have hc : Nat.log2 (3 * 10 ^ 11) ≤ 39 := by decide
      omega
    change (dagToTreeFrege π₀).treeMaxDepth ≤ _
    omega
  exact ⟨⟨π', hπ'_sz, hπ'_d⟩, ⟨τ', hτ'_sz, hτ'_d⟩, ⟨π₀, hπ₀_sz, hπ₀_d⟩, ⟨τ₀, hτ₀_sz, hτ₀_d⟩⟩

/-! ## Section 2: Balanced CNF Encoding, Sound `CNFProofSystem`s, & Sharp `AC⁰`/`NC¹`-Frege Bridge -/

/-- Translate a CNF literal into a depth-`≤ 1` `BForm`. -/
def litToBForm {n : Nat} (l : Lit n) : BForm :=
  if l.sign then .var l.var.val else .neg (.var l.var.val)

/-- Evaluation of `litToBForm` agrees with `Lit.eval`. -/
theorem bEval_litToBForm {n : Nat} (α : Fin n → Bool) (l : Lit n) :
    (litToBForm l).bEval (fun i => if h : i < n then α ⟨i, h⟩ else false) = l.eval α := by
  dsimp only [litToBForm, Lit.eval]
  cases h : l.sign <;> simp [BForm.bEval, l.var.isLt]

/-- Depth bound for `litToBForm`: `≤ 1`. -/
theorem bDepth_litToBForm_le {n : Nat} (l : Lit n) : (litToBForm l).bDepth ≤ 1 := by
  dsimp only [litToBForm]; cases l.sign <;> simp [BForm.bDepth]

/-- Balanced disjunction over a list of binary formulas (depth `≤ ⌈log₂(|L| + 1)⌉ + maxDepth`). -/
def balOr : List BForm → BForm
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest =>
      let l := φ :: ψ :: rest
      let half := l.length / 2
      .or (balOr (l.take half)) (balOr (l.drop half))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Semantic evaluation of `balOr`: `true` iff some formula in `l` evaluates to `true`. -/
theorem bEval_balOr (ρ : Nat → Bool) : ∀ (l : List BForm),
    (balOr l).bEval ρ = l.any (fun φ => φ.bEval ρ)
  | [] => by simp [balOr, BForm.bEval]
  | [φ] => by simp [balOr]
  | φ :: ψ :: rest => by
      let l := φ :: ψ :: rest
      have hlen : 2 ≤ l.length := by simp [l]
      have hlt1 : (l.take (l.length / 2)).length < l.length := by
        rw [List.length_take]; omega
      have hlt2 : (l.drop (l.length / 2)).length < l.length := by
        rw [List.length_drop]; omega
      rw [balOr.eq_def]
      dsimp only [BForm.bEval]
      rw [bEval_balOr ρ (l.take (l.length / 2)), bEval_balOr ρ (l.drop (l.length / 2))]
      have hsplit : l = l.take (l.length / 2) ++ l.drop (l.length / 2) := (List.take_append_drop _ _).symm
      conv => rhs; rw [show (φ :: ψ :: rest) = l from rfl, hsplit, List.any_append]
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Helper: if `l.length ≤ 2 ^ k` and every element has depth `≤ D`, then `(balOr l).bDepth ≤ k + D`. -/
private theorem bDepth_balOr_pow : ∀ (k : Nat) (l : List BForm) (D : Nat),
    l.length ≤ 2 ^ k → (∀ φ ∈ l, φ.bDepth ≤ D) → (balOr l).bDepth ≤ k + D
  | 0, [], _, _, _ => by simp [balOr, BForm.bDepth]
  | 0, [φ], D, _, h => by have := h φ (List.mem_cons_self ..); simp only [balOr]; omega
  | 0, _ :: _ :: _, _, hlen, _ => by simp at hlen
  | k + 1, [], _, _, _ => by simp [balOr, BForm.bDepth]
  | k + 1, [φ], D, _, h => by have := h φ (List.mem_cons_self ..); simp only [balOr]; omega
  | k + 1, φ :: ψ :: rest, D, hlen, h => by
      let l := φ :: ψ :: rest
      have h1 : (l.take (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have h2 : (l.drop (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; rw [Nat.pow_succ] at hlen; dsimp only [l] at hlen ⊢; omega
      have ih1 := bDepth_balOr_pow k (l.take (l.length / 2)) D h1
        (fun x hx => h x (List.mem_of_mem_take hx))
      have ih2 := bDepth_balOr_pow k (l.drop (l.length / 2)) D h2
        (fun x hx => h x (List.mem_of_mem_drop hx))
      rw [balOr.eq_def]; dsimp only [BForm.bDepth]; dsimp only [l] at ih1 ih2; omega

/-- Depth bound for `balOr`: if every element has depth `≤ D`, then
`(balOr l).bDepth ≤ Nat.log2 l.length + D + 1`. -/
theorem bDepth_balOr_le (l : List BForm) (D : Nat) (h : ∀ φ ∈ l, φ.bDepth ≤ D) :
    (balOr l).bDepth ≤ Nat.log2 l.length + D + 1 := by
  by_cases h0 : l.length = 0
  · cases l with
    | nil => simp [balOr, BForm.bDepth]
    | cons _ _ => simp at h0
  · have hlt : l.length < 2 ^ (Nat.log2 l.length + 1) := (Nat.log2_lt h0).mp (Nat.lt_succ_self _)
    have := bDepth_balOr_pow (Nat.log2 l.length + 1) l D (by omega) h
    omega

/-- Balanced disjunction encoding of a CNF clause (`Clause n`). -/
def clauseToBalBForm {n : Nat} (C : Clause n) : BForm :=
  balOr (C.map litToBForm)

/-- Semantic agreement of `clauseToBalBForm` with `Clause.eval`. -/
theorem bEval_clauseToBalBForm {n : Nat} (α : Fin n → Bool) (C : Clause n) :
    (clauseToBalBForm C).bEval (fun i => if h : i < n then α ⟨i, h⟩ else false) = C.eval α := by
  dsimp only [clauseToBalBForm, Clause.eval]
  rw [bEval_balOr, List.any_map]
  exact List.any_congr rfl (fun l => bEval_litToBForm α l)

/-- Helper: semantic evaluation of `BalTree.toForm`. -/
private theorem bEval_balTree (ρ : Nat → Bool) (t : BalTree) :
    t.toForm.bEval ρ = t.leaves.all (fun φ => φ.bEval ρ) := by
  induction t with
  | leaf φ => simp [BalTree.toForm, BalTree.leaves]
  | node l r ihl ihr => simp [BalTree.toForm, BalTree.leaves, BForm.bEval, ihl, ihr]

/-- Helper: semantic evaluation of `forestForm`. -/
private theorem bEval_forestForm (ρ : Nat → Bool) (F : BalForest) :
    (forestForm F).bEval ρ = (forestLeaves F).all (fun φ => φ.bEval ρ) := by
  induction F with
  | nil => simp [forestForm, forestLeaves, BForm.bEval]
  | cons slot rest ih =>
      cases slot with
      | none => exact ih
      | some t => simp [forestForm, forestLeaves, BForm.bEval, bEval_balTree, ih]

/-- Helper: semantic evaluation of `balAnd`. -/
private theorem bEval_balAnd (ρ : Nat → Bool) (L : List BForm) :
    (balAnd L).bEval ρ = L.all (fun φ => φ.bEval ρ) := by
  dsimp only [balAnd]
  rw [bEval_forestForm]
  have hmem := (balAndForest_invariants L).2.2.2.2
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h φ hφ => h φ ((hmem φ).mpr hφ), fun h φ hφ => h φ ((hmem φ).mp hφ)⟩

/-- Helper: upper bound on `listMaxDepth L` when every element has depth `≤ D`. -/
private theorem listMaxDepth_le_of_forall (L : List BForm) (D : Nat)
    (h : ∀ φ ∈ L, φ.bDepth ≤ D) : listMaxDepth L ≤ D := by
  have aux : ∀ (l : List BForm) (acc : Nat), acc ≤ D → (∀ φ ∈ l, φ.bDepth ≤ D) →
      l.foldl (fun a φ => max a φ.bDepth) acc ≤ D := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons φ rest ih =>
        intro acc hacc hmem
        exact ih (max acc φ.bDepth)
          (Nat.max_le.mpr ⟨hacc, hmem φ (List.mem_cons_self ..)⟩)
          (fun ψ hψ => hmem ψ (List.mem_cons_of_mem φ hψ))
  exact aux L 0 (Nat.zero_le D) h

/-- Balanced conjunction encoding of a CNF formula (`CNF n`) using `balAnd` from Core. -/
def cnfToBalBForm {n : Nat} (cnf : CNF n) : BForm :=
  balAnd (cnf.map clauseToBalBForm)

/-- Semantic agreement of `cnfToBalBForm` with `CNF.eval`. -/
theorem bEval_cnfToBalBForm {n : Nat} (α : Fin n → Bool) (cnf : CNF n) :
    (cnfToBalBForm cnf).bEval (fun i => if h : i < n then α ⟨i, h⟩ else false) = cnf.eval α := by
  dsimp only [cnfToBalBForm, CNF.eval]
  rw [bEval_balAnd, List.all_map]
  exact List.all_congr rfl (fun C => bEval_clauseToBalBForm α C)

/-- Helper: maximum clause length bound for `cnfToBalBForm` depth. -/
theorem bDepth_cnfToBalBForm_le {n : Nat} (cnf : CNF n) (W : Nat)
    (hW : ∀ C ∈ cnf, C.length ≤ W) :
    (cnfToBalBForm cnf).bDepth ≤ 2 * Nat.log2 cnf.length + Nat.log2 W + 4 := by
  dsimp only [cnfToBalBForm]
  have hmem : ∀ φ ∈ cnf.map clauseToBalBForm, φ.bDepth ≤ Nat.log2 W + 2 := by
    intro φ hφ
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hφ
    have h1 := bDepth_balOr_le (C.map litToBForm) 1 (fun ψ hψ => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hψ; exact bDepth_litToBForm_le l)
    rw [List.length_map] at h1
    have h2 : Nat.log2 C.length ≤ Nat.log2 W := nat_log2_mono (hW C hC)
    dsimp only [clauseToBalBForm]; omega
  have hbal := bDepth_balAnd_le (cnf.map clauseToBalBForm)
  have hlm := listMaxDepth_le_of_forall (cnf.map clauseToBalBForm) (Nat.log2 W + 2) hmem
  rw [List.length_map] at hbal; omega

/-- Helper: soundness bridge from any `BForm` refutation (`¬ cnfToBalBForm cnf` tautology) to
`cnf.Unsatisfiable`. -/
private theorem unsatisfiable_of_neg_cnfToBalBForm_taut {n : Nat} {cnf : CNF n}
    (htaut : (BForm.neg (cnfToBalBForm cnf)).IsTautology) : cnf.Unsatisfiable := by
  intro α
  have h1 := htaut (fun i => if h : i < n then α ⟨i, h⟩ else false)
  dsimp only [BForm.bEval] at h1
  rw [bEval_cnfToBalBForm] at h1
  cases hc : cnf.eval α <;> simp [hc] at h1 ⊢

/-- Sound `CNFProofSystem` for unrestricted DAG Frege (`DAGFregeProof`). -/
def dagFregeCNFSystem : CNFProofSystem where
  Proof := fun cnf => DAGFregeProof (.neg (cnfToBalBForm cnf))
  size := fun π => π.dagSize
  sound := fun π => unsatisfiable_of_neg_cnfToBalBForm_taut (dagFrege_sound π)

/-- Sound `CNFProofSystem` for tree-like Frege (`TreeFregeProof`). -/
def treeFregeCNFSystem : CNFProofSystem where
  Proof := fun cnf => TreeFregeProof (.neg (cnfToBalBForm cnf))
  size := fun π => π.treeSize
  sound := fun π => unsatisfiable_of_neg_cnfToBalBForm_taut (treeFrege_sound π)

/-- Sound `CNFProofSystem` for logarithmic-depth `NC¹`-Frege (`dagMaxDepth ≤ C₁ * log₂(S + 2) + C₂`). -/
def logDepthFregeCNFSystem (C₁ C₂ : Nat) : CNFProofSystem where
  Proof := fun cnf =>
    { π : DAGFregeProof (.neg (cnfToBalBForm cnf)) //
      π.dagMaxDepth ≤ C₁ * Nat.log2 (π.dagSize + 2) + C₂ }
  size := fun π => π.1.dagSize
  sound := fun π => unsatisfiable_of_neg_cnfToBalBForm_taut (dagFrege_sound π.1)

/-- Exact length and clause-width bounds for `phpCNF n`: every clause has length `≤ n + 2`,
and `(phpCNF n).length ≤ (n + 2) ^ 3`. -/
private theorem phpCNF_length_and_width (n : Nat) :
    (phpCNF n).length ≤ (n + 2) ^ 3 ∧ ∀ C ∈ phpCNF n, C.length ≤ n + 2 := by
  dsimp only [phpCNF]
  have hfl : ∀ (α β : Type) (l : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β l f B hB
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hx := hB x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
        omega
  have h1 : ((List.finRange (n + 1)).map (phpTotalityClause n)).length = n + 1 := by simp
  have h2 : ((List.finRange (n + 1)).flatMap (fun i₁ =>
      ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap (fun i₂ =>
        (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)))).length ≤
      (n + 1) * (n + 1) * n := by
    have hstep1 := hfl _ _ (List.finRange (n + 1))
      (fun i₁ => ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap
        (fun i₂ => (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)))
      ((n + 1) * n) (fun i₁ _ => by
      have hstep2 := hfl _ _
        ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val)))
        (fun i₂ => (List.finRange n).map (fun j => phpInjectivityClause n i₁ i₂ j)) n (fun i₂ _ => by
          simp)
      have hfilt : ((List.finRange (n + 1)).filter (fun i₂ => decide (i₁.val < i₂.val))).length ≤
          n + 1 := by
        have := List.length_filter_le (fun i₂ => decide (i₁.val < i₂.val)) (List.finRange (n + 1))
        simpa using this
      exact Nat.le_trans hstep2 (Nat.mul_le_mul_right n hfilt))
    simpa [Nat.mul_assoc] using hstep1
  constructor
  · rw [List.length_append, h1]
    have h3 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.pow_two]
    have hmul : (n + 1) * (n + 1) * n + (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) := by
      have hm1 : (n + 1) * (n + 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hm2 : (n + 1) * (n + 1) * n ≤ (n + 2) * (n + 2) * n := Nat.mul_le_mul_right n hm1
      have hm3 : (n + 2) * (n + 2) * n + (n + 2) * (n + 2) * 2 =
          (n + 2) * (n + 2) * (n + 2) := by rw [← Nat.mul_add]
      have hm4 : n + 1 ≤ (n + 2) * (n + 2) * 2 := by
        have : n + 2 ≤ (n + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega); omega
      omega
    rw [h3]; omega
  · intro C hC
    rcases List.mem_append.mp hC with hP | hH
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
      dsimp only [phpTotalityClause]; simp
    · obtain ⟨i₁, _, hH1⟩ := List.mem_flatMap.mp hH
      obtain ⟨i₂, _, hH2⟩ := List.mem_flatMap.mp hH1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hH2
      dsimp only [phpInjectivityClause]; simp

/-- Logarithmic depth of the balanced `PHP_n` formula:
`(BForm.neg (cnfToBalBForm (phpCNF n))).bDepth ≤ 7 * Nat.log2 (n + 2) + 11`. -/
theorem bDepth_phpCNF_bal_le (n : Nat) :
    (BForm.neg (cnfToBalBForm (phpCNF n))).bDepth ≤ 7 * Nat.log2 (n + 2) + 11 := by
  have ⟨hlen, hwid⟩ := phpCNF_length_and_width n
  have h1 := bDepth_cnfToBalBForm_le (phpCNF n) (n + 2) hwid
  have hlog : Nat.log2 (phpCNF n).length ≤ 3 * Nat.log2 (n + 2) + 3 :=
    Nat.le_trans (nat_log2_mono hlen) (by have := nat_log2_pow_le (n + 2) 3; omega)
  dsimp only [BForm.bDepth]; omega

/-- **Sharp `O(log n)`-Depth `NC¹`-Frege Compilation of `PHP_n` Refutations (`php_frege_compiles_to_nc1_frege`):**
ANY unrestricted `DAGFregeProof` refuting `phpCNF n` of size `S` constructively compiles into BOTH
a polynomial-size `O(log (S + n + 2))`-depth DAG Frege refutation AND a polynomial-size
`O(log (S + n + 2))`-depth tree-like Frege refutation of `phpCNF n`! -/
theorem php_frege_compiles_to_nc1_frege (n : Nat)
    (π : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n)))) :
    (∃ π' : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n))),
      π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
      π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + n + 2) + 195) ∧
    (∃ τ' : TreeFregeProof (.neg (cnfToBalBForm (phpCNF n))),
      τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
      τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + n + 2) + 310) := by
  obtain ⟨_, _, ⟨π₀, hπsz, hπd⟩, ⟨τ₀, hτsz, hτd⟩⟩ := logDepthFrege_p_simulates_frege π
  have hphp := bDepth_phpCNF_bal_le n
  have hl1 : Nat.log2 (n + 2) ≤ Nat.log2 (π.dagSize + n + 2) := nat_log2_mono (by omega)
  have hl2 : Nat.log2 (π.dagSize + 1) ≤ Nat.log2 (π.dagSize + n + 2) := nat_log2_mono (by omega)
  have hl3 : Nat.log2 (π.dagSize + 2) ≤ Nat.log2 (π.dagSize + n + 2) := nat_log2_mono (by omega)
  exact ⟨⟨π₀, hπsz, Nat.le_trans hπd (by omega)⟩, ⟨τ₀, hτsz, Nat.le_trans hτd (by omega)⟩⟩

/-- **Grand Synthesis — Krajíček (1994) `TreeFrege ≡_p DAGFrege`, Spira (1971) / Bonet–Buss (1994)
`NC¹`-Frege `≡_p` Unrestricted Frege, and Sharp `O(1)`-Depth (`AC⁰`-Frege) vs `O(log n)`-Depth
(`NC¹`-Frege) `PHP_n` Phase Transition:**
Unifies:
1. `TreeFrege ≡_p DAGFrege` (`treeFrege_p_equiv_dagFrege`, Krajíček Theorem 4.4.8),
2. Spira formula balancing inside Frege (`bEval_spiraBalance`, `bDepth_spiraBalance_le`,
   `bSize_spiraBalance_le`, `frege_proves_spiraBalance_iff`),
3. Bonet–Buss `NC¹`-Frege (`O(log S)`-depth) p-simulation of unrestricted Frege
   (`logDepthFrege_p_simulates_frege`) in both DAG and tree-like form,
4. `O(log (S + n))`-depth `NC¹`-Frege compilation of any `PHP_n` Frege refutation
   (`php_frege_compiles_to_nc1_frege`), contrasted with
5. The unconditional `AC⁰`-Frege (`O(1)`-depth) exponential and superpolynomial `PHP_n` lower
   bounds and `V⁰ ⊬ PHP` independence (`AC0FregePHPLowerBound`). -/
theorem frege_tree_dag_logdepth_grand_synthesis :
    ((∀ {φ : BForm} (π : TreeFregeProof φ),
        ∃ π' : DAGFregeProof φ, π'.dagSize ≤ π.treeSize ∧ π'.dagMaxDepth ≤ π.treeMaxDepth) ∧
      (∀ {φ : BForm} (π : DAGFregeProof φ),
        ∃ π' : TreeFregeProof φ,
          π'.treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
          π'.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) ∧
    (∀ φ : BForm,
      (∀ ρ, (spiraBalance φ).bEval ρ = φ.bEval ρ) ∧
      (spiraBalance φ).bDepth ≤ 6 * Nat.log2 (φ.bSize + 2) + 4 ∧
      (spiraBalance φ).bSize ≤ 6 * (φ.bSize + 1) ^ 4 ∧
      ∃ π : DAGFregeProof (φ.iff (spiraBalance φ)), π.dagSize ≤ 10 ^ 10 * (φ.bSize + 1) ^ 4) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      (∃ π' : DAGFregeProof (spiraBalance φ),
        π'.dagSize ≤ 2 * 10 ^ 115 * (π.dagSize + 1) ^ 40 ∧
        π'.dagMaxDepth ≤ 60 * Nat.log2 (π.dagSize + 2) + 820) ∧
      (∃ τ' : TreeFregeProof (spiraBalance φ),
        τ'.treeSize ≤ (10 ^ 120) ^ 3 * (π.dagSize + 1) ^ 120 ∧
        τ'.treeMaxDepth ≤ 145 * Nat.log2 (π.dagSize + 2) + 1700)) ∧
    (∀ (n : Nat) (π : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n)))),
      (∃ π' : DAGFregeProof (.neg (cnfToBalBForm (phpCNF n))),
        π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
        π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + n + 2) + 195) ∧
      (∃ τ' : TreeFregeProof (.neg (cnfToBalBForm (phpCNF n))),
        τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
        τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + n + 2) + 310)) ∧
    (∀ d : Nat,
      let E := 5 ^ (d + 2)
      let N₀ := 4 ^ E
      ∀ n : Nat, N₀ ≤ n → ∀ π : AC0FregeRefutation (phpCNF n) d,
        4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
    (∀ d k C : Nat, ∃ n : Nat, 2 ≤ n ∧ ∀ π : AC0FregeRefutation (phpCNF n) d,
      C * (n + 2) ^ k < π.symbolSize) ∧
    IsEmpty (V0Proof [] [phpSigmaB0Form]) :=
  ⟨treeFrege_p_equiv_dagFrege,
   fun φ => ⟨fun ρ => bEval_spiraBalance ρ φ, bDepth_spiraBalance_le φ, bSize_spiraBalance_le φ,
     ⟨frege_proves_spiraBalance_iff φ, frege_proves_spiraBalance_iff_size φ⟩⟩,
   fun π => let h := logDepthFrege_p_simulates_frege π; ⟨h.1, h.2.1⟩,
   php_frege_compiles_to_nc1_frege,
   ac0_frege_php_exponential_lower_bound,
   ac0_frege_php_superpoly_lower_bound,
   v0_cannot_prove_php⟩

end PNP.FregeTreeAndLogDepth

