/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CF91A5CommutatorAndSafeStorageCore
import PNP.SelfReduciblePSPACE

/-!
# Cai–Furst (1991) Base-`4` Zero-Memory Commutator Compiler: `TQBF` and `PSPACE = UniformBottleneck(5)`

This module formalizes the hard direction of Cai and Furst's theorem
(Jin-Yi Cai and Merrick Furst, *"PSPACE Survives Constant-Width Bottlenecks"*,
*International Journal of Foundations of Computer Science* 2(1):67–76, 1991,
`doi:10.1142/s0129054191000054`; conference version *"PSPACE Survives Three-Bit Bottlenecks"*,
*2nd IEEE Structure in Complexity Theory Conference (SCT '87)*, pp. 94–102,
`doi:10.1109/psct.1987.10319258`): every `PSPACE` language — and concretely `TQBF` — is decided
by a uniform `5`-state (`3`-bit) permutation safe-storage bottleneck machine.

## Contents

1. **Fixed-Width `15`-Bit Codec for `Equiv.Perm (Fin 5)` (`encodePerm5`, `decodePerm5`):**
   Purely computable exact encoder/decoder mapping every permutation in `S₅` to `15` bits, used to
   store the active target and post-multiplier permutations inside polynomial-space pass scratchpads.
2. **Generic Zero-Memory Base-`4` Barrington Tree Compiler (`NodeKind`, `BarrState`, `barrIterStep`):**
   For any implicit depth-`d` Boolean `AND`/`OR`/`NOT`/leaf tree (`step : Node → NodeKind Node`),
   defines the tail-recursive iterative pass evaluator peeling base-`4` digits of `t < 4^d` from
   MSB to LSB in `d` deterministic steps using only a single `(node, target, want, post)` register.
   Proves by induction on depth `d` that the sequential product over `t = 0, ..., 4^d - 1` equals
   `post * (if evalNode step d v == want then c else 1)` for every `5`-cycle `c`.
3. **Uniform Compilation of Polynomial-Depth Implicit Tree Families (`UniformTreeFamily`):**
   Compiles any polynomial-depth, polynomial-node-size implicit Boolean tree family into a concrete
   `UniformPermBottleneckMachine 5` (hence `InUniformPermBottleneck 5` and `InUniformBottleneck 5`).
4. **Concrete `TQBF` Compiler (`evalStepQBF`, `cf91_tqbf_in_width5_bottleneck`):**
   Instantiates the base-`4` compiler directly on prenex quantified Boolean formulas
   `PNP.SelfReduciblePSPACE.evalQBF` and raw-word `TQBF` (`PNP.SelfReduciblePSPACE.qbfWord`),
   proving `prodRev (4 ^ qs.length) (evalStepQBF qs f c) = if evalQBF qs f then c else 1` and
   `InUniformPermBottleneck 5 qbfWord`.
5. **General Savitch Midpoint-Splitting Compilation (`PSPACE ⊆ UniformBottleneck 5`) and Exact
   Characterization (`cf91_pspace_eq_three_bit_bottleneck`, `cf91_pspace_eq_widthW_bottleneck`):**
   Compiles any `ClockedSpaceMachine` into an implicit depth-`(E + 1)(S + 1)` Savitch
   midpoint-splitting `AND`/`OR` tree, establishing `InPSPACE L ↔ InUniformBottleneck 5 L`,
   `InPSPACE L ↔ InUniformPermBottleneck 5 L`, and the matching equivalences for every constant
   width `W ≥ 5`.
-/

namespace PNP.CF91QBFBase4TreeCompilerCore

open PNP.CF91A5CommutatorAndSafeStorageCore
open PNP.FiniteSearch
open PNP.SelfReduciblePSPACE

/-! ## Section 1: Computable `15`-Bit Codec for `Equiv.Perm (Fin 5)` and Bounded Lists -/

/-- Encodes a permutation `σ ∈ Equiv.Perm (Fin 5)` into exactly `15` bits by concatenating the
`3`-bit binary representations of `σ 0, σ 1, σ 2, σ 3, σ 4`. -/
def encodePerm5 (σ : Equiv.Perm (Fin 5)) : List Bool :=
  natToBits 3 (σ 0).val ++
    (natToBits 3 (σ 1).val ++
      (natToBits 3 (σ 2).val ++
        (natToBits 3 (σ 3).val ++ natToBits 3 (σ 4).val)))

/-- `encodePerm5 σ` always has exact bit length `15`. -/
@[simp] theorem encodePerm5_length (σ : Equiv.Perm (Fin 5)) :
    (encodePerm5 σ).length = 15 := by
  simp [encodePerm5]

/-- Builds a computable inverse table on `Fin 5` by searching `0, 1, 2, 3, 4` for a preimage of `y`. -/
def fin5LookupInv (f : Fin 5 → Fin 5) (y : Fin 5) : Fin 5 :=
  if f 0 = y then 0
  else if f 1 = y then 1
  else if f 2 = y then 2
  else if f 3 = y then 3
  else 4

/-- When `σ : Equiv.Perm (Fin 5)`, `fin5LookupInv σ` agrees pointwise with `σ⁻¹`. -/
theorem fin5LookupInv_perm (σ : Equiv.Perm (Fin 5)) (y : Fin 5) :
    fin5LookupInv σ y = σ⁻¹ y := by
  have hmem : ∃ x : Fin 5, σ x = y := ⟨σ⁻¹ y, σ.apply_symm_apply y⟩
  unfold fin5LookupInv
  split_ifs with h0 h1 h2 h3
  · exact (σ.symm_apply_eq.mpr h0.symm).symm
  · exact (σ.symm_apply_eq.mpr h1.symm).symm
  · exact (σ.symm_apply_eq.mpr h2.symm).symm
  · exact (σ.symm_apply_eq.mpr h3.symm).symm
  · obtain ⟨x, hx⟩ := hmem
    fin_cases x
    · exact absurd hx h0
    · exact absurd hx h1
    · exact absurd hx h2
    · exact absurd hx h3
    · exact (σ.symm_apply_eq.mpr hx.symm).symm

/-- Decodes a `15`-bit string back into a permutation `Equiv.Perm (Fin 5)`, returning `none` if
any `3`-bit entry is `≥ 5` or if the resulting table fails to be a bijection. -/
def decodePerm5 (bs : List Bool) : Option (Equiv.Perm (Fin 5)) :=
  match splitBitsAt 3 bs with
  | none => none
  | some (b0, r0) =>
    match splitBitsAt 3 r0 with
    | none => none
    | some (b1, r1) =>
      match splitBitsAt 3 r1 with
      | none => none
      | some (b2, r2) =>
        match splitBitsAt 3 r2 with
        | none => none
        | some (b3, b4) =>
          if b4.length = 3 then
            let n0 := bitsToNat b0
            let n1 := bitsToNat b1
            let n2 := bitsToNat b2
            let n3 := bitsToNat b3
            let n4 := bitsToNat b4
            if h0 : n0 < 5 then
              if h1 : n1 < 5 then
                if h2 : n2 < 5 then
                  if h3 : n3 < 5 then
                    if h4 : n4 < 5 then
                      let f : Fin 5 → Fin 5 := fun i =>
                        match i with
                        | 0 => ⟨n0, h0⟩
                        | 1 => ⟨n1, h1⟩
                        | 2 => ⟨n2, h2⟩
                        | 3 => ⟨n3, h3⟩
                        | 4 => ⟨n4, h4⟩
                      let g := fin5LookupInv f
                      if hfg : (∀ y : Fin 5, f (g y) = y) ∧ (∀ x : Fin 5, g (f x) = x) then
                        some (mkPerm5 f g hfg.1 hfg.2)
                      else none
                    else none
                  else none
                else none
              else none
            else none
          else none

/-- `decodePerm5` is an exact left inverse of `encodePerm5`. -/
@[simp] theorem decodePerm5_encodePerm5 (σ : Equiv.Perm (Fin 5)) :
    decodePerm5 (encodePerm5 σ) = some σ := by
  have hlt : ∀ i : Fin 5, (σ i).val < 2 ^ 3 := fun i => by
    have := (σ i).isLt; omega
  unfold encodePerm5 decodePerm5
  rw [splitBitsAt_append_eq (natToBits_length 3 _)]
  dsimp only
  rw [splitBitsAt_append_eq (natToBits_length 3 _)]
  dsimp only
  rw [splitBitsAt_append_eq (natToBits_length 3 _)]
  dsimp only
  rw [splitBitsAt_append_eq (natToBits_length 3 _)]
  dsimp only
  simp only [natToBits_length, ↓reduceIte, bitsToNat_natToBits_of_lt (hlt 0),
    bitsToNat_natToBits_of_lt (hlt 1), bitsToNat_natToBits_of_lt (hlt 2),
    bitsToNat_natToBits_of_lt (hlt 3), bitsToNat_natToBits_of_lt (hlt 4),
    Fin.isLt, ↓reduceDIte]
  have hf : (fun i : Fin 5 =>
      match i with
      | 0 => ⟨(σ 0).val, (σ 0).isLt⟩
      | 1 => ⟨(σ 1).val, (σ 1).isLt⟩
      | 2 => ⟨(σ 2).val, (σ 2).isLt⟩
      | 3 => ⟨(σ 3).val, (σ 3).isLt⟩
      | 4 => ⟨(σ 4).val, (σ 4).isLt⟩) = σ := by
    funext i
    fin_cases i <;> rfl
  have hf_apply : ∀ i : Fin 5,
      (match i with
      | 0 => ⟨(σ 0).val, (σ 0).isLt⟩
      | 1 => ⟨(σ 1).val, (σ 1).isLt⟩
      | 2 => ⟨(σ 2).val, (σ 2).isLt⟩
      | 3 => ⟨(σ 3).val, (σ 3).isLt⟩
      | 4 => ⟨(σ 4).val, (σ 4).isLt⟩) = σ i := fun i => congrFun hf i
  have hfg : (∀ y : Fin 5, σ (fin5LookupInv σ y) = y) ∧
      (∀ x : Fin 5, fin5LookupInv σ (σ x) = x) := by
    refine ⟨fun y => by rw [fin5LookupInv_perm]; exact σ.apply_symm_apply y,
      fun x => by rw [fin5LookupInv_perm]; exact σ.symm_apply_apply x⟩
  simp only [hf_apply]
  split_ifs with h
  · congr 1
    ext i
    rfl
  · exact absurd hfg h

/-- Encodes a bit-list `bs` of length `≤ M` into exact bit width `Nat.size (M + 1) + M`:
a fixed-width length header followed by `bs` right-padded with `false` bits. -/
def encodeBoundedBits (M : ℕ) (bs : List Bool) : List Bool :=
  natToBits (Nat.size (M + 1)) bs.length ++ padBitsRight M bs

/-- Decodes a fixed-width `Nat.size (M + 1) + M`-bit representation of a bounded bit-list. -/
def decodeBoundedBits (M : ℕ) (code : List Bool) : Option { bs : List Bool // bs.length ≤ M } :=
  match splitBitsAt (Nat.size (M + 1)) code with
  | none => none
  | some (bLen, payload) =>
    let len := bitsToNat bLen
    if hlen : len ≤ M then
      if payload.length = M then
        some ⟨payload.take len, by simp [List.length_take, hlen]⟩
      else none
    else none

/-- Every bounded bit-list `bs` with `bs.length ≤ M` encodes to exact length
`Nat.size (M + 1) + M`. -/
theorem encodeBoundedBits_length {M : ℕ} {bs : List Bool} (h : bs.length ≤ M) :
    (encodeBoundedBits M bs).length = Nat.size (M + 1) + M := by
  simp [encodeBoundedBits, padBitsRight_length h]

/-- `decodeBoundedBits M` is an exact left inverse of `encodeBoundedBits M` on bit-lists of
length `≤ M`. -/
theorem decodeBoundedBits_encode {M : ℕ} (bs : { l : List Bool // l.length ≤ M }) :
    decodeBoundedBits M (encodeBoundedBits M bs.1) = some bs := by
  have hlt : bs.1.length < 2 ^ Nat.size (M + 1) :=
    lt_trans (Nat.lt_succ_of_le bs.2) (lt_two_pow_size (M + 1))
  unfold encodeBoundedBits decodeBoundedBits
  rw [splitBitsAt_append_eq (natToBits_length _ _)]
  dsimp only
  simp only [bitsToNat_natToBits_of_lt hlt, bs.2, ↓reduceDIte, padBitsRight_length bs.2, ↓reduceIte,
    take_padBitsRight]

/-! ## Section 2: Generic Zero-Memory Base-`4` Barrington Tree Compiler -/

/-- Node descriptor for an implicit binary Boolean `AND`/`OR`/`NOT`/leaf tree over node type `Node`. -/
inductive NodeKind (Node : Type) where
  | leaf (b : Bool)
  | idNode (child : Node)
  | notNode (child : Node)
  | andNode (left right : Node)
  | orNode (left right : Node)

/-- Exact semantic Boolean value of an implicit tree rooted at `v : Node` with depth budget `d`. -/
def evalNode {Node : Type} (step : Node → NodeKind Node) : ℕ → Node → Bool
  | 0, v =>
    match step v with
    | .leaf b => b
    | _ => false
  | d + 1, v =>
    match step v with
    | .leaf b => b
    | .idNode u => evalNode step d u
    | .notNode u => !evalNode step d u
    | .andNode l r => evalNode step d l && evalNode step d r
    | .orNode l r => evalNode step d l || evalNode step d r

/-- If `step v = .leaf b`, then `evalNode step d v = b` at every depth `d`. -/
@[simp] theorem evalNode_leaf {Node : Type} (step : Node → NodeKind Node) {v : Node} {b : Bool}
    (hv : step v = .leaf b) : ∀ d : ℕ, evalNode step d v = b
  | 0 => by simp [evalNode, hv]
  | d + 1 => by simp [evalNode, hv]

/-- Explicit depth-indexed alternating Boolean tree (`AltTree d`) for direct structural reasoning
and executable `decide` witnesses. -/
inductive AltTree : ℕ → Type where
  | leaf (b : Bool) : AltTree 0
  | idNode {d : ℕ} (sub : AltTree d) : AltTree (d + 1)
  | notNode {d : ℕ} (sub : AltTree d) : AltTree (d + 1)
  | andNode {d : ℕ} (l r : AltTree d) : AltTree (d + 1)
  | orNode {d : ℕ} (l r : AltTree d) : AltTree (d + 1)

/-- Semantic Boolean evaluation of an explicit depth-`d` `AltTree d`. -/
def AltTree.eval : {d : ℕ} → AltTree d → Bool
  | 0, .leaf b => b
  | _ + 1, .idNode sub => sub.eval
  | _ + 1, .notNode sub => !sub.eval
  | _ + 1, .andNode l r => l.eval && r.eval
  | _ + 1, .orNode l r => l.eval || r.eval

/-- Embeds an explicit `AltTree` into `NodeKind` over the sigma type `(d : ℕ) × AltTree d`. -/
def altTreeStep : ((d : ℕ) × AltTree d) → NodeKind ((d : ℕ) × AltTree d)
  | ⟨0, .leaf b⟩ => .leaf b
  | ⟨d + 1, .idNode sub⟩ => .idNode ⟨d, sub⟩
  | ⟨d + 1, .notNode sub⟩ => .notNode ⟨d, sub⟩
  | ⟨d + 1, .andNode l r⟩ => .andNode ⟨d, l⟩ ⟨d, r⟩
  | ⟨d + 1, .orNode l r⟩ => .orNode ⟨d, l⟩ ⟨d, r⟩

/-- `evalNode altTreeStep` agrees identically with `AltTree.eval`. -/
theorem evalNode_altTreeStep :
    ∀ {d : ℕ} (T : AltTree d), evalNode altTreeStep d ⟨d, T⟩ = T.eval
  | 0, .leaf _ => rfl
  | _ + 1, .idNode sub => by simp [evalNode, altTreeStep, AltTree.eval, evalNode_altTreeStep sub]
  | _ + 1, .notNode sub => by simp [evalNode, altTreeStep, AltTree.eval, evalNode_altTreeStep sub]
  | _ + 1, .andNode l r => by
    simp [evalNode, altTreeStep, AltTree.eval, evalNode_altTreeStep l, evalNode_altTreeStep r]
  | _ + 1, .orNode l r => by
    simp [evalNode, altTreeStep, AltTree.eval, evalNode_altTreeStep l, evalNode_altTreeStep r]

/-- Tail-recursive zero-memory register state for descending a depth-`d` implicit Boolean tree along
the base-`4` digits of pass index `t < 4 ^ d`.

Tracks only a single active node, current `5`-cycle target permutation `target`, desired Boolean
polarity `want`, post-multiplier `post`, remaining depth `remDepth`, and remaining pass index
`remT`. -/
structure BarrState (Node : Type) where
  -- Whether the current path is still live (`false` short-circuits to output `1`).
  active : Bool
  -- Current tree node along the root-to-leaf path.
  node : Node
  -- Active `5`-cycle target permutation for this subtree.
  target : Equiv.Perm (Fin 5)
  -- Polarity flag: emits `target` when subtree evaluates to `want`, else `1`.
  want : Bool
  -- Accumulated left-multiplier carried strictly down the `q = 3` spine.
  post : Equiv.Perm (Fin 5)
  -- Number of base-`4` digits remaining to peel.
  remDepth : ℕ
  -- Remaining pass offset (`< 4 ^ remDepth`).
  remT : ℕ

/-- Four-way base-`4` commutator dispatch for an internal `AND` or `OR` node:
`3 ↦ left(a, post)`, `2 ↦ right(b, 1)`, `1 ↦ left(a⁻¹, 1)`, `0 ↦ right(b⁻¹, 1)` where
`a = fiveCycleCommLeft c` and `b = fiveCycleCommRight c` satisfy `[a, b] = c`. -/
def barrCommDispatch {Node : Type} (l rChild : Node) (c post : Equiv.Perm (Fin 5))
    (childWant : Bool) (d q r : ℕ) : BarrState Node :=
  let a := fiveCycleCommLeft c
  let b := fiveCycleCommRight c
  match q with
  | 3 => ⟨true, l, a, childWant, post, d, r⟩
  | 2 => ⟨true, rChild, b, childWant, 1, d, r⟩
  | 1 => ⟨true, l, a⁻¹, childWant, 1, d, r⟩
  | _ => ⟨true, rChild, b⁻¹, childWant, 1, d, r⟩

/-- Single deterministic step of the iterative zero-memory base-`4` tree descent:
peels the most-significant base-`4` digit `q = remT / 4 ^ d` and advances to the selected child
while updating `(target, want, post)` in `O(1)` group operations. -/
def barrIterStep {Node : Type} (step : Node → NodeKind Node) (st : BarrState Node) :
    BarrState Node :=
  if !st.active then st
  else
    match st.remDepth with
    | 0 => st
    | d + 1 =>
      let block := 4 ^ d
      let q := st.remT / block
      let r := st.remT % block
      match step st.node with
      | .leaf _ =>
        if q = 3 then { st with remDepth := d, remT := r }
        else { st with active := false, remDepth := d, remT := r }
      | .idNode u =>
        if q = 3 then { st with node := u, remDepth := d, remT := r }
        else { st with active := false, remDepth := d, remT := r }
      | .notNode u =>
        if q = 3 then { st with node := u, want := !st.want, remDepth := d, remT := r }
        else { st with active := false, remDepth := d, remT := r }
      | .andNode l rChild =>
        if st.want then barrCommDispatch l rChild st.target st.post true d q r
        else barrCommDispatch l rChild st.target⁻¹ (st.post * st.target) true d q r
      | .orNode l rChild =>
        if st.want then barrCommDispatch l rChild st.target⁻¹ (st.post * st.target) false d q r
        else barrCommDispatch l rChild st.target st.post false d q r

/-- Extracts the `Equiv.Perm (Fin 5)` emitted by a finished `BarrState` (`remDepth = 0`). -/
def barrExtractPerm {Node : Type} (step : Node → NodeKind Node) (st : BarrState Node) :
    Equiv.Perm (Fin 5) :=
  if !st.active then 1
  else
    let b := match step st.node with | .leaf b => b | _ => false
    st.post * (if b == st.want then st.target else 1)

/-- Full `d`-step iterative pass permutation evaluator for an implicit tree `step` rooted at `v`
with depth `d`, target `5`-cycle `c`, polarity `want`, post-multiplier `post`, and pass index `t`. -/
def barrEvalStep {Node : Type} (step : Node → NodeKind Node) (d : ℕ) (v : Node)
    (c : Equiv.Perm (Fin 5)) (want : Bool) (post : Equiv.Perm (Fin 5)) (t : ℕ) :
    Equiv.Perm (Fin 5) :=
  barrExtractPerm step ((barrIterStep step)^[d] ⟨true, v, c, want, post, d, t⟩)

/-- Helper: `barrIterStep` never re-activates an inactive `BarrState`. -/
theorem barrIterStep_inactive {Node : Type} (step : Node → NodeKind Node) (st : BarrState Node)
    (h : st.active = false) : barrIterStep step st = st := by
  simp [barrIterStep, h]

/-- Helper: iterating `barrIterStep` on an inactive `BarrState` keeps it fixed. -/
theorem barrIterStep_iterate_inactive {Node : Type} (step : Node → NodeKind Node)
    (st : BarrState Node) (h : st.active = false) :
    ∀ k : ℕ, (barrIterStep step)^[k] st = st
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, barrIterStep_inactive step st h]
    exact barrIterStep_iterate_inactive step st h k

/-- Helper: `prodRev` of the constant identity function equals `1`. -/
theorem prodRev_const_one {G : Type*} [Group G] : ∀ N : ℕ, prodRev N (fun _ => (1 : G)) = 1
  | 0 => rfl
  | N + 1 => by simp [prodRev, prodRev_const_one N]

/-- Helper: splits `prodRev (4 ^ (d + 1)) f` into four consecutive blocks of length `4 ^ d`,
corresponding to the four most-significant base-`4` digits `q = 3, 2, 1, 0`. -/
theorem prodRev_four_pow_succ {G : Type*} [Group G] (d : ℕ) (f : ℕ → G) :
    prodRev (4 ^ (d + 1)) f =
      prodRev (4 ^ d) (fun r => f (3 * 4 ^ d + r)) *
      prodRev (4 ^ d) (fun r => f (2 * 4 ^ d + r)) *
      prodRev (4 ^ d) (fun r => f (1 * 4 ^ d + r)) *
      prodRev (4 ^ d) (fun r => f (0 * 4 ^ d + r)) := by
  have h1 : 4 ^ (d + 1) = (3 * 4 ^ d) + 4 ^ d := by rw [pow_succ]; ring
  have h2 : 3 * 4 ^ d = (2 * 4 ^ d) + 4 ^ d := by ring
  have h3 : 2 * 4 ^ d = (1 * 4 ^ d) + 4 ^ d := by ring
  have h4 : 1 * 4 ^ d = 4 ^ d := one_mul _
  rw [h1, prodRev_add, h2, prodRev_add, h3, prodRev_add, h4]
  simp only [zero_mul, zero_add, mul_assoc]

/-- Base-`4` quotient identity for `q * 4 ^ d + r` when `r < 4 ^ d`. -/
theorem base4_div_eq {d q r : ℕ} (hr : r < 4 ^ d) :
    (q * 4 ^ d + r) / 4 ^ d = q := by
  have hpos : 0 < 4 ^ d := Nat.pow_pos (by decide)
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Base-`4` remainder identity for `q * 4 ^ d + r` when `r < 4 ^ d`. -/
theorem base4_mod_eq {d q r : ℕ} (hr : r < 4 ^ d) :
    (q * 4 ^ d + r) % 4 ^ d = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Commutator truth-table identity: for any `5`-cycle `c`,
`[if p then a else 1, if q then b else 1] = if (p && q) then c else 1`. -/
theorem comm_bool_eval {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) (p q : Bool) :
    (if p then fiveCycleCommLeft c else 1) *
    (if q then fiveCycleCommRight c else 1) *
    (if p then (fiveCycleCommLeft c)⁻¹ else 1) *
    (if q then (fiveCycleCommRight c)⁻¹ else 1) =
    if p && q then c else 1 := by
  cases p <;> cases q
  · simp
  · simp
  · simp
  · simpa [gcomm] using fiveCycleComm_spec hc

/-- **Master Base-`4` Zero-Memory Barrington Compilation Theorem (`prodRev_barrEvalStep`):**
For every implicit Boolean tree `step`, depth `d`, root node `v`, `5`-cycle target `c`,
polarity `want`, and post-multiplier `post`, the sequential product of `barrEvalStep` across all
`4 ^ d` passes equals `post * (if evalNode step d v == want then c else 1)`. -/
theorem prodRev_barrEvalStep {Node : Type} (step : Node → NodeKind Node) :
    ∀ (d : ℕ) (v : Node) (c : Equiv.Perm (Fin 5)), IsFiveCycle c →
      ∀ (want : Bool) (post : Equiv.Perm (Fin 5)),
        prodRev (4 ^ d) (barrEvalStep step d v c want post) =
          post * (if evalNode step d v == want then c else 1)
  | 0, v, c, _, want, post => by
    simp [prodRev, barrEvalStep, barrExtractPerm, evalNode]
  | d + 1, v, c, hc, want, post => by
    rw [prodRev_four_pow_succ]
    have hstep_eq : ∀ q : ℕ,
        prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c want post (q * 4 ^ d + r)) =
        prodRev (4 ^ d) (fun r =>
          barrExtractPerm step
            ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, want, post, d + 1, q * 4 ^ d + r⟩))) := by
      intro q
      apply prodRev_congr
      intro r _
      simp only [barrEvalStep, Function.iterate_succ_apply]
    have hdead : ∀ (v' : Node) (c' : Equiv.Perm (Fin 5)) (w' : Bool) (p' : Equiv.Perm (Fin 5)),
        prodRev (4 ^ d) (fun r =>
          barrExtractPerm step ((barrIterStep step)^[d] ⟨false, v', c', w', p', d, r⟩)) = 1 := by
      intro v' c' w' p'
      have hcongr : prodRev (4 ^ d) (fun r =>
          barrExtractPerm step ((barrIterStep step)^[d] ⟨false, v', c', w', p', d, r⟩)) =
          prodRev (4 ^ d) (fun _ => (1 : Equiv.Perm (Fin 5))) :=
        prodRev_congr (fun r _ => by rw [barrIterStep_iterate_inactive step _ rfl d]; rfl)
      rw [hcongr, prodRev_const_one]
    cases hv : step v with
    | leaf b =>
      have hq3 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c want post (3 * 4 ^ d + r)) =
          post * (if b == want then c else 1) := by
        rw [hstep_eq 3]
        have hc3 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
            (barrIterStep step ⟨true, v, c, want, post, d + 1, 3 * 4 ^ d + r⟩))) =
            prodRev (4 ^ d) (barrEvalStep step d v c want post) :=
          prodRev_congr (fun r hr => by
            simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
              base4_div_eq hr, base4_mod_eq hr]; rfl)
        rw [hc3]
        have ih := prodRev_barrEvalStep step d v c hc want post
        simpa [evalNode_leaf step hv d] using ih
      have hq012 : ∀ q : ℕ, q ≠ 3 →
          prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c want post (q * 4 ^ d + r)) = 1 := by
        intro q hq
        rw [hstep_eq q]
        have hcq : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
            (barrIterStep step ⟨true, v, c, want, post, d + 1, q * 4 ^ d + r⟩))) =
            prodRev (4 ^ d) (fun r => barrExtractPerm step
              ((barrIterStep step)^[d] ⟨false, v, c, want, post, d, r⟩)) :=
          prodRev_congr (fun r hr => by
            simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
              base4_div_eq hr, base4_mod_eq hr, hq])
        rw [hcq]
        exact hdead v c want post
      rw [hq3, hq012 2 (by decide), hq012 1 (by decide), hq012 0 (by decide)]
      simp [evalNode, hv]
    | idNode u =>
      have hq3 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c want post (3 * 4 ^ d + r)) =
          post * (if evalNode step d u == want then c else 1) := by
        rw [hstep_eq 3]
        have hc3 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
            (barrIterStep step ⟨true, v, c, want, post, d + 1, 3 * 4 ^ d + r⟩))) =
            prodRev (4 ^ d) (barrEvalStep step d u c want post) :=
          prodRev_congr (fun r hr => by
            simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
              base4_div_eq hr, base4_mod_eq hr]; rfl)
        rw [hc3]
        exact prodRev_barrEvalStep step d u c hc want post
      have hq012 : ∀ q : ℕ, q ≠ 3 →
          prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c want post (q * 4 ^ d + r)) = 1 := by
        intro q hq
        rw [hstep_eq q]
        have hcq : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
            (barrIterStep step ⟨true, v, c, want, post, d + 1, q * 4 ^ d + r⟩))) =
            prodRev (4 ^ d) (fun r => barrExtractPerm step
              ((barrIterStep step)^[d] ⟨false, v, c, want, post, d, r⟩)) :=
          prodRev_congr (fun r hr => by
            simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
              base4_div_eq hr, base4_mod_eq hr, hq])
        rw [hcq]
        exact hdead v c want post
      rw [hq3, hq012 2 (by decide), hq012 1 (by decide), hq012 0 (by decide)]
      simp [evalNode, hv]
    | notNode u =>
      have hq3 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c want post (3 * 4 ^ d + r)) =
          post * (if evalNode step d u == !want then c else 1) := by
        rw [hstep_eq 3]
        have hc3 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
            (barrIterStep step ⟨true, v, c, want, post, d + 1, 3 * 4 ^ d + r⟩))) =
            prodRev (4 ^ d) (barrEvalStep step d u c (!want) post) :=
          prodRev_congr (fun r hr => by
            simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
              base4_div_eq hr, base4_mod_eq hr]; rfl)
        rw [hc3]
        exact prodRev_barrEvalStep step d u c hc (!want) post
      have hq012 : ∀ q : ℕ, q ≠ 3 →
          prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c want post (q * 4 ^ d + r)) = 1 := by
        intro q hq
        rw [hstep_eq q]
        have hcq : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
            (barrIterStep step ⟨true, v, c, want, post, d + 1, q * 4 ^ d + r⟩))) =
            prodRev (4 ^ d) (fun r => barrExtractPerm step
              ((barrIterStep step)^[d] ⟨false, v, c, want, post, d, r⟩)) :=
          prodRev_congr (fun r hr => by
            simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
              base4_div_eq hr, base4_mod_eq hr, hq])
        rw [hcq]
        exact hdead v c want post
      rw [hq3, hq012 2 (by decide), hq012 1 (by decide), hq012 0 (by decide)]
      simp only [evalNode, hv, mul_one]
      cases evalNode step d u <;> cases want <;> rfl
    | andNode l rChild =>
      cases want
      · have hc' : IsFiveCycle c⁻¹ := isFiveCycle_inv hc
        have ha : IsFiveCycle (fiveCycleCommLeft c⁻¹) := fiveCycleCommLeft_isFiveCycle c⁻¹
        have hb : IsFiveCycle (fiveCycleCommRight c⁻¹) := fiveCycleCommRight_isFiveCycle c⁻¹
        have hq3 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (3 * 4 ^ d + r)) =
            (post * c) * (if evalNode step d l == true then fiveCycleCommLeft c⁻¹ else 1) := by
          rw [hstep_eq 3]
          have hc3 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 3 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c⁻¹) true (post * c)) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc3]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c⁻¹) ha true (post * c)
        have hq2 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (2 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == true then fiveCycleCommRight c⁻¹ else 1) := by
          rw [hstep_eq 2]
          have hc2 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 2 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c⁻¹) true 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc2]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c⁻¹) hb true 1
        have hq1 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (1 * 4 ^ d + r)) =
            1 * (if evalNode step d l == true then (fiveCycleCommLeft c⁻¹)⁻¹ else 1) := by
          rw [hstep_eq 1]
          have hc1 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 1 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c⁻¹)⁻¹ true 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc1]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c⁻¹)⁻¹ (isFiveCycle_inv ha) true 1
        have hq0 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (0 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == true then (fiveCycleCommRight c⁻¹)⁻¹ else 1) := by
          rw [hstep_eq 0]
          have hc0 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 0 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c⁻¹)⁻¹ true 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc0]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c⁻¹)⁻¹ (isFiveCycle_inv hb) true 1
        rw [hq3, hq2, hq1, hq0]
        simp only [one_mul, beq_true, evalNode, hv]
        have hcomm := comm_bool_eval hc' (evalNode step d l) (evalNode step d rChild)
        have hre :
            (post * c) * (if evalNode step d l = true then fiveCycleCommLeft c⁻¹ else 1) *
            (if evalNode step d rChild = true then fiveCycleCommRight c⁻¹ else 1) *
            (if evalNode step d l = true then (fiveCycleCommLeft c⁻¹)⁻¹ else 1) *
            (if evalNode step d rChild = true then (fiveCycleCommRight c⁻¹)⁻¹ else 1) =
            (post * c) *
              ((if evalNode step d l = true then fiveCycleCommLeft c⁻¹ else 1) *
               (if evalNode step d rChild = true then fiveCycleCommRight c⁻¹ else 1) *
               (if evalNode step d l = true then (fiveCycleCommLeft c⁻¹)⁻¹ else 1) *
               (if evalNode step d rChild = true then (fiveCycleCommRight c⁻¹)⁻¹ else 1)) := by
          simp only [mul_assoc]
        rw [hre, hcomm]
        cases evalNode step d l <;> cases evalNode step d rChild <;> simp [mul_assoc]
      · have ha : IsFiveCycle (fiveCycleCommLeft c) := fiveCycleCommLeft_isFiveCycle c
        have hb : IsFiveCycle (fiveCycleCommRight c) := fiveCycleCommRight_isFiveCycle c
        have hq3 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (3 * 4 ^ d + r)) =
            post * (if evalNode step d l == true then fiveCycleCommLeft c else 1) := by
          rw [hstep_eq 3]
          have hc3 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 3 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c) true post) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc3]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c) ha true post
        have hq2 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (2 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == true then fiveCycleCommRight c else 1) := by
          rw [hstep_eq 2]
          have hc2 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 2 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c) true 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc2]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c) hb true 1
        have hq1 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (1 * 4 ^ d + r)) =
            1 * (if evalNode step d l == true then (fiveCycleCommLeft c)⁻¹ else 1) := by
          rw [hstep_eq 1]
          have hc1 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 1 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c)⁻¹ true 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc1]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c)⁻¹ (isFiveCycle_inv ha) true 1
        have hq0 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (0 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == true then (fiveCycleCommRight c)⁻¹ else 1) := by
          rw [hstep_eq 0]
          have hc0 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 0 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c)⁻¹ true 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc0]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c)⁻¹ (isFiveCycle_inv hb) true 1
        rw [hq3, hq2, hq1, hq0]
        simp only [one_mul, beq_true, evalNode, hv]
        have hcomm := comm_bool_eval hc (evalNode step d l) (evalNode step d rChild)
        have hre :
            post * (if evalNode step d l = true then fiveCycleCommLeft c else 1) *
            (if evalNode step d rChild = true then fiveCycleCommRight c else 1) *
            (if evalNode step d l = true then (fiveCycleCommLeft c)⁻¹ else 1) *
            (if evalNode step d rChild = true then (fiveCycleCommRight c)⁻¹ else 1) =
            post *
              ((if evalNode step d l = true then fiveCycleCommLeft c else 1) *
               (if evalNode step d rChild = true then fiveCycleCommRight c else 1) *
               (if evalNode step d l = true then (fiveCycleCommLeft c)⁻¹ else 1) *
               (if evalNode step d rChild = true then (fiveCycleCommRight c)⁻¹ else 1)) := by
          simp only [mul_assoc]
        rw [hre, hcomm]
    | orNode l rChild =>
      cases want
      · have ha : IsFiveCycle (fiveCycleCommLeft c) := fiveCycleCommLeft_isFiveCycle c
        have hb : IsFiveCycle (fiveCycleCommRight c) := fiveCycleCommRight_isFiveCycle c
        have hq3 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (3 * 4 ^ d + r)) =
            post * (if evalNode step d l == false then fiveCycleCommLeft c else 1) := by
          rw [hstep_eq 3]
          have hc3 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 3 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c) false post) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc3]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c) ha false post
        have hq2 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (2 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == false then fiveCycleCommRight c else 1) := by
          rw [hstep_eq 2]
          have hc2 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 2 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c) false 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc2]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c) hb false 1
        have hq1 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (1 * 4 ^ d + r)) =
            1 * (if evalNode step d l == false then (fiveCycleCommLeft c)⁻¹ else 1) := by
          rw [hstep_eq 1]
          have hc1 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 1 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c)⁻¹ false 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc1]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c)⁻¹ (isFiveCycle_inv ha) false 1
        have hq0 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c false post (0 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == false then (fiveCycleCommRight c)⁻¹ else 1) := by
          rw [hstep_eq 0]
          have hc0 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, false, post, d + 1, 0 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c)⁻¹ false 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc0]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c)⁻¹ (isFiveCycle_inv hb) false 1
        rw [hq3, hq2, hq1, hq0]
        simp only [one_mul, evalNode, hv]
        have hcomm := comm_bool_eval hc (!evalNode step d l) (!evalNode step d rChild)
        have hre :
            post * (if (evalNode step d l == false) = true then fiveCycleCommLeft c else 1) *
            (if (evalNode step d rChild == false) = true then fiveCycleCommRight c else 1) *
            (if (evalNode step d l == false) = true then (fiveCycleCommLeft c)⁻¹ else 1) *
            (if (evalNode step d rChild == false) = true then (fiveCycleCommRight c)⁻¹ else 1) =
            post *
              ((if (!evalNode step d l) = true then fiveCycleCommLeft c else 1) *
               (if (!evalNode step d rChild) = true then fiveCycleCommRight c else 1) *
               (if (!evalNode step d l) = true then (fiveCycleCommLeft c)⁻¹ else 1) *
               (if (!evalNode step d rChild) = true then (fiveCycleCommRight c)⁻¹ else 1)) := by
          cases evalNode step d l <;> cases evalNode step d rChild <;> simp [mul_assoc]
        rw [hre, hcomm]
        cases evalNode step d l <;> cases evalNode step d rChild <;> simp
      · have hc' : IsFiveCycle c⁻¹ := isFiveCycle_inv hc
        have ha : IsFiveCycle (fiveCycleCommLeft c⁻¹) := fiveCycleCommLeft_isFiveCycle c⁻¹
        have hb : IsFiveCycle (fiveCycleCommRight c⁻¹) := fiveCycleCommRight_isFiveCycle c⁻¹
        have hq3 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (3 * 4 ^ d + r)) =
            (post * c) * (if evalNode step d l == false then fiveCycleCommLeft c⁻¹ else 1) := by
          rw [hstep_eq 3]
          have hc3 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 3 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c⁻¹) false (post * c)) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc3]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c⁻¹) ha false (post * c)
        have hq2 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (2 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == false then fiveCycleCommRight c⁻¹ else 1) := by
          rw [hstep_eq 2]
          have hc2 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 2 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c⁻¹) false 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc2]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c⁻¹) hb false 1
        have hq1 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (1 * 4 ^ d + r)) =
            1 * (if evalNode step d l == false then (fiveCycleCommLeft c⁻¹)⁻¹ else 1) := by
          rw [hstep_eq 1]
          have hc1 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 1 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d l (fiveCycleCommLeft c⁻¹)⁻¹ false 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc1]
          exact prodRev_barrEvalStep step d l (fiveCycleCommLeft c⁻¹)⁻¹ (isFiveCycle_inv ha) false 1
        have hq0 : prodRev (4 ^ d) (fun r => barrEvalStep step (d + 1) v c true post (0 * 4 ^ d + r)) =
            1 * (if evalNode step d rChild == false then (fiveCycleCommRight c⁻¹)⁻¹ else 1) := by
          rw [hstep_eq 0]
          have hc0 : prodRev (4 ^ d) (fun r => barrExtractPerm step ((barrIterStep step)^[d]
              (barrIterStep step ⟨true, v, c, true, post, d + 1, 0 * 4 ^ d + r⟩))) =
              prodRev (4 ^ d) (barrEvalStep step d rChild (fiveCycleCommRight c⁻¹)⁻¹ false 1) :=
            prodRev_congr (fun r hr => by
              simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv,
                base4_div_eq hr, base4_mod_eq hr, barrCommDispatch]; rfl)
          rw [hc0]
          exact prodRev_barrEvalStep step d rChild (fiveCycleCommRight c⁻¹)⁻¹ (isFiveCycle_inv hb) false 1
        rw [hq3, hq2, hq1, hq0]
        simp only [one_mul, evalNode, hv]
        have hcomm := comm_bool_eval hc' (!evalNode step d l) (!evalNode step d rChild)
        have hre :
            (post * c) * (if (evalNode step d l == false) = true then fiveCycleCommLeft c⁻¹ else 1) *
            (if (evalNode step d rChild == false) = true then fiveCycleCommRight c⁻¹ else 1) *
            (if (evalNode step d l == false) = true then (fiveCycleCommLeft c⁻¹)⁻¹ else 1) *
            (if (evalNode step d rChild == false) = true then (fiveCycleCommRight c⁻¹)⁻¹ else 1) =
            (post * c) *
              ((if (!evalNode step d l) = true then fiveCycleCommLeft c⁻¹ else 1) *
               (if (!evalNode step d rChild) = true then fiveCycleCommRight c⁻¹ else 1) *
               (if (!evalNode step d l) = true then (fiveCycleCommLeft c⁻¹)⁻¹ else 1) *
               (if (!evalNode step d rChild) = true then (fiveCycleCommRight c⁻¹)⁻¹ else 1)) := by
          cases evalNode step d l <;> cases evalNode step d rChild <;> simp [mul_assoc]
        rw [hre, hcomm]
        cases evalNode step d l <;> cases evalNode step d rChild <;> simp [mul_assoc]

/-- Direct corollary of `prodRev_barrEvalStep` for explicit depth-`d` `AltTree`s:
the sequential product over all `4 ^ d` passes equals `c` if `T.eval = true` and `1` otherwise. -/
theorem prodRev_altTree {d : ℕ} (T : AltTree d) {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    prodRev (4 ^ d) (barrEvalStep altTreeStep d ⟨d, T⟩ c true 1) =
      if T.eval then c else 1 := by
  have h := prodRev_barrEvalStep altTreeStep d ⟨d, T⟩ c hc true 1
  simpa [evalNode_altTreeStep T] using h

/-! ## Section 3: Uniform Compilation of Polynomial-Depth Implicit Tree Families -/

/-- A uniform polynomial-depth, polynomial-node-space implicit Boolean tree family parameterized
by binary inputs `x : List Bool`. -/
structure UniformTreeFamily where
  -- Polynomial upper bound on tree depth `depth x.length`.
  depth : ℕ → ℕ
  -- Witness that `depth` is polynomially bounded.
  depth_poly : PolyBounded depth
  -- Polynomial upper bound on node encoding width `nodeSpace x.length`.
  nodeSpace : ℕ → ℕ
  -- Witness that `nodeSpace` is polynomially bounded.
  nodeSpace_poly : PolyBounded nodeSpace
  -- Implicit node type on input `x`.
  Node : List Bool → Type
  -- Fixed-width binary encoder for nodes on input `x`.
  encodeNode : (x : List Bool) → Node x → List Bool
  -- Exact inverse decoder for nodes on input `x`.
  decodeNode : (x : List Bool) → List Bool → Option (Node x)
  -- Every node encodes to exact length `nodeSpace x.length`.
  encodeNode_length : ∀ x v, (encodeNode x v).length = nodeSpace x.length
  -- Decoding inverts encoding on all nodes.
  decodeNode_encode : ∀ x v, decodeNode x (encodeNode x v) = some v
  -- Root node on input `x`.
  root : (x : List Bool) → Node x
  -- Local node expansion function on input `x`.
  treeStep : (x : List Bool) → Node x → NodeKind (Node x)

/-- Bounded scratchpad state inside a single pass of the width-`5` bottleneck machine compiled
from a `UniformTreeFamily`: carries a `BarrState` with explicit upper bounds `remDepth ≤ D` and
`remT < 4 ^ D`, plus the incoming bottleneck state `qIn : Fin 5`. -/
structure BoundedBarrScratch (Node : Type) (D : ℕ) where
  -- Underlying base-`4` Barrington register state.
  st : BarrState Node
  -- Proof that remaining depth never exceeds `D`.
  hDepth : st.remDepth ≤ D
  -- Proof that remaining pass index stays strictly below `4 ^ D`.
  hRemT : st.remT < 4 ^ D
  -- Incoming `5`-state bottleneck register carried across the pass.
  qIn : Fin 5

/-- Helper: `barrIterStep` preserves `remDepth ≤ D` and `remT < 4 ^ D`. -/
theorem barrIterStep_preserves_bounds {Node : Type} (step : Node → NodeKind Node) {D : ℕ}
    (st : BarrState Node) (hD : st.remDepth ≤ D) (hT : st.remT < 4 ^ D) :
    (barrIterStep step st).remDepth ≤ D ∧ (barrIterStep step st).remT < 4 ^ D := by
  rcases st with ⟨act, node, tgt, want, post, remD, remT⟩
  dsimp only at hD hT
  cases act
  · simp [barrIterStep, hD, hT]
  · cases remD with
    | zero => simp [barrIterStep, hD, hT]
    | succ d =>
      have hdD : d ≤ D := by omega
      have hr : remT % 4 ^ d < 4 ^ D :=
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          (Nat.pow_le_pow_right (by decide) hdD)
      have hcomm : ∀ (l rChild : Node) (c p : Equiv.Perm (Fin 5)) (cw : Bool) (q : ℕ),
          (barrCommDispatch l rChild c p cw d q (remT % 4 ^ d)).remDepth ≤ D ∧
          (barrCommDispatch l rChild c p cw d q (remT % 4 ^ d)).remT < 4 ^ D := by
        intro l rChild c p cw q
        unfold barrCommDispatch
        match q with
        | 3 => exact ⟨hdD, hr⟩
        | 2 => exact ⟨hdD, hr⟩
        | 1 => exact ⟨hdD, hr⟩
        | 0 => exact ⟨hdD, hr⟩
        | _ + 4 => exact ⟨hdD, hr⟩
      simp only [barrIterStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases step node with
      | leaf _ => split_ifs <;> exact ⟨hdD, hr⟩
      | idNode _ => split_ifs <;> exact ⟨hdD, hr⟩
      | notNode _ => split_ifs <;> exact ⟨hdD, hr⟩
      | andNode l rChild =>
        cases want <;> exact hcomm l rChild _ _ true _
      | orNode l rChild =>
        cases want <;> exact hcomm l rChild _ _ false _

/-- Single deterministic pass-scratchpad step for `BoundedBarrScratch`. -/
def boundedBarrNext {Node : Type} (step : Node → NodeKind Node) {D : ℕ}
    (s : BoundedBarrScratch Node D) : BoundedBarrScratch Node D :=
  let hb := barrIterStep_preserves_bounds step s.st s.hDepth s.hRemT
  ⟨barrIterStep step s.st, hb.1, hb.2, s.qIn⟩

/-- Iterating `boundedBarrNext` `k` times applies `barrIterStep` `k` times to `.st` and preserves
`qIn`. -/
theorem boundedBarrNext_iterate {Node : Type} (step : Node → NodeKind Node) {D : ℕ} :
    ∀ (k : ℕ) (s : BoundedBarrScratch Node D),
      ((boundedBarrNext step)^[k] s).st = (barrIterStep step)^[k] s.st ∧
      ((boundedBarrNext step)^[k] s).qIn = s.qIn
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, s => by
    simp only [Function.iterate_succ_apply]
    exact boundedBarrNext_iterate step k (boundedBarrNext step s)

/-- Exact bit width of `BoundedBarrScratch (F.Node x) (F.depth x.length)`:
`1` (`active`) + `nodeSpace n` (`node`) + `15` (`target`) + `1` (`want`) + `15` (`post`)
+ `Nat.size (depth n + 1)` (`remDepth`) + `2 * depth n` (`remT`) + `3` (`qIn`). -/
def treePassSpace (F : UniformTreeFamily) (n : ℕ) : ℕ :=
  1 + F.nodeSpace n + 15 + 1 + 15 + Nat.size (F.depth n + 1) + 2 * F.depth n + 3

/-- `treePassSpace F` is polynomially bounded. -/
theorem treePassSpace_poly (F : UniformTreeFamily) : PolyBounded (treePassSpace F) := by
  unfold treePassSpace
  refine polyBounded_add_const (polyBounded_add (polyBounded_add (polyBounded_add_const
    (polyBounded_add_const (polyBounded_add_const (polyBounded_add (polyBounded_const 1)
      F.nodeSpace_poly) 15) 1) 15) ?_) ?_) 3
  · exact polyBounded_size (polyBounded_add_const F.depth_poly 1)
  · exact polyBounded_const_mul 2 F.depth_poly

/-- Fixed-width binary encoder for `BoundedBarrScratch (F.Node x) (F.depth x.length)`. -/
def encodeTreeScratch (F : UniformTreeFamily) (x : List Bool)
    (s : BoundedBarrScratch (F.Node x) (F.depth x.length)) : List Bool :=
  [s.st.active] ++
    (F.encodeNode x s.st.node ++
      (encodePerm5 s.st.target ++
        ([s.st.want] ++
          (encodePerm5 s.st.post ++
            (natToBits (Nat.size (F.depth x.length + 1)) s.st.remDepth ++
              (natToBits (2 * F.depth x.length) s.st.remT ++
                natToBits 3 s.qIn.val))))))

/-- Exact inverse decoder for `BoundedBarrScratch (F.Node x) (F.depth x.length)`. -/
def decodeTreeScratch (F : UniformTreeFamily) (x : List Bool) (bs : List Bool) :
    Option (BoundedBarrScratch (F.Node x) (F.depth x.length)) :=
  match splitBitsAt 1 bs with
  | none => none
  | some (bAct, r1) =>
    match bAct with
    | [act] =>
      match splitBitsAt (F.nodeSpace x.length) r1 with
      | none => none
      | some (bNode, r2) =>
        match F.decodeNode x bNode with
        | none => none
        | some v =>
          match splitBitsAt 15 r2 with
          | none => none
          | some (bTgt, r3) =>
            match decodePerm5 bTgt with
            | none => none
            | some tgt =>
              match splitBitsAt 1 r3 with
              | none => none
              | some (bWant, r4) =>
                match bWant with
                | [w] =>
                  match splitBitsAt 15 r4 with
                  | none => none
                  | some (bPost, r5) =>
                    match decodePerm5 bPost with
                    | none => none
                    | some pst =>
                      match splitBitsAt (Nat.size (F.depth x.length + 1)) r5 with
                      | none => none
                      | some (bDep, r6) =>
                        match splitBitsAt (2 * F.depth x.length) r6 with
                        | none => none
                        | some (bRemT, bQ) =>
                          let dep := bitsToNat bDep
                          let remT := bitsToNat bRemT
                          let qv := bitsToNat bQ
                          if hD : dep ≤ F.depth x.length then
                            if hT : remT < 4 ^ F.depth x.length then
                              if hq : qv < 5 then
                                some ⟨⟨act, v, tgt, w, pst, dep, remT⟩, hD, hT, ⟨qv, hq⟩⟩
                              else none
                            else none
                          else none
                | _ => none
    | _ => none

/-- `encodeTreeScratch` has exact length `treePassSpace F x.length`. -/
theorem encodeTreeScratch_length (F : UniformTreeFamily) (x : List Bool)
    (s : BoundedBarrScratch (F.Node x) (F.depth x.length)) :
    (encodeTreeScratch F x s).length = treePassSpace F x.length := by
  simp only [encodeTreeScratch, treePassSpace, List.length_append, List.length_cons,
    List.length_nil, F.encodeNode_length, encodePerm5_length, natToBits_length]
  omega

/-- `decodeTreeScratch` is an exact left inverse of `encodeTreeScratch`. -/
theorem decodeTreeScratch_encode (F : UniformTreeFamily) (x : List Bool)
    (s : BoundedBarrScratch (F.Node x) (F.depth x.length)) :
    decodeTreeScratch F x (encodeTreeScratch F x s) = some s := by
  have hdep : s.st.remDepth < 2 ^ Nat.size (F.depth x.length + 1) :=
    lt_trans (Nat.lt_succ_of_le s.hDepth) (lt_two_pow_size (F.depth x.length + 1))
  have hpow4 : (4 : ℕ) ^ F.depth x.length = 2 ^ (2 * F.depth x.length) := by
    rw [pow_mul]; rfl
  have hrem : s.st.remT < 2 ^ (2 * F.depth x.length) := by
    rw [← hpow4]; exact s.hRemT
  have hq : s.qIn.val < 2 ^ 3 := by
    have := s.qIn.isLt; omega
  unfold encodeTreeScratch decodeTreeScratch
  rw [splitBitsAt_append_eq (show ([s.st.active] : List Bool).length = 1 from rfl)]
  dsimp only
  rw [splitBitsAt_append_eq (F.encodeNode_length x s.st.node)]
  dsimp only
  rw [F.decodeNode_encode x s.st.node]
  dsimp only
  rw [splitBitsAt_append_eq (encodePerm5_length s.st.target)]
  dsimp only
  rw [decodePerm5_encodePerm5 s.st.target]
  dsimp only
  rw [splitBitsAt_append_eq (show ([s.st.want] : List Bool).length = 1 from rfl)]
  dsimp only
  rw [splitBitsAt_append_eq (encodePerm5_length s.st.post)]
  dsimp only
  rw [decodePerm5_encodePerm5 s.st.post]
  dsimp only
  rw [splitBitsAt_append_eq (natToBits_length _ _)]
  dsimp only
  rw [splitBitsAt_append_eq (natToBits_length _ _)]
  dsimp only
  simp only [bitsToNat_natToBits_of_lt hdep, bitsToNat_natToBits_of_lt hrem,
    bitsToNat_natToBits_of_lt hq, s.hDepth, s.hRemT, s.qIn.isLt, ↓reduceDIte]

/-- Uniform `5`-state `PassEvaluator` realizing `barrEvalStep` for a `UniformTreeFamily`. -/
def treePassEvaluator (F : UniformTreeFamily) : PassEvaluator 5 where
  passSpace := treePassSpace F
  passSpace_poly := treePassSpace_poly F
  passSteps := F.depth
  passSteps_poly := F.depth_poly
  State x := BoundedBarrScratch (F.Node x) (F.depth x.length)
  encode := encodeTreeScratch F
  decode := decodeTreeScratch F
  encode_length := encodeTreeScratch_length F
  decode_encode := decodeTreeScratch_encode F
  passInit x t q :=
    ⟨⟨true, F.root x, gamma5, true, 1, F.depth x.length, t % 4 ^ F.depth x.length⟩,
      le_refl _, Nat.mod_lt t (Nat.pow_pos (by decide)), q⟩
  passNext x _ := boundedBarrNext (F.treeStep x)
  passOut x s := (barrExtractPerm (F.treeStep x) s.st) s.qIn

/-- Evaluating one pass of `treePassEvaluator F` applies `barrEvalStep` to `q`. -/
theorem treePassEvaluator_eval (F : UniformTreeFamily) (x : List Bool) (t : ℕ) (q : Fin 5) :
    (treePassEvaluator F).eval x t q =
      (barrEvalStep (F.treeStep x) (F.depth x.length) (F.root x) gamma5 true 1
        (t % 4 ^ F.depth x.length)) q := by
  unfold PassEvaluator.eval treePassEvaluator barrEvalStep
  dsimp only
  have h := boundedBarrNext_iterate (F.treeStep x) (F.depth x.length)
    ⟨⟨true, F.root x, gamma5, true, 1, F.depth x.length, t % 4 ^ F.depth x.length⟩,
      le_refl _, Nat.mod_lt t (Nat.pow_pos (by decide)), q⟩
  rw [h.1, h.2]

/-- Compiles any `UniformTreeFamily` into a concrete `UniformPermBottleneckMachine 5`. -/
def treeFamilyToPermBottleneck (F : UniformTreeFamily) : UniformPermBottleneckMachine 5 where
  base :=
    { expBound := fun n => 2 * F.depth n
      expBound_poly := polyBounded_const_mul 2 F.depth_poly
      numPasses := fun x => 4 ^ F.depth x.length
      numPasses_le := fun x => by
        have : (4 : ℕ) ^ F.depth x.length = 2 ^ (2 * F.depth x.length) := by rw [pow_mul]; rfl
        exact le_of_eq this
      init := 0
      accept := fun q => decide (q ≠ 0)
      passEval := treePassEvaluator F }
  stepPerm := fun x t =>
    barrEvalStep (F.treeStep x) (F.depth x.length) (F.root x) gamma5 true 1
      (t % 4 ^ F.depth x.length)
  passEval_eq_perm := treePassEvaluator_eval F

/-- The compiled `5`-state permutation bottleneck machine `treeFamilyToPermBottleneck F` decides
the exact semantic value `evalNode (F.treeStep x) (F.depth x.length) (F.root x)`. -/
theorem treeFamilyToPermBottleneck_run (F : UniformTreeFamily) (x : List Bool) :
    (treeFamilyToPermBottleneck F).run x =
      evalNode (F.treeStep x) (F.depth x.length) (F.root x) := by
  rw [(treeFamilyToPermBottleneck F).run_eq_prodRev]
  dsimp only [treeFamilyToPermBottleneck]
  rw [prodRev_congr (fun t ht => by rw [Nat.mod_eq_of_lt ht])]
  rw [prodRev_barrEvalStep (F.treeStep x) (F.depth x.length) (F.root x) gamma5 isFiveCycle_gamma5
    true 1]
  simp only [one_mul, beq_true]
  cases evalNode (F.treeStep x) (F.depth x.length) (F.root x)
  · simp
  · simp [gamma5_zero_ne_zero]

/-- Any language expressed by a `UniformTreeFamily` belongs to `InUniformPermBottleneck 5`
(and hence to `InUniformBottleneck 5`). -/
theorem inUniformPermBottleneck5_of_treeFamily (F : UniformTreeFamily) {L : List Bool → Bool}
    (hL : ∀ x : List Bool, evalNode (F.treeStep x) (F.depth x.length) (F.root x) = L x) :
    InUniformPermBottleneck 5 L :=
  ⟨treeFamilyToPermBottleneck F, fun x => by rw [treeFamilyToPermBottleneck_run, hL x]⟩

/-! ## Section 4: Concrete Zero-Memory Base-`4` `TQBF` Compiler (`TQBF ⊆ UniformBottleneck 5`) -/

/-- Prenex `QBF` instance type `(qs : List Bool) × Formula qs.length` (`true` = `∃`, `false` = `∀`). -/
abbrev QBFNode := (qs : List Bool) × Formula qs.length

/-- Implicit alternating binary tree expansion of a prenex `QBF` instance `⟨qs, f⟩`:
existential quantifiers expand to `.orNode`, universal quantifiers to `.andNode`, and
quantifier-free matrices evaluate directly to `.leaf (f.eval Fin.elim0)`. -/
def qbfTreeStep : QBFNode → NodeKind QBFNode
  | ⟨[], f⟩ => .leaf (f.eval Fin.elim0)
  | ⟨true :: qs, f⟩ => .orNode ⟨qs, f.restrict false⟩ ⟨qs, f.restrict true⟩
  | ⟨false :: qs, f⟩ => .andNode ⟨qs, f.restrict false⟩ ⟨qs, f.restrict true⟩

/-- Evaluating `qbfTreeStep` at depth `qs.length` matches `PNP.SelfReduciblePSPACE.evalQBF`
identically. -/
theorem evalNode_qbfTreeStep :
    ∀ (qs : List Bool) (f : Formula qs.length),
      evalNode qbfTreeStep qs.length ⟨qs, f⟩ = evalQBF qs f
  | [], f => rfl
  | true :: qs, f => by
    simp only [List.length_cons, evalNode, qbfTreeStep, evalQBF,
      evalNode_qbfTreeStep qs (f.restrict false), evalNode_qbfTreeStep qs (f.restrict true)]
  | false :: qs, f => by
    simp only [List.length_cons, evalNode, qbfTreeStep, evalQBF,
      evalNode_qbfTreeStep qs (f.restrict false), evalNode_qbfTreeStep qs (f.restrict true)]

/-- **Explicit Zero-Memory Base-`4` `QBF` Step Evaluator (`evalStepQBF`):**
Given a prenex `QBF` `(qs, f)`, a `5`-cycle target `c`, and pass index `t < 4 ^ qs.length`,
executes `qs.length` iterative base-`4` descent steps in `O(qs.length)` workspace bits and returns
the `t`-th permutation in `Equiv.Perm (Fin 5)`. -/
def evalStepQBF (qs : List Bool) (f : Formula qs.length) (c : Equiv.Perm (Fin 5)) (t : ℕ) :
    Equiv.Perm (Fin 5) :=
  barrEvalStep qbfTreeStep qs.length ⟨qs, f⟩ c true 1 t

/-- **Exact `QBF` Base-`4` Commutator Compilation Identity (`prodRev_evalStepQBF`):**
For every prenex `QBF` `(qs, f)` and every `5`-cycle `c ∈ Equiv.Perm (Fin 5)`,
the sequential composition of `evalStepQBF qs f c t` across all `t = 0, ..., 4 ^ qs.length - 1`
equals `c` if `evalQBF qs f = true` and `1` if `evalQBF qs f = false`. -/
theorem prodRev_evalStepQBF (qs : List Bool) (f : Formula qs.length)
    {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    prodRev (4 ^ qs.length) (evalStepQBF qs f c) = if evalQBF qs f then c else 1 := by
  unfold evalStepQBF
  rw [prodRev_barrEvalStep qbfTreeStep qs.length ⟨qs, f⟩ c hc true 1]
  rw [evalNode_qbfTreeStep qs f]
  simp

/-- Applies a reversed list of single-variable restriction bits `acc` (head = most recent choice)
to a root `QBFNode`. -/
def restrictQBFByRev : List Bool → QBFNode → QBFNode
  | [], p => p
  | b :: acc, p =>
    match restrictQBFByRev acc p with
    | ⟨[], f⟩ => ⟨[], f⟩
    | ⟨_ :: qs, f⟩ => ⟨qs, f.restrict b⟩

/-- Helper: whenever `decodeQBF x = some ⟨qs, f⟩`, `qs.length ≤ x.length`. -/
theorem decodeQBF_quantifiers_le_length {x : List Bool} {qs : List Bool} {f : Formula qs.length}
    (h : decodeQBF x = some ⟨qs, f⟩) : qs.length ≤ x.length := by
  have hx := decodeQBF_sound h
  rw [hx]
  simp only [encodeQBF, List.length_append]
  omega

/-- Helper: `restrictQBFByRev acc p` shrinks the quantifier prefix by `acc.length` (clamped at `0`). -/
theorem restrictQBFByRev_length :
    ∀ (acc : List Bool) (p : QBFNode),
      (restrictQBFByRev acc p).1.length = p.1.length - acc.length
  | [], _ => by simp [restrictQBFByRev]
  | b :: acc, p => by
    simp only [restrictQBFByRev, List.length_cons]
    have ih := restrictQBFByRev_length acc p
    cases hr : restrictQBFByRev acc p with
    | mk qs f =>
      rw [hr] at ih
      cases qs with
      | nil => simp at ih ⊢; omega
      | cons q qs' => simp at ih ⊢; omega

/-- Bounded-list node step for raw-word `qbfWord` on input `x : List Bool`. -/
def qbfWordTreeStep (x : List Bool) (node : { bs : List Bool // bs.length ≤ x.length }) :
    NodeKind { bs : List Bool // bs.length ≤ x.length } :=
  match hdec : decodeQBF x with
  | none => .leaf false
  | some p =>
    match hcur : restrictQBFByRev node.1 p with
    | ⟨[], f⟩ => .leaf (f.eval Fin.elim0)
    | ⟨q :: qs', _⟩ =>
      have hlen_p : p.1.length ≤ x.length := decodeQBF_quantifiers_le_length hdec
      have hlen_cur : (q :: qs').length = p.1.length - node.1.length := by
        simpa [hcur] using restrictQBFByRev_length node.1 p
      have hsucc : node.1.length + 1 ≤ x.length := by simp at hlen_cur; omega
      let cF : { bs : List Bool // bs.length ≤ x.length } := ⟨false :: node.1, hsucc⟩
      let cT : { bs : List Bool // bs.length ≤ x.length } := ⟨true :: node.1, hsucc⟩
      if q then .orNode cF cT else .andNode cF cT

private theorem qbfWordTreeStep_none {x : List Bool} (hdec : decodeQBF x = none)
    (node : { bs : List Bool // bs.length ≤ x.length }) :
    qbfWordTreeStep x node = .leaf false := by
  unfold qbfWordTreeStep
  split
  · rfl
  · next p hp => rw [hdec] at hp; cases hp

private theorem qbfWordTreeStep_nil {x : List Bool} {p : QBFNode} (hdec : decodeQBF x = some p)
    (node : { bs : List Bool // bs.length ≤ x.length }) {f : Formula 0}
    (hcur : restrictQBFByRev node.1 p = ⟨[], f⟩) :
    qbfWordTreeStep x node = .leaf (f.eval Fin.elim0) := by
  unfold qbfWordTreeStep
  split
  · next h => rw [hdec] at h; cases h
  · next p' hp' =>
    rw [hdec] at hp'
    cases hp'
    split
    · next f' hf' =>
      rw [hcur] at hf'
      cases hf'
      rfl
    · next q qs' f' hf' =>
      rw [hcur] at hf'
      cases hf'

private theorem qbfWordTreeStep_cons {x : List Bool} {p : QBFNode} (hdec : decodeQBF x = some p)
    (node : { bs : List Bool // bs.length ≤ x.length }) {q : Bool} {qs' : List Bool}
    {f : Formula (q :: qs').length} (hcur : restrictQBFByRev node.1 p = ⟨q :: qs', f⟩)
    (hsucc : node.1.length + 1 ≤ x.length) :
    qbfWordTreeStep x node =
      if q then .orNode ⟨false :: node.1, hsucc⟩ ⟨true :: node.1, hsucc⟩
      else .andNode ⟨false :: node.1, hsucc⟩ ⟨true :: node.1, hsucc⟩ := by
  unfold qbfWordTreeStep
  split
  · next h => rw [hdec] at h; cases h
  · next p' hp' =>
    rw [hdec] at hp'
    cases hp'
    split
    · next f' hf' =>
      rw [hcur] at hf'
      cases hf'
    · next q₂ qs₂ f₂ hf' =>
      rw [hcur] at hf'
      cases hf'
      rfl

private theorem evalNode_qbfWordTreeStep_eq (x : List Bool) {p : QBFNode}
    (hdec : decodeQBF x = some p) :
    ∀ (d : ℕ) (node : { bs : List Bool // bs.length ≤ x.length }),
      (restrictQBFByRev node.1 p).1.length ≤ d →
      evalNode (qbfWordTreeStep x) d node =
        evalNode qbfTreeStep (restrictQBFByRev node.1 p).1.length (restrictQBFByRev node.1 p)
  | 0, node, hd => by
    cases hcur : restrictQBFByRev node.1 p with
    | mk qs f =>
      rw [hcur] at hd
      cases qs with
      | nil =>
        rw [evalNode, qbfWordTreeStep_nil hdec node hcur]
        rfl
      | cons _ _ => simp at hd
  | d + 1, node, hd => by
    cases hcur : restrictQBFByRev node.1 p with
    | mk qs f =>
      rw [hcur] at hd
      cases qs with
      | nil =>
        rw [evalNode, qbfWordTreeStep_nil hdec node hcur]
        rfl
      | cons q qs' =>
        have hlen_p : p.1.length ≤ x.length := decodeQBF_quantifiers_le_length hdec
        have hlen_cur : (q :: qs').length = p.1.length - node.1.length := by
          simpa [hcur] using restrictQBFByRev_length node.1 p
        have hsucc : node.1.length + 1 ≤ x.length := by simp at hlen_cur; omega
        let cF : { bs : List Bool // bs.length ≤ x.length } := ⟨false :: node.1, hsucc⟩
        let cT : { bs : List Bool // bs.length ≤ x.length } := ⟨true :: node.1, hsucc⟩
        have hrF : restrictQBFByRev cF.1 p = ⟨qs', f.restrict false⟩ := by
          simp [cF, restrictQBFByRev, hcur]
        have hrT : restrictQBFByRev cT.1 p = ⟨qs', f.restrict true⟩ := by
          simp [cT, restrictQBFByRev, hcur]
        have hd' : qs'.length ≤ d := by simp at hd; omega
        have ihF := evalNode_qbfWordTreeStep_eq x hdec d cF (by simpa [hrF] using hd')
        have ihT := evalNode_qbfWordTreeStep_eq x hdec d cT (by simpa [hrT] using hd')
        rw [hrF] at ihF
        rw [hrT] at ihT
        rw [evalNode, qbfWordTreeStep_cons hdec node hcur hsucc]
        cases q
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, evalNode, qbfTreeStep]
          exact congrArg₂ (· && ·) ihF ihT
        · simp only [↓reduceIte, List.length_cons, evalNode, qbfTreeStep]
          exact congrArg₂ (· || ·) ihF ihT

/-- Uniform polynomial-depth implicit tree family for `PNP.SelfReduciblePSPACE.qbfWord`. -/
def qbfWordTreeFamily : UniformTreeFamily where
  depth n := n
  depth_poly := polyBounded_id
  nodeSpace n := Nat.size (n + 1) + n
  nodeSpace_poly := polyBounded_add (polyBounded_size (polyBounded_add_const polyBounded_id 1))
    polyBounded_id
  Node x := { bs : List Bool // bs.length ≤ x.length }
  encodeNode x node := encodeBoundedBits x.length node.1
  decodeNode x code := decodeBoundedBits x.length code
  encodeNode_length _ node := encodeBoundedBits_length node.2
  decodeNode_encode _ node := decodeBoundedBits_encode node
  root _ := ⟨[], Nat.zero_le _⟩
  treeStep := qbfWordTreeStep

/-- Evaluating `qbfWordTreeFamily` at its root equals `qbfWord x` for every raw word `x`. -/
theorem qbfWordTreeFamily_eval (x : List Bool) :
    evalNode (qbfWordTreeFamily.treeStep x) (qbfWordTreeFamily.depth x.length)
      (qbfWordTreeFamily.root x) = qbfWord x := by
  unfold qbfWordTreeFamily qbfWord
  dsimp only
  cases hdec : decodeQBF x with
  | none =>
    exact evalNode_leaf (qbfWordTreeStep x) (qbfWordTreeStep_none hdec _) x.length
  | some p =>
    rcases p with ⟨qs, f⟩
    have hqs : qs.length ≤ x.length := decodeQBF_quantifiers_le_length hdec
    have heq := evalNode_qbfWordTreeStep_eq x hdec x.length ⟨[], Nat.zero_le _⟩
      (by simpa [restrictQBFByRev] using hqs)
    simpa [restrictQBFByRev, evalNode_qbfTreeStep qs f] using heq

/-- **`TQBF ∈ UniformPermBottleneck(5)` (`cf91_tqbf_in_width5_perm_bottleneck`):**
Raw-word prenex `TQBF` (`PNP.SelfReduciblePSPACE.qbfWord`) is decided by a uniform `5`-state
(`3`-bit) permutation safe-storage bottleneck machine. -/
theorem cf91_tqbf_in_width5_perm_bottleneck :
    InUniformPermBottleneck 5 qbfWord :=
  inUniformPermBottleneck5_of_treeFamily qbfWordTreeFamily qbfWordTreeFamily_eval

/-- **`TQBF ∈ UniformBottleneck(5)` (`cf91_tqbf_in_width5_bottleneck`):**
Raw-word prenex `TQBF` is decided by a uniform `5`-state (`3`-bit) safe-storage bottleneck machine. -/
theorem cf91_tqbf_in_width5_bottleneck :
    InUniformBottleneck 5 qbfWord :=
  inUniformPermBottleneck_subset_inUniformBottleneck cf91_tqbf_in_width5_perm_bottleneck

/-! ## Section 5: General Savitch Midpoint-Splitting Compilation (`PSPACE = UniformBottleneck(5)`) -/

/-- Acceptance bit on a fixed-width `S`-bit configuration encoding for a `ClockedSpaceMachine`. -/
def clockedAcceptBit (M : ClockedSpaceMachine) (x : List Bool) (v : List Bool) : Bool :=
  match M.decode x v with
  | some c => M.accept x c
  | none => false

/-- Single-step reachability bit between `S`-bit configuration encodings `u` and `v`. -/
def clockedStepBit (M : ClockedSpaceMachine) (x : List Bool) (u v : List Bool) : Bool :=
  match M.decode x u with
  | some c => decide (M.encode x (M.step x c) = v)
  | none => false

/-- Node type for the implicit Savitch midpoint-splitting `AND`/`OR` tree of a
`ClockedSpaceMachine M` on input `x`, where `S = M.spaceBound x.length` and
`E = M.expBound x.length`:
- `guessV acc`: existentially guesses the final configuration `v ∈ {0, 1}^S` bit-by-bit;
- `checkAcc v`: leaf checking `clockedAcceptBit M x v`;
- `reach k u v w`: checks `2^k`-step reachability from `u` to `v`, with `w` holding the partial
  midpoint bits when `k > 0`. -/
inductive SavitchNode (S E : ℕ) where
  | guessV (acc : { l : List Bool // l.length ≤ S })
  | checkAcc (v : { l : List Bool // l.length = S })
  | reach (k : Fin (E + 1)) (u : { l : List Bool // l.length = S })
      (v : { l : List Bool // l.length = S }) (w : { l : List Bool // l.length ≤ S })

/-- Local expansion of the implicit Savitch midpoint-splitting tree for `M` on input `x`. -/
def savitchTreeStep (M : ClockedSpaceMachine) (x : List Bool) :
    SavitchNode (M.spaceBound x.length) (M.expBound x.length) →
    NodeKind (SavitchNode (M.spaceBound x.length) (M.expBound x.length))
  | .guessV acc =>
    if hlt : acc.1.length < M.spaceBound x.length then
      .orNode (.guessV ⟨false :: acc.1, hlt⟩) (.guessV ⟨true :: acc.1, hlt⟩)
    else
      let v : { l : List Bool // l.length = M.spaceBound x.length } :=
        ⟨acc.1.reverse, by simp; have := acc.2; omega⟩
      let u0 : { l : List Bool // l.length = M.spaceBound x.length } :=
        ⟨M.encode x (M.init x), M.encode_length x (M.init x)⟩
      .andNode
        (.reach ⟨M.expBound x.length, Nat.lt_succ_self _⟩ u0 v ⟨[], Nat.zero_le _⟩)
        (.checkAcc v)
  | .checkAcc v => .leaf (clockedAcceptBit M x v.1)
  | .reach k u v w =>
    match hk : k.val with
    | 0 => .leaf (clockedStepBit M x u.1 v.1)
    | k' + 1 =>
      if hlt : w.1.length < M.spaceBound x.length then
        .orNode (.reach k u v ⟨false :: w.1, hlt⟩) (.reach k u v ⟨true :: w.1, hlt⟩)
      else
        let mid : { l : List Bool // l.length = M.spaceBound x.length } :=
          ⟨w.1.reverse, by simp; have := w.2; omega⟩
        let kPrev : Fin (M.expBound x.length + 1) := ⟨k', by have := k.isLt; omega⟩
        .andNode (.reach kPrev u mid ⟨[], Nat.zero_le _⟩) (.reach kPrev mid v ⟨[], Nat.zero_le _⟩)

/-- Helper: bit-by-bit existential guessing over the remaining `rem = S - w.length` bits of the
midpoint `mid ∈ {0, 1}^S` in `savitchTreeStep`. -/
theorem evalNode_savitch_reach_guess (M : ClockedSpaceMachine) (x : List Bool)
    (k' : ℕ) (hk' : k' + 1 < M.expBound x.length + 1)
    (u v : { l : List Bool // l.length = M.spaceBound x.length }) :
    ∀ (rem : ℕ) (w : { l : List Bool // l.length ≤ M.spaceBound x.length })
      (hw : w.1.length + rem = M.spaceBound x.length),
      (evalNode (savitchTreeStep M x) (rem + 1 + k' * (M.spaceBound x.length + 1))
        (.reach ⟨k' + 1, hk'⟩ u v w) = true ↔
        ∃ (z : List Bool) (hz : z.length = rem),
          let mid : { l : List Bool // l.length = M.spaceBound x.length } :=
            ⟨w.1.reverse ++ z, by simp [hz]; omega⟩
          evalNode (savitchTreeStep M x) (k' * (M.spaceBound x.length + 1))
            (.reach ⟨k', by omega⟩ u mid ⟨[], Nat.zero_le _⟩) = true ∧
          evalNode (savitchTreeStep M x) (k' * (M.spaceBound x.length + 1))
            (.reach ⟨k', by omega⟩ mid v ⟨[], Nat.zero_le _⟩) = true) := by
  intro rem
  induction rem with
  | zero =>
    intro w hw
    have hnot : ¬ w.1.length < M.spaceBound x.length := by omega
    have hstep : savitchTreeStep M x (.reach ⟨k' + 1, hk'⟩ u v w) =
        .andNode
          (.reach ⟨k', by omega⟩ u ⟨w.1.reverse, by simp; omega⟩ ⟨[], Nat.zero_le _⟩)
          (.reach ⟨k', by omega⟩ ⟨w.1.reverse, by simp; omega⟩ v ⟨[], Nat.zero_le _⟩) := by
      simp [savitchTreeStep, hnot]
    have hd : 0 + 1 + k' * (M.spaceBound x.length + 1) = k' * (M.spaceBound x.length + 1) + 1 := by
      omega
    rw [hd, evalNode, hstep]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨[], rfl, by simpa using h1, by simpa using h2⟩
    · rintro ⟨z, hz, h1, h2⟩
      have hznil : z = [] := List.eq_nil_of_length_eq_zero hz
      subst hznil
      exact ⟨by simpa using h1, by simpa using h2⟩
  | succ rem ihrem =>
    intro w hw
    have hlt : w.1.length < M.spaceBound x.length := by omega
    have hstep : savitchTreeStep M x (.reach ⟨k' + 1, hk'⟩ u v w) =
        .orNode
          (.reach ⟨k' + 1, hk'⟩ u v ⟨false :: w.1, hlt⟩)
          (.reach ⟨k' + 1, hk'⟩ u v ⟨true :: w.1, hlt⟩) := by
      simp [savitchTreeStep, hlt]
    have hd : (rem + 1) + 1 + k' * (M.spaceBound x.length + 1) =
        (rem + 1 + k' * (M.spaceBound x.length + 1)) + 1 := by omega
    rw [hd, evalNode, hstep]
    simp only [Bool.or_eq_true]
    rw [ihrem ⟨false :: w.1, hlt⟩ (by simp; omega), ihrem ⟨true :: w.1, hlt⟩ (by simp; omega)]
    constructor
    · rintro (⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩)
      · exact ⟨false :: z, by simp [hz], by simpa [List.append_assoc] using h1,
          by simpa [List.append_assoc] using h2⟩
      · exact ⟨true :: z, by simp [hz], by simpa [List.append_assoc] using h1,
          by simpa [List.append_assoc] using h2⟩
    · rintro ⟨z, hz, h1, h2⟩
      cases z with
      | nil => simp at hz
      | cons b zs =>
        have hzs : zs.length = rem := by simp at hz; exact hz
        cases b
        · exact Or.inl ⟨zs, hzs, by simpa [List.append_assoc] using h1,
            by simpa [List.append_assoc] using h2⟩
        · exact Or.inr ⟨zs, hzs, by simpa [List.append_assoc] using h1,
            by simpa [List.append_assoc] using h2⟩

/-- Exact reachability soundness and completeness of `savitchTreeStep` at level `k ≤ E`:
for every configuration `c₁ : M.Cfg x` encoded by `u` and every `S`-bit string `v`,
`reach k u v []` evaluates to `true` iff `v = M.encode x ((M.step x)^[2 ^ k] c₁)`. -/
theorem evalNode_savitch_reach (M : ClockedSpaceMachine) (x : List Bool) :
    ∀ (k : ℕ) (hk : k < M.expBound x.length + 1)
      (c₁ : M.Cfg x) (v : { l : List Bool // l.length = M.spaceBound x.length }),
      evalNode (savitchTreeStep M x) (k * (M.spaceBound x.length + 1))
        (.reach ⟨k, hk⟩ ⟨M.encode x c₁, M.encode_length x c₁⟩ v ⟨[], Nat.zero_le _⟩) = true ↔
      v.1 = M.encode x ((M.step x)^[2 ^ k] c₁)
  | 0, hk, c₁, v => by
    simp only [Nat.zero_mul, evalNode, savitchTreeStep, clockedStepBit, M.decode_encode,
      decide_eq_true_eq, pow_zero, Function.iterate_one]
    exact eq_comm
  | k' + 1, hk, c₁, v => by
    have hmul : (k' + 1) * (M.spaceBound x.length + 1) =
        M.spaceBound x.length + 1 + k' * (M.spaceBound x.length + 1) := by ring
    rw [hmul]
    rw [evalNode_savitch_reach_guess M x k' hk
      ⟨M.encode x c₁, M.encode_length x c₁⟩ v (M.spaceBound x.length)
      ⟨[], Nat.zero_le _⟩ (by simp)]
    constructor
    · rintro ⟨z, hz, h1, h2⟩
      have hmid_val : (⟨([] : List Bool).reverse ++ z, by simp; omega⟩ :
          { l : List Bool // l.length = M.spaceBound x.length }).1 =
          M.encode x ((M.step x)^[2 ^ k'] c₁) :=
        (evalNode_savitch_reach M x k' (by omega) c₁ _).mp h1
      have hmid_sub : (⟨([] : List Bool).reverse ++ z, by simp; omega⟩ :
          { l : List Bool // l.length = M.spaceBound x.length }) =
          ⟨M.encode x ((M.step x)^[2 ^ k'] c₁), M.encode_length x _⟩ :=
        Subtype.ext hmid_val
      rw [hmid_sub] at h2
      have hv := (evalNode_savitch_reach M x k' (by omega) ((M.step x)^[2 ^ k'] c₁) v).mp h2
      rw [← Function.iterate_add_apply] at hv
      have hpow : 2 ^ k' + 2 ^ k' = 2 ^ (k' + 1) := by rw [pow_succ]; ring
      rw [hpow] at hv
      exact hv
    · intro hv
      let midCfg := (M.step x)^[2 ^ k'] c₁
      refine ⟨M.encode x midCfg, M.encode_length x midCfg, ?_, ?_⟩
      · have hsub : (⟨([] : List Bool).reverse ++ M.encode x midCfg, by simp [M.encode_length]⟩ :
            { l : List Bool // l.length = M.spaceBound x.length }) =
            ⟨M.encode x midCfg, M.encode_length x midCfg⟩ := by
          ext; simp
        rw [hsub]
        exact (evalNode_savitch_reach M x k' (by omega) c₁ _).mpr rfl
      · have hsub : (⟨([] : List Bool).reverse ++ M.encode x midCfg, by simp [M.encode_length]⟩ :
            { l : List Bool // l.length = M.spaceBound x.length }) =
            ⟨M.encode x midCfg, M.encode_length x midCfg⟩ := by
          ext; simp
        rw [hsub]
        apply (evalNode_savitch_reach M x k' (by omega) midCfg v).mpr
        rw [hv, ← Function.iterate_add_apply]
        have hpow : 2 ^ k' + 2 ^ k' = 2 ^ (k' + 1) := by rw [pow_succ]; ring
        rw [hpow]

/-- Top-level existential bit-by-bit guessing of the final configuration `v ∈ {0, 1}^S` in
`savitchTreeStep`. -/
theorem evalNode_savitch_guessV (M : ClockedSpaceMachine) (x : List Bool) :
    ∀ (rem : ℕ) (acc : { l : List Bool // l.length ≤ M.spaceBound x.length })
      (hacc : acc.1.length + rem = M.spaceBound x.length),
      (evalNode (savitchTreeStep M x) (rem + 1 + M.expBound x.length * (M.spaceBound x.length + 1))
        (.guessV acc) = true ↔
        ∃ (z : List Bool) (hz : z.length = rem),
          let v : { l : List Bool // l.length = M.spaceBound x.length } :=
            ⟨acc.1.reverse ++ z, by simp [hz]; omega⟩
          v.1 = M.encode x ((M.step x)^[2 ^ M.expBound x.length] (M.init x)) ∧
          clockedAcceptBit M x v.1 = true) := by
  intro rem
  induction rem with
  | zero =>
    intro acc hacc
    have hnot : ¬ acc.1.length < M.spaceBound x.length := by omega
    let v0 : { l : List Bool // l.length = M.spaceBound x.length } :=
      ⟨acc.1.reverse, by simp; omega⟩
    let u0 : { l : List Bool // l.length = M.spaceBound x.length } :=
      ⟨M.encode x (M.init x), M.encode_length x (M.init x)⟩
    have hstep : savitchTreeStep M x (.guessV acc) =
        .andNode
          (.reach ⟨M.expBound x.length, Nat.lt_succ_self _⟩ u0 v0 ⟨[], Nat.zero_le _⟩)
          (.checkAcc v0) := by
      simp [savitchTreeStep, hnot, u0, v0]
    have hd : 0 + 1 + M.expBound x.length * (M.spaceBound x.length + 1) =
        M.expBound x.length * (M.spaceBound x.length + 1) + 1 := by omega
    rw [hd, evalNode, hstep]
    simp only [Bool.and_eq_true]
    rw [evalNode_savitch_reach M x (M.expBound x.length) (Nat.lt_succ_self _) (M.init x) v0]
    have hleaf : evalNode (savitchTreeStep M x) (M.expBound x.length * (M.spaceBound x.length + 1))
        (.checkAcc v0) = clockedAcceptBit M x v0.1 :=
      evalNode_leaf (savitchTreeStep M x) rfl _
    rw [hleaf]
    constructor
    · rintro ⟨hr, ha⟩
      exact ⟨[], rfl, by simpa [v0] using hr, by simpa [v0] using ha⟩
    · rintro ⟨z, hz, hr, ha⟩
      have hznil : z = [] := List.eq_nil_of_length_eq_zero hz
      subst hznil
      exact ⟨by simpa [v0] using hr, by simpa [v0] using ha⟩
  | succ rem ihrem =>
    intro acc hacc
    have hlt : acc.1.length < M.spaceBound x.length := by omega
    have hstep : savitchTreeStep M x (.guessV acc) =
        .orNode (.guessV ⟨false :: acc.1, hlt⟩) (.guessV ⟨true :: acc.1, hlt⟩) := by
      simp [savitchTreeStep, hlt]
    have hd : (rem + 1) + 1 + M.expBound x.length * (M.spaceBound x.length + 1) =
        (rem + 1 + M.expBound x.length * (M.spaceBound x.length + 1)) + 1 := by omega
    rw [hd, evalNode, hstep]
    simp only [Bool.or_eq_true]
    rw [ihrem ⟨false :: acc.1, hlt⟩ (by simp; omega), ihrem ⟨true :: acc.1, hlt⟩ (by simp; omega)]
    constructor
    · rintro (⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩)
      · exact ⟨false :: z, by simp [hz], by simpa [List.append_assoc] using h1,
          by simpa [List.append_assoc] using h2⟩
      · exact ⟨true :: z, by simp [hz], by simpa [List.append_assoc] using h1,
          by simpa [List.append_assoc] using h2⟩
    · rintro ⟨z, hz, h1, h2⟩
      cases z with
      | nil => simp at hz
      | cons b zs =>
        have hzs : zs.length = rem := by simp at hz; exact hz
        cases b
        · exact Or.inl ⟨zs, hzs, by simpa [List.append_assoc] using h1,
            by simpa [List.append_assoc] using h2⟩
        · exact Or.inr ⟨zs, hzs, by simpa [List.append_assoc] using h1,
            by simpa [List.append_assoc] using h2⟩

/-- Exact semantic equivalence between the implicit Savitch tree at depth `(E + 1) * (S + 1)`
and `M.run x`. -/
theorem evalNode_savitch_root (M : ClockedSpaceMachine) (x : List Bool) :
    evalNode (savitchTreeStep M x) ((M.expBound x.length + 1) * (M.spaceBound x.length + 1))
      (.guessV ⟨[], Nat.zero_le _⟩) = M.run x := by
  have hd : (M.expBound x.length + 1) * (M.spaceBound x.length + 1) =
      M.spaceBound x.length + 1 + M.expBound x.length * (M.spaceBound x.length + 1) := by ring
  rw [hd]
  apply Bool.eq_iff_iff.mpr
  rw [evalNode_savitch_guessV M x (M.spaceBound x.length) ⟨[], Nat.zero_le _⟩ (by simp)]
  constructor
  · rintro ⟨z, _, hv, hacc⟩
    simp only [List.reverse_nil, List.nil_append] at hv hacc
    rw [hv] at hacc
    simpa [clockedAcceptBit, M.decode_encode, ClockedSpaceMachine.run] using hacc
  · intro hrun
    refine ⟨M.encode x ((M.step x)^[2 ^ M.expBound x.length] (M.init x)), M.encode_length x _, ?_, ?_⟩
    · simp
    · simpa [clockedAcceptBit, M.decode_encode, ClockedSpaceMachine.run] using hrun

/-- Exact fixed-width bit size of an encoded `SavitchNode S E`:
`2` (tag) + `Nat.size (E + 1)` (`k`) + `S` (`u`) + `S` (`v`) + `(Nat.size (S + 1) + S)` (`w`/`acc`). -/
def savitchNodeSpace (S E : ℕ) : ℕ :=
  2 + Nat.size (E + 1) + S + S + (Nat.size (S + 1) + S)

/-- Fixed-width binary encoder for `SavitchNode S E`. -/
def encodeSavitchNode (S E : ℕ) : SavitchNode S E → List Bool
  | .guessV acc =>
    [false, false] ++
      (natToBits (Nat.size (E + 1)) 0 ++
        (List.replicate S false ++
          (List.replicate S false ++ encodeBoundedBits S acc.1)))
  | .checkAcc v =>
    [false, true] ++
      (natToBits (Nat.size (E + 1)) 0 ++
        (List.replicate S false ++
          (v.1 ++ encodeBoundedBits S [])))
  | .reach k u v w =>
    [true, false] ++
      (natToBits (Nat.size (E + 1)) k.val ++
        (u.1 ++ (v.1 ++ encodeBoundedBits S w.1)))

/-- Exact inverse decoder for `SavitchNode S E`. -/
def decodeSavitchNode (S E : ℕ) (bs : List Bool) : Option (SavitchNode S E) :=
  match splitBitsAt 2 bs with
  | none => none
  | some (bTag, r1) =>
    match splitBitsAt (Nat.size (E + 1)) r1 with
    | none => none
    | some (bK, r2) =>
      match splitBitsAt S r2 with
      | none => none
      | some (bU, r3) =>
        match splitBitsAt S r3 with
        | none => none
        | some (bV, bW) =>
          match bTag with
          | [false, false] =>
            match decodeBoundedBits S bW with
            | none => none
            | some acc => some (.guessV acc)
          | [false, true] =>
            if hv : bV.length = S then some (.checkAcc ⟨bV, hv⟩) else none
          | [true, false] =>
            let kv := bitsToNat bK
            if hk : kv < E + 1 then
              if hu : bU.length = S then
                if hv : bV.length = S then
                  match decodeBoundedBits S bW with
                  | none => none
                  | some w => some (.reach ⟨kv, hk⟩ ⟨bU, hu⟩ ⟨bV, hv⟩ w)
                else none
              else none
            else none
          | _ => none

/-- Every `SavitchNode S E` encodes to exact length `savitchNodeSpace S E`. -/
theorem encodeSavitchNode_length (S E : ℕ) (node : SavitchNode S E) :
    (encodeSavitchNode S E node).length = savitchNodeSpace S E := by
  cases node with
  | guessV acc =>
    simp only [encodeSavitchNode, savitchNodeSpace, List.length_append, List.length_cons,
      List.length_nil, natToBits_length, List.length_replicate, encodeBoundedBits_length acc.2]
    omega
  | checkAcc v =>
    simp only [encodeSavitchNode, savitchNodeSpace, List.length_append, List.length_cons,
      List.length_nil, natToBits_length, List.length_replicate, v.2,
      encodeBoundedBits_length (show ([] : List Bool).length ≤ S from Nat.zero_le _)]
    omega
  | reach k u v w =>
    simp only [encodeSavitchNode, savitchNodeSpace, List.length_append, List.length_cons,
      List.length_nil, natToBits_length, u.2, v.2, encodeBoundedBits_length w.2]
    omega

/-- `decodeSavitchNode S E` is an exact left inverse of `encodeSavitchNode S E`. -/
theorem decodeSavitchNode_encode (S E : ℕ) (node : SavitchNode S E) :
    decodeSavitchNode S E (encodeSavitchNode S E node) = some node := by
  cases node with
  | guessV acc =>
    unfold encodeSavitchNode decodeSavitchNode
    rw [splitBitsAt_append_eq (show ([false, false] : List Bool).length = 2 from rfl)]
    dsimp only
    rw [splitBitsAt_append_eq (natToBits_length _ _)]
    dsimp only
    rw [splitBitsAt_append_eq (List.length_replicate)]
    dsimp only
    rw [splitBitsAt_append_eq (List.length_replicate)]
    dsimp only
    simp [decodeBoundedBits_encode acc]
  | checkAcc v =>
    unfold encodeSavitchNode decodeSavitchNode
    rw [splitBitsAt_append_eq (show ([false, true] : List Bool).length = 2 from rfl)]
    dsimp only
    rw [splitBitsAt_append_eq (natToBits_length _ _)]
    dsimp only
    rw [splitBitsAt_append_eq (List.length_replicate)]
    dsimp only
    rw [splitBitsAt_append_eq v.2]
    dsimp only
    simp [v.2]
  | reach k u v w =>
    have hk2 : k.val < 2 ^ Nat.size (E + 1) := lt_trans k.isLt (lt_two_pow_size (E + 1))
    unfold encodeSavitchNode decodeSavitchNode
    rw [splitBitsAt_append_eq (show ([true, false] : List Bool).length = 2 from rfl)]
    dsimp only
    rw [splitBitsAt_append_eq (natToBits_length _ _)]
    dsimp only
    rw [splitBitsAt_append_eq u.2]
    dsimp only
    rw [splitBitsAt_append_eq v.2]
    dsimp only
    simp [bitsToNat_natToBits_of_lt hk2, k.isLt, u.2, v.2, decodeBoundedBits_encode w]

/-- Packages the implicit Savitch midpoint-splitting tree of any `ClockedSpaceMachine M` as a
`UniformTreeFamily`. -/
def savitchTreeFamily (M : ClockedSpaceMachine) : UniformTreeFamily where
  depth n := (M.expBound n + 1) * (M.spaceBound n + 1)
  depth_poly :=
    polyBounded_mul (polyBounded_add_const M.expBound_poly 1)
      (polyBounded_add_const M.spaceBound_poly 1)
  nodeSpace n := savitchNodeSpace (M.spaceBound n) (M.expBound n)
  nodeSpace_poly := by
    unfold savitchNodeSpace
    refine polyBounded_add (polyBounded_add (polyBounded_add (polyBounded_add
      (polyBounded_const 2) (polyBounded_size (polyBounded_add_const M.expBound_poly 1)))
      M.spaceBound_poly) M.spaceBound_poly)
      (polyBounded_add (polyBounded_size (polyBounded_add_const M.spaceBound_poly 1))
        M.spaceBound_poly)
  Node x := SavitchNode (M.spaceBound x.length) (M.expBound x.length)
  encodeNode x := encodeSavitchNode (M.spaceBound x.length) (M.expBound x.length)
  decodeNode x := decodeSavitchNode (M.spaceBound x.length) (M.expBound x.length)
  encodeNode_length x := encodeSavitchNode_length (M.spaceBound x.length) (M.expBound x.length)
  decodeNode_encode x := decodeSavitchNode_encode (M.spaceBound x.length) (M.expBound x.length)
  root _ := .guessV ⟨[], Nat.zero_le _⟩
  treeStep := savitchTreeStep M

/-- **Cai–Furst (1991) Direction 2 (`PSPACE ⊆ UniformPermBottleneck(5)`):**
Every language in `InPSPACE` is decided by a uniform `5`-state (`3`-bit) permutation safe-storage
bottleneck machine. -/
theorem cf91_pspace_subset_width5_perm_bottleneck {L : List Bool → Bool} (h : InPSPACE L) :
    InUniformPermBottleneck 5 L := by
  obtain ⟨M, hM⟩ := h
  exact inUniformPermBottleneck5_of_treeFamily (savitchTreeFamily M)
    (fun x => by rw [savitchTreeFamily]; dsimp only; rw [evalNode_savitch_root M x, hM x])

/-- **Cai–Furst (1991) Direction 2 (`PSPACE ⊆ UniformBottleneck(5)`):**
Every language in `InPSPACE` is decided by a uniform `5`-state (`3`-bit) safe-storage bottleneck
machine. -/
theorem cf91_pspace_subset_width5_bottleneck {L : List Bool → Bool} (h : InPSPACE L) :
    InUniformBottleneck 5 L :=
  inUniformPermBottleneck_subset_inUniformBottleneck (cf91_pspace_subset_width5_perm_bottleneck h)

/-- **Cai–Furst (1991) Flagship Theorem (`PSPACE = UniformBottleneck(5)` — Three-Bit Bottleneck):**
A language `L` belongs to `InPSPACE` if and only if it is decided by a `5`-state (`3`-bit)
uniform safe-storage bottleneck machine. -/
theorem cf91_pspace_eq_three_bit_bottleneck (L : List Bool → Bool) :
    InPSPACE L ↔ InUniformBottleneck 5 L :=
  ⟨cf91_pspace_subset_width5_bottleneck, cf91_uniform_bottleneck_subset_pspace 5 (by decide)⟩

/-- **Cai–Furst (1991) Flagship Permutation Characterization (`PSPACE = UniformPermBottleneck(5)`):**
A language `L` belongs to `InPSPACE` if and only if it is decided by a `5`-state (`3`-bit)
uniform permutation safe-storage bottleneck machine. -/
theorem cf91_pspace_eq_width5_perm_bottleneck (L : List Bool → Bool) :
    InPSPACE L ↔ InUniformPermBottleneck 5 L :=
  ⟨cf91_pspace_subset_width5_perm_bottleneck,
    cf91_uniform_perm_bottleneck_subset_pspace 5 (by decide)⟩

/-- **Constant-Width Universality (`PSPACE = UniformBottleneck(W)` for EVERY `W ≥ 5`):**
For every constant bottleneck width `W ≥ 5`, `InPSPACE L ↔ InUniformBottleneck W L`. -/
theorem cf91_pspace_eq_widthW_bottleneck {W : ℕ} (hW : 5 ≤ W) (L : List Bool → Bool) :
    InPSPACE L ↔ InUniformBottleneck W L :=
  ⟨fun h => inUniformBottleneck_mono (by decide) hW (cf91_pspace_subset_width5_bottleneck h),
    cf91_uniform_bottleneck_subset_pspace W (by omega)⟩

/-- **Constant-Width Permutation Universality (`PSPACE = UniformPermBottleneck(W)` for EVERY `W ≥ 5`):**
For every constant bottleneck width `W ≥ 5`, `InPSPACE L ↔ InUniformPermBottleneck W L`. -/
theorem cf91_pspace_eq_widthW_perm_bottleneck {W : ℕ} (hW : 5 ≤ W) (L : List Bool → Bool) :
    InPSPACE L ↔ InUniformPermBottleneck W L :=
  ⟨fun h => inUniformPermBottleneck_five_le hW (cf91_pspace_subset_width5_perm_bottleneck h),
    cf91_uniform_perm_bottleneck_subset_pspace W (by omega)⟩

/-- Corollary: `TQBF` (`PNP.SelfReduciblePSPACE.qbfWord`) belongs to `InPSPACE`. -/
theorem cf91_tqbf_in_pspace : InPSPACE qbfWord :=
  (cf91_pspace_eq_three_bit_bottleneck qbfWord).mpr cf91_tqbf_in_width5_bottleneck

end PNP.CF91QBFBase4TreeCompilerCore

