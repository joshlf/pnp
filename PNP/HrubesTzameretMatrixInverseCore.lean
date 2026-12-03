/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HrubesTzameretArithProofCore
import PNP.VSBRMainTheorem
import PNP.NonCommDivisionCircuitsCore
import PNP.HigmanLinearizationAndMatrixInvUB
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.CharZero.Defs

/-!
# Hrubeš–Tzameret Depth-Bounded Ring & Balanced-Sum Algebra and `P_f` / `VSBR` / Schur Bridges

Builds on the arithmetic equational proof systems `P_f(R)` / `P_c(R)` and Berkowitz `O(log² n)`
all-gate depth bounds from `PNP.HrubesTzameretArithProofCore`, together with `PNP.VSBRMainTheorem`,
`PNP.NonCommDivisionCircuitsCore`, and `PNP.HigmanLinearizationAndMatrixInvUB`, to formalize:

1. **Depth-Bounded `P_c(R)` Ring & Balanced-Sum Algebra (`Section 1`):**
   - Depth-preserving equational ring combinators (`PCBnd` bundling `PCRes` + `AllWireDepthBounded`)
     including `pcEmitAddNegPair`, unified identity elimination (`pcLeftUnitEq`, `pcRightUnitEq`),
     associativity/distributivity helpers, cancellation (`pcAddRightCancel`), zero multiplication
     (`pcZeroMulEmit`, `pcMulZeroEq`), and four-term swap (`pcAddFourSwap`).
   - `O(L)`-size, `O(log L)`-depth balanced-sum combinators over `emitBalSum` (`pcBalSum_congr`,
     `pcBalSum_allZero`, `pcBalSum_single`, `pcBalSum_add`, `pcBalSum_mulLeft`,
     `pcBalSum_mulRight`, and double-sum swap `pcBalSum_fubini`).
2. **Depth-to-Formula Compilation, VSBR Balancing, & Schur-Complement Bridges (`Section 2`):**
   - General `O(log² n)`-depth `P_c(R)` → `n^{O(log n)}`-size `P_f(R)` compilation bounds
     (`pcProof_allDepth_pfProof_bound`, `pcProof_log2Sq_to_quasipoly_pfProof`), VSBR low-depth
     circuit balancing semantic bridge (`vsbr_pc_semantic_bridge`), and Schur-complement block
     inverse semantic tie (`schurInvBlock_pc_semantic_inv`).
-/

namespace PNP.HrubesTzameretMatrixInverseCore

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.BerkowitzNC2Determinant
open PNP.HrubesTzameretArithProofCore
open PNP.VSBRMainTheorem
open PNP.NonCommDivisionCircuitsCore
open PNP.HigmanLinearizationAndMatrixInvUB

/-! ## Section 1: Depth-Bounded `P_c(R)` Ring & Balanced-Sum Algebra -/

private def htBinGate {R : Type} {n : Nat} (isMul : Bool) (a b : Nat) : AlgGate R n :=
  if isMul then .mul a b else .add a b

private theorem ht_gate_append_right {α : Type} (xs ys : List α) {x : α} (h : ys = xs ++ [x]) :
    ys[xs.length]? = some x := by
  subst h; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Bundled incremental `P_c(R)` result carrying uniform all-gate depth bound
`AllWireDepthBounded res.s.b Kout`. -/
structure PCBnd {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (w₁ w₂ G L Kout : Nat) : Type where
  res : PCRes s₀ w₁ w₂ G L
  allDepth : AllWireDepthBounded res.s.b Kout

/-- Relax gate, line, and all-gate depth budgets of a `PCBnd`. -/
def PCBnd.weaken {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ G₁ G₂ L₁ L₂ K₁ K₂ : Nat}
    (r : PCBnd s₀ w₁ w₂ G₁ L₁ K₁) (hG : G₁ ≤ G₂) (hL : L₁ ≤ L₂) (hK : K₁ ≤ K₂) :
    PCBnd s₀ w₁ w₂ G₂ L₂ K₂ :=
  ⟨r.res.weaken hG hL, allWireDepthBounded_weaken hK r.allDepth⟩

/-- Sequential transitivity composition of two `PCBnd` results (`G₁ + G₂` gates, `L₁ + L₂ + 1`
lines, depth bound `K₂`). -/
def PCBnd.compose {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ w₃ G₁ G₂ L₁ L₂ K₁ K₂ : Nat}
    (r1 : PCBnd s₀ w₁ w₂ G₁ L₁ K₁) (r2 : PCBnd r1.res.s w₂ w₃ G₂ L₂ K₂) :
    PCBnd s₀ w₁ w₃ (G₁ + G₂) (L₁ + L₂ + 1) K₂ :=
  ⟨PCRes.compose r1.res r2.res, r2.allDepth⟩

/-- Prefix-aware continuation composition on `PCBnd` (`r1.composeP fun s hp hK => ...`). -/
def PCBnd.composeP {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ w₃ G₁ G₂ L₁ L₂ K₁ K₂ : Nat}
    (r1 : PCBnd s₀ w₁ w₂ G₁ L₁ K₁)
    (f : ∀ s : PCState R n hyps, s₀.IsPrefix s → AllWireDepthBounded s.b K₁ →
      PCBnd s w₂ w₃ G₂ L₂ K₂) :
    PCBnd s₀ w₁ w₃ (G₁ + G₂) (L₁ + L₂ + 1) K₂ :=
  r1.compose (f r1.res.s r1.res.pref r1.allDepth)

/-- Symmetry wrapper for `PCBnd` preserving the all-gate depth bound. -/
def PCBnd.symm {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ G L K : Nat} (r : PCBnd s₀ w₁ w₂ G L K) :
    PCBnd s₀ w₂ w₁ G (L + 1) K :=
  ⟨pcSymmM r.res, r.allDepth⟩

/-- Extract a standalone `PCProof` from a `PCBnd` together with its `maxDepth ≤ Kout` proof. -/
def PCBnd.toProofBounded {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ G L K : Nat} (r : PCBnd s₀ w₁ w₂ G L K) :
    { π : PCProof R n hyps w₁ w₂ // π.maxDepth ≤ K } :=
  let π := r.res.toProof
  ⟨π, π.maxDepth_le_of_allWireDepthBounded r.allDepth⟩

/-- Push reflexivity `w = w` with preserved `AllWireDepthBounded`. -/
def pcbRefl {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length)
    {K : Nat} (hK : AllWireDepthBounded s.b K) : PCBnd s w w 0 1 K :=
  ⟨pcRefl s w hw, hK⟩

/-- Push hypothesis `hyps[idx].1 = hyps[idx].2` with preserved `AllWireDepthBounded`. -/
def pcbHyp {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (idx : Nat) (hidx : idx < hyps.length)
    {K : Nat} (hK : AllWireDepthBounded s.b K) :
    PCBnd s (hyps[idx]'hidx).1 (hyps[idx]'hidx).2 0 1 K :=
  ⟨pcHyp s idx hidx, hK⟩

private theorem hk_weaken {R : Type} {V : Nat} {b : AlgBuilder R V} {K₁ : Nat}
    (K₂ : Nat) (hle : K₁ ≤ K₂) (h : AllWireDepthBounded b K₁) : AllWireDepthBounded b K₂ :=
  allWireDepthBounded_weaken hle h

/-- Prepend gate-and-line setup (`s_mid.gates ≤ s + G0`, `s_mid.lines ≤ s + L0`) to a `PCBnd`
without rewrapping `r.res.s`. -/
def pcbWithSetup {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s s_mid : PCState R n hyps} (hp : s.IsPrefix s_mid)
    (G0 L0 : Nat) {G1 L1 w₁ w₂ K : Nat}
    (hg : s_mid.b.gates.length ≤ s.b.gates.length + G0)
    (hl : s_mid.lines.length ≤ s.lines.length + L0)
    (r : PCBnd s_mid w₁ w₂ G1 L1 K) :
    PCBnd s w₁ w₂ (G0 + G1) (L0 + L1) K :=
  ⟨⟨r.res.s, r.res.idx, hp.trans r.res.pref,
    by have gr := r.res.gates_le; omega,
    by have lr := r.res.lines_le; omega,
    r.res.w1_lt, r.res.w2_lt, r.res.hasEq⟩, r.allDepth⟩

private theorem pcZeroGates_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ s₁ : PCState R n hyps} (hp : s₀.IsPrefix s₁) (hle : s₁.b.gates.length ≤ s₀.b.gates.length) :
    s₁.b = s₀.b := by
  obtain ⟨tail, htail⟩ := hp.1
  have hnil : tail = [] := List.eq_nil_of_length_eq_zero (by rw [htail, List.length_append] at hle; omega)
  cases h0 : s₀.b
  cases h1 : s₁.b
  simp only [AlgBuilder.mk.injEq]
  have hg : (s₁.b).gates = (s₀.b).gates := by rw [htail, hnil, List.append_nil]
  simpa [h0, h1] using hg

private theorem pcZeroGates_allDepth {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ s₁ : PCState R n hyps} (hp : s₀.IsPrefix s₁) (hle : s₁.b.gates.length ≤ s₀.b.gates.length)
    {K₁ K₂ : Nat} (hK : AllWireDepthBounded s₀.b K₁) (hKle : K₁ ≤ K₂) :
    AllWireDepthBounded s₁.b K₂ := by
  rw [pcZeroGates_b_eq hp hle]
  exact allWireDepthBounded_weaken hKle hK

/-- Result of emitting a single binary gate `htBinGate isMul a b` onto a `PCState`. -/
structure PCBinRes {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (isMul : Bool) (a b Kall Kws : Nat) : Type where
  s : PCState R n hyps
  w : Nat
  pref : s₀.IsPrefix s
  gates_eq : s.b.gates = s₀.b.gates ++ [htBinGate isMul a b]
  lines_eq : s.lines = s₀.lines
  w_eq : w = s₀.b.gates.length
  gate_w : s.b.gates[w]? = some (htBinGate isMul a b)
  w_lt : w < s.b.gates.length
  allDepth : AllWireDepthBounded s.b (max Kall (Kws + 1))
  w_depth : s.b.wireDepth w ≤ Kws + 1

/-- Emit `htBinGate isMul w₁ w₂` on `PCState` with exact gate/depth witnesses (`1` gate, `0` lines). -/
def pcEmitBinBnd {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {w₁ w₂ : Nat}
    (h1 : w₁ < s.b.gates.length) (h2 : w₂ < s.b.gates.length)
    {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hd1 : s.b.wireDepth w₁ ≤ Kws) (hd2 : s.b.wireDepth w₂ ≤ Kws) :
    PCBinRes s isMul w₁ w₂ Kall Kws :=
  let g : AlgGate R n := htBinGate isMul w₁ w₂
  have hg : g.valid s.b.gates.length = true := by
    cases isMul <;> simp [g, htBinGate, AlgGate.valid, h1, h2]
  let p := s.pushGate g hg
  have hd : AllWireDepthBounded p.1.1.b (max Kall (Kws + 1)) ∧ p.1.1.b.wireDepth p.1.2 ≤ Kws + 1 := by
    have hgd : p.1.1.b.gates = s.b.gates ++ [g] := p.2.2.1
    have hidx : p.1.2 = s.b.gates.length := p.2.2.2.2
    rw [hidx]
    have hdep := pcPushGate_allDepth s g hg hK (by
      cases isMul <;> exact Nat.succ_le_succ (max_le hd1 hd2))
    simpa [p, PCState.pushGate] using hdep
  ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2,
    by rw [p.2.2.2.2, p.2.2.1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
    by rw [p.2.2.2.2, p.2.2.1]; simp, hd.1, hd.2⟩

private theorem pcBinRes_g {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s : PCState R n hyps} {isMul : Bool} {a b Kall Kws : Nat} (q : PCBinRes s isMul a b Kall Kws) :
    q.s.b.gates.length = s.b.gates.length + 1 := by
  rw [q.gates_eq, List.length_append, List.length_singleton]

private theorem pcBinRes_l {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s : PCState R n hyps} {isMul : Bool} {a b Kall Kws : Nat} (q : PCBinRes s isMul a b Kall Kws) :
    q.s.lines.length = s.lines.length :=
  congrArg List.length q.lines_eq

private theorem ht_wireDepth_pref_lt {R : Type} {V : Nat} {b₁ b₂ b₃ : AlgBuilder R V}
    (hp₁ : b₁.IsPrefix b₂) (hp₂ : b₂.IsPrefix b₃) {w K : Nat}
    (hw : w < b₁.gates.length) (hd : b₂.wireDepth w ≤ K) :
    w < b₃.gates.length ∧ b₃.wireDepth w ≤ K :=
  ⟨Nat.lt_of_lt_of_le hw (hp₁.trans hp₂).length_le,
   by rw [wireDepth_eq_of_isPrefix hp₂ (Nat.lt_of_lt_of_le hw hp₁.length_le)]; exact hd⟩

private theorem pcZeroLt {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) : 0 < s.b.gates.length :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) s.seeded.length_le

/-- Push `congrAdd` or `congrMul` on existing `htBinGate isMul` wires (`0` gates, `1` line). -/
def pcCongrBinWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {i j lhs rhs a₁ b₁ a₂ b₂ : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul a₁ b₁))
    (hgr : s.b.gates[rhs]? = some (htBinGate isMul a₂ b₂))
    (h1 : s.HasEq i a₁ a₂) (h2 : s.HasEq j b₁ b₂) : PCRes s lhs rhs 0 1 :=
  match isMul with
  | false => pcCongrAddWires s hll hrl hgl hgr h1 h2
  | true => pcCongrMulWires s hll hrl hgl hgr h1 h2

private theorem pcCongrBinWires_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {i j lhs rhs a₁ b₁ a₂ b₂ : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul a₁ b₁))
    (hgr : s.b.gates[rhs]? = some (htBinGate isMul a₂ b₂))
    (h1 : s.HasEq i a₁ a₂) (h2 : s.HasEq j b₁ b₂) :
    (pcCongrBinWires isMul s hll hrl hgl hgr h1 h2).s.b = s.b := by
  cases isMul <;> rfl

/-- Push `addComm` or `mulComm` on existing `htBinGate isMul` wires (`0` gates, `1` line). -/
def pcCommBinWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs rhs a b : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul a b))
    (hgr : s.b.gates[rhs]? = some (htBinGate isMul b a)) : PCRes s lhs rhs 0 1 :=
  match isMul with
  | false => pcAddCommWires s hll hrl hgl hgr
  | true => pcMulCommWires s hll hrl hgl hgr

private theorem pcCommBinWires_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs rhs a b : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul a b))
    (hgr : s.b.gates[rhs]? = some (htBinGate isMul b a)) :
    (pcCommBinWires isMul s hll hrl hgl hgr).s.b = s.b := by
  cases isMul <;> rfl

private theorem pcCongrMulWires_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {i j lhs rhs a₁ b₁ a₂ b₂ : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.mul a₁ b₁))
    (hgr : s.b.gates[rhs]? = some (.mul a₂ b₂))
    (h1 : s.HasEq i a₁ a₂) (h2 : s.HasEq j b₁ b₂) :
    (pcCongrMulWires s hll hrl hgl hgr h1 h2).s.b = s.b := rfl

private theorem pcMulCommWires_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs rhs a b : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.mul a b))
    (hgr : s.b.gates[rhs]? = some (.mul b a)) :
    (pcMulCommWires s hll hrl hgl hgr).s.b = s.b := rfl

/-- Push `zeroAdd` or `oneMul` on existing unit binary wire (`0` gates, `1` line). -/
def pcLeftUnitWire {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs b : Nat}
    (hll : lhs < s.b.gates.length) (hb : b < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul (if isMul then 1 else 0) b)) :
    PCRes s lhs b 0 1 :=
  match isMul with
  | false => pcZeroAddWire s hll hb hgl (pcSeeded_const s.seeded).1
  | true => pcOneMulWire s hll hb hgl (pcSeeded_const s.seeded).2.1

private theorem pcLeftUnitWire_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs b : Nat}
    (hll : lhs < s.b.gates.length) (hb : b < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul (if isMul then 1 else 0) b)) :
    (pcLeftUnitWire isMul s hll hb hgl).s.b = s.b := by
  cases isMul <;> rfl

/-- Push `addAssoc` or `mulAssoc` on already-constructed nested binary wires (`0` gates, `1` line). -/
def pcAssocBinWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs ab x y z yz rhs : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (htBinGate isMul ab z))
    (hab : s.b.gates[ab]? = some (htBinGate isMul x y))
    (hrhs : s.b.gates[rhs]? = some (htBinGate isMul x yz))
    (hyz : s.b.gates[yz]? = some (htBinGate isMul y z)) : PCRes s lhs rhs 0 1 :=
  match isMul with
  | false => s.pushLine { rule := .addAssoc, lhs := lhs, rhs := rhs }
      ⟨hll, hrl, ab, x, y, z, yz, hlhs, hab, hrhs, hyz⟩
  | true => s.pushLine { rule := .mulAssoc, lhs := lhs, rhs := rhs }
      ⟨hll, hrl, ab, x, y, z, yz, hlhs, hab, hrhs, hyz⟩

private theorem pcAssocBinWires_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs ab x y z yz rhs : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (htBinGate isMul ab z))
    (hab : s.b.gates[ab]? = some (htBinGate isMul x y))
    (hrhs : s.b.gates[rhs]? = some (htBinGate isMul x yz))
    (hyz : s.b.gates[yz]? = some (htBinGate isMul y z)) :
    (pcAssocBinWires isMul s hll hrl hlhs hab hrhs hyz).s.b = s.b := by
  cases isMul <;> rfl

/-- Push `leftDistrib` on existing multiplication and addition wires (`0` gates, `1` line). -/
def pcLeftDistribWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs rhs x yz y z xy xz : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (.mul x yz))
    (hyz : s.b.gates[yz]? = some (.add y z))
    (hrhs : s.b.gates[rhs]? = some (.add xy xz))
    (hxy : s.b.gates[xy]? = some (.mul x y))
    (hxz : s.b.gates[xz]? = some (.mul x z)) : PCRes s lhs rhs 0 1 :=
  s.pushLine { rule := .leftDistrib, lhs := lhs, rhs := rhs }
    ⟨hll, hrl, x, yz, y, z, xy, xz, hlhs, hyz, hrhs, hxy, hxz⟩

/-- Push `constAdd` or `constMul` when `lhs` combines constant wires `u, v` (`0` gates, `1` line). -/
def pcConstBinWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs rhs u v : Nat} {cx cy : R}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (htBinGate isMul u v))
    (hu : s.b.gates[u]? = some (.const cx)) (hv : s.b.gates[v]? = some (.const cy))
    (hrhs : s.b.gates[rhs]? = some (.const (if isMul then cx * cy else cx + cy))) :
    PCRes s lhs rhs 0 1 :=
  match isMul with
  | false => s.pushLine { rule := .constAdd, lhs := lhs, rhs := rhs }
      ⟨hll, hrl, u, v, cx, cy, hlhs, hu, hv, hrhs⟩
  | true => s.pushLine { rule := .constMul, lhs := lhs, rhs := rhs }
      ⟨hll, hrl, u, v, cx, cy, hlhs, hu, hv, hrhs⟩

private theorem pcSymmM_b_eq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₀ : PCState R n hyps} {w₁ w₂ G L : Nat} (r : PCRes s₀ w₁ w₂ G L) :
    (pcSymmM r).s.b = r.s.b := rfl

/-- Unified `congrAdd`/`congrMul` combinator in `PCBnd` (`G₁ + G₂` gates, `L₁ + L₂ + 1` lines,
no extra depth beyond `max K₁ K₂`). -/
def pcCongrBinBnd {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) {s₀ : PCState R n hyps} {lhs rhs a₁ b₁ a₂ b₂ G₁ G₂ L₁ L₂ K₁ K₂ : Nat}
    (hll : lhs < s₀.b.gates.length) (hrl : rhs < s₀.b.gates.length)
    (hgl : s₀.b.gates[lhs]? = some (htBinGate isMul a₁ b₁))
    (hgr : s₀.b.gates[rhs]? = some (htBinGate isMul a₂ b₂))
    (r1 : PCBnd s₀ a₁ a₂ G₁ L₁ K₁)
    (f2 : ∀ s₁ : PCState R n hyps, s₀.IsPrefix s₁ → AllWireDepthBounded s₁.b K₁ →
      PCBnd s₁ b₁ b₂ G₂ L₂ K₂) :
    PCBnd s₀ lhs rhs (G₁ + G₂) (L₁ + L₂ + 1) K₂ :=
  let r2 := f2 r1.res.s r1.res.pref r1.allDepth
  let hp12 := r1.res.pref.trans r2.res.pref
  let r3 := pcCongrBinWires isMul r2.res.s (PCState.pref_lt hp12 hll) (PCState.pref_lt hp12 hrl)
    (PCState.pref_gate hp12 hgl) (PCState.pref_gate hp12 hgr)
    (r1.res.hasEq.mono r2.res.pref) r2.res.hasEq
  ⟨⟨r3.s, r3.idx, hp12.trans r3.pref,
    by have g1 := r1.res.gates_le; have g2 := r2.res.gates_le; have g3 := r3.gates_le; omega,
    by have l1 := r1.res.lines_le; have l2 := r2.res.lines_le; have l3 := r3.lines_le; omega,
    r3.w1_lt, r3.w2_lt, r3.hasEq⟩,
    by rw [show r3.s.b = r2.res.s.b from pcCongrBinWires_b_eq _ _ _ _ _ _ _ _]; exact r2.allDepth⟩

/-- Unified left-identity elimination (`a = u → a ⊕ b = b`, `1` gate, `4` lines,
depth `≤ max Kall (Kw + 1)`). -/
def pcLeftUnitEq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs a b idx : Nat}
    (hll : lhs < s.b.gates.length) (hb : b < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul a b))
    (ha : s.HasEq idx a (if isMul then 1 else 0))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdb : s.b.wireDepth b ≤ Kw) :
    PCBnd s lhs b 1 4 (max Kall (Kw + 1)) :=
  have hs3 : 3 ≤ s.b.gates.length := s.seeded.length_le
  let hu : s.b.wireDepth (if isMul then 1 else 0) ≤ Kw := by
    have h0 : s.b.wireDepth (if isMul then 1 else 0) = 0 := by
      cases isMul <;> simp [(pcSeeded_base_depth s.seeded).1, (pcSeeded_base_depth s.seeded).2.1]
    rw [h0]; exact Nat.zero_le _
  let p := pcEmitBinBnd isMul s (by cases isMul <;> simp <;> omega) hb hK hu hdb
  let s1 := p.s; have hp := p.pref; let hgl1 := PCState.pref_gate hp hgl
  let hl1 := PCState.pref_lt hp hll; let hb1 := PCState.pref_lt hp hb
  let r1 := pcRefl s1 b hb1
  let r2 := pcCongrBinWires isMul r1.s (PCState.pref_lt r1.pref hl1) (PCState.pref_lt r1.pref p.w_lt)
    (PCState.pref_gate r1.pref hgl1) (PCState.pref_gate r1.pref p.gate_w) (ha.mono (hp.trans r1.pref)) r1.hasEq
  let r3 := pcLeftUnitWire isMul r2.s (PCState.pref_lt r2.pref (PCState.pref_lt r1.pref p.w_lt))
    (PCState.pref_lt r2.pref (PCState.pref_lt r1.pref hb1)) (PCState.pref_gate (r1.pref.trans r2.pref) p.gate_w)
  let r4 := pcTrans r3.s (PCState.pref_lt r3.pref (PCState.pref_lt r2.pref (PCState.pref_lt r1.pref hl1)))
    (PCState.pref_lt r3.pref (PCState.pref_lt r2.pref (PCState.pref_lt r1.pref hb1))) (r2.hasEq.mono r3.pref) r3.hasEq
  have hb_eq : r4.s.b = p.s.b := by change r3.s.b = p.s.b; rw [pcLeftUnitWire_b_eq, pcCongrBinWires_b_eq]; rfl
  ⟨⟨r4.s, r4.idx, hp.trans (r1.pref.trans (r2.pref.trans (r3.pref.trans r4.pref))),
    by have := pcBinRes_g p; have g1 := r1.gates_le; dsimp only [s1] at g1
       have := r2.gates_le; have := r3.gates_le; have := r4.gates_le
       change r4.s.b.gates.length ≤ s.b.gates.length + 1; omega,
    by have := pcBinRes_l p; have l2 := r1.lines_le; dsimp only [s1] at l2
       have := r2.lines_le; have := r3.lines_le; have := r4.lines_le
       change r4.s.lines.length ≤ s.lines.length + 4; omega,
    r4.w1_lt, r4.w2_lt, r4.hasEq⟩, hb_eq ▸ p.allDepth⟩

/-- Unified right-identity elimination (`b = u → a ⊕ b = a`, `2` gates, `6` lines,
depth `≤ max Kall (Kw + 1)`). -/
def pcRightUnitEq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs a b idx : Nat}
    (hll : lhs < s.b.gates.length) (ha : a < s.b.gates.length) (hb : b < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (htBinGate isMul a b))
    (hbEq : s.HasEq idx b (if isMul then 1 else 0))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hda : s.b.wireDepth a ≤ Kw) (hdb : s.b.wireDepth b ≤ Kw) :
    PCBnd s lhs a 2 6 (max Kall (Kw + 1)) :=
  let pba := pcEmitBinBnd isMul s hb ha hK hdb hda
  let s1 := pba.s; have hp := pba.pref; let hgl1 := PCState.pref_gate hp hgl
  let hl1 := PCState.pref_lt hp hll; let ha1 := PCState.pref_lt hp ha
  let r1 := pcCommBinWires isMul s1 hl1 pba.w_lt hgl1 pba.gate_w
  have hr1b : r1.s.b = s1.b := pcCommBinWires_b_eq _ _ _ _ _ _
  have hda1 : r1.s.b.wireDepth a ≤ Kw := by rw [hr1b, wireDepth_eq_of_isPrefix hp.1 ha]; exact hda
  let r2 := pcLeftUnitEq isMul r1.s (PCState.pref_lt r1.pref pba.w_lt) (PCState.pref_lt r1.pref ha1)
    (PCState.pref_gate r1.pref pba.gate_w) (hbEq.mono (hp.trans r1.pref)) (hr1b ▸ pba.allDepth) hda1
  let r3 := pcTrans r2.res.s (PCState.pref_lt r2.res.pref (PCState.pref_lt r1.pref hl1))
    (PCState.pref_lt r2.res.pref (PCState.pref_lt r1.pref ha1)) (r1.hasEq.mono r2.res.pref) r2.res.hasEq
  ⟨⟨r3.s, r3.idx, hp.trans (r1.pref.trans (r2.res.pref.trans r3.pref)),
    by have := pcBinRes_g pba; have g1 := r1.gates_le; dsimp only [s1] at g1
       have := r2.res.gates_le; have := r3.gates_le; change r3.s.b.gates.length ≤ s.b.gates.length + 2; omega,
    by have := pcBinRes_l pba; have l2 := r1.lines_le; dsimp only [s1] at l2
       have := r2.res.lines_le; have := r3.lines_le; change r3.s.lines.length ≤ s.lines.length + 6; omega,
    r3.w1_lt, r3.w2_lt, r3.hasEq⟩, hk_weaken (max Kall (Kw + 1)) (by omega) r2.allDepth⟩

/-- Result of emitting `(-1)*w` and `w + (-1)*w`, witnessing both wires and `w + (-1)*w = 0`. -/
structure PCAddNegRes {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (w Kall Kw : Nat) : Type where
  nz : Nat
  sumW : Nat
  bnd : PCBnd s₀ sumW 0 2 1 (max Kall (Kw + 2))
  nz_lt : nz < bnd.res.s.b.gates.length
  nz_gate : bnd.res.s.b.gates[nz]? = some (.mul 2 w)
  sum_gate : bnd.res.s.b.gates[sumW]? = some (.add w nz)
  nz_depth : bnd.res.s.b.wireDepth nz ≤ Kw + 1
  sum_depth : bnd.res.s.b.wireDepth sumW ≤ Kw + 2

/-- Emit `nz = (-1) * w` and `sumW = w + nz` proving `sumW = 0` (`2` gates, `1` line, depth `+ 2`). -/
def pcEmitAddNegPair {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdw : s.b.wireDepth w ≤ Kw) :
    PCAddNegRes s w Kall Kw :=
  have hs3 : 3 ≤ s.b.gates.length := s.seeded.length_le
  have hd2 : s.b.wireDepth 2 ≤ Kw := by rw [(pcSeeded_base_depth s.seeded).2.2]; exact Nat.zero_le _
  let m := pcEmitBinBnd true s (by omega) hw hK hd2 hdw; let s1 := m.s
  have hw1 : w < s1.b.gates.length := PCState.pref_lt m.pref hw
  have hdw1 : s1.b.wireDepth w ≤ Kw := by rwa [wireDepth_eq_of_isPrefix m.pref.1 hw]
  let a := pcEmitBinBnd false s1 hw1 m.w_lt m.allDepth (Nat.le_trans hdw1 (Nat.le_succ _)) m.w_depth
  let s2 := a.s
  have hmax : max (max Kall (Kw + 1)) (Kw + 1 + 1) = max Kall (Kw + 2) := by omega
  have hgm : s2.b.gates[m.w]? = some (.mul 2 w) := PCState.pref_gate a.pref m.gate_w
  have h0_lt : 0 < s2.b.gates.length := pcZeroLt s2
  let r := s2.pushLine { rule := .addNeg, lhs := a.w, rhs := 0 }
    ⟨a.w_lt, h0_lt, w, m.w, 2, a.gate_w, hgm, (pcSeeded_const s2.seeded).2.2, (pcSeeded_const s2.seeded).1⟩
  have hd_nz_r : r.s.b.wireDepth m.w ≤ Kw + 1 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (a.pref.trans r.pref).1 m.w_lt m.w_depth).2
  have hd_sum_r : r.s.b.wireDepth a.w ≤ Kw + 2 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) r.pref.1 a.w_lt (Nat.le_trans a.w_depth (by omega))).2
  ⟨m.w, a.w, ⟨⟨r.s, r.idx, m.pref.trans (a.pref.trans r.pref),
    by have := pcBinRes_g m; have := pcBinRes_g a; dsimp only [s1] at *
       have := r.gates_le; dsimp only [s2] at *; change r.s.b.gates.length ≤ s.b.gates.length + 2; omega,
    by have := pcBinRes_l m; have := pcBinRes_l a; dsimp only [s1] at *
       have := r.lines_le; dsimp only [s2] at *; change r.s.lines.length ≤ s.lines.length + 1; omega,
    r.w1_lt, r.w2_lt, r.hasEq⟩, hmax ▸ a.allDepth⟩,
    PCState.pref_lt r.pref (PCState.pref_lt a.pref m.w_lt), PCState.pref_gate r.pref hgm,
    PCState.pref_gate r.pref a.gate_w, hd_nz_r, hd_sum_r⟩

private theorem ht_evalGateDepths_append {R : Type} {V : Nat}
    (ds : List Nat) (gs₁ gs₂ : List (AlgGate R V)) :
    evalGateDepths ds (gs₁ ++ gs₂) = evalGateDepths (evalGateDepths ds gs₁) gs₂ := by
  induction gs₁ generalizing ds with
  | nil => rfl
  | cons g gs₁ ih => exact ih (ds ++ [evalGateDepth ds g])

private theorem ht_evalGateDepths_len {R : Type} {V : Nat}
    (ds : List Nat) (gs : List (AlgGate R V)) :
    (evalGateDepths ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih => rw [evalGateDepths, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem ht_evalGateDepths_prefix_getD {R : Type} {V : Nat}
    (ds : List Nat) (gs : List (AlgGate R V)) (i : Nat) (hi : i < ds.length) :
    (evalGateDepths ds gs).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (ds ++ [evalGateDepth ds g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [evalGateDepths, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem ht_algGatesValid_getElem?_bin {R : Type} {V : Nat} (isMul : Bool)
    (idx : Nat) (gs : List (AlgGate R V)) {k a b₀ : Nat}
    (hwf : algGatesValid idx gs = true) (hg : gs[k]? = some (htBinGate isMul a b₀)) :
    a < idx + k ∧ b₀ < idx + k := by
  induction gs generalizing idx k with
  | nil => simp at hg
  | cons g gs ih =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          simp only [algGatesValid, Bool.and_eq_true] at hwf
          have hv := hwf.1
          rw [hg] at hv
          cases isMul <;> simp [htBinGate, AlgGate.valid] at hv <;> omega
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hg
          simp only [algGatesValid, Bool.and_eq_true] at hwf
          have hsub := ih (idx + 1) hwf.2 hg
          omega

/-- Exact syntactic depth of a binary gate `htBinGate isMul a b₀` at wire `w` in a well-formed DAG. -/
theorem wireDepth_of_getElem?_bin {R : Type} {V : Nat} (isMul : Bool)
    (b : AlgBuilder R V) (hwf : algGatesValid 0 b.gates = true)
    {w a b₀ : Nat} (hg : b.gates[w]? = some (htBinGate isMul a b₀)) :
    b.wireDepth w = max (b.wireDepth a) (b.wireDepth b₀) + 1 := by
  have hw : w < b.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hg; cases hg
  have hab := ht_algGatesValid_getElem?_bin isMul 0 b.gates hwf hg
  rw [Nat.zero_add] at hab
  let g : AlgGate R V := htBinGate isMul a b₀
  have hget_w : b.gates[w]'hw = g := Option.some.inj (by rwa [← List.getElem?_eq_getElem hw])
  have hdrop : b.gates.drop w = g :: b.gates.drop (w + 1) := by
    rw [← hget_w]; exact List.drop_eq_getElem_cons hw
  have hsplit : b.gates = b.gates.take w ++ (g :: b.gates.drop (w + 1)) := by
    rw [← hdrop, List.take_append_drop]
  let bPref : AlgBuilder R V := { gates := b.gates.take w }
  have hpPref : bPref.IsPrefix b := ⟨g :: b.gates.drop (w + 1), hsplit⟩
  have hlenPref : bPref.gates.length = w := List.length_take_of_le hw.le
  have hda : bPref.wireDepth a = b.wireDepth a :=
    (wireDepth_eq_of_isPrefix hpPref (hlenPref.symm ▸ hab.1)).symm
  have hdb : bPref.wireDepth b₀ = b.wireDepth b₀ :=
    (wireDepth_eq_of_isPrefix hpPref (hlenPref.symm ▸ hab.2)).symm
  have hw_eq : b.wireDepth w = evalGateDepth (evalGateDepths [] bPref.gates) g := by
    unfold AlgBuilder.wireDepth
    rw [hsplit, ht_evalGateDepths_append, evalGateDepths]
    change (evalGateDepths (evalGateDepths [] bPref.gates ++ [evalGateDepth (evalGateDepths [] bPref.gates) g])
      (b.gates.drop (w + 1))).getD w 0 = evalGateDepth (evalGateDepths [] bPref.gates) g
    have hl0 : (evalGateDepths [] bPref.gates).length = w := by
      rw [ht_evalGateDepths_len, List.length_nil, Nat.zero_add, hlenPref]
    have hlt_app : w < (evalGateDepths [] bPref.gates ++ [evalGateDepth (evalGateDepths [] bPref.gates) g]).length := by
      rw [List.length_append, List.length_singleton, hl0]; omega
    rw [ht_evalGateDepths_prefix_getD _ _ w hlt_app, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq hl0), hl0, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  rw [hw_eq, ← hda, ← hdb]
  cases isMul <;> rfl

/-- Result of emitting a unit expression (`u ⊕ w` or `w ⊕ u`) equal to `w`. -/
structure PCUnitOut {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (isMul : Bool) (u w G L Kall Kw : Nat) (left : Bool) : Type where
  lhs : Nat
  bnd : PCBnd s₀ lhs w G L (max Kall (Kw + 1))
  lhs_lt : lhs < bnd.res.s.b.gates.length
  lhs_gate : bnd.res.s.b.gates[lhs]? =
    some (if left then htBinGate isMul u w else htBinGate isMul w u)
  lhs_depth : bnd.res.s.b.wireDepth lhs ≤ Kw + 1

/-- Emit `u ⊕ w` (`0 + w` or `1 * w`) and prove `u ⊕ w = w` (`1` gate, `1` line, depth `max Kall (Kw + 1)`). -/
def pcLeftUnitEmit {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdw : s.b.wireDepth w ≤ Kw) :
    PCUnitOut s isMul (if isMul then 1 else 0) w 1 1 Kall Kw true :=
  have hs3 : 3 ≤ s.b.gates.length := s.seeded.length_le
  have hdu : s.b.wireDepth (if isMul then 1 else 0) ≤ Kw := by
    have h0 : s.b.wireDepth (if isMul then 1 else 0) = 0 := by
      cases isMul <;> simp [(pcSeeded_base_depth s.seeded).1, (pcSeeded_base_depth s.seeded).2.1]
    rw [h0]; exact Nat.zero_le _
  let q := pcEmitBinBnd isMul s (by cases isMul <;> simp <;> omega) hw hK hdu hdw
  let r := pcLeftUnitWire isMul q.s q.w_lt (PCState.pref_lt q.pref hw) q.gate_w
  have hrb : r.s.b = q.s.b := pcLeftUnitWire_b_eq _ _ _ _ _
  ⟨q.w, ⟨⟨r.s, r.idx, q.pref.trans r.pref,
    by have := pcBinRes_g q; have := r.gates_le; change r.s.b.gates.length ≤ s.b.gates.length + 1; omega,
    by have := pcBinRes_l q; have := r.lines_le; change r.s.lines.length ≤ s.lines.length + 1; omega,
    r.w1_lt, r.w2_lt, r.hasEq⟩, hrb ▸ q.allDepth⟩,
    PCState.pref_lt r.pref q.w_lt, PCState.pref_gate r.pref q.gate_w,
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) r.pref.1 q.w_lt q.w_depth).2⟩

/-- Emit `w ⊕ u` (`w + 0` or `w * 1`) and prove `w ⊕ u = w` (`2` gates, `3` lines, depth `max Kall (Kw + 1)`). -/
def pcRightUnitEmit {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdw : s.b.wireDepth w ≤ Kw) :
    PCUnitOut s isMul (if isMul then 1 else 0) w 2 3 Kall Kw false :=
  have hs3 : 3 ≤ s.b.gates.length := s.seeded.length_le
  have hdu : s.b.wireDepth (if isMul then 1 else 0) ≤ Kw := by
    have h0 : s.b.wireDepth (if isMul then 1 else 0) = 0 := by
      cases isMul <;> simp [(pcSeeded_base_depth s.seeded).1, (pcSeeded_base_depth s.seeded).2.1]
    rw [h0]; exact Nat.zero_le _
  let q := pcEmitBinBnd isMul s hw (by cases isMul <;> simp <;> omega) hK hdw hdu
  let lu := pcLeftUnitEmit isMul q.s w (PCState.pref_lt q.pref hw) (Kw := Kw) q.allDepth
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) q.pref.1 hw hdw).2
  let r1 := pcCommBinWires isMul lu.bnd.res.s (PCState.pref_lt lu.bnd.res.pref q.w_lt) lu.lhs_lt
    (PCState.pref_gate lu.bnd.res.pref q.gate_w) lu.lhs_gate
  let r2 := pcTrans r1.s (PCState.pref_lt r1.pref (PCState.pref_lt lu.bnd.res.pref q.w_lt))
    (PCState.pref_lt r1.pref lu.bnd.res.w2_lt) r1.hasEq (lu.bnd.res.hasEq.mono r1.pref)
  have hr2b : r2.s.b = lu.bnd.res.s.b := pcCommBinWires_b_eq _ _ _ _ _ _
  let hfin := lu.bnd.res.pref.trans (r1.pref.trans r2.pref)
  ⟨q.w, ⟨⟨r2.s, r2.idx, q.pref.trans hfin,
    by have := pcBinRes_g q; have := lu.bnd.res.gates_le; have := r1.gates_le; have := r2.gates_le
       change r2.s.b.gates.length ≤ s.b.gates.length + 2; omega,
    by have := pcBinRes_l q; have := lu.bnd.res.lines_le; have := r1.lines_le; have := r2.lines_le
       change r2.s.lines.length ≤ s.lines.length + 3; omega,
    r2.w1_lt, r2.w2_lt, r2.hasEq⟩, hr2b ▸ hk_weaken (max Kall (Kw + 1)) (by omega) lu.bnd.allDepth⟩,
    PCState.pref_lt hfin q.w_lt, PCState.pref_gate hfin q.gate_w,
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hfin.1 q.w_lt q.w_depth).2⟩

/-- Result of emitting a reassociated expression `x ⊕ (y ⊕ z)` or `(x ⊕ y) ⊕ z`. -/
structure PCAssocOut {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (isMul : Bool) (lhs x y z G L Kall Kw : Nat) (toRight : Bool) : Type where
  rhs : Nat
  mid : Nat
  bnd : PCBnd s₀ lhs rhs G L (max Kall (Kw + 2))
  rhs_lt : rhs < bnd.res.s.b.gates.length
  mid_lt : mid < bnd.res.s.b.gates.length
  rhs_gate : bnd.res.s.b.gates[rhs]? = some (if toRight then htBinGate isMul x mid else htBinGate isMul mid z)
  mid_gate : bnd.res.s.b.gates[mid]? = some (if toRight then htBinGate isMul y z else htBinGate isMul x y)
  rhs_depth : bnd.res.s.b.wireDepth rhs ≤ Kw + 2

/-- Reassociate right: from `lhs = (a ⊕ b) ⊕ c`, emit `b ⊕ c` and `rhs = a ⊕ (b ⊕ c)`,
proving `lhs = rhs` (`2` gates, `1` line, depth `max Kall (Kw + 2)`). -/
def pcAssocEmitR {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs ab a b c : Nat}
    (hll : lhs < s.b.gates.length) (ha : a < s.b.gates.length)
    (hb : b < s.b.gates.length) (hc : c < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (htBinGate isMul ab c)) (hab : s.b.gates[ab]? = some (htBinGate isMul a b))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hda : s.b.wireDepth a ≤ Kw) (hdb : s.b.wireDepth b ≤ Kw) (hdc : s.b.wireDepth c ≤ Kw) :
    PCAssocOut s isMul lhs a b c 2 1 Kall Kw true :=
  let q1 := pcEmitBinBnd isMul s hb hc hK hdb hdc
  have ha1 : a < q1.s.b.gates.length := PCState.pref_lt q1.pref ha
  have hda1 : q1.s.b.wireDepth a ≤ Kw + 1 := by
    rw [wireDepth_eq_of_isPrefix q1.pref.1 ha]; exact Nat.le_trans hda (Nat.le_succ _)
  let q2 := pcEmitBinBnd isMul q1.s ha1 q1.w_lt q1.allDepth hda1 q1.w_depth; let hp12 := q1.pref.trans q2.pref
  let r := pcAssocBinWires isMul q2.s (PCState.pref_lt hp12 hll) q2.w_lt
    (PCState.pref_gate hp12 hlhs) (PCState.pref_gate hp12 hab) q2.gate_w (PCState.pref_gate q2.pref q1.gate_w)
  have hmax : max (max Kall (Kw + 1)) (Kw + 1 + 1) = max Kall (Kw + 2) := by omega
  have hrb : r.s.b = q2.s.b := pcAssocBinWires_b_eq _ _ _ _ _ _ _ _
  ⟨q2.w, q1.w, ⟨⟨r.s, r.idx, hp12.trans r.pref,
    by have := pcBinRes_g q1; have := pcBinRes_g q2; have := r.gates_le
       change r.s.b.gates.length ≤ s.b.gates.length + 2; omega,
    by have := pcBinRes_l q1; have := pcBinRes_l q2; have := r.lines_le
       change r.s.lines.length ≤ s.lines.length + 1; omega,
    r.w1_lt, r.w2_lt, r.hasEq⟩, hmax ▸ (hrb ▸ q2.allDepth)⟩,
    PCState.pref_lt r.pref q2.w_lt, PCState.pref_lt (q2.pref.trans r.pref) q1.w_lt,
    PCState.pref_gate r.pref q2.gate_w, PCState.pref_gate (q2.pref.trans r.pref) q1.gate_w,
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) r.pref.1 q2.w_lt (Nat.le_trans q2.w_depth (by omega))).2⟩

/-- Reassociate left: from `lhs = a ⊕ (b ⊕ c)`, emit `a ⊕ b` and `rhs = (a ⊕ b) ⊕ c`,
proving `lhs = rhs` (`2` gates, `2` lines, depth `max Kall (Kw + 2)`). -/
def pcAssocEmitL {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (isMul : Bool) (s : PCState R n hyps) {lhs a bc b c : Nat}
    (hll : lhs < s.b.gates.length) (ha : a < s.b.gates.length)
    (hb : b < s.b.gates.length) (hc : c < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (htBinGate isMul a bc)) (hbc : s.b.gates[bc]? = some (htBinGate isMul b c))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hda : s.b.wireDepth a ≤ Kw) (hdb : s.b.wireDepth b ≤ Kw) (hdc : s.b.wireDepth c ≤ Kw) :
    PCAssocOut s isMul lhs a b c 2 2 Kall Kw false :=
  let q1 := pcEmitBinBnd isMul s ha hb hK hda hdb
  have hc1 : c < q1.s.b.gates.length := PCState.pref_lt q1.pref hc
  have hdc1 : q1.s.b.wireDepth c ≤ Kw + 1 := by
    rw [wireDepth_eq_of_isPrefix q1.pref.1 hc]; exact Nat.le_trans hdc (Nat.le_succ _)
  let q2 := pcEmitBinBnd isMul q1.s q1.w_lt hc1 q1.allDepth q1.w_depth hdc1; let hp12 := q1.pref.trans q2.pref
  let r := pcAssocBinWires isMul q2.s q2.w_lt (PCState.pref_lt hp12 hll) q2.gate_w
    (PCState.pref_gate q2.pref q1.gate_w) (PCState.pref_gate hp12 hlhs) (PCState.pref_gate hp12 hbc)
  let rs := pcSymmM r
  have hmax : max (max Kall (Kw + 1)) (Kw + 1 + 1) = max Kall (Kw + 2) := by omega
  have hrb : rs.s.b = q2.s.b := pcAssocBinWires_b_eq _ _ _ _ _ _ _ _
  ⟨q2.w, q1.w, ⟨⟨rs.s, rs.idx, hp12.trans rs.pref,
    by have := pcBinRes_g q1; have := pcBinRes_g q2; have := rs.gates_le
       change rs.s.b.gates.length ≤ s.b.gates.length + 2; omega,
    by have := pcBinRes_l q1; have := pcBinRes_l q2; have := rs.lines_le
       change rs.s.lines.length ≤ s.lines.length + 2; omega,
    rs.w1_lt, rs.w2_lt, rs.hasEq⟩, hmax ▸ (hrb ▸ q2.allDepth)⟩,
    PCState.pref_lt rs.pref q2.w_lt, PCState.pref_lt (q2.pref.trans rs.pref) q1.w_lt,
    PCState.pref_gate rs.pref q2.gate_w, PCState.pref_gate (q2.pref.trans rs.pref) q1.gate_w,
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) rs.pref.1 q2.w_lt (Nat.le_trans q2.w_depth (by omega))).2⟩

/-- Right distributivity on existing wires `lhs = (a + b) * c` and `rhs = (a * c) + (b * c)`
(`4` gates, `7` lines, depth `max Kall (Kw + 2)`). -/
def pcRightDistribWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs ab a b c rhs ac bc : Nat}
    (hll : lhs < s.b.gates.length) (hrl : rhs < s.b.gates.length)
    (hab : ab < s.b.gates.length) (ha : a < s.b.gates.length) (hb : b < s.b.gates.length)
    (hc : c < s.b.gates.length) (hac : ac < s.b.gates.length) (hbc : bc < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (.mul ab c)) (hg_ab : s.b.gates[ab]? = some (.add a b))
    (hrhs : s.b.gates[rhs]? = some (.add ac bc)) (hg_ac : s.b.gates[ac]? = some (.mul a c))
    (hg_bc : s.b.gates[bc]? = some (.mul b c))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hda : s.b.wireDepth a ≤ Kw) (hdb : s.b.wireDepth b ≤ Kw) (hdc : s.b.wireDepth c ≤ Kw) :
    PCBnd s lhs rhs 4 7 (max Kall (Kw + 2)) :=
  have hdab : s.b.wireDepth ab ≤ Kw + 1 := by
    rw [wireDepth_of_getElem?_bin false s.b s.wf hg_ab]; exact Nat.succ_le_succ (max_le hda hdb)
  let qcab := pcEmitBinBnd true s hc hab hK (Kws := Kw + 1) (Nat.le_trans hdc (Nat.le_succ _)) hdab
  let qca := pcEmitBinBnd true qcab.s (PCState.pref_lt qcab.pref hc) (PCState.pref_lt qcab.pref ha)
    qcab.allDepth (Kws := Kw) (by rw [wireDepth_eq_of_isPrefix qcab.pref.1 hc]; exact hdc)
    (by rw [wireDepth_eq_of_isPrefix qcab.pref.1 ha]; exact hda)
  let hp2 := qcab.pref.trans qca.pref
  let qcb := pcEmitBinBnd true qca.s (PCState.pref_lt hp2 hc) (PCState.pref_lt hp2 hb) qca.allDepth (Kws := Kw)
    (by rw [wireDepth_eq_of_isPrefix hp2.1 hc]; exact hdc) (by rw [wireDepth_eq_of_isPrefix hp2.1 hb]; exact hdb)
  let hp3 := hp2.trans qcb.pref
  have hd_ca : qcb.s.b.wireDepth qca.w ≤ Kw + 1 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) qcb.pref.1 qca.w_lt qca.w_depth).2
  let qsum := pcEmitBinBnd false qcb.s (PCState.pref_lt qcb.pref qca.w_lt) qcb.w_lt
    qcb.allDepth (Kws := Kw + 1) hd_ca qcb.w_depth
  let hp4 := hp3.trans qsum.pref; let s4 := qsum.s
  have hk4 : AllWireDepthBounded s4.b (max Kall (Kw + 2)) := hk_weaken (max Kall (Kw + 2)) (by omega) qsum.allDepth
  let r1 : PCBnd s4 lhs qcab.w 0 1 (max Kall (Kw + 2)) :=
    ⟨pcMulCommWires s4 (PCState.pref_lt hp4 hll) (PCState.pref_lt (qca.pref.trans (qcb.pref.trans qsum.pref)) qcab.w_lt)
      (PCState.pref_gate hp4 hlhs) (PCState.pref_gate (qca.pref.trans (qcb.pref.trans qsum.pref)) qcab.gate_w), hk4⟩
  let s5 := r1.res.s; let hp5 := hp4.trans r1.res.pref
  let r2 : PCBnd s5 qcab.w qsum.w 0 1 (max Kall (Kw + 2)) :=
    ⟨pcLeftDistribWires s5
      (PCState.pref_lt (qca.pref.trans (qcb.pref.trans (qsum.pref.trans r1.res.pref))) qcab.w_lt)
      (PCState.pref_lt r1.res.pref qsum.w_lt)
      (PCState.pref_gate (qca.pref.trans (qcb.pref.trans (qsum.pref.trans r1.res.pref))) qcab.gate_w)
      (PCState.pref_gate hp5 hg_ab) (PCState.pref_gate r1.res.pref qsum.gate_w)
      (PCState.pref_gate (qcb.pref.trans (qsum.pref.trans r1.res.pref)) qca.gate_w)
      (PCState.pref_gate (qsum.pref.trans r1.res.pref) qcb.gate_w), r1.allDepth⟩
  let r12 : PCBnd s4 lhs qsum.w 0 3 (max Kall (Kw + 2)) := r1.compose r2
  let s6 := r12.res.s; let hp6 := hp4.trans r12.res.pref
  let r3a : PCBnd s6 qca.w ac 0 1 (max Kall (Kw + 2)) :=
    ⟨pcMulCommWires s6 (PCState.pref_lt (qcb.pref.trans (qsum.pref.trans r12.res.pref)) qca.w_lt)
      (PCState.pref_lt hp6 hac) (PCState.pref_gate (qcb.pref.trans (qsum.pref.trans r12.res.pref)) qca.gate_w)
      (PCState.pref_gate hp6 hg_ac), r12.allDepth⟩
  let r3 : PCBnd s6 qsum.w rhs 0 3 (max Kall (Kw + 2)) :=
    pcCongrBinBnd false (PCState.pref_lt r12.res.pref qsum.w_lt) (PCState.pref_lt hp6 hrl)
      (PCState.pref_gate r12.res.pref qsum.gate_w) (PCState.pref_gate hp6 hrhs) r3a
      (fun s7 hp7 hk7 =>
        ⟨pcMulCommWires s7 (PCState.pref_lt (qsum.pref.trans (r12.res.pref.trans hp7)) qcb.w_lt)
          (PCState.pref_lt (hp6.trans hp7) hbc)
          (PCState.pref_gate (qsum.pref.trans (r12.res.pref.trans hp7)) qcb.gate_w)
          (PCState.pref_gate (hp6.trans hp7) hg_bc), hk7⟩)
  pcbWithSetup hp4 4 0
    (by have := pcBinRes_g qcab; have := pcBinRes_g qca; have := pcBinRes_g qcb; have := pcBinRes_g qsum; omega)
    (by have := pcBinRes_l qcab; have := pcBinRes_l qca; have := pcBinRes_l qcb; have := pcBinRes_l qsum; omega)
    (r12.compose r3)

/-- Result of swapping middle and inner summands `b + (c + d) = c + (b + d)`. -/
structure PCAddSwap3Res {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (lhs b c d Kall Kw : Nat) : Type where
  rhs : Nat
  bd : Nat
  bnd : PCBnd s₀ lhs rhs 6 8 (max Kall (Kw + 2))
  rhs_lt : rhs < bnd.res.s.b.gates.length
  bd_lt : bd < bnd.res.s.b.gates.length
  rhs_gate : bnd.res.s.b.gates[rhs]? = some (.add c bd)
  bd_gate : bnd.res.s.b.gates[bd]? = some (.add b d)
  rhs_depth : bnd.res.s.b.wireDepth rhs ≤ Kw + 2

/-- Swap middle and inner summands `b + (c + d) = c + (b + d)` (`6` gates, `8` lines,
depth `≤ max Kall (Kw + 2)`). -/
def pcAddSwap3 {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs b cd c d : Nat}
    (hll : lhs < s.b.gates.length) (hb : b < s.b.gates.length) (_hcd : cd < s.b.gates.length)
    (hc : c < s.b.gates.length) (hd : d < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (.add b cd)) (hg_cd : s.b.gates[cd]? = some (.add c d))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdb : s.b.wireDepth b ≤ Kw) (hdc : s.b.wireDepth c ≤ Kw) (hdd : s.b.wireDepth d ≤ Kw) :
    PCAddSwap3Res s lhs b c d Kall Kw :=
  let a1 := pcAssocEmitL false s hll hb hc hd hlhs hg_cd hK hdb hdc hdd
  let s1 := a1.bnd.res.s; let hp1 := a1.bnd.res.pref; have hk1 := a1.bnd.allDepth
  have hdc1 : s1.b.wireDepth c ≤ Kw := (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1.1 hc hdc).2
  have hdb1 : s1.b.wireDepth b ≤ Kw := (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1.1 hb hdb).2
  have hdd1 : s1.b.wireDepth d ≤ Kw := (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1.1 hd hdd).2
  let qcb := pcEmitBinBnd false s1 (PCState.pref_lt hp1 hc) (PCState.pref_lt hp1 hb) hk1 hdc1 hdb1
  have hdd_cb : qcb.s.b.wireDepth d ≤ Kw + 1 :=
    (ht_wireDepth_pref_lt hp1.1 qcb.pref.1 hd (Nat.le_trans hdd1 (Nat.le_succ _))).2
  let qcbd := pcEmitBinBnd false qcb.s qcb.w_lt (PCState.pref_lt (hp1.trans qcb.pref) hd)
    qcb.allDepth qcb.w_depth hdd_cb
  let hp2 := qcb.pref.trans qcbd.pref; let hp12 := hp1.trans hp2
  let rc := pcAddCommWires qcbd.s (PCState.pref_lt hp2 a1.mid_lt) (PCState.pref_lt qcbd.pref qcb.w_lt)
    (PCState.pref_gate hp2 a1.mid_gate) (PCState.pref_gate qcbd.pref qcb.gate_w)
  let rd := pcRefl rc.s d (PCState.pref_lt (hp12.trans rc.pref) hd)
  let rcong := pcCongrAddWires rd.s (PCState.pref_lt (hp2.trans (rc.pref.trans rd.pref)) a1.rhs_lt)
    (PCState.pref_lt (rc.pref.trans rd.pref) qcbd.w_lt)
    (PCState.pref_gate (hp2.trans (rc.pref.trans rd.pref)) a1.rhs_gate)
    (PCState.pref_gate (rc.pref.trans rd.pref) qcbd.gate_w) (rc.hasEq.mono rd.pref) rd.hasEq
  let s3 := rcong.s; let hp23 := hp2.trans (rc.pref.trans (rd.pref.trans rcong.pref)); let hp13 := hp1.trans hp23
  have hk3 : AllWireDepthBounded s3.b (max Kall (Kw + 2)) := hk_weaken (max Kall (Kw + 2)) (by omega) qcbd.allDepth
  have hdc3 : s3.b.wireDepth c ≤ Kw := (ht_wireDepth_pref_lt hp1.1 hp23.1 hc hdc1).2
  have hdb3 : s3.b.wireDepth b ≤ Kw := (ht_wireDepth_pref_lt hp1.1 hp23.1 hb hdb1).2
  have hdd3 : s3.b.wireDepth d ≤ Kw := (ht_wireDepth_pref_lt hp1.1 hp23.1 hd hdd1).2
  let rmid : PCBnd s1 a1.rhs qcbd.w 2 3 (max Kall (Kw + 2)) :=
    ⟨⟨s3, rcong.idx, hp23,
      by have g1 := pcBinRes_g qcb; have g2 := pcBinRes_g qcbd; have := rc.gates_le; have := rd.gates_le
         have := rcong.gates_le; dsimp only [s1] at g1
         change rcong.s.b.gates.length ≤ a1.bnd.res.s.b.gates.length + 2; omega,
      by have l1 := pcBinRes_l qcb; have l2 := pcBinRes_l qcbd; have := rc.lines_le; have := rd.lines_le
         have := rcong.lines_le; dsimp only [s1] at l1; change rcong.s.lines.length ≤ a1.bnd.res.s.lines.length + 3
         omega,
      rcong.w1_lt, rcong.w2_lt, rcong.hasEq⟩, hk3⟩
  let a2 := pcAssocEmitR false s3 (PCState.pref_lt (rc.pref.trans (rd.pref.trans rcong.pref)) qcbd.w_lt)
    (PCState.pref_lt hp13 hc) (PCState.pref_lt hp13 hb) (PCState.pref_lt hp13 hd)
    (PCState.pref_gate (rc.pref.trans (rd.pref.trans rcong.pref)) qcbd.gate_w)
    (PCState.pref_gate (qcbd.pref.trans (rc.pref.trans (rd.pref.trans rcong.pref))) qcb.gate_w)
    hk3 hdc3 hdb3 hdd3
  let ha2_w := a2.bnd.weaken (Nat.le_refl 2) (Nat.le_refl 1) (K₂ := max Kall (Kw + 2)) (by omega)
  ⟨a2.rhs, a2.mid, a1.bnd.compose (rmid.compose ha2_w), a2.rhs_lt, a2.mid_lt, a2.rhs_gate, a2.mid_gate, a2.rhs_depth⟩

private def pcAddFourSwapChain {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (sf : PCState R n hyps) {lhs rhs a b c d bd ac sw_rhs sw_bd a1_rhs a1_mid qcbd qacbd idx_a1 idx_sw K : Nat}
    (hll : lhs < sf.b.gates.length) (hrl : rhs < sf.b.gates.length)
    (ha : a < sf.b.gates.length) (hc : c < sf.b.gates.length) (hbd : bd < sf.b.gates.length)
    (hsw_rhs : sw_rhs < sf.b.gates.length) (hsw_bd : sw_bd < sf.b.gates.length)
    (ha1_rhs : a1_rhs < sf.b.gates.length) (ha1_mid : a1_mid < sf.b.gates.length)
    (hqcbd : qcbd < sf.b.gates.length) (hqacbd : qacbd < sf.b.gates.length)
    (hgrhs : sf.b.gates[rhs]? = some (.add ac bd)) (hg_ac : sf.b.gates[ac]? = some (.add a c))
    (hg_bd : sf.b.gates[bd]? = some (.add b d)) (hg_sw_rhs : sf.b.gates[sw_rhs]? = some (.add c sw_bd))
    (hg_sw_bd : sf.b.gates[sw_bd]? = some (.add b d))
    (hg_a1_rhs : sf.b.gates[a1_rhs]? = some (.add a a1_mid))
    (hg_qcbd : sf.b.gates[qcbd]? = some (.add c bd)) (hg_qacbd : sf.b.gates[qacbd]? = some (.add a qcbd))
    (heq_a1 : sf.HasEq idx_a1 lhs a1_rhs) (heq_sw : sf.HasEq idx_sw a1_mid sw_rhs)
    (hk : AllWireDepthBounded sf.b K) : PCBnd sf lhs rhs 0 10 K :=
  let r_bd := pcSameGate sf hsw_bd hbd (by rw [hg_sw_bd, hg_bd])
  let r_c := pcRefl r_bd.s c (PCState.pref_lt r_bd.pref hc)
  let r_cbd := pcCongrAddWires r_c.s (PCState.pref_lt (r_bd.pref.trans r_c.pref) hsw_rhs)
    (PCState.pref_lt (r_bd.pref.trans r_c.pref) hqcbd) (PCState.pref_gate (r_bd.pref.trans r_c.pref) hg_sw_rhs)
    (PCState.pref_gate (r_bd.pref.trans r_c.pref) hg_qcbd) r_c.hasEq (r_bd.hasEq.mono r_c.pref)
  let h1 := r_bd.pref.trans (r_c.pref.trans r_cbd.pref)
  let r_mid := pcTrans r_cbd.s (PCState.pref_lt h1 ha1_mid) (PCState.pref_lt h1 hqcbd) (heq_sw.mono h1) r_cbd.hasEq
  let hfin := h1.trans r_mid.pref
  let r_a := pcRefl r_mid.s a (PCState.pref_lt hfin ha)
  let r_top := pcCongrAddWires r_a.s (PCState.pref_lt (hfin.trans r_a.pref) ha1_rhs)
    (PCState.pref_lt (hfin.trans r_a.pref) hqacbd) (PCState.pref_gate (hfin.trans r_a.pref) hg_a1_rhs)
    (PCState.pref_gate (hfin.trans r_a.pref) hg_qacbd) r_a.hasEq (r_mid.hasEq.mono r_a.pref)
  let ht := hfin.trans (r_a.pref.trans r_top.pref)
  let r_rhs_ass := pcAssocBinWires false r_top.s (PCState.pref_lt ht hrl) (PCState.pref_lt ht hqacbd)
    (PCState.pref_gate ht hgrhs) (PCState.pref_gate ht hg_ac)
    (PCState.pref_gate ht hg_qacbd) (PCState.pref_gate ht hg_qcbd)
  let r_ass_sym := pcSymm r_rhs_ass.s (PCState.pref_lt (ht.trans r_rhs_ass.pref) hrl)
    (PCState.pref_lt (ht.trans r_rhs_ass.pref) hqacbd) r_rhs_ass.hasEq
  let hend := r_a.pref.trans (r_top.pref.trans (r_rhs_ass.pref.trans r_ass_sym.pref))
  let r_arhs := pcTrans r_ass_sym.s (PCState.pref_lt (hfin.trans hend) ha1_rhs)
    (PCState.pref_lt (hfin.trans hend) hrl) (r_top.hasEq.mono (r_rhs_ass.pref.trans r_ass_sym.pref)) r_ass_sym.hasEq
  let r_done := pcTrans r_arhs.s (PCState.pref_lt (hfin.trans (hend.trans r_arhs.pref)) hll)
    (PCState.pref_lt (hfin.trans (hend.trans r_arhs.pref)) hrl)
    (heq_a1.mono (hfin.trans (hend.trans r_arhs.pref))) r_arhs.hasEq
  let hp_zero := hfin.trans (hend.trans (r_arhs.pref.trans r_done.pref))
  have hg_zero : r_done.s.b.gates.length ≤ sf.b.gates.length := by
    have := r_bd.gates_le; have := r_c.gates_le; have := r_cbd.gates_le; have := r_mid.gates_le
    have := r_a.gates_le; have := r_top.gates_le; have := r_rhs_ass.gates_le
    have := r_ass_sym.gates_le; have := r_arhs.gates_le; have := r_done.gates_le; omega
  have hl_zero : r_done.s.lines.length ≤ sf.lines.length + 10 := by
    have := r_bd.lines_le; have := r_c.lines_le; have := r_cbd.lines_le; have := r_mid.lines_le
    have := r_a.lines_le; have := r_top.lines_le; have := r_rhs_ass.lines_le
    have := r_ass_sym.lines_le; have := r_arhs.lines_le; have := r_done.lines_le; omega
  ⟨⟨r_done.s, r_done.idx, hp_zero, hg_zero, hl_zero, r_done.w1_lt, r_done.w2_lt, r_done.hasEq⟩,
    pcZeroGates_allDepth hp_zero hg_zero hk (Nat.le_refl _)⟩

/-- Four-summand swap `(a + b) + (c + d) = (a + c) + (b + d)` (`10` gates, `19` lines,
depth `≤ max Kall (Kw + 3)`). -/
def pcAddFourSwapWires {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs ab a b cd c d rhs ac bd : Nat}
    (hll : lhs < s.b.gates.length) (_hab : ab < s.b.gates.length)
    (ha : a < s.b.gates.length) (hb : b < s.b.gates.length) (hcd : cd < s.b.gates.length)
    (hc : c < s.b.gates.length) (hd : d < s.b.gates.length)
    (hrl : rhs < s.b.gates.length) (_hac : ac < s.b.gates.length) (hbd : bd < s.b.gates.length)
    (hlhs : s.b.gates[lhs]? = some (.add ab cd)) (hg_ab : s.b.gates[ab]? = some (.add a b))
    (hg_cd : s.b.gates[cd]? = some (.add c d)) (hrhs : s.b.gates[rhs]? = some (.add ac bd))
    (hg_ac : s.b.gates[ac]? = some (.add a c)) (hg_bd : s.b.gates[bd]? = some (.add b d))
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hda : s.b.wireDepth a ≤ Kw) (hdb : s.b.wireDepth b ≤ Kw)
    (hdc : s.b.wireDepth c ≤ Kw) (hdd : s.b.wireDepth d ≤ Kw) :
    PCBnd s lhs rhs 10 19 (max Kall (Kw + 3)) :=
  have hd_cd : s.b.wireDepth cd ≤ Kw + 1 := by
    rw [wireDepth_of_getElem?_bin false s.b s.wf hg_cd]; exact Nat.succ_le_succ (max_le hdc hdd)
  let a1 := pcAssocEmitR false s hll ha hb hcd hlhs hg_ab hK
    (Nat.le_trans hda (Nat.le_succ _)) (Nat.le_trans hdb (Nat.le_succ _)) hd_cd
  let s1 := a1.bnd.res.s; let hp1 := a1.bnd.res.pref
  have hk1 : AllWireDepthBounded s1.b (max Kall (Kw + 3)) := a1.bnd.allDepth
  have hdb1 : s1.b.wireDepth b ≤ Kw := (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1.1 hb hdb).2
  have hdc1 : s1.b.wireDepth c ≤ Kw := (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1.1 hc hdc).2
  have hdd1 : s1.b.wireDepth d ≤ Kw := (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1.1 hd hdd).2
  let sw := pcAddSwap3 s1 a1.mid_lt (PCState.pref_lt hp1 hb) (PCState.pref_lt hp1 hcd)
    (PCState.pref_lt hp1 hc) (PCState.pref_lt hp1 hd) a1.mid_gate (PCState.pref_gate hp1 hg_cd) hk1 hdb1 hdc1 hdd1
  let s2 := sw.bnd.res.s; let hp2 := sw.bnd.res.pref; let hp12 := hp1.trans hp2
  have hk2 := hk_weaken (max Kall (Kw + 3)) (by omega) sw.bnd.allDepth
  have hdc2 : s2.b.wireDepth c ≤ Kw + 1 := (ht_wireDepth_pref_lt hp1.1 hp2.1 hc (Nat.le_trans hdc1 (by omega))).2
  have hdbd2 : s2.b.wireDepth bd ≤ Kw + 1 := by
    rw [wireDepth_eq_of_isPrefix hp12.1 hbd, wireDepth_of_getElem?_bin false s.b s.wf hg_bd]
    exact Nat.succ_le_succ (max_le hdb hdd)
  have hda2 : s2.b.wireDepth a ≤ Kw + 2 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp12.1 ha (Nat.le_trans hda (by omega))).2
  let qcbd := pcEmitBinBnd false s2 (PCState.pref_lt hp12 hc) (PCState.pref_lt hp12 hbd) hk2 (Kws := Kw + 1) hdc2 hdbd2
  have hda3 : qcbd.s.b.wireDepth a ≤ Kw + 2 :=
    (ht_wireDepth_pref_lt (hp1.trans hp2).1 qcbd.pref.1 ha (by omega : s2.b.wireDepth a ≤ Kw + 2)).2
  let qacbd := pcEmitBinBnd false qcbd.s (PCState.pref_lt (hp12.trans qcbd.pref) ha) qcbd.w_lt
    (hk_weaken (max Kall (Kw + 3)) (by omega) qcbd.allDepth) (Kws := Kw + 2) hda3 qcbd.w_depth
  let sf := qacbd.s; let hpf := qcbd.pref.trans qacbd.pref; let hp2f := hp2.trans hpf; let hp1f := hp1.trans hp2f
  have hk_sf : AllWireDepthBounded sf.b (max Kall (Kw + 3)) := hk_weaken (max Kall (Kw + 3)) (by omega) qacbd.allDepth
  let ch := pcAddFourSwapChain sf (PCState.pref_lt hp1f hll) (PCState.pref_lt hp1f hrl)
    (PCState.pref_lt hp1f ha) (PCState.pref_lt hp1f hc) (PCState.pref_lt hp1f hbd)
    (PCState.pref_lt hpf sw.rhs_lt) (PCState.pref_lt hpf sw.bd_lt)
    (PCState.pref_lt hp2f a1.rhs_lt) (PCState.pref_lt hp2f a1.mid_lt) (PCState.pref_lt qacbd.pref qcbd.w_lt) qacbd.w_lt
    (PCState.pref_gate hp1f hrhs) (PCState.pref_gate hp1f hg_ac) (PCState.pref_gate hp1f hg_bd)
    (PCState.pref_gate hpf sw.rhs_gate) (PCState.pref_gate hpf sw.bd_gate) (PCState.pref_gate hp2f a1.rhs_gate)
    (PCState.pref_gate qacbd.pref qcbd.gate_w) qacbd.gate_w
    (a1.bnd.res.hasEq.mono hp2f) (sw.bnd.res.hasEq.mono hpf) hk_sf
  pcbWithSetup hp1f 10 9
    (by have := a1.bnd.res.gates_le; have := sw.bnd.res.gates_le; have := pcBinRes_g qcbd
        have := pcBinRes_g qacbd; dsimp only [s1, s2, sf] at *; omega)
    (by have := a1.bnd.res.lines_le; have := sw.bnd.res.lines_le; have := pcBinRes_l qcbd
        have := pcBinRes_l qacbd; dsimp only [s1, s2, sf] at *; change qacbd.s.lines.length ≤ s.lines.length + 9; omega)
    ch

private def pcAddRightCancelB1 {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (sf : PCState R n hyps) {x xz z nz sumW w_x_znz w_xz_nz x0 idx_x0 idx_sum K : Nat}
    (hx : x < sf.b.gates.length) (_hxz_lt : xz < sf.b.gates.length) (_hnz : nz < sf.b.gates.length)
    (hsum : sumW < sf.b.gates.length) (hx_znz : w_x_znz < sf.b.gates.length)
    (hxz_nz : w_xz_nz < sf.b.gates.length) (hx0 : x0 < sf.b.gates.length)
    (hg_xz : sf.b.gates[xz]? = some (.add x z)) (hg_sum : sf.b.gates[sumW]? = some (.add z nz))
    (hg_x_znz : sf.b.gates[w_x_znz]? = some (.add x sumW)) (hg_xz_nz : sf.b.gates[w_xz_nz]? = some (.add xz nz))
    (hg_x0 : sf.b.gates[x0]? = some (.add x 0)) (heq_x0 : sf.HasEq idx_x0 x0 x)
    (heq_sum : sf.HasEq idx_sum sumW 0) (hk : AllWireDepthBounded sf.b K) : PCBnd sf x w_xz_nz 0 9 K :=
  let r1 := pcSymm sf hx0 hx heq_x0; let r2 := pcRefl r1.s x (PCState.pref_lt r1.pref hx)
  let r3 := pcSymm r2.s (PCState.pref_lt (r1.pref.trans r2.pref) hsum)
    (pcZeroLt r2.s) (heq_sum.mono (r1.pref.trans r2.pref))
  let hp13 := r1.pref.trans (r2.pref.trans r3.pref)
  let r4 := pcCongrAddWires r3.s (PCState.pref_lt hp13 hx0) (PCState.pref_lt hp13 hx_znz)
    (PCState.pref_gate hp13 hg_x0) (PCState.pref_gate hp13 hg_x_znz) (r2.hasEq.mono r3.pref) r3.hasEq
  let ha := hp13.trans r4.pref
  let r5 := pcAssocBinWires false r4.s (PCState.pref_lt ha hxz_nz) (PCState.pref_lt ha hx_znz)
    (PCState.pref_gate ha hg_xz_nz) (PCState.pref_gate ha hg_xz)
    (PCState.pref_gate ha hg_x_znz) (PCState.pref_gate ha hg_sum)
  let r6 := pcSymm r5.s (PCState.pref_lt (ha.trans r5.pref) hxz_nz) (PCState.pref_lt (ha.trans r5.pref) hx_znz) r5.hasEq
  let ha56 := ha.trans (r5.pref.trans r6.pref)
  let t1 := pcTrans r6.s (PCState.pref_lt ha56 hx) (PCState.pref_lt ha56 hx_znz)
    (r1.hasEq.mono (r2.pref.trans (r3.pref.trans (r4.pref.trans (r5.pref.trans r6.pref)))))
    (r4.hasEq.mono (r5.pref.trans r6.pref))
  let t2 := pcTrans t1.s (PCState.pref_lt (ha56.trans t1.pref) hx) (PCState.pref_lt (ha56.trans t1.pref) hxz_nz)
    t1.hasEq (r6.hasEq.mono t1.pref)
  let hp_b1 := ha56.trans (t1.pref.trans t2.pref)
  have hg_b1 : t2.s.b.gates.length ≤ sf.b.gates.length := by
    have := r1.gates_le; have := r2.gates_le; have := r3.gates_le; have := r4.gates_le
    have := r5.gates_le; have := r6.gates_le; have := t1.gates_le; have := t2.gates_le; omega
  have hl_b1 : t2.s.lines.length ≤ sf.lines.length + 9 := by
    have := r1.lines_le; have := r2.lines_le; have := r3.lines_le; have := r4.lines_le
    have := r5.lines_le; have := r6.lines_le; have := t1.lines_le; have := t2.lines_le; omega
  ⟨⟨t2.s, t2.idx, hp_b1, hg_b1, hl_b1, t2.w1_lt, t2.w2_lt, t2.hasEq⟩,
    pcZeroGates_allDepth hp_b1 hg_b1 hk (Nat.le_refl _)⟩

private def pcAddRightCancelB2 {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s1 : PCState R n hyps) {y yz z nz sumW x_w w_xz_nz w_yz_nz w_y_znz y0 idx_eq idx_sum idx_y0 K : Nat}
    (hy : y < s1.b.gates.length) (_hyz_lt : yz < s1.b.gates.length) (hnz : nz < s1.b.gates.length)
    (_hsum : sumW < s1.b.gates.length) (hxz_nz : w_xz_nz < s1.b.gates.length) (hyz_nz : w_yz_nz < s1.b.gates.length)
    (hy_znz : w_y_znz < s1.b.gates.length) (hy0 : y0 < s1.b.gates.length)
    (hg_yz : s1.b.gates[yz]? = some (.add y z)) (hg_sum : s1.b.gates[sumW]? = some (.add z nz))
    (hg_xz_nz : s1.b.gates[w_xz_nz]? = some (.add x_w nz)) (hg_yz_nz : s1.b.gates[w_yz_nz]? = some (.add yz nz))
    (hg_y_znz : s1.b.gates[w_y_znz]? = some (.add y sumW)) (hg_y0 : s1.b.gates[y0]? = some (.add y 0))
    (heq : s1.HasEq idx_eq x_w yz) (heq_sum : s1.HasEq idx_sum sumW 0)
    (heq_y0 : s1.HasEq idx_y0 y0 y) (hk : AllWireDepthBounded s1.b K) : PCBnd s1 w_xz_nz y 0 8 K :=
  let r7 := pcRefl s1 nz hnz
  let r8 := pcCongrAddWires r7.s (PCState.pref_lt r7.pref hxz_nz) (PCState.pref_lt r7.pref hyz_nz)
    (PCState.pref_gate r7.pref hg_xz_nz) (PCState.pref_gate r7.pref hg_yz_nz) (heq.mono r7.pref) r7.hasEq
  let hp78 := r7.pref.trans r8.pref
  let r9 := pcAssocBinWires false r8.s (PCState.pref_lt hp78 hyz_nz) (PCState.pref_lt hp78 hy_znz)
    (PCState.pref_gate hp78 hg_yz_nz) (PCState.pref_gate hp78 hg_yz)
    (PCState.pref_gate hp78 hg_y_znz) (PCState.pref_gate hp78 hg_sum)
  let r10 := pcRefl r9.s y (PCState.pref_lt (hp78.trans r9.pref) hy)
  let hc := hp78.trans (r9.pref.trans r10.pref)
  let r11 := pcCongrAddWires r10.s (PCState.pref_lt hc hy_znz) (PCState.pref_lt hc hy0)
    (PCState.pref_gate hc hg_y_znz) (PCState.pref_gate hc hg_y0) r10.hasEq (heq_sum.mono hc)
  let hc11 := hc.trans r11.pref
  let t3 := pcTrans r11.s (PCState.pref_lt hc11 hxz_nz) (PCState.pref_lt hc11 hy_znz)
    (r8.hasEq.mono (r9.pref.trans (r10.pref.trans r11.pref))) (r9.hasEq.mono (r10.pref.trans r11.pref))
  let t4 := pcTrans t3.s (PCState.pref_lt (hc11.trans t3.pref) hxz_nz) (PCState.pref_lt (hc11.trans t3.pref) hy0)
    t3.hasEq (r11.hasEq.mono t3.pref)
  let hc34 := hc11.trans (t3.pref.trans t4.pref)
  let t5 := pcTrans t4.s (PCState.pref_lt hc34 hxz_nz) (PCState.pref_lt hc34 hy) t4.hasEq (heq_y0.mono hc34)
  let hp_b2 := hc34.trans t5.pref
  have hg_b2 : t5.s.b.gates.length ≤ s1.b.gates.length := by
    have g7 := r7.gates_le; have g8 := r8.gates_le; have g9 := r9.gates_le; have g10 := r10.gates_le
    have g11 := r11.gates_le; have gt3 := t3.gates_le; have gt4 := t4.gates_le; have gt5 := t5.gates_le; omega
  ⟨⟨t5.s, t5.idx, hp_b2, hg_b2,
    by have l7 := r7.lines_le; have l8 := r8.lines_le; have l9 := r9.lines_le; have l10 := r10.lines_le
       have l11 := r11.lines_le; have lt3 := t3.lines_le; have lt4 := t4.lines_le; have lt5 := t5.lines_le
       change t5.s.lines.length ≤ s1.lines.length + 8; omega,
    t5.w1_lt, t5.w2_lt, t5.hasEq⟩, pcZeroGates_allDepth hp_b2 hg_b2 hk (Nat.le_refl _)⟩

/-- Cancel a common right summand: `x + z = y + z ⊢ x = y` (`10` gates, `25` lines,
depth `≤ max Kall (Kw + 3)`). -/
def pcAddRightCancel {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {xz yz x y z idx : Nat}
    (hxz_lt : xz < s.b.gates.length) (hyz_lt : yz < s.b.gates.length)
    (hx_lt : x < s.b.gates.length) (hy_lt : y < s.b.gates.length) (hz_lt : z < s.b.gates.length)
    (hxz : s.b.gates[xz]? = some (.add x z)) (hyz : s.b.gates[yz]? = some (.add y z))
    (heq : s.HasEq idx xz yz) {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdx : s.b.wireDepth x ≤ Kw) (hdy : s.b.wireDepth y ≤ Kw) (hdz : s.b.wireDepth z ≤ Kw) :
    PCBnd s x y 10 25 (max Kall (Kw + 3)) :=
  let pn := pcEmitAddNegPair s z hz_lt hK hdz
  let s1 := pn.bnd.res.s; let hp1 := pn.bnd.res.pref; have hk1 := pn.bnd.allDepth
  have hdx1 : s1.b.wireDepth x ≤ Kw := by rw [wireDepth_eq_of_isPrefix hp1.1 hx_lt]; exact hdx
  let rx0 := pcRightUnitEmit false s1 x (PCState.pref_lt hp1 hx_lt) (Kw := Kw) hk1 hdx1
  let s2 := rx0.bnd.res.s; let hp2 := hp1.trans rx0.bnd.res.pref
  have hk2 := hk_weaken (max Kall (Kw + 2)) (by omega) rx0.bnd.allDepth
  have hdy2 : s2.b.wireDepth y ≤ Kw := by rw [wireDepth_eq_of_isPrefix hp2.1 hy_lt]; exact hdy
  let ry0 := pcRightUnitEmit false s2 y (PCState.pref_lt hp2 hy_lt) (Kw := Kw) hk2 hdy2
  let s3 := ry0.bnd.res.s; let hp23 := rx0.bnd.res.pref.trans ry0.bnd.res.pref; let hp13 := hp1.trans hp23
  have hk3 := hk_weaken (max Kall (Kw + 2)) (by omega) ry0.bnd.allDepth
  have hdx3 : s3.b.wireDepth x ≤ Kw + 2 :=
    (ht_wireDepth_pref_lt hp1.1 hp23.1 hx_lt (Nat.le_trans hdx1 (by omega))).2
  have hdy3 : s3.b.wireDepth y ≤ Kw + 2 :=
    (ht_wireDepth_pref_lt hp2.1 ry0.bnd.res.pref.1 hy_lt (Nat.le_trans hdy2 (by omega))).2
  have hdznz3 : s3.b.wireDepth pn.sumW ≤ Kw + 2 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp23.1 pn.bnd.res.w1_lt pn.sum_depth).2
  have hdnz3 : s3.b.wireDepth pn.nz ≤ Kw + 1 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp23.1 pn.nz_lt pn.nz_depth).2
  have hdxz3 : s3.b.wireDepth xz ≤ Kw + 1 := by
    rw [wireDepth_eq_of_isPrefix hp13.1 hxz_lt, wireDepth_of_getElem?_bin false s.b s.wf hxz]
    exact Nat.succ_le_succ (max_le hdx hdz)
  have hdyz3 : s3.b.wireDepth yz ≤ Kw + 1 := by
    rw [wireDepth_eq_of_isPrefix hp13.1 hyz_lt, wireDepth_of_getElem?_bin false s.b s.wf hyz]
    exact Nat.succ_le_succ (max_le hdy hdz)
  let q_x_znz := pcEmitBinBnd false s3 (PCState.pref_lt hp13 hx_lt) (PCState.pref_lt hp23 pn.bnd.res.w1_lt)
    hk3 (Kws := Kw + 2) hdx3 hdznz3
  let q_xz_nz := pcEmitBinBnd false q_x_znz.s (PCState.pref_lt (hp13.trans q_x_znz.pref) hxz_lt)
    (PCState.pref_lt (hp23.trans q_x_znz.pref) pn.nz_lt)
    (hk_weaken (max Kall (Kw + 3)) (by omega) q_x_znz.allDepth) (Kws := Kw + 2)
    (ht_wireDepth_pref_lt hp13.1 q_x_znz.pref.1 hxz_lt (Nat.le_trans hdxz3 (Nat.le_succ _))).2
    (ht_wireDepth_pref_lt hp23.1 q_x_znz.pref.1 pn.nz_lt (Nat.le_trans hdnz3 (Nat.le_succ _))).2
  let hp_ab := q_x_znz.pref.trans q_xz_nz.pref
  let q_yz_nz := pcEmitBinBnd false q_xz_nz.s (PCState.pref_lt (hp13.trans hp_ab) hyz_lt)
    (PCState.pref_lt (hp23.trans hp_ab) pn.nz_lt) (hk_weaken (max Kall (Kw + 3)) (by omega) q_xz_nz.allDepth)
    (Kws := Kw + 2)
    (ht_wireDepth_pref_lt hp13.1 hp_ab.1 hyz_lt (Nat.le_trans hdyz3 (Nat.le_succ _))).2
    (ht_wireDepth_pref_lt hp23.1 hp_ab.1 pn.nz_lt (Nat.le_trans hdnz3 (Nat.le_succ _))).2
  let hp_abc := hp_ab.trans q_yz_nz.pref
  let q_y_znz := pcEmitBinBnd false q_yz_nz.s (PCState.pref_lt (hp13.trans hp_abc) hy_lt)
    (PCState.pref_lt (hp23.trans hp_abc) pn.bnd.res.w1_lt) (hk_weaken (max Kall (Kw + 3)) (by omega) q_yz_nz.allDepth)
    (Kws := Kw + 2) (ht_wireDepth_pref_lt hp13.1 hp_abc.1 hy_lt hdy3).2
    (ht_wireDepth_pref_lt hp23.1 hp_abc.1 pn.bnd.res.w1_lt hdznz3).2
  let sf := q_y_znz.s; let hpf := hp_abc.trans q_y_znz.pref; let hp2f := hp23.trans hpf; let hp1f := hp13.trans hpf
  let b1 := pcAddRightCancelB1 sf (PCState.pref_lt hp1f hx_lt) (PCState.pref_lt hp1f hxz_lt)
    (PCState.pref_lt hp2f pn.nz_lt) (PCState.pref_lt hp2f pn.bnd.res.w1_lt)
    (PCState.pref_lt (q_xz_nz.pref.trans (q_yz_nz.pref.trans q_y_znz.pref)) q_x_znz.w_lt)
    (PCState.pref_lt (q_yz_nz.pref.trans q_y_znz.pref) q_xz_nz.w_lt)
    (PCState.pref_lt (ry0.bnd.res.pref.trans hpf) rx0.lhs_lt)
    (PCState.pref_gate hp1f hxz) (PCState.pref_gate hp2f pn.sum_gate)
    (PCState.pref_gate (q_xz_nz.pref.trans (q_yz_nz.pref.trans q_y_znz.pref)) q_x_znz.gate_w)
    (PCState.pref_gate (q_yz_nz.pref.trans q_y_znz.pref) q_xz_nz.gate_w)
    (PCState.pref_gate (ry0.bnd.res.pref.trans hpf) rx0.lhs_gate)
    (rx0.bnd.res.hasEq.mono (ry0.bnd.res.pref.trans hpf)) (pn.bnd.res.hasEq.mono hp2f)
    (hk_weaken (max Kall (Kw + 3)) (by omega) q_y_znz.allDepth)
  let hp_b1 := b1.res.pref
  let b2 := pcAddRightCancelB2 b1.res.s (PCState.pref_lt (hp1f.trans hp_b1) hy_lt)
    (PCState.pref_lt (hp1f.trans hp_b1) hyz_lt) (PCState.pref_lt (hp2f.trans hp_b1) pn.nz_lt)
    (PCState.pref_lt (hp2f.trans hp_b1) pn.bnd.res.w1_lt)
    (PCState.pref_lt ((q_yz_nz.pref.trans q_y_znz.pref).trans hp_b1) q_xz_nz.w_lt)
    (PCState.pref_lt (q_y_znz.pref.trans hp_b1) q_yz_nz.w_lt) (PCState.pref_lt hp_b1 q_y_znz.w_lt)
    (PCState.pref_lt (hpf.trans hp_b1) ry0.lhs_lt) (PCState.pref_gate (hp1f.trans hp_b1) hyz)
    (PCState.pref_gate (hp2f.trans hp_b1) pn.sum_gate)
    (PCState.pref_gate ((q_yz_nz.pref.trans q_y_znz.pref).trans hp_b1) q_xz_nz.gate_w)
    (PCState.pref_gate (q_y_znz.pref.trans hp_b1) q_yz_nz.gate_w) (PCState.pref_gate hp_b1 q_y_znz.gate_w)
    (PCState.pref_gate (hpf.trans hp_b1) ry0.lhs_gate) (heq.mono (hp1f.trans hp_b1))
    (pn.bnd.res.hasEq.mono (hp2f.trans hp_b1)) (ry0.bnd.res.hasEq.mono (hpf.trans hp_b1)) b1.allDepth
  (pcbWithSetup hp1f 10 7
    (by have := pn.bnd.res.gates_le; have := rx0.bnd.res.gates_le; have := ry0.bnd.res.gates_le
        have := pcBinRes_g q_x_znz; have := pcBinRes_g q_xz_nz; have := pcBinRes_g q_yz_nz; have := pcBinRes_g q_y_znz
        dsimp only [s1, s2, s3, sf] at *; omega)
    (by have := pn.bnd.res.lines_le; have := rx0.bnd.res.lines_le; have := ry0.bnd.res.lines_le
        have := pcBinRes_l q_x_znz; have := pcBinRes_l q_xz_nz; have := pcBinRes_l q_yz_nz; have := pcBinRes_l q_y_znz
        dsimp only [s1, s2, s3, sf] at *; omega)
    (b1.compose b2)).weaken (Nat.le_refl 10) (Nat.le_refl 25) (Nat.le_refl _)

/-- Result of emitting a zero-product wire (`0 * w` or `w * 0`) equal to `0`. -/
structure PCZeroMulOut {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s₀ : PCState R n hyps) (w G L Kall Kw : Nat) (left : Bool) : Type where
  lhs : Nat
  bnd : PCBnd s₀ lhs 0 G L (max Kall (Kw + 4))
  lhs_lt : lhs < bnd.res.s.b.gates.length
  lhs_gate : bnd.res.s.b.gates[lhs]? = some (if left then .mul 0 w else .mul w 0)
  lhs_depth : bnd.res.s.b.wireDepth lhs ≤ Kw + 1

private def pcRightZeroMulReduce {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (sf : PCState R n hyps) {w w0 w00 ww00 ww0_w0 w0_w0 K : Nat}
    (hw : w < sf.b.gates.length) (hw0 : w0 < sf.b.gates.length)
    (hw00 : w00 < sf.b.gates.length) (hww00 : ww00 < sf.b.gates.length)
    (hww0_w0 : ww0_w0 < sf.b.gates.length) (hw0_w0 : w0_w0 < sf.b.gates.length)
    (hg_w0 : sf.b.gates[w0]? = some (.mul w 0)) (hg_00 : sf.b.gates[w00]? = some (.add 0 0))
    (hg_ww00 : sf.b.gates[ww00]? = some (.mul w w00)) (hg_ww0_w0 : sf.b.gates[ww0_w0]? = some (.add w0 w0))
    (hg_0_w0 : sf.b.gates[w0_w0]? = some (.add 0 w0)) (hk : AllWireDepthBounded sf.b K) :
    PCBnd sf w0_w0 ww0_w0 0 8 K :=
  let r00 := pcZeroAddWire sf hw00 (pcZeroLt sf) hg_00 (pcSeeded_const sf.seeded).1
  let r0_w0 := pcZeroAddWire r00.s (PCState.pref_lt r00.pref hw0_w0) (PCState.pref_lt r00.pref hw0)
    (PCState.pref_gate r00.pref hg_0_w0) (pcSeeded_const r00.s.seeded).1
  let rw_ref := pcRefl r0_w0.s w (PCState.pref_lt (r00.pref.trans r0_w0.pref) hw)
  let r0_00 := pcSymm rw_ref.s (PCState.pref_lt (r00.pref.trans (r0_w0.pref.trans rw_ref.pref)) hw00)
    (pcZeroLt rw_ref.s) (r00.hasEq.mono (r0_w0.pref.trans rw_ref.pref))
  let hr1 := r00.pref.trans (r0_w0.pref.trans (rw_ref.pref.trans r0_00.pref))
  let rcong := pcCongrMulWires r0_00.s (PCState.pref_lt hr1 hw0) (PCState.pref_lt hr1 hww00)
    (PCState.pref_gate hr1 hg_w0) (PCState.pref_gate hr1 hg_ww00) (rw_ref.hasEq.mono r0_00.pref) r0_00.hasEq
  let rld := pcLeftDistribWires rcong.s (PCState.pref_lt (hr1.trans rcong.pref) hww00)
    (PCState.pref_lt (hr1.trans rcong.pref) hww0_w0) (PCState.pref_gate (hr1.trans rcong.pref) hg_ww00)
    (PCState.pref_gate (hr1.trans rcong.pref) hg_00) (PCState.pref_gate (hr1.trans rcong.pref) hg_ww0_w0)
    (PCState.pref_gate (hr1.trans rcong.pref) hg_w0) (PCState.pref_gate (hr1.trans rcong.pref) hg_w0)
  let t1 := pcTrans rld.s (PCState.pref_lt (hr1.trans (rcong.pref.trans rld.pref)) hw0_w0)
    (PCState.pref_lt (hr1.trans (rcong.pref.trans rld.pref)) hww00)
    (r0_w0.hasEq.mono (rw_ref.pref.trans (r0_00.pref.trans (rcong.pref.trans rld.pref)))) (rcong.hasEq.mono rld.pref)
  let t2 := pcTrans t1.s (PCState.pref_lt (hr1.trans (rcong.pref.trans (rld.pref.trans t1.pref))) hw0_w0)
    (PCState.pref_lt (hr1.trans (rcong.pref.trans (rld.pref.trans t1.pref))) hww0_w0) t1.hasEq (rld.hasEq.mono t1.pref)
  have hpre_c := hr1.trans (rcong.pref.trans (rld.pref.trans (t1.pref.trans t2.pref)))
  have hg_c : t2.s.b.gates.length ≤ sf.b.gates.length := by
    have := r00.gates_le; have := r0_w0.gates_le; have := rw_ref.gates_le; have := r0_00.gates_le
    have := rcong.gates_le; have := rld.gates_le; have := t1.gates_le; have := t2.gates_le; omega
  have hl_c : t2.s.lines.length ≤ sf.lines.length + 8 := by
    have := r00.lines_le; have := r0_w0.lines_le; have := rw_ref.lines_le; have := r0_00.lines_le
    have := rcong.lines_le; have := rld.lines_le; have := t1.lines_le; have := t2.lines_le; omega
  ⟨⟨t2.s, t2.idx, hpre_c, hg_c, hl_c, t2.w1_lt, t2.w2_lt, t2.hasEq⟩,
    pcZeroGates_allDepth hpre_c hg_c hk (Nat.le_refl _)⟩

/-- Emit `w * 0` and prove `w * 0 = 0` (`15` gates, `34` lines, depth `≤ max Kall (Kw + 4)`). -/
def pcRightZeroMulEmit {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdw : s.b.wireDepth w ≤ Kw) :
    PCZeroMulOut s w 15 34 Kall Kw false :=
  have hd0 : s.b.wireDepth 0 = 0 := (pcSeeded_base_depth s.seeded).1
  let qw0 := pcEmitBinBnd true s hw (pcZeroLt s) hK (Kws := Kw) hdw (by rw [hd0]; exact Nat.zero_le _)
  have hd0_1 : qw0.s.b.wireDepth 0 ≤ Kw := by rw [(pcSeeded_base_depth qw0.s.seeded).1]; exact Nat.zero_le _
  let q00 := pcEmitBinBnd false qw0.s (pcZeroLt qw0.s) (pcZeroLt qw0.s) qw0.allDepth (Kws := Kw) hd0_1 hd0_1
  have hdw2 : q00.s.b.wireDepth w ≤ Kw + 1 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (qw0.pref.trans q00.pref).1 hw (by omega)).2
  let qw00 := pcEmitBinBnd true q00.s (PCState.pref_lt (qw0.pref.trans q00.pref) hw) q00.w_lt
    q00.allDepth (Kws := Kw + 1) hdw2 q00.w_depth
  have hdw0_3 : qw00.s.b.wireDepth qw0.w ≤ Kw + 1 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (q00.pref.trans qw00.pref).1 qw0.w_lt qw0.w_depth).2
  let qw0_w0 := pcEmitBinBnd false qw00.s (PCState.pref_lt (q00.pref.trans qw00.pref) qw0.w_lt)
    (PCState.pref_lt (q00.pref.trans qw00.pref) qw0.w_lt) (hk_weaken (max Kall (Kw + 2)) (by omega) qw00.allDepth)
    (Kws := Kw + 1) hdw0_3 hdw0_3
  let q0_w0 := pcEmitBinBnd false qw0_w0.s (pcZeroLt qw0_w0.s)
    (PCState.pref_lt (q00.pref.trans (qw00.pref.trans qw0_w0.pref)) qw0.w_lt)
    (hk_weaken (max Kall (Kw + 2)) (by omega) qw0_w0.allDepth) (Kws := Kw + 1)
    (by rw [(pcSeeded_base_depth qw0_w0.s.seeded).1]; exact Nat.zero_le _)
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (q00.pref.trans (qw00.pref.trans qw0_w0.pref)).1
      qw0.w_lt qw0.w_depth).2
  let sf := q0_w0.s; let hp_w0 := q00.pref.trans (qw00.pref.trans (qw0_w0.pref.trans q0_w0.pref))
  let hp_00 := qw00.pref.trans (qw0_w0.pref.trans q0_w0.pref); let hp_w00 := qw0_w0.pref.trans q0_w0.pref
  let hptot := qw0.pref.trans hp_w0
  let red := pcRightZeroMulReduce sf (PCState.pref_lt hptot hw) (PCState.pref_lt hp_w0 qw0.w_lt)
    (PCState.pref_lt hp_00 q00.w_lt) (PCState.pref_lt hp_w00 qw00.w_lt) (PCState.pref_lt q0_w0.pref qw0_w0.w_lt)
    q0_w0.w_lt (PCState.pref_gate hp_w0 qw0.gate_w) (PCState.pref_gate hp_00 q00.gate_w)
    (PCState.pref_gate hp_w00 qw00.gate_w) (PCState.pref_gate q0_w0.pref qw0_w0.gate_w) q0_w0.gate_w
    (hk_weaken (max Kall (Kw + 3)) (by omega) q0_w0.allDepth)
  let hpre_c := red.res.pref
  have hdc_0 : red.res.s.b.wireDepth 0 ≤ Kw + 1 := by rw [(pcSeeded_base_depth red.res.s.seeded).1]; exact Nat.zero_le _
  have hdc_w0 : red.res.s.b.wireDepth qw0.w ≤ Kw + 1 :=
    (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (hp_w0.trans hpre_c).1 qw0.w_lt qw0.w_depth).2
  let rc := pcAddRightCancel red.res.s (PCState.pref_lt hpre_c q0_w0.w_lt)
    (PCState.pref_lt (q0_w0.pref.trans hpre_c) qw0_w0.w_lt) (pcZeroLt red.res.s)
    (PCState.pref_lt (hp_w0.trans hpre_c) qw0.w_lt) (PCState.pref_lt (hp_w0.trans hpre_c) qw0.w_lt)
    (PCState.pref_gate hpre_c q0_w0.gate_w) (PCState.pref_gate (q0_w0.pref.trans hpre_c) qw0_w0.gate_w)
    red.res.hasEq red.allDepth hdc_0 hdc_w0 hdc_w0
  let rc_sym := rc.symm.weaken (Nat.le_refl 10) (Nat.le_refl 26) (K₂ := max Kall (Kw + 4)) (by omega)
  let b_red := pcbWithSetup red.res.pref 0 8 (by simpa using red.res.gates_le) (by simpa using red.res.lines_le) rc_sym
  let b_tot : PCBnd s qw0.w 0 15 34 (max Kall (Kw + 4)) := pcbWithSetup (qw0.pref.trans hp_w0) 5 0
    (by have := pcBinRes_g qw0; have := pcBinRes_g q00; have := pcBinRes_g qw00
        have := pcBinRes_g qw0_w0; have := pcBinRes_g q0_w0; omega)
    (by have := pcBinRes_l qw0; have := pcBinRes_l q00; have := pcBinRes_l qw00
        have := pcBinRes_l qw0_w0; have := pcBinRes_l q0_w0; omega) b_red
  let hfin : qw0.s.IsPrefix b_tot.res.s := hp_w0.trans b_red.res.pref
  ⟨qw0.w, b_tot, PCState.pref_lt hfin qw0.w_lt, PCState.pref_gate hfin qw0.gate_w,
    by rw [wireDepth_eq_of_isPrefix hfin.1 qw0.w_lt]; exact qw0.w_depth⟩

private def pcZeroMulFinish {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s1 : PCState R n hyps) {q0w rw_lhs w idx K : Nat} (hq0w : q0w < s1.b.gates.length)
    (hrwl : rw_lhs < s1.b.gates.length) (hg_q0w : s1.b.gates[q0w]? = some (.mul 0 w))
    (hg_rw : s1.b.gates[rw_lhs]? = some (.mul w 0)) (heq : s1.HasEq idx rw_lhs 0)
    (hk : AllWireDepthBounded s1.b K) : PCBnd s1 q0w 0 0 2 K :=
  let rcomm := pcMulCommWires s1 hq0w hrwl hg_q0w hg_rw
  let rt := pcTrans rcomm.s (PCState.pref_lt rcomm.pref hq0w) (pcZeroLt rcomm.s)
    rcomm.hasEq (heq.mono rcomm.pref)
  have hrtb : rt.s.b = s1.b := pcMulCommWires_b_eq s1 hq0w hrwl hg_q0w hg_rw
  ⟨⟨rt.s, rt.idx, rcomm.pref.trans rt.pref, by have gc := rcomm.gates_le; have gt := rt.gates_le; omega,
    by have lc := rcomm.lines_le; have lt := rt.lines_le; change rt.s.lines.length ≤ s1.lines.length + 2; omega,
    rt.w1_lt, rt.w2_lt, rt.hasEq⟩, hrtb ▸ hk⟩

/-- Emit `0 * w` and prove `0 * w = 0` (`16` gates, `36` lines, depth `≤ max Kall (Kw + 4)`). -/
def pcZeroMulEmit {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (w : Nat) (hw : w < s.b.gates.length)
    {Kall Kw : Nat} (hK : AllWireDepthBounded s.b Kall) (hdw : s.b.wireDepth w ≤ Kw) :
    PCZeroMulOut s w 16 36 Kall Kw true :=
  have hd0 : s.b.wireDepth 0 = 0 := (pcSeeded_base_depth s.seeded).1
  let q0w := pcEmitBinBnd true s (pcZeroLt s) hw hK (Kws := Kw) (by rw [hd0]; exact Nat.zero_le _) hdw
  let rw0 := pcRightZeroMulEmit q0w.s w (PCState.pref_lt q0w.pref hw) (Kw := Kw) q0w.allDepth
    (by rw [wireDepth_eq_of_isPrefix q0w.pref.1 hw]; exact hdw)
  let fin := pcZeroMulFinish rw0.bnd.res.s (PCState.pref_lt rw0.bnd.res.pref q0w.w_lt) rw0.lhs_lt
    (PCState.pref_gate rw0.bnd.res.pref q0w.gate_w) rw0.lhs_gate rw0.bnd.res.hasEq
    (hk_weaken (max Kall (Kw + 4)) (by omega) rw0.bnd.allDepth)
  let b1 : PCBnd q0w.s q0w.w 0 15 36 (max Kall (Kw + 4)) :=
    pcbWithSetup rw0.bnd.res.pref 15 34 rw0.bnd.res.gates_le rw0.bnd.res.lines_le fin
  let b_tot : PCBnd s q0w.w 0 16 36 (max Kall (Kw + 4)) := pcbWithSetup q0w.pref 1 0
    (by rw [q0w.gates_eq, List.length_append, List.length_singleton])
    (by have lq : q0w.s.lines.length = s.lines.length := congrArg List.length q0w.lines_eq; omega) b1
  let hfin : q0w.s.IsPrefix b_tot.res.s := b1.res.pref
  ⟨q0w.w, b_tot, PCState.pref_lt hfin q0w.w_lt, PCState.pref_gate hfin q0w.gate_w,
    by rw [wireDepth_eq_of_isPrefix hfin.1 q0w.w_lt]; exact q0w.w_depth⟩

private def pcMulZeroStep {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s1 : PCState R n hyps) {lhs rhs r₁ r₂ arg idx2 i₁ i₂ K : Nat}
    (hll : lhs < s1.b.gates.length) (hrl : rhs < s1.b.gates.length)
    (hgl : s1.b.gates[lhs]? = some (.mul r₁ r₂)) (hr0 : s1.HasEq idx2 rhs 0)
    (hgr : s1.b.gates[rhs]? = some (.mul r₁ arg))
    (hk : AllWireDepthBounded s1.b K) (hl1 : s1.HasEq i₁ r₁ r₁) (hl2 : s1.HasEq i₂ r₂ arg) :
    PCBnd s1 lhs 0 0 2 K :=
  let rcong := pcCongrMulWires s1 hll hrl hgl hgr hl1 hl2
  let rt := pcTrans rcong.s (PCState.pref_lt rcong.pref hll) (pcZeroLt rcong.s)
    rcong.hasEq (hr0.mono rcong.pref)
  have hrtb : rt.s.b = s1.b := pcZeroGates_b_eq (rcong.pref.trans rt.pref)
    (by have g2 := rcong.gates_le; have gt := rt.gates_le; omega)
  ⟨⟨rt.s, rt.idx, rcong.pref.trans rt.pref,
    by have g2 := rcong.gates_le; have gt := rt.gates_le; omega,
    by have l2 := rcong.lines_le; have lt := rt.lines_le; change rt.s.lines.length ≤ s1.lines.length + 2; omega,
    rt.w1_lt, rt.w2_lt, rt.hasEq⟩, hrtb ▸ hk⟩

private def pcMulZeroFinish {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s1 : PCState R n hyps) (isLeft : Bool) {lhs a b rhs idx1 idx2 K : Nat}
    (hll : lhs < s1.b.gates.length) (hk_arg : (if isLeft then b else a) < s1.b.gates.length)
    (hrl : rhs < s1.b.gates.length) (hgl : s1.b.gates[lhs]? = some (.mul a b))
    (hgr : s1.b.gates[rhs]? = some (if isLeft then .mul 0 b else .mul a 0))
    (hzero : s1.HasEq idx1 (if isLeft then a else b) 0) (hr0 : s1.HasEq idx2 rhs 0)
    (hk : AllWireDepthBounded s1.b K) : PCBnd s1 lhs 0 0 3 K := by
  cases isLeft with
  | true =>
      simp only [↓reduceIte] at hk_arg hgr hzero
      let r_b := pcRefl s1 b hk_arg
      let rcong := pcCongrMulWires r_b.s (PCState.pref_lt r_b.pref hll) (PCState.pref_lt r_b.pref hrl)
        (PCState.pref_gate r_b.pref hgl) (PCState.pref_gate r_b.pref hgr) (hzero.mono r_b.pref) r_b.hasEq
      let rt := pcTrans rcong.s (PCState.pref_lt (r_b.pref.trans rcong.pref) hll) (pcZeroLt rcong.s)
        rcong.hasEq (hr0.mono (r_b.pref.trans rcong.pref))
      have hrtb : rt.s.b = s1.b := pcZeroGates_b_eq (r_b.pref.trans (rcong.pref.trans rt.pref))
        (by have g1 := r_b.gates_le; have g2 := rcong.gates_le; have gt := rt.gates_le; omega)
      exact ⟨⟨rt.s, rt.idx, r_b.pref.trans (rcong.pref.trans rt.pref),
        by have g1 := r_b.gates_le; have g2 := rcong.gates_le; have gt := rt.gates_le; omega,
        by have l1 := r_b.lines_le; have l2 := rcong.lines_le; have lt := rt.lines_le
           change rt.s.lines.length ≤ s1.lines.length + 3; omega, rt.w1_lt, rt.w2_lt, rt.hasEq⟩, hrtb ▸ hk⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hk_arg hgr hzero
      let r_a := pcRefl s1 a hk_arg
      let fin := pcMulZeroStep r_a.s (PCState.pref_lt r_a.pref hll) (PCState.pref_lt r_a.pref hrl)
        (PCState.pref_gate r_a.pref hgl) (hr0.mono r_a.pref) (PCState.pref_gate r_a.pref hgr)
        (pcZeroGates_allDepth r_a.pref r_a.gates_le hk (Nat.le_refl _)) r_a.hasEq (hzero.mono r_a.pref)
      exact pcbWithSetup r_a.pref 0 1 r_a.gates_le r_a.lines_le fin

/-- Prove `lhs = 0` from `lhs = a * b` and either `a = 0` (`isLeft = true`) or `b = 0` (`isLeft = false`)
(`16` gates, `39` lines, depth `≤ max Kall (max Ka Kb + 4)`). -/
def pcMulZeroEq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) {lhs a b idx : Nat} (isLeft : Bool)
    (hll : lhs < s.b.gates.length) (ha : a < s.b.gates.length) (hb : b < s.b.gates.length)
    (hgl : s.b.gates[lhs]? = some (.mul a b)) (hzero : s.HasEq idx (if isLeft then a else b) 0)
    {Kall Ka Kb : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hda : s.b.wireDepth a ≤ Ka) (hdb : s.b.wireDepth b ≤ Kb) :
    PCBnd s lhs 0 16 39 (max Kall (max Ka Kb + 4)) := by
  cases isLeft with
  | true =>
      let rz := pcZeroMulEmit s b hb (Kw := max Ka Kb) hK (Nat.le_trans hdb (le_max_right _ _))
      let fin := pcMulZeroFinish rz.bnd.res.s true (PCState.pref_lt rz.bnd.res.pref hll)
        (PCState.pref_lt rz.bnd.res.pref hb) rz.lhs_lt (PCState.pref_gate rz.bnd.res.pref hgl)
        rz.lhs_gate (hzero.mono rz.bnd.res.pref) rz.bnd.res.hasEq rz.bnd.allDepth
      exact pcbWithSetup rz.bnd.res.pref 16 36 rz.bnd.res.gates_le rz.bnd.res.lines_le fin
  | false =>
      let rz := pcRightZeroMulEmit s a ha (Kw := max Ka Kb) hK (Nat.le_trans hda (le_max_left _ _))
      let fin := pcMulZeroFinish rz.bnd.res.s false (PCState.pref_lt rz.bnd.res.pref hll)
        (PCState.pref_lt rz.bnd.res.pref ha) rz.lhs_lt (PCState.pref_gate rz.bnd.res.pref hgl)
        rz.lhs_gate (hzero.mono rz.bnd.res.pref) rz.bnd.res.hasEq rz.bnd.allDepth
      exact (pcbWithSetup rz.bnd.res.pref 15 34 rz.bnd.res.gates_le rz.bnd.res.lines_le fin).weaken
        (G₂ := 16) (L₂ := 39) (K₂ := max Kall (max Ka Kb + 4)) (by omega) (by omega) (Nat.le_refl _)

/-! ### Subsection 1.2: Depth-Bounded `O(log L)` Balanced-Sum Algebra over `emitBalSum` -/

private theorem ht_ab_pref_gate {R : Type} {V : Nat} {b₁ b₂ : AlgBuilder R V}
    (hp : b₁.IsPrefix b₂) {w : Nat} {g : AlgGate R V} (hg : b₁.gates[w]? = some g) :
    b₂.gates[w]? = some g := by
  obtain ⟨t, ht⟩ := hp
  have hw : w < b₁.gates.length := by
    by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hg; cases hg
  rw [ht, List.getElem?_append_left hw, hg]

private theorem ht_emitAdd_pref {R : Type} {V : Nat} (b : AlgBuilder R V) (w₁ w₂ : Nat) :
    b.IsPrefix (b.emitAdd w₁ w₂).1 :=
  ⟨[.add w₁ w₂], rfl⟩

private theorem ht_emitAdd_gate {R : Type} {V : Nat} (b : AlgBuilder R V) (w₁ w₂ : Nat) :
    (b.emitAdd w₁ w₂).1.gates[(b.emitAdd w₁ w₂).2]? = some (.add w₁ w₂) ∧
    (b.emitAdd w₁ w₂).2 < (b.emitAdd w₁ w₂).1.gates.length := ⟨by simp [AlgBuilder.emitAdd, AlgBuilder.push],
    by simp [AlgBuilder.emitAdd, AlgBuilder.push]⟩

private theorem ht_emitMul_gate {R : Type} {V : Nat} (b : AlgBuilder R V) (w₁ w₂ : Nat) :
    (b.emitMul w₁ w₂).1.gates[(b.emitMul w₁ w₂).2]? = some (.mul w₁ w₂) ∧
    (b.emitMul w₁ w₂).2 < (b.emitMul w₁ w₂).1.gates.length := ⟨by simp [AlgBuilder.emitMul, AlgBuilder.push],
    by simp [AlgBuilder.emitMul, AlgBuilder.push]⟩

private theorem ht_emitPairAddPass_len {R : Type} {V : Nat} :
    ∀ (b : AlgBuilder R V) (ws : List Nat), (emitPairAddPass b ws).2.length = (ws.length + 1) / 2
  | _, [] => rfl
  | _, [_] => by simp [emitPairAddPass]
  | b, _ :: _ :: rest => by dsimp only [emitPairAddPass, List.length_cons]; rw [ht_emitPairAddPass_len _ rest]; omega

private theorem ht_emitPairAddPass_pref {R : Type} {V : Nat} :
    ∀ (b : AlgBuilder R V) (ws : List Nat), b.IsPrefix (emitPairAddPass b ws).1
  | b, [] => AlgBuilder.IsPrefix.refl b
  | b, [_] => AlgBuilder.IsPrefix.refl b
  | b, w₁ :: w₂ :: rest => (ht_emitAdd_pref b w₁ w₂).trans (ht_emitPairAddPass_pref (b.emitAdd w₁ w₂).1 rest)

private theorem ht_emitPairAddPass_mem_lt {R : Type} {V : Nat} :
    ∀ (b : AlgBuilder R V) (ws : List Nat), (∀ w ∈ ws, w < b.gates.length) →
      ∀ u ∈ (emitPairAddPass b ws).2, u < (emitPairAddPass b ws).1.gates.length
  | _, [], _, _, h => nomatch h
  | _, [_], hws, _, hu => by
      dsimp only [emitPairAddPass] at hu; rcases List.mem_singleton.mp hu with rfl; exact hws _ List.mem_cons_self
  | b, w₁ :: w₂ :: rest, hws, u, hu => by
      dsimp only [emitPairAddPass] at hu ⊢; let s1 := b.emitAdd w₁ w₂; have hp1 := ht_emitAdd_pref b w₁ w₂
      have hrest : ∀ v ∈ rest, v < s1.1.gates.length := fun v hv =>
        Nat.lt_of_lt_of_le (hws v (by simp [hv])) hp1.length_le
      rcases List.mem_cons.mp hu with rfl | htl
      · exact Nat.lt_of_lt_of_le (ht_emitAdd_gate b w₁ w₂).2 (ht_emitPairAddPass_pref s1.1 rest).length_le
      · exact ht_emitPairAddPass_mem_lt s1.1 rest hrest u htl

private theorem ht_emitBalSumLoop_pref {R : Type} {V : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (ws : List Nat), b.IsPrefix (emitBalSumLoop t b ws).1
  | 0, b, _ => AlgBuilder.IsPrefix.refl b
  | t + 1, b, ws => (ht_emitPairAddPass_pref b ws).trans (ht_emitBalSumLoop_pref t _ _)

private theorem ht_emitBalSumLoop_len_one {R : Type} {V : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (ws : List Nat),
      1 ≤ ws.length → ws.length ≤ 2 ^ t → (emitBalSumLoop t b ws).2.length = 1
  | 0, _, ws, hpos, hle => by
      rw [Nat.pow_zero] at hle; have heq : ws.length = 1 := Nat.le_antisymm hle hpos
      cases ws with | nil => cases heq | cons _ tl => cases tl with | nil => rfl | cons _ _ => simp at heq
  | t + 1, b, ws, _, hle => by
      dsimp only [emitBalSumLoop]; have hlen := ht_emitPairAddPass_len b ws
      have hpos1 : 1 ≤ (emitPairAddPass b ws).2.length := by rw [hlen]; omega
      have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
      exact ht_emitBalSumLoop_len_one t _ _ hpos1 (by rw [hlen]; omega)

private theorem list_get0_eq_getD {α : Type} : ∀ (xs : List α) (d : α) (h : xs.length = 1),
    xs[0]'(by rw [h]; decide) = xs.getD 0 d
  | [], _, h => False.elim (by cases h)
  | _ :: _, _, _ => by simp [List.getD_eq_getElem?_getD]

private theorem ht_emitBalSum_get {R : Type} {V : Nat} (b : AlgBuilder R V) (w : Nat) (ws : List Nat)
    (h1 : (emitBalSumLoop (Nat.log2 (w :: ws).length + 1) b (w :: ws)).2.length = 1) :
    (emitBalSumLoop (Nat.log2 (w :: ws).length + 1) b (w :: ws)).2[0]'(by rw [h1]; decide) =
      (emitBalSum b (w :: ws)).2 :=
  list_get0_eq_getD _ 0 h1

private theorem ht_emitBalSum_loop_get {R : Type} {V : Nat} {t : Nat} (b : AlgBuilder R V)
    (w : Nat) (ws : List Nat) (ht : t = Nat.log2 (w :: ws).length + 1)
    (h1 : (emitBalSumLoop t b (w :: ws)).2.length = 1) :
    (emitBalSumLoop t b (w :: ws)).2[0]'(by rw [h1]; decide) = (emitBalSum b (w :: ws)).2 := by
  subst ht; exact list_get0_eq_getD _ 0 h1

private noncomputable def pcbOfExists {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s : PCState R n hyps} {u v G L K : Nat}
    (h : ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + G ∧
      s'.lines.length ≤ s.lines.length + L ∧ u < s'.b.gates.length ∧ v < s'.b.gates.length ∧
      (∃ idx, s'.HasEq idx u v) ∧ AllWireDepthBounded s'.b K) :
    PCBnd s u v G L K :=
  ⟨⟨Classical.choose h, (Classical.choose_spec h).2.2.2.2.2.1.choose,
    (Classical.choose_spec h).1, (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2.1,
    (Classical.choose_spec h).2.2.2.1, (Classical.choose_spec h).2.2.2.2.1,
    (Classical.choose_spec h).2.2.2.2.2.1.choose_spec⟩, (Classical.choose_spec h).2.2.2.2.2.2⟩

/-- Pointwise `P_c(R)` equality predicate between two equal-length wire lists. -/
def PCListEq {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (ws₁ ws₂ : List Nat) : Prop :=
  ws₁.length = ws₂.length ∧
    ∀ k (h₁ : k < ws₁.length) (h₂ : k < ws₂.length), ∃ idx, s.HasEq idx (ws₁[k]'h₁) (ws₂[k]'h₂)

/-- Transport a `PCListEq` predicate along a `PCState.IsPrefix`. -/
theorem pcListEq_mono {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₁ s₂ : PCState R n hyps} (hp : s₁.IsPrefix s₂) {ws₁ ws₂ : List Nat}
    (h : PCListEq s₁ ws₁ ws₂) : PCListEq s₂ ws₁ ws₂ :=
  ⟨h.1, fun k h₁ h₂ => let ⟨idx, hq⟩ := h.2 k h₁ h₂; ⟨idx, hq.mono hp⟩⟩

private theorem pcListEq_tail2 {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s : PCState R n hyps} {a₁ b₁ a₂ b₂ : Nat} {r₁ r₂ : List Nat}
    (h : PCListEq s (a₁ :: b₁ :: r₁) (a₂ :: b₂ :: r₂)) : PCListEq s r₁ r₂ :=
  ⟨by have := h.1; simp only [List.length_cons] at this; omega,
   fun k h₁ h₂ => h.2 (k + 2) (by simp only [List.length_cons]; omega)
     (by simp only [List.length_cons]; omega)⟩

/-- Construct `PCListEq` from a pointwise `Fin m`-indexed proof witness. -/
theorem pcListEq_of_fin {R : Type} [CommRing R] {n m : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (f₁ f₂ : Fin m → Nat)
    (hEq : ∀ k : Fin m, ∃ idx, s.HasEq idx (f₁ k) (f₂ k)) :
    PCListEq s ((List.finRange m).map f₁) ((List.finRange m).map f₂) :=
  ⟨by simp, fun k h₁ _ => by
    have hk : k < m := by simp only [List.length_map, List.length_finRange] at h₁; exact h₁
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact hEq ⟨k, hk⟩⟩

/-- Pointwise `P_c(R)` zero predicate (`ws[k] = 0`) for every entry of a wire list. -/
def PCListZero {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (ws : List Nat) : Prop :=
  ∀ k (hk : k < ws.length), ∃ idx, s.HasEq idx (ws[k]'hk) 0

/-- Transport a `PCListZero` predicate along a `PCState.IsPrefix`. -/
theorem pcListZero_mono {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₁ s₂ : PCState R n hyps} (hp : s₁.IsPrefix s₂) {ws : List Nat}
    (h : PCListZero s₁ ws) : PCListZero s₂ ws :=
  fun k hk => let ⟨idx, hq⟩ := h k hk; ⟨idx, hq.mono hp⟩

private theorem pcListZero_tail2 {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s : PCState R n hyps} {a b : Nat} {r : List Nat}
    (h : PCListZero s (a :: b :: r)) : PCListZero s r :=
  fun k hk => h (k + 2) (by simp only [List.length_cons]; omega)

private theorem pcPairAddPassCongr_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (m : Nat) (ws₁ ws₂ : List Nat), ws₁.length ≤ m → ∀ (b₁ b₂ : AlgBuilder R n) (s : PCState R n hyps),
      (emitPairAddPass b₁ ws₁).1.IsPrefix s.b → (emitPairAddPass b₂ ws₂).1.IsPrefix s.b →
      (∀ w ∈ ws₁, w < b₁.gates.length) → (∀ w ∈ ws₂, w < b₂.gates.length) →
      PCListEq s ws₁ ws₂ → ∀ (K : Nat), AllWireDepthBounded s.b K →
      ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
        s'.lines.length ≤ s.lines.length + ws₁.length / 2 ∧
        PCListEq s' (emitPairAddPass b₁ ws₁).2 (emitPairAddPass b₂ ws₂).2 ∧ AllWireDepthBounded s'.b K
  | 0, [], [], _, _, _, s, _, _, _, _, _, _, hK => ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _,
      Nat.le_refl _, ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
  | 0, [], _ :: _, _, _, _, _, _, _, _, _, heq, _, _ => False.elim (by have := heq.1; cases this)
  | 0, _ :: _, _, hm, _, _, _, _, _, _, _, _, _, _ => False.elim (by simp only [List.length_cons] at hm; omega)
  | m + 1, ws₁, ws₂, hm, b₁, b₂, s, hp₁, hp₂, hws₁, hws₂, heq, K, hK => by
      rcases ws₁ with _ | ⟨a₁, _ | ⟨b₁', r₁⟩⟩
      · rcases ws₂ with _ | _
        · exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_refl _,
            ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
        · exact False.elim (by have := heq.1; cases this)
      · rcases ws₂ with _ | ⟨a₂, _ | _⟩
        · exact False.elim (by have := heq.1; cases this)
        · exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _, heq, hK⟩
        · exact False.elim (by have := heq.1; simp at this)
      · cases ws₂ with
        | nil => exact False.elim (by have := heq.1; simp at this)
        | cons a₂ tl₂ =>
          cases tl₂ with
          | nil => exact False.elim (by have := heq.1; simp at this)
          | cons b₂' r₂ =>
            let s1_1 := b₁.emitAdd a₁ b₁'; let s1_2 := b₂.emitAdd a₂ b₂'
            have hs1_1 : s1_1.1.IsPrefix s.b := (ht_emitPairAddPass_pref s1_1.1 r₁).trans hp₁
            have hs1_2 : s1_2.1.IsPrefix s.b := (ht_emitPairAddPass_pref s1_2.1 r₂).trans hp₂
            obtain ⟨i0, h0⟩ := heq.2 0 (by simp) (by simp); obtain ⟨i1, h1⟩ := heq.2 1 (by simp) (by simp)
            let rHead := pcCongrAddWires s
              (Nat.lt_of_lt_of_le (ht_emitAdd_gate b₁ a₁ b₁').2 hs1_1.length_le)
              (Nat.lt_of_lt_of_le (ht_emitAdd_gate b₂ a₂ b₂').2 hs1_2.length_le)
              (ht_ab_pref_gate hs1_1 (ht_emitAdd_gate b₁ a₁ b₁').1)
              (ht_ab_pref_gate hs1_2 (ht_emitAdd_gate b₂ a₂ b₂').1) h0 h1
            have hrb : rHead.s.b = s.b := pcZeroGates_b_eq rHead.pref rHead.gates_le
            have hr₁ : ∀ w ∈ r₁, w < s1_1.1.gates.length := fun w hw =>
              Nat.lt_of_lt_of_le (hws₁ w (by simp [hw])) (ht_emitAdd_pref b₁ a₁ b₁').length_le
            have hr₂ : ∀ w ∈ r₂, w < s1_2.1.gates.length := fun w hw =>
              Nat.lt_of_lt_of_le (hws₂ w (by simp [hw])) (ht_emitAdd_pref b₂ a₂ b₂').length_le
            obtain ⟨s', hp', hg', hl', heq', hK'⟩ := pcPairAddPassCongr_prop m r₁ r₂
              (by simp only [List.length_cons] at hm; omega) s1_1.1 s1_2.1 rHead.s
              (hp₁.trans rHead.pref.1) (hp₂.trans rHead.pref.1) hr₁ hr₂
              (pcListEq_mono rHead.pref (pcListEq_tail2 heq)) K (hrb ▸ hK)
            refine ⟨s', rHead.pref.trans hp', by have g1 := rHead.gates_le; omega,
              by have l1 := rHead.lines_le; simp only [List.length_cons] at *; omega,
              ⟨by simp only [emitPairAddPass, List.length_cons]
                  have := heq'.1; dsimp only [s1_1, s1_2] at this; omega, fun k h₁ h₂ => ?_⟩, hK'⟩
            cases k with
            | zero => exact ⟨rHead.idx, rHead.hasEq.mono hp'⟩
            | succ k' => exact heq'.2 k' (by simpa [emitPairAddPass] using h₁) (by simpa [emitPairAddPass] using h₂)

private theorem pcBalSumLoopCongr_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (t : Nat) (ws₁ ws₂ : List Nat) (b₁ b₂ : AlgBuilder R n) (s : PCState R n hyps),
      (emitBalSumLoop t b₁ ws₁).1.IsPrefix s.b → (emitBalSumLoop t b₂ ws₂).1.IsPrefix s.b →
      (∀ w ∈ ws₁, w < b₁.gates.length) → (∀ w ∈ ws₂, w < b₂.gates.length) →
      PCListEq s ws₁ ws₂ → ∀ (K : Nat), AllWireDepthBounded s.b K →
      ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
        s'.lines.length ≤ s.lines.length + 2 * ws₁.length ∧
        PCListEq s' (emitBalSumLoop t b₁ ws₁).2 (emitBalSumLoop t b₂ ws₂).2 ∧ AllWireDepthBounded s'.b K
  | 0, _, _, _, _, s, _, _, _, _, heq, _, hK =>
      ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _, heq, hK⟩
  | t + 1, ws₁, ws₂, b₁, b₂, s, hp₁, hp₂, hws₁, hws₂, heq, K, hK => by
      let p₁ := emitPairAddPass b₁ ws₁; let p₂ := emitPairAddPass b₂ ws₂
      obtain ⟨s1, hp1, hg1, hl1, heq1, hK1⟩ := pcPairAddPassCongr_prop ws₁.length ws₁ ws₂ (Nat.le_refl _) b₁ b₂ s
        ((ht_emitBalSumLoop_pref t p₁.1 p₁.2).trans hp₁) ((ht_emitBalSumLoop_pref t p₂.1 p₂.2).trans hp₂)
        hws₁ hws₂ heq K hK
      obtain ⟨s', hp', hg', hl', heq', hK'⟩ := pcBalSumLoopCongr_prop t p₁.2 p₂.2 p₁.1 p₂.1 s1
        (hp₁.trans hp1.1) (hp₂.trans hp1.1) (ht_emitPairAddPass_mem_lt b₁ ws₁ hws₁)
        (ht_emitPairAddPass_mem_lt b₂ ws₂ hws₂) heq1 K hK1
      have hl : p₁.2.length = (ws₁.length + 1) / 2 := ht_emitPairAddPass_len b₁ ws₁
      exact ⟨s', hp1.trans hp', by omega, by omega, heq', hK'⟩

private theorem ht_emitBalSumLoop_mem_lt {R : Type} {V : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (ws : List Nat), (∀ w ∈ ws, w < b.gates.length) →
      ∀ u ∈ (emitBalSumLoop t b ws).2, u < (emitBalSumLoop t b ws).1.gates.length
  | 0, _, _, hws, u, hu => hws u hu
  | t + 1, b, ws, hws, u, hu => ht_emitBalSumLoop_mem_lt t _ _ (ht_emitPairAddPass_mem_lt b ws hws) u hu

/-- Congruence on `emitBalSum`: if equal-length wire lists `ws₁, ws₂` are entrywise equal in `s`,
then `emitBalSum b₁ ws₁ = emitBalSum b₂ ws₂` (`0` extra gates, `≤ 2 * ws₁.length + 1` lines,
`0` depth increase). -/
noncomputable def pcBalSum_congr {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (b₁ b₂ : AlgBuilder R n) (ws₁ ws₂ : List Nat)
    (hp₁ : (emitBalSum b₁ ws₁).1.IsPrefix s.b) (hp₂ : (emitBalSum b₂ ws₂).1.IsPrefix s.b)
    (hws₁ : ∀ w ∈ ws₁, w < b₁.gates.length) (hws₂ : ∀ w ∈ ws₂, w < b₂.gates.length)
    (heq : PCListEq s ws₁ ws₂) {K : Nat} (hK : AllWireDepthBounded s.b K) :
    PCBnd s (emitBalSum b₁ ws₁).2 (emitBalSum b₂ ws₂).2 0 (2 * ws₁.length + 1) K :=
  match ws₁, ws₂ with
  | [], [] => (pcbRefl s 0 (pcZeroLt s) hK).weaken (Nat.le_refl 0) (by omega) (Nat.le_refl K)
  | [], _ :: _ => False.elim (by have := heq.1; cases this)
  | _ :: _, [] => False.elim (by have := heq.1; cases this)
  | w₁ :: tl₁, w₂ :: tl₂ => by
      refine pcbOfExists ?_
      have hlen_eq : (w₁ :: tl₁).length = (w₂ :: tl₂).length := heq.1
      let t := Nat.log2 (w₁ :: tl₁).length + 1
      have hp₂_t : (emitBalSumLoop t b₂ (w₂ :: tl₂)).1.IsPrefix s.b := by dsimp only [t]; rw [hlen_eq]; exact hp₂
      obtain ⟨s', hp', hg', hl', heq', hK'⟩ :=
        pcBalSumLoopCongr_prop t (w₁ :: tl₁) (w₂ :: tl₂) b₁ b₂ s hp₁ hp₂_t hws₁ hws₂ heq K hK
      have h1 := ht_emitBalSumLoop_len_one t b₁ (w₁ :: tl₁) (by simp) (Nat.le_of_lt Nat.lt_log2_self)
      have h2 := ht_emitBalSumLoop_len_one t b₂ (w₂ :: tl₂) (by simp) (Nat.le_of_lt (hlen_eq ▸ Nat.lt_log2_self))
      have he0 := heq'.2 0 (by rw [h1]; decide) (by rw [h2]; decide)
      have hget₁ := ht_emitBalSum_get b₁ w₁ tl₁ h1
      have hget₂ := ht_emitBalSum_loop_get b₂ w₂ tl₂ (by dsimp only [t]; rw [hlen_eq]) h2
      have bres₁ : (emitBalSum b₁ (w₁ :: tl₁)).2 < s'.b.gates.length := by
        rw [← hget₁]
        exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t b₁ (w₁ :: tl₁) hws₁ _ (List.getElem_mem _))
          (hp₁.trans hp'.1).length_le
      have bres₂ : (emitBalSum b₂ (w₂ :: tl₂)).2 < s'.b.gates.length := by
        rw [← hget₂]
        exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t b₂ (w₂ :: tl₂) hws₂ _ (List.getElem_mem _))
          (hp₂_t.trans hp'.1).length_le
      rw [hget₁, hget₂] at he0
      exact ⟨s', hp', by omega, by omega, bres₁, bres₂, he0, hK'⟩

private theorem pcPairAddPassAllZero_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (m : Nat) (ws : List Nat), ws.length ≤ m → ∀ (b : AlgBuilder R n) (s : PCState R n hyps),
      (emitPairAddPass b ws).1.IsPrefix s.b → (∀ w ∈ ws, w < b.gates.length) →
      ∀ (z00 iz0 : Nat), z00 < s.b.gates.length → s.b.gates[z00]? = some (.add 0 0) →
      s.HasEq iz0 z00 0 → PCListZero s ws → ∀ (K : Nat), AllWireDepthBounded s.b K →
      ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
        s'.lines.length ≤ s.lines.length + 2 * (ws.length / 2) ∧
        PCListZero s' (emitPairAddPass b ws).2 ∧ AllWireDepthBounded s'.b K
  | 0, [], _, _, s, _, _, _, _, _, _, _, _, _, hK =>
      ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_refl _, fun _ hk => by simp [emitPairAddPass] at hk, hK⟩
  | 0, _ :: _, hm, _, _, _, _, _, _, _, _, _, _, _, _ => False.elim (by simp only [List.length_cons] at hm; omega)
  | m + 1, ws, hm, b, s, hp, hws, z00, iz0, hz_lt, hg_z, heq_z, hz, K, hK => by
      rcases ws with _ | ⟨a₁, _ | ⟨b₁, rest⟩⟩
      · exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_refl _,
          fun _ hk => by simp [emitPairAddPass] at hk, hK⟩
      · exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _, hz, hK⟩
      · let s1 := b.emitAdd a₁ b₁; have hs1_pref : s1.1.IsPrefix s.b := (ht_emitPairAddPass_pref s1.1 rest).trans hp
        obtain ⟨ia, ha⟩ := hz 0 (by simp); obtain ⟨ib, hb⟩ := hz 1 (by simp)
        let r1 := pcCongrAddWires s (Nat.lt_of_lt_of_le (ht_emitAdd_gate b a₁ b₁).2 hs1_pref.length_le) hz_lt
          (ht_ab_pref_gate hs1_pref (ht_emitAdd_gate b a₁ b₁).1) hg_z ha hb
        let r2 := pcTrans r1.s (PCState.pref_lt r1.pref
            (Nat.lt_of_lt_of_le (ht_emitAdd_gate b a₁ b₁).2 hs1_pref.length_le))
          (pcZeroLt r1.s) r1.hasEq (heq_z.mono r1.pref)
        let hp12 := r1.pref.trans r2.pref
        have hg12 : r2.s.b.gates.length ≤ s.b.gates.length := by have g1 := r1.gates_le; have g2 := r2.gates_le; omega
        have hrb : r2.s.b = s.b := pcZeroGates_b_eq hp12 hg12
        have hrest : ∀ w ∈ rest, w < s1.1.gates.length := fun w hw =>
          Nat.lt_of_lt_of_le (hws w (by simp [hw])) (ht_emitAdd_pref b a₁ b₁).length_le
        obtain ⟨s', hp', hg', hl', hz', hK'⟩ := pcPairAddPassAllZero_prop m rest
          (by simp only [List.length_cons] at hm; omega) s1.1 r2.s (hp.trans hp12.1) hrest z00 iz0
          (PCState.pref_lt hp12 hz_lt) (PCState.pref_gate hp12 hg_z) (heq_z.mono hp12)
          (pcListZero_mono hp12 (pcListZero_tail2 hz)) K (hrb ▸ hK)
        refine ⟨s', hp12.trans hp', by omega, ?_, fun k hk => ?_, hK'⟩
        · have l1 := r1.lines_le; have l2 := r2.lines_le; simp only [List.length_cons] at *; omega
        · cases k with
          | zero => exact ⟨r2.idx, r2.hasEq.mono hp'⟩
          | succ k' => exact hz' k' (by simpa [emitPairAddPass] using hk)

private theorem pcBalSumLoopAllZero_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (t : Nat) (ws : List Nat) (b : AlgBuilder R n) (s : PCState R n hyps),
      (emitBalSumLoop t b ws).1.IsPrefix s.b → (∀ w ∈ ws, w < b.gates.length) →
      ∀ (z00 iz0 : Nat), z00 < s.b.gates.length → s.b.gates[z00]? = some (.add 0 0) →
      s.HasEq iz0 z00 0 → PCListZero s ws → ∀ (K : Nat), AllWireDepthBounded s.b K →
      ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
        s'.lines.length ≤ s.lines.length + 2 * ws.length ∧ PCListZero s' (emitBalSumLoop t b ws).2 ∧
        AllWireDepthBounded s'.b K
  | 0, _, _, s, _, _, _, _, _, _, _, hz, _, hK =>
      ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _, hz, hK⟩
  | t + 1, ws, b, s, hp, hws, z00, iz0, hz_lt, hg_z, heq_z, hz, K, hK => by
      let p := emitPairAddPass b ws
      obtain ⟨s1, hp1, hg1, hl1, hz1, hK1⟩ := pcPairAddPassAllZero_prop ws.length ws (Nat.le_refl _)
        b s ((ht_emitBalSumLoop_pref t p.1 p.2).trans hp) hws z00 iz0 hz_lt hg_z heq_z hz K hK
      obtain ⟨s', hp', hg', hl', hz', hK'⟩ := pcBalSumLoopAllZero_prop t p.2 p.1 s1
        (hp.trans hp1.1) (ht_emitPairAddPass_mem_lt b ws hws) z00 iz0
        (PCState.pref_lt hp1 hz_lt) (PCState.pref_gate hp1 hg_z) (heq_z.mono hp1) hz1 K hK1
      have hl : p.2.length = (ws.length + 1) / 2 := ht_emitPairAddPass_len b ws
      exact ⟨s', hp1.trans hp', by omega, by omega, hz', hK'⟩

/-- Collapse an all-zero balanced sum `emitBalSum b ws` to `0` (`1` extra gate,
`≤ 2 * ws.length + 3` lines, depth `≤ max K 1`). -/
noncomputable def pcBalSum_allZero {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (b : AlgBuilder R n) (ws : List Nat)
    (hp : (emitBalSum b ws).1.IsPrefix s.b) (hws : ∀ w ∈ ws, w < b.gates.length)
    (hz : PCListZero s ws) {K : Nat} (hK : AllWireDepthBounded s.b K) :
    PCBnd s (emitBalSum b ws).2 0 1 (2 * ws.length + 3) (max K 1) :=
  match ws with
  | [] => (pcbRefl s 0 (pcZeroLt s) hK).weaken (by omega) (by omega) (le_max_left _ _)
  | w₀ :: tl => by
      refine pcbOfExists ?_
      have hd0 : s.b.wireDepth 0 = 0 := (pcSeeded_base_depth s.seeded).1
      let lu := pcLeftUnitEmit false s 0 (pcZeroLt s) (Kw := 0) hK (by rw [hd0])
      let s1 := lu.bnd.res.s; let t := Nat.log2 (w₀ :: tl).length + 1
      obtain ⟨s', hp', hg', hl', hz', hK'⟩ := pcBalSumLoopAllZero_prop t (w₀ :: tl) b s1
        (hp.trans lu.bnd.res.pref.1) hws lu.lhs lu.bnd.res.idx lu.lhs_lt lu.lhs_gate
        lu.bnd.res.hasEq (pcListZero_mono lu.bnd.res.pref hz) (max K 1) lu.bnd.allDepth
      have h1 := ht_emitBalSumLoop_len_one t b (w₀ :: tl) (by simp) (Nat.le_of_lt Nat.lt_log2_self)
      have hget := ht_emitBalSum_get b w₀ tl h1; have he0 := hz' 0 (by rw [h1]; decide)
      have hlt : (emitBalSum b (w₀ :: tl)).2 < s'.b.gates.length := by
        rw [← hget]
        exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t b (w₀ :: tl) hws _ (List.getElem_mem _))
          (hp.trans (lu.bnd.res.pref.trans hp').1).length_le
      rw [hget] at he0
      exact ⟨s', lu.bnd.res.pref.trans hp', by have g1 := lu.bnd.res.gates_le; dsimp only [s1] at hg'; omega,
        by have l1 := lu.bnd.res.lines_le; dsimp only [s1] at hl'; omega, hlt, pcZeroLt s', he0, hK'⟩

private def PCListBasis {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (ws : List Nat) (k₀ tgt : Nat) : Prop :=
  k₀ < ws.length ∧ (∀ hk₀ : k₀ < ws.length, ∃ idx, s.HasEq idx (ws[k₀]'hk₀) tgt) ∧
    (∀ k (hk : k < ws.length), k ≠ k₀ → ∃ idx, s.HasEq idx (ws[k]'hk) 0)

private theorem pcListBasis_mono {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {s₁ s₂ : PCState R n hyps} (hp : s₁.IsPrefix s₂) {ws : List Nat} {k₀ tgt : Nat}
    (hb : PCListBasis s₁ ws k₀ tgt) : PCListBasis s₂ ws k₀ tgt :=
  ⟨hb.1, fun hk => let ⟨i, h⟩ := hb.2.1 hk; ⟨i, h.mono hp⟩,
   fun k hk hne => let ⟨i, h⟩ := hb.2.2 k hk hne; ⟨i, h.mono hp⟩⟩

private theorem pcPairAddPassBasisHead {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    {b : AlgBuilder R n} {s : PCState R n hyps} {a₁ b₁ : Nat} {rest : List Nat}
    {z00 iz0 kept tgt idx_t Kall Kws G L : Nat} (hG : G ≤ 2) (hL : L ≤ 6)
    (hp : (emitPairAddPass b (a₁ :: b₁ :: rest)).1.IsPrefix s.b)
    (hrest : ∀ w ∈ rest, w < (b.emitAdd a₁ b₁).1.gates.length)
    (hz_lt : z00 < s.b.gates.length) (hg_z : s.b.gates[z00]? = some (.add 0 0)) (heq_z : s.HasEq iz0 z00 0)
    (htgt : tgt < s.b.gates.length)
    (r1 : PCBnd s (b.emitAdd a₁ b₁).2 kept G L (max (max Kall (Kws + 1)) (Kws + 1)))
    (htgt_eq : s.HasEq idx_t kept tgt)
    (hz_rest : ∀ j (hj : j < rest.length), ∃ idx, s.HasEq idx (rest[j]'hj) 0) :
    ∃ s' : PCState R n hyps, ∃ k' : Nat, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + 2 ∧
      s'.lines.length ≤ s.lines.length + (2 * ((a₁ :: b₁ :: rest).length / 2) + 7) ∧
      PCListBasis s' (emitPairAddPass b (a₁ :: b₁ :: rest)).2 k' tgt ∧
      AllWireDepthBounded s'.b (max Kall (Kws + 1)) := by
  let s1 := b.emitAdd a₁ b₁
  have hsum_lt : s1.2 < s.b.gates.length := Nat.lt_of_lt_of_le (ht_emitAdd_gate b a₁ b₁).2
    ((ht_emitPairAddPass_pref s1.1 rest).trans hp).length_le
  let rt := pcTrans r1.res.s (PCState.pref_lt r1.res.pref hsum_lt) (PCState.pref_lt r1.res.pref htgt)
    r1.res.hasEq (htgt_eq.mono r1.res.pref)
  let hp12 := r1.res.pref.trans rt.pref
  have hk1 : AllWireDepthBounded rt.s.b (max Kall (Kws + 1)) :=
    (show rt.s.b = r1.res.s.b from rfl) ▸ hk_weaken (max Kall (Kws + 1)) (by omega) r1.allDepth
  obtain ⟨s', hp', hg', hl', hz', hK'⟩ := pcPairAddPassAllZero_prop rest.length rest (Nat.le_refl _) s1.1 rt.s
    (hp.trans hp12.1) hrest z00 iz0 (PCState.pref_lt hp12 hz_lt) (PCState.pref_gate hp12 hg_z)
    (heq_z.mono hp12) (pcListZero_mono hp12 hz_rest) _ hk1
  refine ⟨s', 0, hp12.trans hp', by have g1 := r1.res.gates_le; have g2 := rt.gates_le; omega,
    by have l1 := r1.res.lines_le; have l2 := rt.lines_le; simp only [List.length_cons] at *; omega,
    ⟨by simp [emitPairAddPass], fun _ => ⟨rt.idx, rt.hasEq.mono hp'⟩, fun j hj hne => by
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => exact hz' j' (by simpa [emitPairAddPass] using hj)⟩, hK'⟩

private theorem pcPairAddPassBasis_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (m : Nat) (ws : List Nat), ws.length ≤ m → ∀ (b : AlgBuilder R n) (s : PCState R n hyps),
      (emitPairAddPass b ws).1.IsPrefix s.b → (∀ w ∈ ws, w < b.gates.length) →
      ∀ (z00 iz0 k₀ tgt : Nat), z00 < s.b.gates.length → s.b.gates[z00]? = some (.add 0 0) →
      s.HasEq iz0 z00 0 → tgt < s.b.gates.length → PCListBasis s ws k₀ tgt →
      ∀ (Kall Kws : Nat), AllWireDepthBounded s.b (max Kall (Kws + 1)) → (∀ w ∈ ws, s.b.wireDepth w ≤ Kws) →
      ∃ s' : PCState R n hyps, ∃ k' : Nat, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + 2 ∧
        s'.lines.length ≤ s.lines.length + (2 * (ws.length / 2) + 7) ∧
        PCListBasis s' (emitPairAddPass b ws).2 k' tgt ∧ AllWireDepthBounded s'.b (max Kall (Kws + 1))
  | 0, [], _, _, _, _, _, _, _, _, _, _, _, _, _, hb, _, _, _, _ => False.elim (Nat.not_lt_zero _ hb.1)
  | 0, _ :: _, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      False.elim (by simp only [List.length_cons] at hm; omega)
  | m + 1, ws, hm, b, s, hp, hws, z00, iz0, k₀, tgt, hz_lt, hg_z, heq_z, htgt, hb, Kall, Kws, hK, hdws => by
      rcases ws with _ | ⟨a₁, _ | ⟨b₁, rest⟩⟩
      · exact False.elim (Nat.not_lt_zero _ hb.1)
      · have hk0 : k₀ = 0 := Nat.lt_one_iff.mp hb.1
        refine ⟨s, 0, PCState.IsPrefix.refl s, Nat.le_add_right _ _, Nat.le_add_right _ _,
          ⟨by simp [emitPairAddPass], fun _ => by subst hk0; exact hb.2.1 (by simp),
           fun k hk _ => False.elim (by simp [emitPairAddPass] at hk; omega)⟩, hK⟩
      · let s1 := b.emitAdd a₁ b₁; have hs1_pref : s1.1.IsPrefix s.b := (ht_emitPairAddPass_pref s1.1 rest).trans hp
        have ha_lt := Nat.lt_of_lt_of_le (hws a₁ List.mem_cons_self)
          ((ht_emitAdd_pref b a₁ b₁).trans hs1_pref).length_le
        have hb_lt := Nat.lt_of_lt_of_le (hws b₁ (by simp)) ((ht_emitAdd_pref b a₁ b₁).trans hs1_pref).length_le
        have hsum_lt := Nat.lt_of_lt_of_le (ht_emitAdd_gate b a₁ b₁).2 hs1_pref.length_le
        have hsum_g : s.b.gates[s1.2]? = some (.add a₁ b₁) := ht_ab_pref_gate hs1_pref (ht_emitAdd_gate b a₁ b₁).1
        have hrest : ∀ w ∈ rest, w < s1.1.gates.length := fun w hw =>
          Nat.lt_of_lt_of_le (hws w (by simp [hw])) (ht_emitAdd_pref b a₁ b₁).length_le
        rcases k₀ with _ | _ | k
        · obtain ⟨itgt, htgt_eq⟩ := hb.2.1 (by simp); obtain ⟨iz, hzb⟩ := hb.2.2 1 (by simp) (by decide)
          let r1 := pcRightUnitEq false s hsum_lt ha_lt hb_lt hsum_g hzb hK
            (hdws a₁ List.mem_cons_self) (hdws b₁ (by simp))
          exact pcPairAddPassBasisHead (Nat.le_refl 2) (Nat.le_refl 6) hp hrest hz_lt hg_z heq_z htgt r1 htgt_eq
            (fun j _ => hb.2.2 (j + 2) (by simp only [List.length_cons]; omega) (by omega))
        · obtain ⟨itgt, htgt_eq⟩ := hb.2.1 (by simp); obtain ⟨iz, hza⟩ := hb.2.2 0 (by simp) (by decide)
          let r1 := pcLeftUnitEq false s hsum_lt hb_lt hsum_g hza hK (hdws b₁ (by simp))
          exact pcPairAddPassBasisHead (G := 1) (L := 4) (by omega) (by omega) hp hrest hz_lt hg_z heq_z htgt
            r1 htgt_eq (fun j _ => hb.2.2 (j + 2) (by simp only [List.length_cons]; omega) (by omega))
        · obtain ⟨ia, hza⟩ := hb.2.2 0 (by simp) (by omega); obtain ⟨ib, hzb⟩ := hb.2.2 1 (by simp) (by omega)
          let r1 := pcCongrAddWires s hsum_lt hz_lt hsum_g hg_z hza hzb
          let r2 := pcTrans r1.s (PCState.pref_lt r1.pref hsum_lt) (pcZeroLt r1.s) r1.hasEq (heq_z.mono r1.pref)
          let hp12 := r1.pref.trans r2.pref
          have hrb : r2.s.b = s.b := pcZeroGates_b_eq hp12 (by have g1 := r1.gates_le; have g2 := r2.gates_le; omega)
          have hrest_b : PCListBasis r2.s rest k tgt :=
            ⟨by have := hb.1; simp only [List.length_cons] at this; omega,
             fun _ => (let ⟨i, h⟩ := hb.2.1 (by simp only [List.length_cons]; omega); ⟨i, h.mono hp12⟩),
             fun j _ _ => (let ⟨i, h⟩ := hb.2.2 (j + 2) (by simp only [List.length_cons]; omega) (by omega)
               ⟨i, h.mono hp12⟩)⟩
          obtain ⟨s', k', hp', hg', hl', hb', hK'⟩ := pcPairAddPassBasis_prop m rest
            (by simp only [List.length_cons] at hm; omega) s1.1 r2.s (hp.trans hp12.1) hrest z00 iz0 k tgt
            (PCState.pref_lt hp12 hz_lt) (PCState.pref_gate hp12 hg_z) (heq_z.mono hp12) (PCState.pref_lt hp12 htgt)
            hrest_b Kall Kws (hrb ▸ hK) (fun w hw => hrb ▸ hdws w (by simp [hw]))
          refine ⟨s', k' + 1, hp12.trans hp', by have g1 := r1.gates_le; have g2 := r2.gates_le; omega,
            by have l1 := r1.lines_le; have l2 := r2.lines_le; simp only [List.length_cons] at *; omega,
            ⟨by change k' + 1 < (s1.2 :: (emitPairAddPass s1.1 rest).2).length
                simp only [List.length_cons]; have := hb'.1; omega,
             fun hk' => hb'.2.1 (by simpa [emitPairAddPass] using hk'), fun j hj hne => by
               cases j with
               | zero => exact ⟨r2.idx, r2.hasEq.mono hp'⟩
               | succ j' => exact hb'.2.2 j' (by simpa [emitPairAddPass] using hj) (by omega)⟩, hK'⟩

private theorem ht_emitPairAddPass_depth {R : Type} {V : Nat} :
    ∀ (ws : List Nat) (b s_b : AlgBuilder R V) (Kws : Nat),
      (emitPairAddPass b ws).1.IsPrefix s_b → algGatesValid 0 s_b.gates = true →
      (∀ w ∈ ws, s_b.wireDepth w ≤ Kws) → ∀ u ∈ (emitPairAddPass b ws).2, s_b.wireDepth u ≤ Kws + 1
  | [], _, _, _, _, _, _, _, hu => nomatch hu
  | [_], _, _, _, _, _, hd, _, hu => by
      dsimp only [emitPairAddPass] at hu; rcases List.mem_singleton.mp hu with rfl
      exact Nat.le_trans (hd _ List.mem_cons_self) (Nat.le_succ _)
  | a :: b₀ :: rest, b, s_b, Kws, hp, hwf, hd, u, hu => by
      dsimp only [emitPairAddPass] at hu ⊢
      let s1 := b.emitAdd a b₀; have hp1 : s1.1.IsPrefix s_b := (ht_emitPairAddPass_pref s1.1 rest).trans hp
      rcases List.mem_cons.mp hu with rfl | htl
      · have hg := ht_ab_pref_gate hp1 (ht_emitAdd_gate b a b₀).1
        rw [wireDepth_of_getElem?_bin false s_b hwf hg]
        exact Nat.succ_le_succ (max_le (hd a List.mem_cons_self) (hd b₀ (by simp)))
      · exact ht_emitPairAddPass_depth rest s1.1 s_b Kws hp hwf (fun w hw => hd w (by simp [hw])) u htl

private theorem pcBalSumLoopBasis_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (t : Nat) (ws : List Nat) (b : AlgBuilder R n) (s : PCState R n hyps),
      (emitBalSumLoop t b ws).1.IsPrefix s.b → (∀ w ∈ ws, w < b.gates.length) →
      ∀ (z00 iz0 k₀ tgt : Nat), z00 < s.b.gates.length → s.b.gates[z00]? = some (.add 0 0) →
      s.HasEq iz0 z00 0 → tgt < s.b.gates.length → PCListBasis s ws k₀ tgt →
      ∀ (Kall Kws : Nat), AllWireDepthBounded s.b (max Kall (Kws + t)) → (∀ w ∈ ws, s.b.wireDepth w ≤ Kws) →
      ∃ s' : PCState R n hyps, ∃ k' : Nat, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + 2 * t ∧
        s'.lines.length ≤ s.lines.length + (2 * ws.length + 7 * t) ∧
        PCListBasis s' (emitBalSumLoop t b ws).2 k' tgt ∧ AllWireDepthBounded s'.b (max Kall (Kws + t))
  | 0, _, _, s, _, _, _, _, k₀, _, _, _, _, _, hb, _, _, hK, _ =>
      ⟨s, k₀, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _, hb, hK⟩
  | t + 1, ws, b, s, hp, hws, z00, iz0, k₀, tgt, hz_lt, hg_z, heq_z, htgt, hb, Kall, Kws, hK, hdws => by
      let p := emitPairAddPass b ws; have hp_p : p.1.IsPrefix s.b := (ht_emitBalSumLoop_pref t p.1 p.2).trans hp
      obtain ⟨s1, k1, hp1, hg1, hl1, hb1, hK1'⟩ := pcPairAddPassBasis_prop ws.length ws (Nat.le_refl _) b s
        hp_p hws z00 iz0 k₀ tgt hz_lt hg_z heq_z htgt hb (max Kall (Kws + (t + 1))) Kws (hk_weaken _ (by omega) hK) hdws
      have hd_p : ∀ w ∈ p.2, s1.b.wireDepth w ≤ Kws + 1 := fun w hw => by
        rw [wireDepth_eq_of_isPrefix hp1.1
          (Nat.lt_of_lt_of_le (ht_emitPairAddPass_mem_lt b ws hws w hw) hp_p.length_le)]
        exact ht_emitPairAddPass_depth ws b s.b Kws hp_p s.wf hdws w hw
      obtain ⟨s', k', hp', hg', hl', hb', hK'⟩ := pcBalSumLoopBasis_prop t p.2 p.1 s1 (hp.trans hp1.1)
        (ht_emitPairAddPass_mem_lt b ws hws) z00 iz0 k1 tgt (PCState.pref_lt hp1 hz_lt) (PCState.pref_gate hp1 hg_z)
        (heq_z.mono hp1) (PCState.pref_lt hp1 htgt) hb1 Kall (Kws + 1) (hk_weaken _ (by omega) hK1') hd_p
      have hl : p.2.length = (ws.length + 1) / 2 := ht_emitPairAddPass_len b ws
      exact ⟨s', k', hp1.trans hp', by omega, by omega, hb', hk_weaken (max Kall (Kws + (t + 1))) (by omega) hK'⟩

private theorem list_getElem_idx0 {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length) (h0 : i = 0) :
    xs[i]'hi = xs[0]'(by omega) := by subst h0; rfl

/-- Extract a single non-zero term from a balanced sum `emitBalSum b ws` when every other entry
is provably `0` (`O(log L)` gates, `O(L)` lines, `O(log L)` depth increase). -/
noncomputable def pcBalSum_single {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (b : AlgBuilder R n) (ws : List Nat) (k₀ : Nat)
    (hp : (emitBalSum b ws).1.IsPrefix s.b) (hws : ∀ w ∈ ws, w < b.gates.length)
    (hk₀ : k₀ < ws.length) (idxZero : Nat → Nat)
    (h0 : ∀ k (hk : k < ws.length), k ≠ k₀ → s.HasEq (idxZero k) (ws[k]'hk) 0)
    {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall) (hdws : ∀ w ∈ ws, s.b.wireDepth w ≤ Kws) :
    PCBnd s (emitBalSum b ws).2 (ws[k₀]'hk₀)
      (2 * Nat.log2 ws.length + 3) (2 * ws.length + 7 * Nat.log2 ws.length + 9)
      (max Kall (Kws + Nat.log2 ws.length + 1)) :=
  match ws with
  | [] => False.elim (Nat.not_lt_zero _ hk₀)
  | w₀ :: tl => by
      refine pcbOfExists ?_
      let ws' := w₀ :: tl; have hd0 : s.b.wireDepth 0 = 0 := (pcSeeded_base_depth s.seeded).1
      let lu := pcLeftUnitEmit false s 0 (pcZeroLt s) (Kw := 0) hK (by rw [hd0])
      let s1 := lu.bnd.res.s; let t := Nat.log2 ws'.length + 1
      have hK1 : AllWireDepthBounded s1.b (max Kall (Kws + t)) :=
        hk_weaken (max Kall (Kws + t)) (by dsimp only [t, ws']; omega) lu.bnd.allDepth
      have htgt_lt : (ws'[k₀]'hk₀) < s1.b.gates.length := PCState.pref_lt lu.bnd.res.pref
        (Nat.lt_of_lt_of_le (hws _ (List.getElem_mem hk₀)) ((ht_emitBalSumLoop_pref t b ws').trans hp).length_le)
      let req0 := pcRefl s1 (ws'[k₀]'hk₀) htgt_lt; let s2 := req0.s; let h12 := lu.bnd.res.pref.trans req0.pref
      have hb_in : PCListBasis s2 ws' k₀ (ws'[k₀]'hk₀) :=
        ⟨hk₀, fun _ => ⟨req0.idx, req0.hasEq⟩, fun k hk hne => ⟨idxZero k, (h0 k hk hne).mono h12⟩⟩
      obtain ⟨s', k', hp', hg', hl', hb', hK'⟩ := pcBalSumLoopBasis_prop t ws' b s2 (hp.trans h12.1) hws
        lu.lhs lu.bnd.res.idx k₀ (ws'[k₀]'hk₀) (PCState.pref_lt req0.pref lu.lhs_lt)
        (PCState.pref_gate req0.pref lu.lhs_gate) (lu.bnd.res.hasEq.mono req0.pref)
        (PCState.pref_lt req0.pref htgt_lt) hb_in Kall Kws hK1 (fun w hw => by
          have hw_lt := Nat.lt_of_lt_of_le (hws w hw) ((ht_emitBalSumLoop_pref t b ws').trans hp).length_le
          rw [wireDepth_eq_of_isPrefix h12.1 hw_lt]; exact hdws w hw)
      have hlen1 := ht_emitBalSumLoop_len_one t b ws' (by simp [ws']) (Nat.le_of_lt Nat.lt_log2_self)
      have hk'0 : k' = 0 := by have := hb'.1; rw [hlen1] at this; omega
      have hget : (emitBalSumLoop t b ws').2[k']'hb'.1 = (emitBalSum b ws').2 :=
        (list_getElem_idx0 _ hb'.1 hk'0).trans (ht_emitBalSum_get b w₀ tl hlen1)
      have hlt_lhs : (emitBalSum b ws').2 < s'.b.gates.length := by
        rw [← hget]
        exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t b ws' hws _ (List.getElem_mem hb'.1))
          (hp.trans (h12.trans hp').1).length_le
      have hlt_rhs : (ws'[k₀]'hk₀) < s'.b.gates.length := PCState.pref_lt hp' (PCState.pref_lt req0.pref htgt_lt)
      obtain ⟨idxOut, heqOut⟩ := hb'.2.1 hb'.1; rw [hget] at heqOut
      have g1 := lu.bnd.res.gates_le; have g2 := req0.gates_le
      have l1 := lu.bnd.res.lines_le; have l2 := req0.lines_le
      dsimp only [s1, s2, t, ws'] at g2 l2 hg' hl' hK'
      exact ⟨s', h12.trans hp', by omega, by omega, hlt_lhs, hlt_rhs, ⟨idxOut, heqOut⟩, hK'⟩

private theorem ht_emitPairAddPass_gates_le {R : Type} {V : Nat} :
    ∀ (ws : List Nat) (b : AlgBuilder R V), (emitPairAddPass b ws).1.gates.length ≤ b.gates.length + ws.length / 2
  | [], b => by simp [emitPairAddPass]
  | [_], b => by simp [emitPairAddPass]
  | w₁ :: w₂ :: rest, b => by
      dsimp only [emitPairAddPass, List.length_cons]; have ih := ht_emitPairAddPass_gates_le rest (b.emitAdd w₁ w₂).1
      have hs1 : (b.emitAdd w₁ w₂).1.gates.length = b.gates.length + 1 := by simp [AlgBuilder.emitAdd, AlgBuilder.push]
      omega

private theorem ht_emitBalSumLoop_gates_le {R : Type} {V : Nat} :
    ∀ (t : Nat) (ws : List Nat) (b : AlgBuilder R V),
      (emitBalSumLoop t b ws).1.gates.length ≤ b.gates.length + ws.length
  | 0, _, b => by simp [emitBalSumLoop]
  | t + 1, ws, b => by
      dsimp only [emitBalSumLoop]; have h1 := ht_emitPairAddPass_gates_le ws b
      have h2 := ht_emitBalSumLoop_gates_le t (emitPairAddPass b ws).2 (emitPairAddPass b ws).1
      have hlen := ht_emitPairAddPass_len b ws; omega

private theorem ht_emitBalSumLoop_singleton_get {R : Type} {V : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (w : Nat), (emitBalSumLoop t b [w]).2 = [w]
  | 0, _, _ => rfl
  | t + 1, b, w => ht_emitBalSumLoop_singleton_get t b w

/-- Emit pairwise additions `ws₁[k] + ws₂[k]` across two equal-length wire lists. -/
def emitZipAdd {R : Type} {V : Nat} : AlgBuilder R V → List Nat → List Nat → AlgBuilder R V × List Nat
  | b, [], _ => (b, [])
  | b, _, [] => (b, [])
  | b, a :: as, c :: cs => let s1 := b.emitAdd a c; let s2 := emitZipAdd s1.1 as cs; (s2.1, s1.2 :: s2.2)

private theorem ht_emitZipAdd_len {R : Type} {V : Nat} :
    ∀ (b : AlgBuilder R V) (ws₁ ws₂ : List Nat), (emitZipAdd b ws₁ ws₂).2.length = min ws₁.length ws₂.length
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | b, _ :: as, _ :: cs => by dsimp only [emitZipAdd, List.length_cons]; rw [ht_emitZipAdd_len _ as cs]; omega

private theorem ht_emitZipAdd_pref {R : Type} {V : Nat} :
    ∀ (b : AlgBuilder R V) (ws₁ ws₂ : List Nat), b.IsPrefix (emitZipAdd b ws₁ ws₂).1
  | b, [], _ => AlgBuilder.IsPrefix.refl b
  | b, _ :: _, [] => AlgBuilder.IsPrefix.refl b
  | b, a :: as, c :: cs => (ht_emitAdd_pref b a c).trans (ht_emitZipAdd_pref _ as cs)

private theorem ht_push_wireDepth {R : Type} {V : Nat} (b : AlgBuilder R V) (g : AlgGate R V) :
    (b.push g).1.wireDepth (b.push g).2 = evalGateDepth (evalGateDepths [] b.gates) g := by
  unfold AlgBuilder.push AlgBuilder.wireDepth; dsimp only; rw [ht_evalGateDepths_append, evalGateDepths, evalGateDepths]
  have hl : (evalGateDepths [] b.gates).length = b.gates.length := by
    rw [ht_evalGateDepths_len, List.length_nil, Nat.zero_add]
  rw [← hl]; simp [List.getD_eq_getElem?_getD]

private theorem ht_emitZipAdd_valid_depth {R : Type} [CommRing R] {V : Nat} :
    ∀ (ws₁ ws₂ : List Nat) (b : AlgBuilder R V) (Kall Kws : Nat),
      algGatesValid 0 b.gates = true → AllWireDepthBounded b Kall →
      (∀ w ∈ ws₁, w < b.gates.length ∧ b.wireDepth w ≤ Kws) →
      (∀ w ∈ ws₂, w < b.gates.length ∧ b.wireDepth w ≤ Kws) →
      let res := emitZipAdd b ws₁ ws₂
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧
      res.1.gates.length ≤ b.gates.length + min ws₁.length ws₂.length ∧
      AllWireDepthBounded res.1 (max Kall (Kws + 1)) ∧
      ∀ w ∈ res.2, w < res.1.gates.length ∧ res.1.wireDepth w ≤ Kws + 1
  | [], _, b, _, _, hwf, hK, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, hwf, Nat.le_refl _,
       allWireDepthBounded_weaken (le_max_left _ _) hK, fun _ h => nomatch h⟩
  | _ :: _, [], b, _, _, hwf, hK, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, hwf, Nat.le_refl _,
       allWireDepthBounded_weaken (le_max_left _ _) hK, fun _ h => nomatch h⟩
  | a :: as, c :: cs, b, Kall, Kws, hwf, hK, h1, h2 => by
      dsimp only [emitZipAdd]; have ha := h1 a List.mem_cons_self; have hc := h2 c List.mem_cons_self
      have hdnew : evalGateDepth (evalGateDepths [] b.gates) (@AlgGate.add R V a c) ≤ Kws + 1 :=
        Nat.succ_le_succ (max_le ha.2 hc.2)
      let s1 := b.emitAdd a c; have hp1 : b.IsPrefix s1.1 := ht_emitAdd_pref b a c
      have hwf1 : algGatesValid 0 s1.1.gates = true := algGatesValid_emitAdd hwf ha.1 hc.1
      have hK1 := allWireDepthBounded_push hK (@AlgGate.add R V a c) hdnew
      have ih := ht_emitZipAdd_valid_depth as cs s1.1 (max Kall (Kws + 1)) Kws hwf1 hK1
        (fun w hw => let h := h1 w (by simp [hw]); ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1 h.1 h.2)
        (fun w hw => let h := h2 w (by simp [hw]); ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1 h.1 h.2)
      have hmax : max (max Kall (Kws + 1)) (Kws + 1) = max Kall (Kws + 1) := by omega
      have hs1_len : s1.1.gates.length = b.gates.length + 1 := by simp [s1, AlgBuilder.emitAdd, AlgBuilder.push]
      have ih_len := ih.2.2.1; dsimp only [s1] at hs1_len ih_len
      refine ⟨hp1.trans ih.1, ih.2.1, by simp only [List.length_cons] at *; omega, hmax ▸ ih.2.2.2.1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | htl
      · have hslt := (ht_emitAdd_gate b a c).2
        refine ⟨Nat.lt_of_lt_of_le hslt ih.1.length_le, ?_⟩
        rw [wireDepth_eq_of_isPrefix ih.1 hslt]; exact (ht_push_wireDepth b (@AlgGate.add R V a c)).trans_le hdnew
      · exact ih.2.2.2.2 u htl

private theorem ht_emitZipAdd_gate {R : Type} {V : Nat} :
    ∀ (ws₁ ws₂ : List Nat) (b s_b : AlgBuilder R V), (emitZipAdd b ws₁ ws₂).1.IsPrefix s_b →
      ∀ (k : Nat) (h1 : k < ws₁.length) (h2 : k < ws₂.length) (hz : k < (emitZipAdd b ws₁ ws₂).2.length),
        s_b.gates[(emitZipAdd b ws₁ ws₂).2[k]'hz]? = some (.add (ws₁[k]'h1) (ws₂[k]'h2))
  | [], _, _, _, _, _, h1, _, _ => False.elim (Nat.not_lt_zero _ h1)
  | _ :: _, [], _, _, _, _, _, h2, _ => False.elim (Nat.not_lt_zero _ h2)
  | a :: as, c :: cs, b, s_b, hp, k, h1, h2, hz => by
      dsimp only [emitZipAdd] at hp hz ⊢
      let s1 := b.emitAdd a c; have hp1 : s1.1.IsPrefix s_b := (ht_emitZipAdd_pref s1.1 as cs).trans hp
      cases k with
      | zero => exact ht_ab_pref_gate hp1 (ht_emitAdd_gate b a c).1
      | succ k' =>
          exact ht_emitZipAdd_gate as cs s1.1 s_b hp k' (by simpa using h1) (by simpa using h2) (by simpa using hz)

private theorem pcPairAddPass_zipAdd_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (m : Nat) (ws₁ ws₂ wsZ pMid : List Nat), ws₁.length ≤ m → ws₁.length = ws₂.length → wsZ.length = ws₁.length →
      ∀ (b₁ b₂ bZ : AlgBuilder R n) (s : PCState R n hyps),
        (emitPairAddPass b₁ ws₁).1.IsPrefix s.b → (emitPairAddPass b₂ ws₂).1.IsPrefix s.b →
        (emitPairAddPass bZ wsZ).1.IsPrefix s.b → (∀ w ∈ ws₁, w < b₁.gates.length) →
        (∀ w ∈ ws₂, w < b₂.gates.length) → (∀ w ∈ wsZ, w < bZ.gates.length) →
        pMid.length = (emitPairAddPass b₁ ws₁).2.length → (∀ w ∈ pMid, w < s.b.gates.length) →
        (∀ k (h1 : k < ws₁.length) (h2 : k < ws₂.length) (hz : k < wsZ.length),
          s.b.gates[wsZ[k]'hz]? = some (.add (ws₁[k]'h1) (ws₂[k]'h2))) →
        (∀ k (h1 : k < (emitPairAddPass b₁ ws₁).2.length) (h2 : k < (emitPairAddPass b₂ ws₂).2.length)
          (hm : k < pMid.length),
          s.b.gates[pMid[k]'hm]? = some (.add ((emitPairAddPass b₁ ws₁).2[k]'h1) ((emitPairAddPass b₂ ws₂).2[k]'h2))) →
        ∀ (Kall Kws : Nat), AllWireDepthBounded s.b (max Kall (Kws + 3)) →
        (∀ w ∈ ws₁, s.b.wireDepth w ≤ Kws) → (∀ w ∈ ws₂, s.b.wireDepth w ≤ Kws) →
        ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + 10 * (ws₁.length / 2) ∧
          s'.lines.length ≤ s.lines.length + (19 * (ws₁.length / 2) + 1) ∧
          PCListEq s' pMid (emitPairAddPass bZ wsZ).2 ∧ AllWireDepthBounded s'.b (max Kall (Kws + 3))
  | 0, ws₁, ws₂, wsZ, pMid, hm, h12, hZ1, _, _, _, s, _, _, _, _, _, _, hpMidLen, _, _, _, _, _, hK, _, _ => by
      have h0 : ws₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : ws₂ = [] := List.eq_nil_of_length_eq_zero (by rw [h0] at h12; exact h12.symm)
      have hz : wsZ = [] := List.eq_nil_of_length_eq_zero (by rw [h0] at hZ1; exact hZ1)
      have hp : pMid = [] := by subst h0; simp [emitPairAddPass] at hpMidLen; exact hpMidLen
      subst h0 h2 hz hp; exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _,
        ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
  | m + 1, ws₁, ws₂, wsZ, pMid, hm, h12, hZ1, b₁, b₂, bZ, s, hp₁, hp₂, hpZ,
      hws₁, hws₂, hwsZ, hpMidLen, hpMidLt, hZgate, hMgate, Kall, Kws, hK, hd1, hd2 => by
      rcases ws₁ with _ | ⟨a₁, _ | ⟨b₁', r₁⟩⟩
      · have h2 : ws₂ = [] := List.eq_nil_of_length_eq_zero (by simp at h12; exact h12.symm)
        have hz : wsZ = [] := by simp at hZ1; exact hZ1
        have hp : pMid = [] := by simp [emitPairAddPass] at hpMidLen; exact hpMidLen
        subst h2 hz hp; exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _,
          ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
      · rcases ws₂ with _ | ⟨a₂, _ | _⟩ <;> try (exfalso; simp only [List.length_nil, List.length_cons] at h12; omega)
        rcases wsZ with _ | ⟨az, _ | _⟩ <;> try (exfalso; simp only [List.length_nil, List.length_cons] at hZ1; omega)
        rcases pMid with _ | ⟨pm, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons, emitPairAddPass] at hpMidLen; omega)
        have hm0 := hMgate 0 (by simp [emitPairAddPass]) (by simp [emitPairAddPass]) (by simp)
        have hz0 := hZgate 0 (by simp) (by simp) (by simp)
        dsimp only [emitPairAddPass, List.getElem_cons_zero] at hm0 hz0 ⊢
        let rs := pcSameGate s (hpMidLt pm List.mem_cons_self)
          (Nat.lt_of_lt_of_le (hwsZ az List.mem_cons_self) hpZ.length_le) (by rw [hm0, hz0]; rfl)
        have hrb : rs.s.b = s.b := pcZeroGates_b_eq rs.pref rs.gates_le
        exact ⟨rs.s, rs.pref, by have g1 := rs.gates_le; omega, by have l1 := rs.lines_le; omega,
          ⟨rfl, fun k h₁ _ => by cases k; exact ⟨rs.idx, rs.hasEq⟩; simp at h₁⟩, hrb ▸ hK⟩
      · rcases ws₂ with _ | ⟨a₂, _ | ⟨b₂', r₂⟩⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at h12; omega)
        rcases wsZ with _ | ⟨az, _ | ⟨bz, rZ⟩⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hZ1; omega)
        rcases pMid with _ | ⟨pm, tlM⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons, emitPairAddPass] at hpMidLen; omega)
        let s1 := b₁.emitAdd a₁ b₁'; let s2 := b₂.emitAdd a₂ b₂'; let sZ := bZ.emitAdd az bz
        have hs1 : s1.1.IsPrefix s.b := (ht_emitPairAddPass_pref s1.1 r₁).trans hp₁
        have hs2 : s2.1.IsPrefix s.b := (ht_emitPairAddPass_pref s2.1 r₂).trans hp₂
        have hsZ : sZ.1.IsPrefix s.b := (ht_emitPairAddPass_pref sZ.1 rZ).trans hpZ
        have ha1_lt := ht_emitAdd_pref b₁ a₁ b₁'; have ha2_lt := ht_emitAdd_pref b₂ a₂ b₂'
        have haZ_lt := ht_emitAdd_pref bZ az bz
        let rsw := pcAddFourSwapWires s (hpMidLt pm List.mem_cons_self)
          (Nat.lt_of_lt_of_le (ht_emitAdd_gate b₁ a₁ b₁').2 hs1.length_le)
          (Nat.lt_of_lt_of_le (hws₁ a₁ List.mem_cons_self) (ha1_lt.trans hs1).length_le)
          (Nat.lt_of_lt_of_le (hws₁ b₁' (by simp)) (ha1_lt.trans hs1).length_le)
          (Nat.lt_of_lt_of_le (ht_emitAdd_gate b₂ a₂ b₂').2 hs2.length_le)
          (Nat.lt_of_lt_of_le (hws₂ a₂ List.mem_cons_self) (ha2_lt.trans hs2).length_le)
          (Nat.lt_of_lt_of_le (hws₂ b₂' (by simp)) (ha2_lt.trans hs2).length_le)
          (Nat.lt_of_lt_of_le (ht_emitAdd_gate bZ az bz).2 hsZ.length_le)
          (Nat.lt_of_lt_of_le (hwsZ az List.mem_cons_self) (haZ_lt.trans hsZ).length_le)
          (Nat.lt_of_lt_of_le (hwsZ bz (by simp)) (haZ_lt.trans hsZ).length_le)
          (hMgate 0 (by simp [emitPairAddPass]) (by simp [emitPairAddPass]) (by simp))
          (ht_ab_pref_gate hs1 (ht_emitAdd_gate b₁ a₁ b₁').1) (ht_ab_pref_gate hs2 (ht_emitAdd_gate b₂ a₂ b₂').1)
          (ht_ab_pref_gate hsZ (ht_emitAdd_gate bZ az bz).1) (hZgate 0 (by simp) (by simp) (by simp))
          (hZgate 1 (by simp) (by simp) (by simp)) hK (hd1 a₁ List.mem_cons_self) (hd1 b₁' (by simp))
          (hd2 a₂ List.mem_cons_self) (hd2 b₂' (by simp))
        have hr₁ : ∀ w ∈ r₁, w < s1.1.gates.length := fun w hw =>
          Nat.lt_of_lt_of_le (hws₁ w (by simp [hw])) ha1_lt.length_le
        have hr₂ : ∀ w ∈ r₂, w < s2.1.gates.length := fun w hw =>
          Nat.lt_of_lt_of_le (hws₂ w (by simp [hw])) ha2_lt.length_le
        have hrZ : ∀ w ∈ rZ, w < sZ.1.gates.length := fun w hw =>
          Nat.lt_of_lt_of_le (hwsZ w (by simp [hw])) haZ_lt.length_le
        let s'1 := rsw.res.s; let hp'1 := rsw.res.pref; dsimp only [s1, s2, sZ] at hr₁ hr₂ hrZ
        obtain ⟨s', hp', hg', hl', heq', hK'⟩ := pcPairAddPass_zipAdd_prop m r₁ r₂ rZ tlM
          (by simp only [List.length_cons] at hm; omega) (by simp only [List.length_cons] at h12; omega)
          (by simp only [List.length_cons] at hZ1; omega) s1.1 s2.1 sZ.1 s'1
          (hp₁.trans hp'1.1) (hp₂.trans hp'1.1) (hpZ.trans hp'1.1) hr₁ hr₂ hrZ
          (by dsimp only [s1] at *; simp only [emitPairAddPass, List.length_cons] at hpMidLen; omega)
          (fun w hw => PCState.pref_lt hp'1 (hpMidLt w (List.mem_cons_of_mem _ hw)))
          (fun k _ _ _ => PCState.pref_gate hp'1 (hZgate (k + 2)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)))
          (fun k _ _ _ => PCState.pref_gate hp'1 (hMgate (k + 1)
            (by dsimp only [s1] at *; simp only [emitPairAddPass, List.length_cons]; omega)
            (by dsimp only [s2] at *; simp only [emitPairAddPass, List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)))
          Kall Kws (hk_weaken (max Kall (Kws + 3)) (by omega) rsw.allDepth)
          (fun w hw =>
            (ht_wireDepth_pref_lt (ha1_lt.trans hs1) hp'1.1 (hws₁ w (by simp [hw])) (hd1 w (by simp [hw]))).2)
          (fun w hw =>
            (ht_wireDepth_pref_lt (ha2_lt.trans hs2) hp'1.1 (hws₂ w (by simp [hw])) (hd2 w (by simp [hw]))).2)
        have hdiv : (a₁ :: b₁' :: r₁).length / 2 = r₁.length / 2 + 1 := by simp only [List.length_cons]; omega
        refine ⟨s', hp'1.trans hp', by have g1 := rsw.res.gates_le; dsimp only [s'1] at hg'; omega,
          by have l1 := rsw.res.lines_le; dsimp only [s'1] at hl'; omega,
          ⟨by simp only [emitPairAddPass, List.length_cons]; have := heq'.1; dsimp only [sZ] at this; omega,
           fun k h₁ h₂ => ?_⟩, hK'⟩
        cases k with
        | zero => dsimp only [List.getElem_cons_zero, emitPairAddPass]; exact ⟨rsw.res.idx, rsw.res.hasEq.mono hp'⟩
        | succ k' => exact heq'.2 k' (by simpa using h₁) (by simpa [emitPairAddPass] using h₂)

private theorem pcBalSumLoop_add_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (t : Nat) (ws₁ ws₂ wsZ : List Nat) (b₁ b₂ bZ : AlgBuilder R n) (s : PCState R n hyps)
      (h12 : ws₁.length = ws₂.length) (hZ1 : wsZ.length = ws₁.length)
      (hpos : 1 ≤ ws₁.length) (hle : ws₁.length ≤ 2 ^ t),
      (emitBalSumLoop t b₁ ws₁).1.IsPrefix s.b → (emitBalSumLoop t b₂ ws₂).1.IsPrefix s.b →
      (emitBalSumLoop t bZ wsZ).1.IsPrefix s.b → (∀ w ∈ ws₁, w < b₁.gates.length) →
      (∀ w ∈ ws₂, w < b₂.gates.length) → (∀ w ∈ wsZ, w < bZ.gates.length) →
      (∀ k (h1 : k < ws₁.length) (h2 : k < ws₂.length) (hz : k < wsZ.length),
        s.b.gates[wsZ[k]'hz]? = some (.add (ws₁[k]'h1) (ws₂[k]'h2))) →
      ∀ (sum12 Kall Kws : Nat), sum12 < s.b.gates.length →
        s.b.gates[sum12]? = some (.add
          ((emitBalSumLoop t b₁ ws₁).2[0]'(by rw [ht_emitBalSumLoop_len_one t b₁ ws₁ hpos hle]; decide))
          ((emitBalSumLoop t b₂ ws₂).2[0]'(by
            rw [ht_emitBalSumLoop_len_one t b₂ ws₂ (by rw [← h12]; exact hpos) (by rw [← h12]; exact hle)]; decide))) →
        AllWireDepthBounded s.b (max Kall (Kws + t + 3)) →
        (∀ w ∈ ws₁, s.b.wireDepth w ≤ Kws) → (∀ w ∈ ws₂, s.b.wireDepth w ≤ Kws) →
        ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + 16 * ws₁.length ∧
          s'.lines.length ≤ s.lines.length + 45 * ws₁.length + 2 ∧
          (∃ idx, s'.HasEq idx sum12 ((emitBalSumLoop t bZ wsZ).2[0]'(by
            rw [ht_emitBalSumLoop_len_one t bZ wsZ (by rw [hZ1]; exact hpos) (by rw [hZ1]; exact hle)]; decide))) ∧
          AllWireDepthBounded s'.b (max Kall (Kws + t + 3))
  | 0, ws₁, ws₂, wsZ, b₁, b₂, bZ, s, h12, hZ1, hpos, hle, _, _, hpZ, _, _, hwsZ,
      hZgate, sum12, Kall, Kws, hsum_lt, hsum_g, hK, _, _ => by
      rw [Nat.pow_zero] at hle; have hlen1 : ws₁.length = 1 := by omega
      have hlen2 : ws₂.length = 1 := (by omega); have hlenZ : wsZ.length = 1 := (by omega)
      have hz0 := hZgate 0 (by omega) (by omega) (by omega)
      have hzlt : wsZ[0]'(by omega) < s.b.gates.length := Nat.lt_of_lt_of_le (hwsZ _ (List.getElem_mem _)) hpZ.length_le
      have heq1 : (emitBalSumLoop 0 b₁ ws₁).2[0]'(by
          have := ht_emitBalSumLoop_len_one 0 b₁ ws₁ hpos hle; omega) = ws₁[0]'(by omega) := rfl
      have heq2 : (emitBalSumLoop 0 b₂ ws₂).2[0]'(by
          have := ht_emitBalSumLoop_len_one 0 b₂ ws₂ (by omega) (by omega); omega) = ws₂[0]'(by omega) := rfl
      have heqZ : (emitBalSumLoop 0 bZ wsZ).2[0]'(by
          have := ht_emitBalSumLoop_len_one 0 bZ wsZ (by omega) (by omega); omega) = wsZ[0]'(by omega) := rfl
      rw [heq1, heq2] at hsum_g; let rs := pcSameGate s hsum_lt hzlt (by rw [hsum_g, hz0])
      have hrb : rs.s.b = s.b := pcZeroGates_b_eq rs.pref rs.gates_le; rw [heqZ]
      exact ⟨rs.s, rs.pref, by have g1 := rs.gates_le; omega,
        by have l1 := rs.lines_le; omega, ⟨rs.idx, rs.hasEq⟩, hrb ▸ hK⟩
  | t + 1, ws₁, ws₂, wsZ, b₁, b₂, bZ, s, h12, hZ1, hpos, hle, hp₁, hp₂, hpZ, hws₁, hws₂, hwsZ,
      hZgate, sum12, Kall, Kws, hsum_lt, hsum_g, hK, hd1, hd2 => by
      by_cases hlen1 : ws₁.length = 1
      · rcases ws₁ with _ | ⟨a₁, _ | _⟩ <;> try (exfalso; simp only [List.length_nil, List.length_cons] at hlen1; omega)
        rcases ws₂ with _ | ⟨a₂, _ | _⟩ <;> try (exfalso; simp only [List.length_nil, List.length_cons] at h12; omega)
        rcases wsZ with _ | ⟨az, _ | _⟩ <;> try (exfalso; simp only [List.length_nil, List.length_cons] at hZ1; omega)
        have hz0 := hZgate 0 (by simp) (by simp) (by simp); dsimp only [List.getElem_cons_zero] at hz0
        have hzlt := Nat.lt_of_lt_of_le (hwsZ az List.mem_cons_self)
          ((ht_emitBalSumLoop_pref (t + 1) bZ [az]).trans hpZ).length_le
        simp only [ht_emitBalSumLoop_singleton_get, List.getElem_cons_zero] at hsum_g ⊢
        let rs := pcSameGate s hsum_lt hzlt (by rw [hsum_g, hz0])
        have hrb : rs.s.b = s.b := pcZeroGates_b_eq rs.pref rs.gates_le
        exact ⟨rs.s, rs.pref, by have g1 := rs.gates_le; omega,
          by have l1 := rs.lines_le; omega, ⟨rs.idx, rs.hasEq⟩, hrb ▸ hK⟩
      · have h2le : 2 ≤ ws₁.length := by omega
        let p₁ := emitPairAddPass b₁ ws₁; let p₂ := emitPairAddPass b₂ ws₂; let pz := emitPairAddPass bZ wsZ
        have hp_p₁ : p₁.1.IsPrefix s.b := (ht_emitBalSumLoop_pref t p₁.1 p₁.2).trans hp₁
        have hp_p₂ : p₂.1.IsPrefix s.b := (ht_emitBalSumLoop_pref t p₂.1 p₂.2).trans hp₂
        have hp_pZ : pz.1.IsPrefix s.b := (ht_emitBalSumLoop_pref t pz.1 pz.2).trans hpZ
        have hlen_p1 : p₁.2.length = (ws₁.length + 1) / 2 := ht_emitPairAddPass_len b₁ ws₁
        have hlen_p2 : p₂.2.length = (ws₂.length + 1) / 2 := ht_emitPairAddPass_len b₂ ws₂
        have hmem_p1 := ht_emitPairAddPass_mem_lt b₁ ws₁ hws₁; have hmem_p2 := ht_emitPairAddPass_mem_lt b₂ ws₂ hws₂
        have hd_p1 : ∀ w ∈ p₁.2, w < s.b.gates.length ∧ s.b.wireDepth w ≤ Kws + 1 := fun w hw =>
          ⟨Nat.lt_of_lt_of_le (hmem_p1 w hw) hp_p₁.length_le,
           ht_emitPairAddPass_depth ws₁ b₁ s.b Kws hp_p₁ s.wf hd1 w hw⟩
        have hd_p2 : ∀ w ∈ p₂.2, w < s.b.gates.length ∧ s.b.wireDepth w ≤ Kws + 1 := fun w hw =>
          ⟨Nat.lt_of_lt_of_le (hmem_p2 w hw) hp_p₂.length_le,
           ht_emitPairAddPass_depth ws₂ b₂ s.b Kws hp_p₂ s.wf hd2 w hw⟩
        let sZmid := emitZipAdd s.b p₁.2 p₂.2
        have hz_spec := ht_emitZipAdd_valid_depth p₁.2 p₂.2 s.b
          (max Kall (Kws + (t + 1) + 3)) (Kws + 1) s.wf hK hd_p1 hd_p2
        let sLoop := emitBalSumLoop t sZmid.1 sZmid.2
        have hL_wf := algGatesValid_emitBalSumLoop t sZmid.1 sZmid.2 hz_spec.2.1 (fun w hw => (hz_spec.2.2.2.2 w hw).1)
        have hL_depth := emitBalSumLoop_allDepth t sZmid.1 sZmid.2 (max (max Kall (Kws + (t + 1) + 3)) (Kws + 2))
          (Kws + 2) hz_spec.2.2.2.1 (fun w hw => ⟨(hz_spec.2.2.2.2 w hw).1, by have := (hz_spec.2.2.2.2 w hw).2; omega⟩)
        let sLift := s.liftEmit sLoop.1 (hz_spec.1.trans hL_wf.1) hL_wf.2.1
        let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = sLoop.1 := sLift.2.2.1
        have hK1 : AllWireDepthBounded s1.b (max Kall (Kws + (t + 1) + 3)) := by
          rw [hb1]; exact hk_weaken (max Kall (Kws + (t + 1) + 3)) (by omega) hL_depth.2.1
        obtain ⟨s2, hp2, hg2, hl2, heq_zp, hK2⟩ := pcPairAddPass_zipAdd_prop ws₁.length ws₁ ws₂ wsZ sZmid.2
          (Nat.le_refl _) h12 hZ1 b₁ b₂ bZ s1 (hp_p₁.trans hp1.1) (hp_p₂.trans hp1.1) (hp_pZ.trans hp1.1)
          hws₁ hws₂ hwsZ (by dsimp only [sZmid, p₁]; rw [ht_emitZipAdd_len, hlen_p1, hlen_p2, h12]; omega)
          (fun w hw => Nat.lt_of_lt_of_le (hz_spec.2.2.2.2 w hw).1 (by rw [hb1]; exact hL_wf.1.length_le))
          (fun k h1' h2' hz' => PCState.pref_gate hp1 (hZgate k h1' h2' hz'))
          (fun k h1' h2' hm' => by rw [hb1]; exact ht_emitZipAdd_gate p₁.2 p₂.2 s.b sLoop.1 hL_wf.1 k h1' h2' hm')
          (max Kall (Kws + (t + 1) + 3)) Kws (hk_weaken _ (by omega) hK1)
          (fun w hw => (ht_wireDepth_pref_lt ((ht_emitBalSumLoop_pref (t + 1) b₁ ws₁).trans hp₁) hp1.1
            (hws₁ w hw) (hd1 w hw)).2)
          (fun w hw => (ht_wireDepth_pref_lt ((ht_emitBalSumLoop_pref (t + 1) b₂ ws₂).trans hp₂) hp1.1
            (hws₂ w hw) (hd2 w hw)).2)
        have hpw : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
        have hm'pos : 1 ≤ p₁.2.length := by omega
        have hm'pow : p₁.2.length ≤ 2 ^ t := by rw [hlen_p1]; omega
        have hzp_len : sZmid.2.length = p₁.2.length := by
          dsimp only [sZmid]; rw [ht_emitZipAdd_len, hlen_p1, hlen_p2, h12, min_self]
        have hp2b : sLoop.1.IsPrefix s2.b := by rw [← hb1]; exact hp2.1
        have hz_lt_s3 : ∀ w ∈ sZmid.2, w < sZmid.1.gates.length := fun w hw => (hz_spec.2.2.2.2 w hw).1
        obtain ⟨s3, hp3, hg3, hl3, heq_cgr, hK3⟩ := pcBalSumLoopCongr_prop t sZmid.2 pz.2 sZmid.1 pz.1 s2
          hp2b (hpZ.trans (hp1.trans hp2).1) hz_lt_s3 (ht_emitPairAddPass_mem_lt bZ wsZ hwsZ)
          heq_zp (max Kall (Kws + (t + 1) + 3)) (hk_weaken _ (by omega) hK2)
        obtain ⟨s4, hp4, hg4, hl4, heq_ih, hK4⟩ := pcBalSumLoop_add_prop t p₁.2 p₂.2 sZmid.2 p₁.1 p₂.1 sZmid.1 s3
          (by omega) hzp_len hm'pos hm'pow (hp₁.trans (hp1.trans (hp2.trans hp3)).1)
          (hp₂.trans (hp1.trans (hp2.trans hp3)).1) (hp2b.trans hp3.1) hmem_p1 hmem_p2 hz_lt_s3
          (fun k h1' h2' hz' => ht_ab_pref_gate (hL_wf.1.trans (hp2b.trans hp3.1))
            (ht_emitZipAdd_gate p₁.2 p₂.2 s.b sZmid.1 (AlgBuilder.IsPrefix.refl _) k h1' h2' hz'))
          sum12 Kall (Kws + 1) (PCState.pref_lt (hp1.trans (hp2.trans hp3)) hsum_lt)
          (PCState.pref_gate (hp1.trans (hp2.trans hp3)) hsum_g) (hk_weaken _ (by omega) hK3)
          (fun w hw => (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (hp1.trans (hp2.trans hp3)).1
            (hd_p1 w hw).1 (hd_p1 w hw).2).2)
          (fun w hw => (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (hp1.trans (hp2.trans hp3)).1
            (hd_p2 w hw).1 (hd_p2 w hw).2).2)
        have hlenL1 := ht_emitBalSumLoop_len_one t sZmid.1 sZmid.2 (by omega) (by omega)
        have hlenPZ := ht_emitPairAddPass_len bZ wsZ
        have hlenL2 := ht_emitBalSumLoop_len_one t pz.1 pz.2 (by rw [hlenPZ, hZ1, ← hlen_p1]; exact hm'pos)
          (by rw [hlenPZ, hZ1, ← hlen_p1]; exact hm'pow)
        obtain ⟨i1, h1'⟩ := heq_ih
        obtain ⟨i2, h2'⟩ := heq_cgr.2 0 (by rw [hlenL1]; decide) (by rw [hlenL2]; decide)
        let rt := pcTrans s4 (PCState.pref_lt (hp1.trans (hp2.trans (hp3.trans hp4))) hsum_lt)
          (Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t pz.1 pz.2 (ht_emitPairAddPass_mem_lt bZ wsZ hwsZ) _
            (List.getElem_mem _)) (hpZ.trans (hp1.trans (hp2.trans (hp3.trans hp4))).1).length_le) h1' (h2'.mono hp4)
        have hrb_t : rt.s.b = s4.b := pcZeroGates_b_eq rt.pref rt.gates_le
        have hsz_1 : s1.b.gates.length ≤ s.b.gates.length + 2 * p₁.2.length := by
          have h1 : sLoop.1.gates.length ≤ sZmid.1.gates.length + sZmid.2.length :=
            ht_emitBalSumLoop_gates_le t sZmid.2 sZmid.1
          have h2 : sZmid.1.gates.length ≤ s.b.gates.length + min p₁.2.length p₂.2.length := hz_spec.2.2.1
          have h3 : min p₁.2.length p₂.2.length ≤ p₁.2.length := min_le_left _ _; rw [hb1]; omega
        have hl_1 : s1.lines.length = s.lines.length := congrArg List.length sLift.2.2.2
        have hadd_gl : 2 * ((ws₁.length + 1) / 2) + 10 * (ws₁.length / 2) + 16 * ((ws₁.length + 1) / 2) ≤
            16 * ws₁.length ∧ 19 * (ws₁.length / 2) + 1 + 2 * ((ws₁.length + 1) / 2) +
            (45 * ((ws₁.length + 1) / 2) + 2) + 1 ≤ 45 * ws₁.length + 2 := by
          rcases (by omega : ws₁.length = 2 ∨ ws₁.length = 3 ∨ ws₁.length = 4 ∨ 5 ≤ ws₁.length) with
            h | h | h | h <;> omega
        dsimp only [p₁, pz] at hg2 hl2 hg3 hl3 hg4 hl4 hsz_1; rw [hlen_p1] at hsz_1 hg4 hl4
        exact ⟨rt.s, hp1.trans (hp2.trans (hp3.trans (hp4.trans rt.pref))),
          by have g4 := hg4; have gt := rt.gates_le; omega, by have l4 := hl4; have lt := rt.lines_le; omega,
          ⟨rt.idx, rt.hasEq⟩, hrb_t ▸ hk_weaken (max Kall (Kws + (t + 1) + 3)) (by omega) hK4⟩

/-- Balanced-sum linearity (`O(L)` gates/lines, `O(log L)` depth): if `sum12` adds
`(emitBalSum b₁ ws₁).2` and `(emitBalSum b₂ ws₂).2`, and every entry `wsZ[k]` of an equal-length
list `wsZ` is `.add (ws₁[k]) (ws₂[k])`, then `sum12 = (emitBalSum bZ wsZ).2`. -/
noncomputable def pcBalSum_add {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (b₁ b₂ bZ : AlgBuilder R n) (ws₁ ws₂ wsZ : List Nat)
    (h12 : ws₁.length = ws₂.length) (hZ1 : wsZ.length = ws₁.length)
    (hp₁ : (emitBalSum b₁ ws₁).1.IsPrefix s.b) (hp₂ : (emitBalSum b₂ ws₂).1.IsPrefix s.b)
    (hpZ : (emitBalSum bZ wsZ).1.IsPrefix s.b) (hws₁ : ∀ w ∈ ws₁, w < b₁.gates.length)
    (hws₂ : ∀ w ∈ ws₂, w < b₂.gates.length) (hwsZ : ∀ w ∈ wsZ, w < bZ.gates.length)
    (hZgate : ∀ k (h1 : k < ws₁.length) (h2 : k < ws₂.length) (hz : k < wsZ.length),
      s.b.gates[wsZ[k]'hz]? = some (.add (ws₁[k]'h1) (ws₂[k]'h2)))
    (sum12 : Nat) (hsum_lt : sum12 < s.b.gates.length)
    (hsum_g : s.b.gates[sum12]? = some (.add (emitBalSum b₁ ws₁).2 (emitBalSum b₂ ws₂).2))
    {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hd1 : ∀ w ∈ ws₁, s.b.wireDepth w ≤ Kws) (hd2 : ∀ w ∈ ws₂, s.b.wireDepth w ≤ Kws) :
    PCBnd s sum12 (emitBalSum bZ wsZ).2 (16 * ws₁.length) (45 * ws₁.length + 2)
      (max Kall (Kws + Nat.log2 ws₁.length + 4)) :=
  match ws₁, ws₂, wsZ with
  | [], [], [] =>
      (⟨pcZeroAddWire s hsum_lt (pcZeroLt s) hsum_g (pcSeeded_const s.seeded).1, hK⟩ :
        PCBnd s sum12 0 0 1 Kall).weaken (by omega) (by omega) (le_max_left _ _)
  | [], _ :: _, _ => False.elim (by simp at h12) | _ :: _, [], _ => False.elim (by simp at h12)
  | [], [], _ :: _ => False.elim (by simp at hZ1) | _ :: _, _ :: _, [] => False.elim (by simp at hZ1)
  | w₁ :: tl₁, w₂ :: tl₂, az :: tlZ => by
      refine pcbOfExists ?_
      let ws₁' := w₁ :: tl₁; let ws₂' := w₂ :: tl₂; let wsZ' := az :: tlZ; let t := Nat.log2 ws₁'.length + 1
      have h1_len := ht_emitBalSumLoop_len_one t b₁ ws₁' (by simp [ws₁']) (Nat.le_of_lt Nat.lt_log2_self)
      have h2_len := ht_emitBalSumLoop_len_one _ b₂ ws₂' (by simp [ws₂']) (Nat.le_of_lt Nat.lt_log2_self)
      have hZ_len := ht_emitBalSumLoop_len_one _ bZ wsZ' (by simp [wsZ']) (Nat.le_of_lt Nat.lt_log2_self)
      have hrew2 : Nat.log2 ws₂'.length + 1 = t := by dsimp only [t]; rw [h12]
      have hrewZ : Nat.log2 wsZ'.length + 1 = t := by dsimp only [t]; rw [hZ1]
      have hg1 := ht_emitBalSum_get b₁ w₁ tl₁ h1_len
      have hg2 := ht_emitBalSum_loop_get b₂ w₂ tl₂ hrew2.symm (by rw [← hrew2]; exact h2_len)
      have hgZ := ht_emitBalSum_loop_get bZ az tlZ hrewZ.symm (by rw [← hrewZ]; exact hZ_len)
      rw [← hg1, ← hg2] at hsum_g
      have hp₂' : (emitBalSumLoop t b₂ ws₂').1.IsPrefix s.b := by rw [← hrew2]; exact hp₂
      have hpZ' : (emitBalSumLoop t bZ wsZ').1.IsPrefix s.b := by rw [← hrewZ]; exact hpZ
      obtain ⟨s', hp', hg', hl', ⟨idxOut, heqOut⟩, hK'⟩ := pcBalSumLoop_add_prop t ws₁' ws₂' wsZ' b₁ b₂ bZ s
        h12 hZ1 (by simp [ws₁']) (Nat.le_of_lt Nat.lt_log2_self) hp₁ hp₂' hpZ' hws₁ hws₂ hwsZ hZgate sum12 Kall Kws
        hsum_lt hsum_g (hk_weaken (max Kall (Kws + t + 3)) (by dsimp only [t]; omega) hK) hd1 hd2
      rw [hgZ] at heqOut
      have hlt_rhs : (emitBalSum bZ wsZ').2 < s'.b.gates.length := by
        rw [← hgZ]
        exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t bZ wsZ' hwsZ _ (List.getElem_mem _))
          (hpZ'.trans hp'.1).length_le
      dsimp only [t, ws₁', wsZ'] at hg' hl' hK' ⊢
      exact ⟨s', hp', hg', hl', PCState.pref_lt hp' hsum_lt, hlt_rhs, ⟨idxOut, heqOut⟩, hK'⟩

/-- Emit scalar left-multiplications `c * ws[k]` across a wire list. -/
def emitMapMulLeft {R : Type} {V : Nat} (b : AlgBuilder R V) (c : Nat) : List Nat → AlgBuilder R V × List Nat
  | [] => (b, [])
  | w :: ws => let s1 := b.emitMul c w; let s2 := emitMapMulLeft s1.1 c ws; (s2.1, s1.2 :: s2.2)

private theorem ht_emitMapMulLeft_len {R : Type} {V : Nat} (c : Nat) :
    ∀ (b : AlgBuilder R V) (ws : List Nat), (emitMapMulLeft b c ws).2.length = ws.length
  | _, [] => rfl
  | _, _ :: ws => by dsimp only [emitMapMulLeft, List.length_cons]; rw [ht_emitMapMulLeft_len c _ ws]

private theorem ht_emitMapMulLeft_pref {R : Type} {V : Nat} (c : Nat) :
    ∀ (b : AlgBuilder R V) (ws : List Nat), b.IsPrefix (emitMapMulLeft b c ws).1
  | b, [] => AlgBuilder.IsPrefix.refl b
  | _, w :: ws => AlgBuilder.IsPrefix.trans ⟨[.mul c w], rfl⟩ (ht_emitMapMulLeft_pref c _ ws)

private theorem ht_emitMapMulLeft_valid_depth {R : Type} [CommRing R] {V : Nat} (c : Nat) :
    ∀ (ws : List Nat) (b : AlgBuilder R V) (Kall Kc Kws : Nat),
      algGatesValid 0 b.gates = true → AllWireDepthBounded b Kall →
      c < b.gates.length → b.wireDepth c ≤ Kc →
      (∀ w ∈ ws, w < b.gates.length ∧ b.wireDepth w ≤ Kws) →
      let res := emitMapMulLeft b c ws
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧
      res.1.gates.length ≤ b.gates.length + ws.length ∧
      AllWireDepthBounded res.1 (max Kall (max Kc Kws + 1)) ∧
      ∀ w ∈ res.2, w < res.1.gates.length ∧ res.1.wireDepth w ≤ max Kc Kws + 1
  | [], b, _, _, _, hwf, hK, _, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, hwf, Nat.le_refl _,
       allWireDepthBounded_weaken (le_max_left _ _) hK, fun _ h => nomatch h⟩
  | w :: ws, b, Kall, Kc, Kws, hwf, hK, hc_lt, hdc, hws => by
      dsimp only [emitMapMulLeft]
      have hw := hws w List.mem_cons_self
      have hdnew : evalGateDepth (evalGateDepths [] b.gates) (@AlgGate.mul R V c w) ≤ max Kc Kws + 1 :=
        Nat.succ_le_succ (Nat.max_le.mpr ⟨le_trans hdc (le_max_left _ _), le_trans hw.2 (le_max_right _ _)⟩)
      let s1 := b.emitMul c w
      have hp1 : b.IsPrefix s1.1 := ⟨[.mul c w], rfl⟩
      have hwf1 := algGatesValid_emitMul hwf hc_lt hw.1
      have hK1 := allWireDepthBounded_push hK (@AlgGate.mul R V c w) hdnew
      have ih := ht_emitMapMulLeft_valid_depth c ws s1.1 (max Kall (max Kc Kws + 1)) Kc Kws hwf1 hK1
        (Nat.lt_of_lt_of_le hc_lt hp1.length_le) (by rw [wireDepth_eq_of_isPrefix hp1 hc_lt]; exact hdc)
        (fun u hu => let hu' := hws u (by simp [hu]); ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hp1 hu'.1 hu'.2)
      have hmax : max (max Kall (max Kc Kws + 1)) (max Kc Kws + 1) = max Kall (max Kc Kws + 1) := by omega
      have hs1_len : s1.1.gates.length = b.gates.length + 1 := by simp [s1, AlgBuilder.emitMul, AlgBuilder.push]
      have ih_len := ih.2.2.1; dsimp only [s1] at hs1_len ih_len
      refine ⟨hp1.trans ih.1, ih.2.1, by simp only [List.length_cons]; omega, hmax ▸ ih.2.2.2.1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | htl
      · have hslt := (ht_emitMul_gate b c w).2
        refine ⟨Nat.lt_of_lt_of_le hslt ih.1.length_le, ?_⟩
        rw [wireDepth_eq_of_isPrefix ih.1 hslt]; exact (ht_push_wireDepth b (@AlgGate.mul R V c w)).trans_le hdnew
      · exact ih.2.2.2.2 u htl

private theorem ht_emitMapMulLeft_gate {R : Type} {V : Nat} (c : Nat) :
    ∀ (ws : List Nat) (b s_b : AlgBuilder R V), (emitMapMulLeft b c ws).1.IsPrefix s_b →
      ∀ (k : Nat) (h1 : k < ws.length) (hm : k < (emitMapMulLeft b c ws).2.length),
        s_b.gates[(emitMapMulLeft b c ws).2[k]'hm]? = some (.mul c (ws[k]'h1))
  | [], _, _, _, _, h1, _ => False.elim (Nat.not_lt_zero _ h1)
  | w :: ws, b, s_b, hp, k, h1, hm => by
      dsimp only [emitMapMulLeft] at hp hm ⊢
      let s1 := b.emitMul c w; have hp1 : s1.1.IsPrefix s_b := (ht_emitMapMulLeft_pref c s1.1 ws).trans hp
      cases k with
      | zero => exact ht_ab_pref_gate hp1 (ht_emitMul_gate b c w).1
      | succ k' => exact ht_emitMapMulLeft_gate c ws s1.1 s_b hp k' (by simpa using h1) (by simpa using hm)

private theorem pcPairAddPass_mulLeft_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (m : Nat) (ws wsM pMid : List Nat) (c : Nat), ws.length ≤ m →
      wsM.length = ws.length → ∀ (b bM : AlgBuilder R n) (s : PCState R n hyps),
        (emitPairAddPass b ws).1.IsPrefix s.b → (emitPairAddPass bM wsM).1.IsPrefix s.b →
        (∀ w ∈ ws, w < b.gates.length) → (∀ w ∈ wsM, w < bM.gates.length) →
        pMid.length = (emitPairAddPass b ws).2.length → (∀ w ∈ pMid, w < s.b.gates.length) →
        (∀ k (h1 : k < ws.length) (hm : k < wsM.length), s.b.gates[wsM[k]'hm]? = some (.mul c (ws[k]'h1))) →
        (∀ k (h1 : k < (emitPairAddPass b ws).2.length) (hm : k < pMid.length),
          s.b.gates[pMid[k]'hm]? = some (.mul c ((emitPairAddPass b ws).2[k]'h1))) →
        ∀ (K : Nat), AllWireDepthBounded s.b K →
        ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
          s'.lines.length ≤ s.lines.length + (ws.length + 1) ∧
          PCListEq s' pMid (emitPairAddPass bM wsM).2 ∧ AllWireDepthBounded s'.b K
  | 0, ws, wsM, pMid, _, hm, hMlen, _, _, s, _, _, _, _, hpMLen, _, _, _, K, hK => by
      have h0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hm0 : wsM = [] := List.eq_nil_of_length_eq_zero (by rw [h0] at hMlen; exact hMlen)
      have hp0 : pMid = [] := by subst h0; simp [emitPairAddPass] at hpMLen; exact hpMLen
      subst h0 hm0 hp0; exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _,
        ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
  | m + 1, ws, wsM, pMid, c, hm, hMlen, b, bM, s, hp, hpM, hws, hwsM, hpMLen, hpMLt, hMg, hMidg, K, hK => by
      rcases ws with _ | ⟨a₁, _ | ⟨b₁, rest⟩⟩
      · have hm0 : wsM = [] := by simp at hMlen; exact hMlen
        have hp0 : pMid = [] := by simp [emitPairAddPass] at hpMLen; exact hpMLen
        subst hm0 hp0; exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _,
          ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
      · rcases wsM with _ | ⟨am, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hMlen; omega)
        rcases pMid with _ | ⟨pm, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons, emitPairAddPass] at hpMLen; omega)
        have hpm := hMidg 0 (by simp [emitPairAddPass]) (by simp)
        have ham := hMg 0 (by simp) (by simp)
        dsimp only [emitPairAddPass, List.getElem_cons_zero] at hpm ham ⊢
        let rs := pcSameGate s (hpMLt pm List.mem_cons_self)
          (Nat.lt_of_lt_of_le (hwsM am List.mem_cons_self) hpM.length_le) (by rw [hpm, ham]; rfl)
        have hrb : rs.s.b = s.b := pcZeroGates_b_eq rs.pref rs.gates_le
        exact ⟨rs.s, rs.pref, by have g1 := rs.gates_le; omega, by have l1 := rs.lines_le; omega,
          ⟨rfl, fun k h₁ _ => by have hk0 : k = 0 := (by simp at h₁; omega); subst hk0; exact ⟨rs.idx, rs.hasEq⟩⟩,
          hrb ▸ hK⟩
      · rcases wsM with _ | ⟨am, _ | ⟨bm, restM⟩⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hMlen; omega)
        rcases pMid with _ | ⟨pm, tlP⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons, emitPairAddPass] at hpMLen; omega)
        let s1 := b.emitAdd a₁ b₁; let sM := bM.emitAdd am bm
        have hs1 : s1.1.IsPrefix s.b := (ht_emitPairAddPass_pref s1.1 rest).trans hp
        have hsM : sM.1.IsPrefix s.b := (ht_emitPairAddPass_pref sM.1 restM).trans hpM
        let rld := pcLeftDistribWires s (hpMLt pm List.mem_cons_self)
          (Nat.lt_of_lt_of_le (ht_emitAdd_gate bM am bm).2 hsM.length_le)
          (hMidg 0 (by simp [emitPairAddPass]) (by simp))
          (ht_ab_pref_gate hs1 (ht_emitAdd_gate b a₁ b₁).1) (ht_ab_pref_gate hsM (ht_emitAdd_gate bM am bm).1)
          (hMg 0 (by simp) (by simp)) (hMg 1 (by simp) (by simp))
        have hr1 : ∀ w ∈ rest, w < s1.1.gates.length := fun w hw =>
          Nat.lt_of_lt_of_le (hws w (by simp [hw])) (ht_emitAdd_pref b a₁ b₁).length_le
        have hrM : ∀ w ∈ restM, w < sM.1.gates.length := fun w hw =>
          Nat.lt_of_lt_of_le (hwsM w (by simp [hw])) (ht_emitAdd_pref bM am bm).length_le
        have hrb : rld.s.b = s.b := pcZeroGates_b_eq rld.pref rld.gates_le
        dsimp only [s1, sM] at hr1 hrM
        obtain ⟨s', hp', hg', hl', heq', hK'⟩ := pcPairAddPass_mulLeft_prop m rest restM tlP c
          (by simp only [List.length_cons] at hm; omega) (by simp only [List.length_cons] at hMlen; omega)
          s1.1 sM.1 rld.s (hp.trans rld.pref.1) (hpM.trans rld.pref.1) hr1 hrM
          (by dsimp only [s1] at *; simp only [emitPairAddPass, List.length_cons] at hpMLen; omega)
          (fun w hw => PCState.pref_lt rld.pref (hpMLt w (List.mem_cons_of_mem _ hw)))
          (fun k _ _ => PCState.pref_gate rld.pref (hMg (k + 2)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)))
          (fun k _ _ => PCState.pref_gate rld.pref (hMidg (k + 1)
            (by dsimp only [s1] at *; simp only [emitPairAddPass, List.length_cons]; omega)
            (by simp only [List.length_cons]; omega))) K (hrb ▸ hK)
        refine ⟨s', rld.pref.trans hp', by have g1 := rld.gates_le; omega,
          by have l1 := rld.lines_le; simp only [List.length_cons] at *; omega,
          ⟨by simp only [emitPairAddPass, List.length_cons]; have := heq'.1; dsimp only [sM] at this; omega,
           fun k h₁ h₂ => ?_⟩, hK'⟩
        cases k with
        | zero => exact ⟨rld.idx, rld.hasEq.mono hp'⟩
        | succ k' => exact heq'.2 k' (by simpa using h₁) (by simpa [emitPairAddPass] using h₂)

private theorem pcBalSumLoop_mulLeft_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (t : Nat) (ws wsM : List Nat) (c : Nat) (b bM : AlgBuilder R n) (s : PCState R n hyps)
      (hlen : wsM.length = ws.length) (hpos : 1 ≤ ws.length) (hle : ws.length ≤ 2 ^ t),
      (emitBalSumLoop t b ws).1.IsPrefix s.b → (emitBalSumLoop t bM wsM).1.IsPrefix s.b →
      (∀ w ∈ ws, w < b.gates.length) → (∀ w ∈ wsM, w < bM.gates.length) →
      (∀ k (h1 : k < ws.length) (hm : k < wsM.length), s.b.gates[wsM[k]'hm]? = some (.mul c (ws[k]'h1))) →
      ∀ (mulW Kall Kc Kws : Nat),
        c < s.b.gates.length → s.b.wireDepth c ≤ Kc → mulW < s.b.gates.length →
        s.b.gates[mulW]? = some (.mul c
          ((emitBalSumLoop t b ws).2[0]'(by rw [ht_emitBalSumLoop_len_one t b ws hpos hle]; decide))) →
        AllWireDepthBounded s.b (max Kall (max Kc Kws + t + 2)) → (∀ w ∈ ws, s.b.wireDepth w ≤ Kws) →
        ∃ s' : PCState R n hyps, s.IsPrefix s' ∧
          s'.b.gates.length ≤ s.b.gates.length + 4 * ws.length ∧
          s'.lines.length ≤ s.lines.length + 16 * ws.length + 2 ∧
          (∃ idx, s'.HasEq idx mulW
            ((emitBalSumLoop t bM wsM).2[0]'(by
              rw [ht_emitBalSumLoop_len_one t bM wsM (by rw [hlen]; exact hpos) (by rw [hlen]; exact hle)]; decide))) ∧
          AllWireDepthBounded s'.b (max Kall (max Kc Kws + t + 2))
  | 0, ws, wsM, c, b, bM, s, hlen, hpos, hle, _, hpM, _, hwsM, hMg, mulW, Kall, Kc, Kws,
      _, _, hmul_lt, hmul_g, hK, _ => by
      rw [Nat.pow_zero] at hle
      have hm0 := hMg 0 (by omega) (by omega)
      have hm_lt : wsM[0]'(by omega) < s.b.gates.length :=
        Nat.lt_of_lt_of_le (hwsM _ (List.getElem_mem _)) hpM.length_le
      have heq1 : (emitBalSumLoop 0 b ws).2[0]'(by
          have := ht_emitBalSumLoop_len_one 0 b ws hpos hle; omega) = ws[0]'(by omega) := rfl
      have heqM : (emitBalSumLoop 0 bM wsM).2[0]'(by
          have := ht_emitBalSumLoop_len_one 0 bM wsM (by rw [hlen]; exact hpos)
            (by rw [hlen]; exact hle); omega) = wsM[0]'(by omega) := rfl
      rw [heq1] at hmul_g; rw [heqM]
      let rs := pcSameGate s hmul_lt hm_lt (by rw [hmul_g, hm0])
      have hrb : rs.s.b = s.b := pcZeroGates_b_eq rs.pref rs.gates_le
      exact ⟨rs.s, rs.pref, by have g1 := rs.gates_le; omega, by have l1 := rs.lines_le; omega,
        ⟨rs.idx, rs.hasEq⟩, hrb ▸ hK⟩
  | t + 1, ws, wsM, c, b, bM, s, hlen, hpos, hle, hp, hpM, hws, hwsM, hMg, mulW, Kall, Kc, Kws,
      hc_lt, hdc, hmul_lt, hmul_g, hK, hd => by
      by_cases hlen1 : ws.length = 1
      · rcases ws with _ | ⟨a, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen1; omega)
        rcases wsM with _ | ⟨am, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega)
        have hm0 := hMg 0 (by simp) (by simp); dsimp only [List.getElem_cons_zero] at hm0
        have hm_lt : am < s.b.gates.length := Nat.lt_of_lt_of_le
          (hwsM am List.mem_cons_self) ((ht_emitBalSumLoop_pref (t + 1) bM [am]).trans hpM).length_le
        simp only [ht_emitBalSumLoop_singleton_get, List.getElem_cons_zero] at hmul_g ⊢
        let rs := pcSameGate s hmul_lt hm_lt (by rw [hmul_g, hm0])
        have hrb : rs.s.b = s.b := pcZeroGates_b_eq rs.pref rs.gates_le
        exact ⟨rs.s, rs.pref, by have g1 := rs.gates_le; omega, by have l1 := rs.lines_le; omega,
          ⟨rs.idx, rs.hasEq⟩, hrb ▸ hK⟩
      · have h2le : 2 ≤ ws.length := by omega
        let p := emitPairAddPass b ws; let pm := emitPairAddPass bM wsM
        have hp_p : p.1.IsPrefix s.b := (ht_emitBalSumLoop_pref t p.1 p.2).trans hp
        have hp_pm : pm.1.IsPrefix s.b := (ht_emitBalSumLoop_pref t pm.1 pm.2).trans hpM
        have hlen_p : p.2.length = (ws.length + 1) / 2 := ht_emitPairAddPass_len b ws
        have hmem_p := ht_emitPairAddPass_mem_lt b ws hws
        have hd_p : ∀ w ∈ p.2, w < s.b.gates.length ∧ s.b.wireDepth w ≤ Kws + 1 := fun w hw =>
          ⟨Nat.lt_of_lt_of_le (hmem_p w hw) hp_p.length_le, ht_emitPairAddPass_depth ws b s.b Kws hp_p s.wf hd w hw⟩
        let sMmid := emitMapMulLeft s.b c p.2
        have hm_spec := ht_emitMapMulLeft_valid_depth c p.2 s.b (max Kall (max Kc Kws + (t + 1) + 2))
          Kc (Kws + 1) s.wf hK hc_lt hdc hd_p
        let sLoop := emitBalSumLoop t sMmid.1 sMmid.2
        have hL_wf := algGatesValid_emitBalSumLoop t sMmid.1 sMmid.2 hm_spec.2.1 (fun w hw => (hm_spec.2.2.2.2 w hw).1)
        have hL_depth := emitBalSumLoop_allDepth t sMmid.1 sMmid.2
          (max (max Kall (max Kc Kws + (t + 1) + 2)) (max Kc (Kws + 1) + 1)) (max Kc (Kws + 1) + 1)
          hm_spec.2.2.2.1 (fun w hw => ⟨(hm_spec.2.2.2.2 w hw).1, by have := (hm_spec.2.2.2.2 w hw).2; omega⟩)
        let sLift := s.liftEmit sLoop.1 (hm_spec.1.trans hL_wf.1) hL_wf.2.1
        let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = sLoop.1 := sLift.2.2.1
        have hK1 : AllWireDepthBounded s1.b (max Kall (max Kc Kws + (t + 1) + 2)) := by
          rw [hb1]; exact hk_weaken (max Kall (max Kc Kws + (t + 1) + 2)) (by omega) hL_depth.2.1
        obtain ⟨s2, hp2, hg2, hl2, heq_mp, hK2⟩ := pcPairAddPass_mulLeft_prop ws.length ws wsM sMmid.2 c
          (Nat.le_refl _) hlen b bM s1 (hp_p.trans hp1.1) (hp_pm.trans hp1.1) hws hwsM (by rw [ht_emitMapMulLeft_len])
          (fun w hw => Nat.lt_of_lt_of_le (hm_spec.2.2.2.2 w hw).1 (by rw [hb1]; exact hL_wf.1.length_le))
          (fun k h1' hm' => PCState.pref_gate hp1 (hMg k h1' hm'))
          (fun k h1' hm' => by rw [hb1]; exact ht_emitMapMulLeft_gate c p.2 s.b sLoop.1 hL_wf.1 k h1' hm')
          (max Kall (max Kc Kws + (t + 1) + 2)) hK1
        have hpw : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
        have hm'pos : 1 ≤ p.2.length := by omega
        have hm'pow : p.2.length ≤ 2 ^ t := by rw [hlen_p]; omega
        have hmp_len : sMmid.2.length = p.2.length := ht_emitMapMulLeft_len c s.b p.2
        have hp2b : sLoop.1.IsPrefix s2.b := by rw [← hb1]; exact hp2.1
        have hm_lt_s3 : ∀ w ∈ sMmid.2, w < sMmid.1.gates.length := fun w hw => (hm_spec.2.2.2.2 w hw).1
        obtain ⟨s3, hp3, hg3, hl3, heq_cgr, hK3⟩ := pcBalSumLoopCongr_prop t sMmid.2 pm.2 sMmid.1 pm.1 s2
          hp2b (hpM.trans (hp1.trans hp2).1) hm_lt_s3 (ht_emitPairAddPass_mem_lt bM wsM hwsM)
          heq_mp (max Kall (max Kc Kws + (t + 1) + 2)) hK2
        obtain ⟨s4, hp4, hg4, hl4, heq_ih, hK4⟩ := pcBalSumLoop_mulLeft_prop t p.2 sMmid.2 c p.1 sMmid.1 s3
          hmp_len hm'pos hm'pow (hp.trans (hp1.trans (hp2.trans hp3)).1) (hp2b.trans hp3.1) hmem_p hm_lt_s3
          (fun k h1' hm' => ht_ab_pref_gate (hL_wf.1.trans (hp2b.trans hp3.1))
            (ht_emitMapMulLeft_gate c p.2 s.b sMmid.1 (AlgBuilder.IsPrefix.refl _) k h1' hm'))
          mulW (max Kall (max Kc Kws + (t + 1) + 2)) Kc (Kws + 1)
          (PCState.pref_lt (hp1.trans (hp2.trans hp3)) hc_lt)
          (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) (hp1.trans (hp2.trans hp3)).1 hc_lt hdc).2
          (PCState.pref_lt (hp1.trans (hp2.trans hp3)) hmul_lt)
          (PCState.pref_gate (hp1.trans (hp2.trans hp3)) hmul_g)
          (hk_weaken (max (max Kall (max Kc Kws + (t + 1) + 2)) (max Kc (Kws + 1) + t + 2)) (by omega) hK3)
          (fun w hw => (ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _)
            (hp1.trans (hp2.trans hp3)).1 (hd_p w hw).1 (hd_p w hw).2).2)
        have hlenL1 := ht_emitBalSumLoop_len_one t sMmid.1 sMmid.2 (by omega) (by omega)
        have hlenPM := ht_emitPairAddPass_len bM wsM
        have hlenL2 := ht_emitBalSumLoop_len_one t pm.1 pm.2
          (by rw [hlenPM, hlen, ← hlen_p]; exact hm'pos) (by rw [hlenPM, hlen, ← hlen_p]; exact hm'pow)
        obtain ⟨i1, h1'⟩ := heq_ih; obtain ⟨i2, h2'⟩ := heq_cgr.2 0 (by rw [hlenL1]; decide) (by rw [hlenL2]; decide)
        let rt := pcTrans s4 (PCState.pref_lt (hp1.trans (hp2.trans (hp3.trans hp4))) hmul_lt)
          (Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t pm.1 pm.2 (ht_emitPairAddPass_mem_lt bM wsM hwsM) _
            (List.getElem_mem _)) (hpM.trans (hp1.trans (hp2.trans (hp3.trans hp4))).1).length_le) h1' (h2'.mono hp4)
        have hrb_t : rt.s.b = s4.b := pcZeroGates_b_eq rt.pref rt.gates_le
        have hsz_1 : s1.b.gates.length ≤ s.b.gates.length + 2 * p.2.length := by
          have h1 : sLoop.1.gates.length ≤ sMmid.1.gates.length + sMmid.2.length :=
            ht_emitBalSumLoop_gates_le t sMmid.2 sMmid.1
          have h2 : sMmid.1.gates.length ≤ s.b.gates.length + p.2.length := hm_spec.2.2.1
          rw [hb1, hmp_len] at *; omega
        have hl1 : s1.lines.length = s.lines.length := congrArg List.length sLift.2.2.2
        have hadd_g : 2 * ((ws.length + 1) / 2) + 4 * ((ws.length + 1) / 2) ≤ 4 * ws.length := by
          rcases (by omega : ws.length = 2 ∨ ws.length = 3 ∨ 4 ≤ ws.length) with h | h | h <;> omega
        have hadd_l : (ws.length + 1) + 2 * ((ws.length + 1) / 2) + (16 * ((ws.length + 1) / 2) + 2) + 1 ≤
            16 * ws.length + 2 := by
          rcases (by omega : ws.length = 2 ∨ ws.length = 3 ∨ 4 ≤ ws.length) with h | h | h <;> omega
        dsimp only [p, pm] at hg2 hl2 hg3 hl3 hg4 hl4 hsz_1; rw [hmp_len] at hl3; rw [hlen_p] at hl3 hg4 hl4 hsz_1
        exact ⟨rt.s, hp1.trans (hp2.trans (hp3.trans (hp4.trans rt.pref))),
          by have g4 := hg4; have gt := rt.gates_le; omega, by have l4 := hl4; have lt := rt.lines_le; omega,
          ⟨rt.idx, rt.hasEq⟩, hrb_t ▸ hk_weaken (max Kall (max Kc Kws + (t + 1) + 2)) (by omega) hK4⟩

private theorem ht_emitBalSumLoop_depth {R : Type} [CommRing R] {V : Nat} :
    ∀ (t : Nat) (ws : List Nat) (b s_b : AlgBuilder R V) (Kws : Nat),
      (emitBalSumLoop t b ws).1.IsPrefix s_b → algGatesValid 0 s_b.gates = true →
      (∀ w ∈ ws, s_b.wireDepth w ≤ Kws) →
      ∀ u ∈ (emitBalSumLoop t b ws).2, s_b.wireDepth u ≤ Kws + t
  | 0, _, _, _, _, _, _, hd, u, hu => Nat.le_trans (hd u hu) (Nat.le_add_right _ _)
  | t + 1, ws, b, s_b, Kws, hp, hwf, hd, u, hu => by
      let p := emitPairAddPass b ws
      have hp_p : p.1.IsPrefix s_b := (ht_emitBalSumLoop_pref t p.1 p.2).trans hp
      have hd1 : ∀ v ∈ p.2, s_b.wireDepth v ≤ Kws + 1 :=
        ht_emitPairAddPass_depth ws b s_b Kws hp_p hwf hd
      exact Nat.le_trans (ht_emitBalSumLoop_depth t p.2 p.1 s_b (Kws + 1) hp hwf hd1 u hu) (by omega)

private theorem ht_emitBalSum_depth {R : Type} [CommRing R] {V : Nat} (b s_b : AlgBuilder R V)
    (hs_b : s_b.Seeded) (hwf : algGatesValid 0 s_b.gates = true)
    (ws : List Nat) (Kws : Nat) (hp : (emitBalSum b ws).1.IsPrefix s_b)
    (hws : ∀ w ∈ ws, w < b.gates.length) (hd : ∀ w ∈ ws, s_b.wireDepth w ≤ Kws) :
    (emitBalSum b ws).2 < s_b.gates.length ∧
      s_b.wireDepth (emitBalSum b ws).2 ≤ Kws + Nat.log2 ws.length + 1 := by
  have hlen3 : 3 ≤ s_b.gates.length := hs_b.length_le
  cases ws with
  | nil =>
      dsimp only [emitBalSum]
      have hd0 : s_b.wireDepth 0 = 0 := (pcSeeded_base_depth hs_b).1
      exact ⟨by omega, by rw [hd0]; exact Nat.zero_le _⟩
  | cons w₀ tl =>
      let t := Nat.log2 (w₀ :: tl).length + 1
      have hlen1 := ht_emitBalSumLoop_len_one t b (w₀ :: tl) (by simp) (Nat.le_of_lt Nat.lt_log2_self)
      have hget := ht_emitBalSum_get b w₀ tl hlen1
      have hmem : (emitBalSum b (w₀ :: tl)).2 ∈ (emitBalSumLoop t b (w₀ :: tl)).2 := by
        rw [← hget]; exact List.getElem_mem _
      have hlt : (emitBalSum b (w₀ :: tl)).2 < s_b.gates.length :=
        Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t b (w₀ :: tl) hws _ hmem) hp.length_le
      have hdep := ht_emitBalSumLoop_depth t (w₀ :: tl) b s_b Kws hp hwf hd _ hmem
      exact ⟨hlt, Nat.le_trans hdep (by dsimp only [t]; omega)⟩

private theorem ht_emitBalSum_pref {R : Type} {V : Nat} (b : AlgBuilder R V) :
    ∀ (ws : List Nat), b.IsPrefix (emitBalSum b ws).1
  | [] => AlgBuilder.IsPrefix.refl b
  | w₀ :: tl => ht_emitBalSumLoop_pref _ b (w₀ :: tl)

private theorem ht_emitBalSum_gates_le {R : Type} {V : Nat} (b : AlgBuilder R V) (ws : List Nat) :
    (emitBalSum b ws).1.gates.length ≤ b.gates.length + ws.length := by
  rcases ws with _ | ⟨x, xs⟩
  · simp [emitBalSum]
  · exact ht_emitBalSumLoop_gates_le (Nat.log2 (x :: xs).length + 1) (x :: xs) b

private theorem pcBalSum_mulLeft_nil_prop {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (c : Nat) (b bM : AlgBuilder R n)
    (_hpM : (emitBalSum bM ([] : List Nat)).1.IsPrefix s.b)
    (mulW : Nat) (hmul_lt : mulW < s.b.gates.length)
    (hmul_g : s.b.gates[mulW]? = some (.mul c (emitBalSum b ([] : List Nat)).2))
    (hc_lt : c < s.b.gates.length) {Kall Kc Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdc : s.b.wireDepth c ≤ Kc) :
    ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + 16 ∧
      s'.lines.length ≤ s.lines.length + 39 ∧ mulW < s'.b.gates.length ∧
      (emitBalSum bM ([] : List Nat)).2 < s'.b.gates.length ∧
      (∃ idx, s'.HasEq idx mulW (emitBalSum bM ([] : List Nat)).2) ∧
      AllWireDepthBounded s'.b (max Kall (max Kc Kws + Nat.log2 ([] : List Nat).length + 4)) := by
  let rz := pcRightZeroMulEmit s c hc_lt (Kw := Kc) hK hdc
  let rs := pcSameGate rz.bnd.res.s (PCState.pref_lt rz.bnd.res.pref hmul_lt) rz.lhs_lt
    (by rw [PCState.pref_gate rz.bnd.res.pref hmul_g, rz.lhs_gate]; rfl)
  let rt := pcTrans rs.s (PCState.pref_lt (rz.bnd.res.pref.trans rs.pref) hmul_lt) (pcZeroLt rs.s)
    rs.hasEq (rz.bnd.res.hasEq.mono rs.pref)
  have g0 := rz.bnd.res.gates_le; have g1 := rs.gates_le; have g2 := rt.gates_le
  have l0 := rz.bnd.res.lines_le; have l1 := rs.lines_le; have l2 := rt.lines_le
  exact ⟨rt.s, rz.bnd.res.pref.trans (rs.pref.trans rt.pref), by omega, by omega,
    rt.w1_lt, (by dsimp only [emitBalSum]; exact pcZeroLt rt.s), ⟨rt.idx, rt.hasEq⟩,
    pcZeroGates_allDepth (rs.pref.trans rt.pref) (by omega) rz.bnd.allDepth
      (by simp only [List.length_nil, Nat.log2_zero]; omega)⟩

/-- Balanced-sum left scalar distribution (`O(L)` gates/lines, `O(log L)` depth): if `mulW` is
`c * (emitBalSum b ws).2` and every `wsM[k]` is `.mul c (ws[k])`, then `mulW = (emitBalSum bM wsM).2`. -/
noncomputable def pcBalSum_mulLeft {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (c : Nat) (b bM : AlgBuilder R n) (ws wsM : List Nat) (hlen : wsM.length = ws.length)
    (hp : (emitBalSum b ws).1.IsPrefix s.b) (hpM : (emitBalSum bM wsM).1.IsPrefix s.b)
    (hws : ∀ w ∈ ws, w < b.gates.length) (hwsM : ∀ w ∈ wsM, w < bM.gates.length)
    (hMg : ∀ k (h1 : k < ws.length) (hm : k < wsM.length), s.b.gates[wsM[k]'hm]? = some (.mul c (ws[k]'h1)))
    (mulW : Nat) (hmul_lt : mulW < s.b.gates.length) (hmul_g : s.b.gates[mulW]? = some (.mul c (emitBalSum b ws).2))
    (hc_lt : c < s.b.gates.length) {Kall Kc Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdc : s.b.wireDepth c ≤ Kc) (hd : ∀ w ∈ ws, s.b.wireDepth w ≤ Kws) :
    PCBnd s mulW (emitBalSum bM wsM).2 (4 * ws.length + 16) (16 * ws.length + 39)
      (max Kall (max Kc Kws + Nat.log2 ws.length + 4)) :=
  match ws, wsM with
  | [], [] => pcbOfExists (pcBalSum_mulLeft_nil_prop s c b bM hpM mulW hmul_lt hmul_g hc_lt hK hdc)
  | [], _ :: _ => False.elim (by simp at hlen)
  | _ :: _, [] => False.elim (by simp at hlen)
  | w₀ :: tl, wm₀ :: tlM => by
      refine pcbOfExists ?_
      let ws' := w₀ :: tl; let wsM' := wm₀ :: tlM; let t := Nat.log2 ws'.length + 1
      have h1_len := ht_emitBalSumLoop_len_one t b ws' (by simp [ws']) (Nat.le_of_lt Nat.lt_log2_self)
      have hM_len := ht_emitBalSumLoop_len_one _ bM wsM' (by simp [wsM']) (Nat.le_of_lt Nat.lt_log2_self)
      have hrewM : Nat.log2 wsM'.length + 1 = t := by dsimp only [t]; rw [hlen]
      have hg1 := ht_emitBalSum_get b w₀ tl h1_len
      have hgM := ht_emitBalSum_loop_get bM wm₀ tlM hrewM.symm (by rw [← hrewM]; exact hM_len)
      rw [← hg1] at hmul_g
      have hpM' : (emitBalSumLoop t bM wsM').1.IsPrefix s.b := by rw [← hrewM]; exact hpM
      obtain ⟨s', hp', hg', hl', ⟨idxOut, heqOut⟩, hK'⟩ := pcBalSumLoop_mulLeft_prop t ws' wsM' c b bM s
        hlen (by simp [ws']) (Nat.le_of_lt Nat.lt_log2_self) hp hpM' hws hwsM hMg mulW Kall Kc Kws
        hc_lt hdc hmul_lt hmul_g (hk_weaken (max Kall (max Kc Kws + t + 2)) (by dsimp only [t]; omega) hK) hd
      rw [hgM] at heqOut
      have hlt_rhs : (emitBalSum bM wsM').2 < s'.b.gates.length := by
        rw [← hgM]
        exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t bM wsM' hwsM _ (List.getElem_mem _))
          (hpM'.trans hp'.1).length_le
      dsimp only [t, ws', wsM'] at hg' hl' hK' ⊢
      exact ⟨s', hp', by omega, by omega, PCState.pref_lt hp' hmul_lt, hlt_rhs, ⟨idxOut, heqOut⟩,
        hk_weaken (max Kall (max Kc Kws + Nat.log2 (w₀ :: tl).length + 4)) (by omega) hK'⟩

private theorem ht_pcBalSum_mulRight_commList {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (c : Nat) (bM : AlgBuilder R n) (ws wsM : List Nat) (hlen : wsM.length = ws.length)
    (bL : AlgBuilder R n) (hp_bL : bL.IsPrefix s.b) (hpM : (emitBalSum bM wsM).1.IsPrefix s.b)
    (hwsM : ∀ w ∈ wsM, w < bM.gates.length) (hMg : ∀ k (h1 : k < ws.length) (hm : k < wsM.length),
      s.b.gates[wsM[k]'hm]? = some (.mul (ws[k]'h1) c))
    (hsL_pref : (emitMapMulLeft bL c ws).1.IsPrefix s.b)
    (hL_lt : ∀ w ∈ (emitMapMulLeft bL c ws).2, w < (emitMapMulLeft bL c ws).1.gates.length) :
    ∀ (k : Nat) (st : PCState R n hyps) (K : Nat), k ≤ ws.length → s.IsPrefix st →
      st.b.gates.length ≤ s.b.gates.length → AllWireDepthBounded st.b K →
      ∃ s2 : PCState R n hyps, st.IsPrefix s2 ∧ s2.b.gates.length ≤ st.b.gates.length ∧
        s2.lines.length ≤ st.lines.length + k ∧
        (∀ j (hj1 : j < (emitMapMulLeft bL c ws).2.length) (hj2 : j < wsM.length),
          j < k → ∃ idx, s2.HasEq idx ((emitMapMulLeft bL c ws).2[j]'hj1) (wsM[j]'hj2)) ∧
        AllWireDepthBounded s2.b K
  | 0, st, _, _, _, _, hKt => ⟨st, PCState.IsPrefix.refl st, Nat.le_refl _, Nat.le_add_right _ _,
      fun _ _ _ h => False.elim (Nat.not_lt_zero _ h), hKt⟩
  | k + 1, st, K, hk, hst_pref, hg_st, hKt => by
      obtain ⟨s2, hp2, hg2, hl2, hrec, hK2⟩ := ht_pcBalSum_mulRight_commList s c bM ws wsM hlen bL hp_bL hpM
        hwsM hMg hsL_pref hL_lt k st K (Nat.le_of_succ_le hk) hst_pref hg_st hKt
      have h1k : k < (emitMapMulLeft bL c ws).2.length := by rw [ht_emitMapMulLeft_len]; omega
      have h2k : k < wsM.length := by omega
      have hp_tot := hst_pref.trans hp2
      have hwk1 : (emitMapMulLeft bL c ws).2[k]'h1k < s2.b.gates.length :=
        Nat.lt_of_lt_of_le (hL_lt _ (List.getElem_mem h1k)) (hsL_pref.trans hp_tot.1).length_le
      have hwk2 : wsM[k]'h2k < s2.b.gates.length := Nat.lt_of_lt_of_le (hwsM _ (List.getElem_mem h2k))
        ((ht_emitBalSum_pref bM wsM).trans (hpM.trans hp_tot.1)).length_le
      let rc := pcMulCommWires s2 hwk1 hwk2 (ht_emitMapMulLeft_gate c ws bL s2.b (hsL_pref.trans hp_tot.1) k hk h1k)
        (PCState.pref_gate hp_tot (hMg k hk h2k))
      have hrc_b : rc.s.b = s2.b := pcZeroGates_b_eq rc.pref rc.gates_le
      refine ⟨rc.s, hp2.trans rc.pref, by have g1 := rc.gates_le; omega,
        by have l1 := rc.lines_le; omega, fun j hj1 hj2 hj => ?_, hrc_b ▸ hK2⟩
      by_cases hjk : j < k
      · exact let ⟨idx, h⟩ := hrec j hj1 hj2 hjk; ⟨idx, h.mono rc.pref⟩
      · have hjeq : j = k := (by omega); subst hjeq; exact ⟨rc.idx, rc.hasEq⟩

/-- Balanced-sum right scalar distribution (`O(L)` gates/lines, `O(log L)` depth): if `mulW` is
`(emitBalSum b ws).2 * c` and every `wsM[k]` is `.mul (ws[k]) c`, then `mulW = (emitBalSum bM wsM).2`. -/
noncomputable def pcBalSum_mulRight {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (c : Nat) (b bM : AlgBuilder R n) (ws wsM : List Nat) (hlen : wsM.length = ws.length)
    (hp : (emitBalSum b ws).1.IsPrefix s.b) (hpM : (emitBalSum bM wsM).1.IsPrefix s.b)
    (hws : ∀ w ∈ ws, w < b.gates.length) (hwsM : ∀ w ∈ wsM, w < bM.gates.length)
    (hMg : ∀ k (h1 : k < ws.length) (hm : k < wsM.length), s.b.gates[wsM[k]'hm]? = some (.mul (ws[k]'h1) c))
    (mulW : Nat) (hmul_lt : mulW < s.b.gates.length) (hmul_g : s.b.gates[mulW]? = some (.mul (emitBalSum b ws).2 c))
    (hc_lt : c < s.b.gates.length) {Kall Kc Kws : Nat} (hK : AllWireDepthBounded s.b Kall)
    (hdc : s.b.wireDepth c ≤ Kc) (hd : ∀ w ∈ ws, s.b.wireDepth w ≤ Kws) :
    PCBnd s mulW (emitBalSum bM wsM).2 (6 * ws.length + 17) (20 * ws.length + 43)
      (max Kall (max Kc Kws + Nat.log2 ws.length + 4)) := by
  refine pcbOfExists ?_
  have hsum_bd := ht_emitBalSum_depth b s.b s.seeded s.wf ws Kws hp hws hd
  have hws_s : ∀ w ∈ ws, w < s.b.gates.length ∧ s.b.wireDepth w ≤ Kws := fun w hw =>
    ⟨Nat.lt_of_lt_of_le (hws w hw) ((ht_emitBalSum_pref b ws).trans hp).length_le, hd w hw⟩
  let sL := emitMapMulLeft s.b c ws; have hml : sL.2.length = ws.length := ht_emitMapMulLeft_len c s.b ws
  have hL_spec := ht_emitMapMulLeft_valid_depth c ws s.b (max Kall (max Kc Kws + Nat.log2 ws.length + 4))
    Kc Kws s.wf (hk_weaken _ (le_max_left _ _) hK) hc_lt hdc hws_s
  let sBL := emitBalSum sL.1 sL.2
  have hBL_wf := algGatesValid_emitBalSum (s.seeded.mono hL_spec.1) hL_spec.2.1 sL.2
    (fun w hw => (hL_spec.2.2.2.2 w hw).1)
  have hBL_dep := emitBalSum_allDepth (s.seeded.mono hL_spec.1) sL.2
    (Kall := max Kall (max Kc Kws + Nat.log2 ws.length + 4)) (Kws := max Kc Kws + 1)
    (hk_weaken (max Kall (max Kc Kws + Nat.log2 ws.length + 4)) (by omega) hL_spec.2.2.2.1)
    (fun w hw => ⟨(hL_spec.2.2.2.2 w hw).1, by have := (hL_spec.2.2.2.2 w hw).2; omega⟩)
  have hBL_gates : sBL.1.gates.length ≤ sL.1.gates.length + ws.length := by
    rw [← hml]; exact ht_emitBalSum_gates_le sL.1 sL.2
  have hsum_lt' := Nat.lt_of_lt_of_le hsum_bd.1 (hL_spec.1.trans hBL_wf.1).length_le
  have hc_lt' := Nat.lt_of_lt_of_le hc_lt (hL_spec.1.trans hBL_wf.1).length_le
  let sMulL := sBL.1.emitMul c (emitBalSum b ws).2; have hp_mulL : sBL.1.IsPrefix sMulL.1 := ⟨[.mul c _], rfl⟩
  have hwf_mulL := algGatesValid_emitMul hBL_wf.2.1 hc_lt' hsum_lt'
  have hd_mulL : evalGateDepth (evalGateDepths [] sBL.1.gates) (@AlgGate.mul R n c (emitBalSum b ws).2) ≤
      max Kc Kws + Nat.log2 ws.length + 4 := by
    have dc1 : sBL.1.wireDepth c ≤ Kc := by rw [wireDepth_eq_of_isPrefix (hL_spec.1.trans hBL_wf.1) hc_lt]; exact hdc
    have ds1 : sBL.1.wireDepth (emitBalSum b ws).2 ≤ Kws + Nat.log2 ws.length + 1 := by
      rw [wireDepth_eq_of_isPrefix (hL_spec.1.trans hBL_wf.1) hsum_bd.1]; exact hsum_bd.2
    exact (Nat.succ_le_succ (Nat.max_le.mpr ⟨le_trans dc1 (le_max_left _ _), le_trans ds1 (le_max_right _ _)⟩)).trans
      (by omega)
  let sLift := s.liftEmit sMulL.1 (hL_spec.1.trans (hBL_wf.1.trans hp_mulL)) hwf_mulL
  let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = sMulL.1 := sLift.2.2.1
  have hK1 : AllWireDepthBounded s1.b (max Kall (max Kc Kws + Nat.log2 ws.length + 4)) := by
    rw [hb1]; exact hk_weaken _ (by rw [hml]; omega) (allWireDepthBounded_push hBL_dep.2.1 _ hd_mulL)
  have hmulL_lt : sMulL.2 < s1.b.gates.length := by rw [hb1]; simp [sMulL, AlgBuilder.emitMul, AlgBuilder.push]
  have hmulL_g : s1.b.gates[sMulL.2]? = some (.mul c (emitBalSum b ws).2) := by
    rw [hb1]; simp [sMulL, AlgBuilder.emitMul, AlgBuilder.push]
  let rComm := pcMulCommWires s1 (PCState.pref_lt hp1 hmul_lt) hmulL_lt (PCState.pref_gate hp1 hmul_g) hmulL_g
  have hrcb : rComm.s.b = s1.b := pcZeroGates_b_eq rComm.pref rComm.gates_le
  have hsL_pref_r : (emitMapMulLeft s.b c ws).1.IsPrefix rComm.s.b := by rw [hrcb, hb1]; exact hBL_wf.1.trans hp_mulL
  let rML := pcBalSum_mulLeft rComm.s c b sL.1 ws sL.2 hml (hp.trans (hp1.trans rComm.pref).1)
    (by rw [hrcb, hb1]; exact hp_mulL) hws (fun w hw => (hL_spec.2.2.2.2 w hw).1)
    (fun k h1 hm => ht_emitMapMulLeft_gate c ws s.b rComm.s.b hsL_pref_r k h1 hm)
    sMulL.2 (PCState.pref_lt rComm.pref hmulL_lt) (PCState.pref_gate rComm.pref hmulL_g)
    (PCState.pref_lt (hp1.trans rComm.pref) hc_lt) (Kall := max Kall (max Kc Kws + Nat.log2 ws.length + 4))
    (Kc := Kc) (Kws := Kws) (hrcb ▸ hK1) (by rw [wireDepth_eq_of_isPrefix (hp1.trans rComm.pref).1 hc_lt]; exact hdc)
    (fun w hw => by rw [wireDepth_eq_of_isPrefix (hp1.trans rComm.pref).1 (hws_s w hw).1]; exact hd w hw)
  have hpref_sr : s.b.IsPrefix rML.res.s.b := (hp1.trans (rComm.pref.trans rML.res.pref)).1
  obtain ⟨s2, hp2, hg2, hl2, hrec, hK2⟩ := ht_pcBalSum_mulRight_commList rML.res.s c bM ws wsM hlen s.b
    hpref_sr (hpM.trans hpref_sr) hwsM
    (fun k h1 hm => PCState.pref_gate (hp1.trans (rComm.pref.trans rML.res.pref)) (hMg k h1 hm))
    (hsL_pref_r.trans rML.res.pref.1) (fun w hw => (hL_spec.2.2.2.2 w hw).1) ws.length rML.res.s
    (max Kall (max Kc Kws + Nat.log2 ws.length + 4)) (Nat.le_refl _) (PCState.IsPrefix.refl _) (Nat.le_refl _)
    (hk_weaken _ (by omega) rML.allDepth)
  let hp_r2 := rML.res.pref.trans hp2
  let rCgr := pcBalSum_congr s2 sL.1 bM sL.2 wsM
    ((by rw [hrcb, hb1]; exact hp_mulL : sBL.1.IsPrefix rComm.s.b).trans hp_r2.1)
    (hpM.trans (hp1.trans (rComm.pref.trans hp_r2)).1) (fun w hw => (hL_spec.2.2.2.2 w hw).1) hwsM
    ⟨by rw [hml]; exact hlen.symm, fun j hj1 hj2 => hrec j hj1 hj2 (by rw [hml] at hj1; exact hj1)⟩ hK2
  let hp_rc := hp_r2.trans rCgr.res.pref
  let rt1 := pcTrans rCgr.res.s (PCState.pref_lt hp_rc rComm.w1_lt) (PCState.pref_lt (hp2.trans rCgr.res.pref)
    rML.res.w2_lt) (rComm.hasEq.mono hp_rc) (rML.res.hasEq.mono (hp2.trans rCgr.res.pref))
  let rt2 := pcTrans rt1.s (PCState.pref_lt (hp_rc.trans rt1.pref) rComm.w1_lt)
    (PCState.pref_lt rt1.pref rCgr.res.w2_lt) rt1.hasEq (rCgr.res.hasEq.mono rt1.pref)
  have hrb_fin : rt2.s.b = rCgr.res.s.b := pcZeroGates_b_eq (rt1.pref.trans rt2.pref)
    (by have g1 := rt1.gates_le; have g2 := rt2.gates_le; omega)
  have htot_gl : rt2.s.b.gates.length ≤ s.b.gates.length + (6 * ws.length + 17) ∧
      rt2.s.lines.length ≤ s.lines.length + (20 * ws.length + 43) := by
    have h2 := hL_spec.2.2.1; have h3 : sMulL.1.gates.length = sBL.1.gates.length + 1 := by
      simp [sMulL, AlgBuilder.emitMul, AlgBuilder.push]
    dsimp only [sL] at hBL_gates h2; rw [← hb1] at h3; have hrcb_g := congrArg (fun x => x.gates.length) hrcb
    have g1 := rComm.gates_le; have g2 := rML.res.gates_le; have g3 := rCgr.res.gates_le
    have g4 := rt1.gates_le; have g5 := rt2.gates_le
    have l1 : s1.lines.length = s.lines.length := congrArg List.length sLift.2.2.2
    have l2 := rComm.lines_le; have l3 := rML.res.lines_le; have l5 := rt1.lines_le; have l6 := rt2.lines_le
    have l4 : rCgr.res.s.lines.length ≤ s2.lines.length + (2 * ws.length + 1) := by
      simpa [sL, ht_emitMapMulLeft_len] using rCgr.res.lines_le
    omega
  exact ⟨rt2.s, hp1.trans (rComm.pref.trans (hp_rc.trans (rt1.pref.trans rt2.pref))),
    htot_gl.1, htot_gl.2, rt2.w1_lt, rt2.w2_lt, ⟨rt2.idx, rt2.hasEq⟩, hrb_fin ▸ rCgr.allDepth⟩

private theorem ht_emitFinFun_pref {R : Type} {V : Nat} {β : Nat → Type} :
    ∀ (k : Nat) (f : AlgBuilder R V → Fin k → AlgBuilder R V × β 0) (b : AlgBuilder R V),
      (∀ (b' : AlgBuilder R V) (i : Fin k), b'.IsPrefix (f b' i).1) → b.IsPrefix (emitFinFun k f b).1
  | 0, _, b, _ => AlgBuilder.IsPrefix.refl b
  | k + 1, f, b, hf =>
      (hf b 0).trans (ht_emitFinFun_pref k (fun b' j => f b' j.succ) (f b 0).1 (fun b' j => hf b' j.succ))

private def emitRowZipPass {R : Type} {V c : Nat} (b : AlgBuilder R V) :
    List (Fin c → Nat) → AlgBuilder R V × List (Fin c → Nat)
  | [] => (b, [])
  | [f] => (b, [f])
  | f₁ :: f₂ :: rest =>
      let sP := emitFinFun c (fun b' j => b'.emitAdd (f₁ j) (f₂ j)) b
      let sR := emitRowZipPass sP.1 rest; (sR.1, sP.2 :: sR.2)

private theorem ht_emitRowZipPass_len {R : Type} {V c : Nat} :
    ∀ (b : AlgBuilder R V) (rows : List (Fin c → Nat)), (emitRowZipPass b rows).2.length = (rows.length + 1) / 2
  | _, [] => by simp [emitRowZipPass]
  | _, [_] => by simp [emitRowZipPass]
  | b, _ :: _ :: rest => by dsimp only [emitRowZipPass, List.length_cons]; rw [ht_emitRowZipPass_len _ rest]; omega

private theorem ht_emitRowZipPass_pref {R : Type} {V c : Nat} (b : AlgBuilder R V) :
    ∀ (rows : List (Fin c → Nat)), b.IsPrefix (emitRowZipPass b rows).1
  | [] => AlgBuilder.IsPrefix.refl b
  | [_] => AlgBuilder.IsPrefix.refl b
  | f₁ :: f₂ :: rest =>
      let sP := emitFinFun c (fun b' j => b'.emitAdd (f₁ j) (f₂ j)) b
      have hp1 : b.IsPrefix sP.1 := ht_emitFinFun_pref c (β := fun _ => Nat) _ b (fun _ _ => ⟨[.add _ _], rfl⟩)
      hp1.trans (ht_emitRowZipPass_pref sP.1 rest)

private def emitRowZipLoop {R : Type} {V c : Nat} :
    Nat → AlgBuilder R V → List (Fin c → Nat) → AlgBuilder R V × List (Fin c → Nat)
  | 0, b, rows => (b, rows)
  | t + 1, b, rows => let p := emitRowZipPass b rows; emitRowZipLoop t p.1 p.2

private theorem ht_emitRowZipLoop_pref {R : Type} {V c : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (rows : List (Fin c → Nat)), b.IsPrefix (emitRowZipLoop t b rows).1
  | 0, b, _ => AlgBuilder.IsPrefix.refl b
  | t + 1, b, rows => (ht_emitRowZipPass_pref b rows).trans (ht_emitRowZipLoop_pref t _ _)

private theorem ht_emitRowZipLoop_len_one {R : Type} {V c : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (rows : List (Fin c → Nat)),
      1 ≤ rows.length → rows.length ≤ 2 ^ t → (emitRowZipLoop t b rows).2.length = 1
  | 0, _, rows, h1, h2 => by rw [Nat.pow_zero] at h2; dsimp only [emitRowZipLoop]; omega
  | t + 1, b, rows, h1, h2 => by
      dsimp only [emitRowZipLoop]; have hlen := ht_emitRowZipPass_len b rows
      have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
      exact ht_emitRowZipLoop_len_one t _ _ (by omega) (by omega)

private theorem ht_emitRowZipLoop_singleton_get {R : Type} {V c : Nat} :
    ∀ (t : Nat) (b : AlgBuilder R V) (f : Fin c → Nat), (emitRowZipLoop t b [f]).2 = [f]
  | 0, _, _ => rfl
  | t + 1, b, f => ht_emitRowZipLoop_singleton_get t b f

private theorem ht_emitFinFun_add_gate {R : Type} {V : Nat} :
    ∀ (k : Nat) (f₁ f₂ : Fin k → Nat) (b : AlgBuilder R V) (i : Fin k),
      let res := emitFinFun k (fun b' u => b'.emitAdd (f₁ u) (f₂ u)) b
      res.2 i < res.1.gates.length ∧ res.1.gates[res.2 i]? = some (.add (f₁ i) (f₂ i))
  | 0, _, _, _, i => i.elim0
  | k + 1, f₁, f₂, b, i => by
      dsimp only [emitFinFun]
      let u0 := b.emitAdd (f₁ 0) (f₂ 0)
      have hpref := ht_emitFinFun_pref k (β := fun _ => Nat)
        (fun b' j => b'.emitAdd (f₁ j.succ) (f₂ j.succ)) u0.1 (fun _ _ => ⟨[.add _ _], rfl⟩)
      refine Fin.cases ?_ (fun j => ht_emitFinFun_add_gate k _ _ u0.1 j) i
      have hg := ht_emitAdd_gate b (f₁ 0) (f₂ 0)
      exact ⟨Nat.lt_of_lt_of_le hg.2 hpref.length_le, ht_ab_pref_gate hpref hg.1⟩

private theorem ht_emitRowZipPass_depth {R : Type} {V c : Nat} :
    ∀ (rows : List (Fin c → Nat)) (b s_b : AlgBuilder R V) (Kws : Nat),
      (emitRowZipPass b rows).1.IsPrefix s_b → algGatesValid 0 s_b.gates = true →
      (∀ f ∈ rows, ∀ j : Fin c, s_b.wireDepth (f j) ≤ Kws) →
      ∀ f ∈ (emitRowZipPass b rows).2, ∀ j : Fin c, s_b.wireDepth (f j) ≤ Kws + 1
  | [], _, _, _, _, _, _, _, h, _ => nomatch h
  | [f], _, _, _, _, _, hdr, g, hg, j => by
      rcases List.mem_singleton.mp hg with rfl; exact Nat.le_trans (hdr g List.mem_cons_self j) (Nat.le_succ _)
  | f₁ :: f₂ :: rest, b, s_b, Kws, hp, hwf, hdr, g, hg, j => by
      dsimp only [emitRowZipPass] at hg ⊢
      let sP := emitFinFun c (fun b' u => b'.emitAdd (f₁ u) (f₂ u)) b
      rcases List.mem_cons.mp hg with rfl | htl
      · have hgate := ht_ab_pref_gate ((ht_emitRowZipPass_pref sP.1 rest).trans hp)
          (ht_emitFinFun_add_gate c f₁ f₂ b j).2
        rw [wireDepth_of_getElem?_bin false s_b hwf hgate]
        exact Nat.succ_le_succ (max_le (hdr f₁ List.mem_cons_self j) (hdr f₂ (by simp) j))
      · exact ht_emitRowZipPass_depth rest sP.1 s_b Kws hp hwf (fun f hf => hdr f (by simp [hf])) g htl j

private theorem pcPairAddPass_fubini_prop {R : Type} [CommRing R] {n c : Nat} {hyps : List (Nat × Nat)} :
    ∀ (m : Nat) (rows : List (Fin c → Nat)) (rowSums : List Nat), rows.length ≤ m →
      rowSums.length = rows.length →
      ∀ (bO bZ : AlgBuilder R n) (s : PCState R n hyps),
        (emitPairAddPass bO rowSums).1.IsPrefix s.b → (emitRowZipPass bZ rows).1.IsPrefix s.b →
        (∀ f ∈ rows, ∀ j : Fin c, f j < bZ.gates.length) →
        (∀ w ∈ rowSums, w < bO.gates.length) →
        (∀ k (h1 : k < rows.length) (h2 : k < rowSums.length), ∃ bR : AlgBuilder R n,
          (emitBalSum bR ((List.finRange c).map (rows[k]'h1))).1.IsPrefix s.b ∧
          (∀ j : Fin c, (rows[k]'h1) j < bR.gates.length) ∧
          rowSums[k]'h2 = (emitBalSum bR ((List.finRange c).map (rows[k]'h1))).2) →
        ∀ (Kall Kws : Nat), AllWireDepthBounded s.b (max Kall (Kws + Nat.log2 c + 4)) →
        (∀ f ∈ rows, ∀ j : Fin c, s.b.wireDepth (f j) ≤ Kws) →
        ∃ s' : PCState R n hyps, ∃ rzSums : List Nat,
          s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + 17 * c * (rows.length / 2) ∧
          s'.lines.length ≤ s.lines.length + (45 * c + 2) * (rows.length / 2) + 1 ∧
          rzSums.length = (emitRowZipPass bZ rows).2.length ∧
          PCListEq s' (emitPairAddPass bO rowSums).2 rzSums ∧
          (∀ k (h1 : k < (emitRowZipPass bZ rows).2.length) (h2 : k < rzSums.length),
            ∃ bR : AlgBuilder R n,
              (emitBalSum bR ((List.finRange c).map ((emitRowZipPass bZ rows).2[k]'h1))).1.IsPrefix s'.b ∧
              (∀ j : Fin c, ((emitRowZipPass bZ rows).2[k]'h1) j < bR.gates.length) ∧
              rzSums[k]'h2 = (emitBalSum bR ((List.finRange c).map ((emitRowZipPass bZ rows).2[k]'h1))).2) ∧
          AllWireDepthBounded s'.b (max Kall (Kws + Nat.log2 c + 4))
  | 0, rows, rowSums, hm, hlen, _, _, s, _, _, _, _, _, _, _, hK, _ => by
      have h0 : rows = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hs0 : rowSums = [] := List.eq_nil_of_length_eq_zero (by rw [h0] at hlen; exact hlen); subst h0 hs0
      exact ⟨s, [], PCState.IsPrefix.refl s, by simp, by simp, rfl,
        ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩,
        fun _ h1 _ => False.elim (by simp [emitRowZipPass] at h1), hK⟩
  | m + 1, rows, rowSums, hm, hlen, bO, bZ, s, hpO, hpZ, hr, hrs, hrow, Kall, Kws, hK, hdr => by
      rcases rows with _ | ⟨f₁, _ | ⟨f₂, rest⟩⟩
      · have hs0 : rowSums = [] := by simp at hlen; exact hlen
        subst hs0
        exact ⟨s, [], PCState.IsPrefix.refl s, by simp, by simp, rfl,
          ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩,
          fun _ h1 _ => False.elim (by simp [emitRowZipPass] at h1), hK⟩
      · rcases rowSums with _ | ⟨r₀, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega)
        obtain ⟨bR, hpR, hltR, heqR⟩ := hrow 0 (by simp) (by simp)
        dsimp only [List.getElem_cons_zero] at hpR hltR heqR
        let rf := pcRefl s r₀ (Nat.lt_of_lt_of_le (hrs r₀ List.mem_cons_self) hpO.length_le)
        have hrb : rf.s.b = s.b := pcZeroGates_b_eq rf.pref rf.gates_le
        refine ⟨rf.s, [r₀], rf.pref, by have g1 := rf.gates_le; omega, by have l1 := rf.lines_le; omega, rfl,
          ⟨rfl, fun k h₁ _ => by cases k; exact ⟨rf.idx, rf.hasEq⟩; simp [emitPairAddPass] at h₁⟩,
          fun k h₁ _ => by
            cases k
            · exact ⟨bR, hpR.trans rf.pref.1, hltR, heqR⟩
            · exfalso; simp [emitRowZipPass] at h₁,
          hrb ▸ hK⟩
      · rcases rowSums with _ | ⟨r₁, _ | ⟨r₂, rRest⟩⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega)
        let sP := emitFinFun c (fun b' j => b'.emitAdd (f₁ j) (f₂ j)) bZ; let sO1 := bO.emitAdd r₁ r₂
        have hp_sP : sP.1.IsPrefix s.b := (ht_emitRowZipPass_pref sP.1 rest).trans hpZ
        have hp_sO1 : sO1.1.IsPrefix s.b := (ht_emitPairAddPass_pref sO1.1 rRest).trans hpO
        have hbZ_s : bZ.IsPrefix s.b := (ht_emitRowZipPass_pref bZ (f₁ :: f₂ :: rest)).trans hpZ
        obtain ⟨bR₁, hpR₁, hltR₁, heqR₁⟩ := hrow 0 (by simp) (by simp)
        obtain ⟨bR₂, hpR₂, hltR₂, heqR₂⟩ := hrow 1 (by simp) (by simp)
        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hpR₁ hltR₁ heqR₁ hpR₂ hltR₂ heqR₂
        have hsP_s : ∀ j : Fin c, sP.2 j < s.b.gates.length ∧ s.b.wireDepth (sP.2 j) ≤ Kws + 1 := fun j => by
          have hgP := ht_emitFinFun_add_gate c f₁ f₂ bZ j; have hg := ht_ab_pref_gate hp_sP hgP.2
          rw [wireDepth_of_getElem?_bin false s.b s.wf hg]
          exact ⟨Nat.lt_of_lt_of_le hgP.1 hp_sP.length_le,
            Nat.succ_le_succ (max_le (hdr f₁ List.mem_cons_self j) (hdr f₂ (by simp) j))⟩
        let wsZ := (List.finRange c).map sP.2; let sB := emitBalSum s.b wsZ
        have hB_wf := algGatesValid_emitBalSum s.seeded s.wf wsZ
          (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (hsP_s j).1)
        have hB_dep := emitBalSum_allDepth s.seeded wsZ (Kall := max Kall (Kws + Nat.log2 c + 4))
          (Kws := Kws + 1) hK (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact hsP_s j)
        have hB_g : sB.1.gates.length ≤ s.b.gates.length + c := by
          simpa [wsZ] using ht_emitBalSum_gates_le s.b wsZ
        let sLift := s.liftEmit sB.1 hB_wf.1 hB_wf.2.1
        let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = sB.1 := sLift.2.2.1
        have hK1 : AllWireDepthBounded s1.b (max Kall (Kws + Nat.log2 c + 4)) := by
          rw [hb1]; exact hk_weaken _ (by simp [wsZ]; omega) hB_dep.2.1
        have hsum_lt := Nat.lt_of_lt_of_le (ht_emitAdd_gate bO r₁ r₂).2 (hp_sO1.trans hp1.1).length_le
        have hsum_g : s1.b.gates[sO1.2]? = some (.add (emitBalSum bR₁ ((List.finRange c).map f₁)).2
            (emitBalSum bR₂ ((List.finRange c).map f₂)).2) := by
          rw [← heqR₁, ← heqR₂]; exact PCState.pref_gate hp1 (ht_ab_pref_gate hp_sO1 (ht_emitAdd_gate bO r₁ r₂).1)
        let rAdd := pcBalSum_add s1 bR₁ bR₂ s.b ((List.finRange c).map f₁) ((List.finRange c).map f₂) wsZ
          (by simp) (by simp [wsZ]) (hpR₁.trans hp1.1) (hpR₂.trans hp1.1)
          (by rw [hb1]; exact AlgBuilder.IsPrefix.refl _)
          (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact hltR₁ j)
          (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact hltR₂ j)
          (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; exact (hsP_s j).1)
          (fun k h1 _ _ => by
            have hk : k < c := by simpa using h1
            simp only [wsZ, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            exact PCState.pref_gate hp1 (ht_ab_pref_gate hp_sP (ht_emitFinFun_add_gate c f₁ f₂ bZ ⟨k, hk⟩).2))
          sO1.2 hsum_lt hsum_g hK1
          (fun w hw => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
            rw [wireDepth_eq_of_isPrefix hp1.1 (Nat.lt_of_lt_of_le (hr f₁ List.mem_cons_self j) hbZ_s.length_le)]
            exact hdr f₁ List.mem_cons_self j)
          (fun w hw => by
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
            rw [wireDepth_eq_of_isPrefix hp1.1 (Nat.lt_of_lt_of_le (hr f₂ (by simp) j) hbZ_s.length_le)]
            exact hdr f₂ (by simp) j)
        let hp_pre := hp1.trans rAdd.res.pref
        obtain ⟨s', rzTail, hp', hg', hl', hrzLen, heq', hrow', hK'⟩ := pcPairAddPass_fubini_prop m rest rRest
          (by simp only [List.length_cons] at hm; omega) (by simp only [List.length_cons] at hlen; omega)
          sO1.1 sP.1 rAdd.res.s (hpO.trans hp_pre.1) (hpZ.trans hp_pre.1)
          (fun f hf j => Nat.lt_of_lt_of_le (hr f (by simp [hf]) j)
            (ht_emitFinFun_pref c (β := fun _ => Nat) _ bZ (fun _ _ => ⟨[.add _ _], rfl⟩)).length_le)
          (fun w hw => Nat.lt_of_lt_of_le (hrs w (by simp [hw])) (ht_emitAdd_pref bO r₁ r₂).length_le)
          (fun k hk1 hk2 => let ⟨bR, hpR, hltR, heqR⟩ := hrow (k + 2) (by simp; omega) (by simp; omega)
            ⟨bR, hpR.trans hp_pre.1, hltR, heqR⟩)
          Kall Kws (hk_weaken (max Kall (Kws + Nat.log2 c + 4)) (by simp) rAdd.allDepth) (fun f hf j => by
            rw [wireDepth_eq_of_isPrefix hp_pre.1 (Nat.lt_of_lt_of_le (hr f (by simp [hf]) j) hbZ_s.length_le)]
            exact hdr f (by simp [hf]) j)
        have hdiv : (f₁ :: f₂ :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
        refine ⟨s', sB.2 :: rzTail, hp_pre.trans hp', ?_, ?_,
          by simp only [emitRowZipPass, List.length_cons]; dsimp only [sP] at hrzLen; omega,
          ⟨by simp only [emitPairAddPass, List.length_cons]; have := heq'.1; dsimp only [sO1] at this; omega,
           fun k h₁ h₂ => ?_⟩, fun k h₁ h₂ => ?_, hK'⟩
        · have g1 : s1.b.gates.length ≤ s.b.gates.length + c := by rw [hb1]; exact hB_g
          have g2 := rAdd.res.gates_le; simp only [List.length_map, List.length_finRange] at g2
          have : 17 * c * (rest.length / 2 + 1) = 17 * c * (rest.length / 2) + 17 * c := by ring
          dsimp only [sP, sO1] at hg'; rw [hdiv, this]; omega
        · have l1 : s1.lines.length = s.lines.length := congrArg List.length sLift.2.2.2
          have l2 := rAdd.res.lines_le; simp only [List.length_map, List.length_finRange] at l2
          have : (45 * c + 2) * (rest.length / 2 + 1) = (45 * c + 2) * (rest.length / 2) + (45 * c + 2) := by ring
          dsimp only [sP, sO1] at hl'; rw [hdiv, this]; omega
        · cases k with
          | zero => exact ⟨rAdd.res.idx, rAdd.res.hasEq.mono hp'⟩
          | succ k' => exact heq'.2 k' (by simpa [emitPairAddPass] using h₁) (by simpa using h₂)
        · cases k with
          | zero => refine ⟨s.b, ?_, fun j => (hsP_s j).1, rfl⟩; dsimp only [emitRowZipPass, List.getElem_cons_zero]
                    change sB.1.IsPrefix s'.b; rw [← hb1]; exact (rAdd.res.pref.trans hp').1
          | succ k' => exact hrow' k' (by simpa [emitRowZipPass] using h₁) (by simpa using h₂)

private theorem ht_emitRowZipPass_mem_lt {R : Type} {V c : Nat} :
    ∀ (b : AlgBuilder R V) (rows : List (Fin c → Nat)),
      (∀ f ∈ rows, ∀ j : Fin c, f j < b.gates.length) →
      ∀ f ∈ (emitRowZipPass b rows).2, ∀ j : Fin c, f j < (emitRowZipPass b rows).1.gates.length
  | _, [], _, _, h, _ => nomatch h
  | _, [_], h, f, hf, j => by rcases List.mem_singleton.mp hf with rfl; exact h f List.mem_cons_self j
  | b, f₁ :: f₂ :: rest, h, g, hg, j => by
      dsimp only [emitRowZipPass] at hg ⊢
      let sP := emitFinFun c (fun b' u => b'.emitAdd (f₁ u) (f₂ u)) b
      have hpR := ht_emitRowZipPass_pref sP.1 rest
      have hP : ∀ u ∈ rest, ∀ j', u j' < sP.1.gates.length := fun u hu j' => Nat.lt_of_lt_of_le
        (h u (by simp [hu]) j') (ht_emitFinFun_pref c (β := fun _ => Nat) _ b (fun _ _ => ⟨[.add _ _], rfl⟩)).length_le
      rcases List.mem_cons.mp hg with rfl | htl
      · exact Nat.lt_of_lt_of_le (ht_emitFinFun_add_gate c f₁ f₂ b j).1 hpR.length_le
      · exact ht_emitRowZipPass_mem_lt sP.1 rest hP g htl j

private theorem ht_rowZip_bounds (r c : Nat) (hr : 2 ≤ r) :
    17 * c * (r / 2) + 2 * ((r + 1) / 2) + (40 * c + 6) * ((r + 1) / 2) ≤ (40 * c + 6) * r ∧
    (45 * c + 2) * (r / 2) + 1 + 2 * ((r + 1) / 2) + ((96 * c + 12) * ((r + 1) / 2) + 1) + 1 ≤
      (96 * c + 12) * r + 1 := by
  have h0 : 17 * (r / 2) + 40 * ((r + 1) / 2) ≤ 40 * r ∧
      45 * (r / 2) + 96 * ((r + 1) / 2) ≤ 96 * r ∧
      2 * ((r + 1) / 2) + 6 * ((r + 1) / 2) ≤ 6 * r ∧
      2 * (r / 2) + 1 + 2 * ((r + 1) / 2) + 12 * ((r + 1) / 2) + 2 ≤ 12 * r := by
    rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with h | h | h <;> omega
  have hg_mul : 17 * c * (r / 2) + 40 * c * ((r + 1) / 2) ≤ 40 * c * r := by nlinarith [h0.1]
  have hl_mul : 45 * c * (r / 2) + 96 * c * ((r + 1) / 2) ≤ 96 * c * r := by nlinarith [h0.2.1]
  have h1 := h0.2.2.1; have h2 := h0.2.2.2
  simp only [Nat.add_mul]
  omega

private theorem pcRowZipLoop_row_prop {R : Type} [CommRing R] {n c : Nat} {hyps : List (Nat × Nat)} :
    ∀ (t : Nat) (rows : List (Fin c → Nat)) (rowSums : List Nat)
      (hpos : 1 ≤ rows.length) (hle : rows.length ≤ 2 ^ t) (hlen : rowSums.length = rows.length),
      ∀ (bO bZ : AlgBuilder R n) (s : PCState R n hyps),
        (emitBalSumLoop t bO rowSums).1.IsPrefix s.b → (emitRowZipLoop t bZ rows).1.IsPrefix s.b →
        (∀ f ∈ rows, ∀ j : Fin c, f j < bZ.gates.length) →
        (∀ w ∈ rowSums, w < bO.gates.length) →
        (∀ k (h1 : k < rows.length) (h2 : k < rowSums.length), ∃ bR : AlgBuilder R n,
          (emitBalSum bR ((List.finRange c).map (rows[k]'h1))).1.IsPrefix s.b ∧
          (∀ j : Fin c, (rows[k]'h1) j < bR.gates.length) ∧
          rowSums[k]'h2 = (emitBalSum bR ((List.finRange c).map (rows[k]'h1))).2) →
        ∀ (Kall Kws : Nat), AllWireDepthBounded s.b (max Kall (Kws + t + Nat.log2 c + 4)) →
        (∀ f ∈ rows, ∀ j : Fin c, s.b.wireDepth (f j) ≤ Kws) →
        ∃ s' : PCState R n hyps, ∃ rzSum : Nat,
          s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length + (40 * c + 6) * rows.length ∧
          s'.lines.length ≤ s.lines.length + (96 * c + 12) * rows.length + 1 ∧
          (∃ idx, s'.HasEq idx ((emitBalSumLoop t bO rowSums).2[0]'(by
            rw [ht_emitBalSumLoop_len_one t bO rowSums (by omega) (by omega)]; decide)) rzSum) ∧
          (∃ bR : AlgBuilder R n, let fFin := (emitRowZipLoop t bZ rows).2[0]'(by
              rw [ht_emitRowZipLoop_len_one t bZ rows (by omega) (by omega)]; decide)
            (emitBalSum bR ((List.finRange c).map fFin)).1.IsPrefix s'.b ∧
            (∀ j : Fin c, fFin j < bR.gates.length) ∧
            rzSum = (emitBalSum bR ((List.finRange c).map fFin)).2) ∧
          AllWireDepthBounded s'.b (max Kall (Kws + t + Nat.log2 c + 4))
  | 0, rows, rowSums, hpos, hle, hlen, bO, _, s, hpO, _, _, hrs, hrow, _, _, hK, _ => by
      rw [Nat.pow_zero] at hle
      have hr0 := hrow 0 (by omega) (by omega)
      let rf := pcRefl s (rowSums[0]'(by omega))
        (Nat.lt_of_lt_of_le (hrs _ (List.getElem_mem (by omega))) hpO.length_le)
      have hrb : rf.s.b = s.b := pcZeroGates_b_eq rf.pref rf.gates_le
      obtain ⟨bR, hpR, hltR, heqR⟩ := hr0
      refine ⟨rf.s, rowSums[0]'(by omega), rf.pref, by have g1 := rf.gates_le; omega,
        by have l1 := rf.lines_le; omega, ⟨rf.idx, rf.hasEq⟩,
        ⟨bR, hpR.trans rf.pref.1, hltR, heqR⟩, hrb ▸ hK⟩
  | t + 1, rows, rowSums, hpos, hle, hlen, bO, bZ, s, hpO, hpZ, hr, hrs, hrow, Kall, Kws, hK, hdr => by
      by_cases hlen1 : rows.length = 1
      · rcases rows with _ | ⟨f₀, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen1; omega)
        rcases rowSums with _ | ⟨r₀, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega)
        obtain ⟨bR, hpR, hltR, heqR⟩ := hrow 0 (by simp) (by simp)
        let rf := pcRefl s r₀ (Nat.lt_of_lt_of_le (hrs r₀ List.mem_cons_self)
          ((ht_emitBalSumLoop_pref (t + 1) bO [r₀]).trans hpO).length_le)
        have hrb : rf.s.b = s.b := pcZeroGates_b_eq rf.pref rf.gates_le
        have hbs : (emitBalSumLoop (t + 1) bO [r₀]).2 = [r₀] := ht_emitBalSumLoop_singleton_get (t + 1) bO r₀
        have hrz : (emitRowZipLoop (t + 1) bZ [f₀]).2 = [f₀] := ht_emitRowZipLoop_singleton_get (t + 1) bZ f₀
        dsimp only
        rw [List.getElem_of_eq hbs, List.getElem_of_eq hrz]
        simp only [List.getElem_cons_zero] at heqR hpR hltR ⊢
        exact ⟨rf.s, r₀, rf.pref, by have g1 := rf.gates_le; omega, by have l1 := rf.lines_le; omega,
          ⟨rf.idx, rf.hasEq⟩, ⟨bR, hpR.trans rf.pref.1, hltR, heqR⟩, hrb ▸ hK⟩
      · have h2le : 2 ≤ rows.length := by omega
        let pZ := emitRowZipPass bZ rows; let pO := emitPairAddPass bO rowSums
        have hp_pO : pO.1.IsPrefix s.b := (ht_emitBalSumLoop_pref t pO.1 pO.2).trans hpO
        have hp_pZ : pZ.1.IsPrefix s.b := (ht_emitRowZipLoop_pref t pZ.1 pZ.2).trans hpZ
        obtain ⟨s1, rzSums, hp1, hg1, hl1, hrzLen, heq1, hrow1, hK1⟩ := pcPairAddPass_fubini_prop rows.length
          rows rowSums (Nat.le_refl _) hlen bO bZ s hp_pO hp_pZ hr hrs hrow
          (max Kall (Kws + (t + 1) + Nat.log2 c + 4)) Kws
          (hk_weaken (max (max Kall (Kws + (t + 1) + Nat.log2 c + 4)) (Kws + Nat.log2 c + 4)) (by omega) hK) hdr
        have hpZ_lt := ht_emitRowZipPass_mem_lt bZ rows hr
        have hpZ_d := ht_emitRowZipPass_depth rows bZ s.b Kws hp_pZ s.wf hdr
        have hrz_dep : ∀ w ∈ rzSums, w < s1.b.gates.length ∧ s1.b.wireDepth w ≤ Kws + Nat.log2 c + 2 := by
          intro w hw; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          have hk' : k < pZ.2.length := hrzLen ▸ hk
          obtain ⟨bR, hpR, hltR, heqR⟩ := hrow1 k hk' hk
          have hbd := ht_emitBalSum_depth bR s1.b s1.seeded s1.wf ((List.finRange c).map (pZ.2[k]'hk')) (Kws + 1)
            hpR (fun u hu => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hltR j)
            (fun u hu => by
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
              rw [wireDepth_eq_of_isPrefix hp1.1 (Nat.lt_of_lt_of_le (hpZ_lt _ (List.getElem_mem _) j)
                hp_pZ.length_le)]
              exact hpZ_d _ (List.getElem_mem _) j)
          rw [← heqR] at hbd; exact ⟨hbd.1, by simp only [List.length_map, List.length_finRange] at hbd; omega⟩
        let sL := emitBalSumLoop t s1.b rzSums
        have hL_wf := algGatesValid_emitBalSumLoop t s1.b rzSums s1.wf (fun w hw => (hrz_dep w hw).1)
        have hL_dep := emitBalSumLoop_allDepth t s1.b rzSums (max Kall (Kws + (t + 1) + Nat.log2 c + 4))
          (Kws + Nat.log2 c + 2) (hk_weaken _ (by omega) hK1) hrz_dep
        let sLift := s1.liftEmit sL.1 hL_wf.1 hL_wf.2.1
        let s2 := sLift.1; have hp2 := sLift.2.1; have hb2 : s2.b = sL.1 := sLift.2.2.1
        have hK2 : AllWireDepthBounded s2.b (max Kall (Kws + (t + 1) + Nat.log2 c + 4)) := by
          rw [hb2]; exact hk_weaken _ (by omega) hL_dep.2.1
        obtain ⟨s3, hp3, hg3, hl3, heq_cgr, hK3⟩ := pcBalSumLoopCongr_prop t pO.2 rzSums pO.1 s1.b s2
          (hpO.trans (hp1.trans hp2).1) (by rw [hb2]; exact AlgBuilder.IsPrefix.refl _)
          (ht_emitPairAddPass_mem_lt bO rowSums hrs) (fun w hw => (hrz_dep w hw).1)
          (pcListEq_mono hp2 heq1) (max Kall (Kws + (t + 1) + Nat.log2 c + 4)) hK2
        have hpZ_len : pZ.2.length = (rows.length + 1) / 2 := ht_emitRowZipPass_len bZ rows
        have hpO_len : pO.2.length = (rowSums.length + 1) / 2 := ht_emitPairAddPass_len bO rowSums
        have hpw : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
        have hp123 := hp1.trans (hp2.trans hp3)
        obtain ⟨s4, rzSum, hp4, hg4, hl4, ⟨i2, hi2⟩, ⟨bR4, hpR4, hltR4, heqR4⟩, hK4⟩ := pcRowZipLoop_row_prop t
          pZ.2 rzSums (by rw [hpZ_len]; omega) (by rw [hpZ_len]; omega) hrzLen s1.b pZ.1 s3
          (by rw [← hb2]; exact hp3.1) (hpZ.trans hp123.1) hpZ_lt (fun w hw => (hrz_dep w hw).1)
          (fun k hk1 hk2 => let ⟨bR, hpR, hltR, heqR⟩ := hrow1 k hk1 hk2; ⟨bR, hpR.trans (hp2.trans hp3).1, hltR, heqR⟩)
          Kall (Kws + 1) (hk_weaken _ (by omega) hK3)
          (fun f hf j => by
            rw [wireDepth_eq_of_isPrefix hp123.1 (Nat.lt_of_lt_of_le (hpZ_lt f hf j) hp_pZ.length_le)]
            exact hpZ_d f hf j)
        have hL1 := ht_emitBalSumLoop_len_one t pO.1 pO.2 (by rw [hpO_len, hlen]; omega) (by rw [hpO_len, hlen]; omega)
        have hL2 := ht_emitBalSumLoop_len_one t s1.b rzSums (by rw [hrzLen, hpZ_len]; omega)
          (by rw [hrzLen, hpZ_len]; omega)
        obtain ⟨i1, hi1⟩ := heq_cgr.2 0 (by rw [hL1]; decide) (by rw [hL2]; decide)
        have hlt1 : (emitBalSumLoop t pO.1 pO.2).2[0]'(by rw [hL1]; decide) < s4.b.gates.length :=
          Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t pO.1 pO.2
            (ht_emitPairAddPass_mem_lt bO rowSums hrs) _ (List.getElem_mem _))
            (hpO.trans (hp123.trans hp4).1).length_le
        have hlt2 : rzSum < s4.b.gates.length := by
          rw [heqR4]
          rcases hmap : (List.finRange c).map
              ((emitRowZipLoop t pZ.1 pZ.2).2[0]'(by
                rw [ht_emitRowZipLoop_len_one t pZ.1 pZ.2 (by rw [hpZ_len]; omega) (by rw [hpZ_len]; omega)]
                decide)) with _ | ⟨w₀, tl⟩
          · exact pcZeroLt s4
          · let tb := Nat.log2 (w₀ :: tl).length + 1
            have hb1 := ht_emitBalSumLoop_len_one tb bR4 (w₀ :: tl) (by simp) (Nat.le_of_lt Nat.lt_log2_self)
            have hgb := ht_emitBalSum_get bR4 w₀ tl hb1
            rw [hmap] at hpR4; rw [← hgb]
            exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt tb bR4 (w₀ :: tl) (fun u hu => by
              rw [← hmap] at hu; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hltR4 j) _
              (List.getElem_mem _)) hpR4.length_le
        let rt := pcTrans s4 hlt1 hlt2 (hi1.mono hp4) hi2
        have hrb_t : rt.s.b = s4.b := pcZeroGates_b_eq rt.pref rt.gates_le
        have hg_s2 : s2.b.gates.length ≤ s1.b.gates.length + 2 * rzSums.length := by
          have h1 : sL.1.gates.length ≤ s1.b.gates.length + rzSums.length :=
            ht_emitBalSumLoop_gates_le t rzSums s1.b
          rw [hb2]; omega
        have hl_s2 : s2.lines.length = s1.lines.length := congrArg List.length sLift.2.2.2
        have hbd := ht_rowZip_bounds rows.length c h2le
        have g_rt := rt.gates_le; have l_rt := rt.lines_le
        rw [hpO_len, hlen] at hl3; rw [hrzLen, hpZ_len] at hg_s2; rw [hpZ_len] at hg4 hl4
        refine ⟨rt.s, rzSum, hp123.trans (hp4.trans rt.pref), by omega, by omega,
          ⟨rt.idx, rt.hasEq⟩, ⟨bR4, hpR4.trans rt.pref.1, hltR4, heqR4⟩, hrb_t ▸ hk_weaken _ (by omega) hK4⟩

private theorem pcRowZipPass_col_prop {R : Type} [CommRing R] {n c : Nat} {hyps : List (Nat × Nat)}
    (j : Fin c) :
    ∀ (m : Nat) (rows : List (Fin c → Nat)) (wsC : List Nat), rows.length ≤ m → wsC.length = rows.length →
      ∀ (bZ bC : AlgBuilder R n) (s : PCState R n hyps),
        (emitRowZipPass bZ rows).1.IsPrefix s.b → (emitPairAddPass bC wsC).1.IsPrefix s.b →
        (∀ f ∈ rows, f j < bZ.gates.length) → (∀ w ∈ wsC, w < bC.gates.length) →
        PCListEq s (rows.map (· j)) wsC → ∀ (K : Nat), AllWireDepthBounded s.b K →
        ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
          s'.lines.length ≤ s.lines.length + rows.length / 2 ∧
          PCListEq s' ((emitRowZipPass bZ rows).2.map (· j)) (emitPairAddPass bC wsC).2 ∧
          AllWireDepthBounded s'.b K
  | 0, rows, wsC, hm, hlen, _, _, s, _, _, _, _, _, _, hK => by
      have h0 : rows = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hc0 : wsC = [] := List.eq_nil_of_length_eq_zero (by rw [h0] at hlen; exact hlen)
      subst h0 hc0
      exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, by simp,
        ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
  | m + 1, rows, wsC, hm, hlen, bZ, bC, s, hpZ, hpC, hr, hc, heq, K, hK => by
      rcases rows with _ | ⟨f₁, _ | ⟨f₂, rest⟩⟩
      · have hc0 : wsC = [] := by simp at hlen; exact hlen
        subst hc0
        exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, by simp,
          ⟨rfl, fun _ h₁ _ => False.elim (Nat.not_lt_zero _ h₁)⟩, hK⟩
      · rcases wsC with _ | ⟨c₀, _ | _⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega)
        exact ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _, heq, hK⟩
      · rcases wsC with _ | ⟨c₁, _ | ⟨c₂, cRest⟩⟩ <;>
          try (exfalso; simp only [List.length_nil, List.length_cons] at hlen; omega)
        let sP := emitFinFun c (fun b' u => b'.emitAdd (f₁ u) (f₂ u)) bZ; let sC := bC.emitAdd c₁ c₂
        have hp_sP : sP.1.IsPrefix s.b := (ht_emitRowZipPass_pref sP.1 rest).trans hpZ
        have hp_sC : sC.1.IsPrefix s.b := (ht_emitPairAddPass_pref sC.1 cRest).trans hpC
        obtain ⟨i0, h0⟩ := heq.2 0 (by simp) (by simp); obtain ⟨i1, h1⟩ := heq.2 1 (by simp) (by simp)
        have hP := ht_emitFinFun_add_gate c f₁ f₂ bZ j; have hCg := ht_emitAdd_gate bC c₁ c₂
        let rC := pcCongrAddWires s (Nat.lt_of_lt_of_le hP.1 hp_sP.length_le)
          (Nat.lt_of_lt_of_le hCg.2 hp_sC.length_le) (ht_ab_pref_gate hp_sP hP.2) (ht_ab_pref_gate hp_sC hCg.1) h0 h1
        have hrb : rC.s.b = s.b := pcZeroGates_b_eq rC.pref rC.gates_le
        have hrest : ∀ f ∈ rest, f j < sP.1.gates.length := fun f hf => Nat.lt_of_lt_of_le (hr f (by simp [hf]))
          (ht_emitFinFun_pref c (β := fun _ => Nat) _ bZ (fun _ _ => ⟨[.add _ _], rfl⟩)).length_le
        have hcRest : ∀ w ∈ cRest, w < sC.1.gates.length := fun w hw => Nat.lt_of_lt_of_le (hc w (by simp [hw]))
          (ht_emitAdd_pref bC c₁ c₂).length_le
        obtain ⟨s', hp', hg', hl', heq', hK'⟩ := pcRowZipPass_col_prop j m rest cRest
          (by simp only [List.length_cons] at hm; omega) (by simp only [List.length_cons] at hlen; omega)
          sP.1 sC.1 rC.s (hpZ.trans rC.pref.1) (hpC.trans rC.pref.1) hrest hcRest
          (pcListEq_mono rC.pref (pcListEq_tail2 (by simpa using heq))) K (hrb ▸ hK)
        have hdiv : (f₁ :: f₂ :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
        refine ⟨s', rC.pref.trans hp', by have g1 := rC.gates_le; omega,
          by have l1 := rC.lines_le; omega,
          ⟨by dsimp only [emitRowZipPass, emitPairAddPass]
              rw [List.length_map, List.length_cons, List.length_cons, ← List.length_map (f := (· j))]
              exact congrArg Nat.succ heq'.1,
           fun k h₁ h₂ => ?_⟩, hK'⟩
        cases k with
        | zero => exact ⟨rC.idx, rC.hasEq.mono hp'⟩
        | succ k' => exact heq'.2 k' (by simpa [emitRowZipPass] using h₁) (by simpa [emitPairAddPass] using h₂)

private theorem pcRowZipLoop_col_prop {R : Type} [CommRing R] {n c : Nat} {hyps : List (Nat × Nat)}
    (j : Fin c) :
    ∀ (t : Nat) (rows : List (Fin c → Nat)) (wsC : List Nat) (bZ bC : AlgBuilder R n) (s : PCState R n hyps),
      wsC.length = rows.length → (emitRowZipLoop t bZ rows).1.IsPrefix s.b →
      (emitBalSumLoop t bC wsC).1.IsPrefix s.b → (∀ f ∈ rows, ∀ j' : Fin c, f j' < bZ.gates.length) →
      (∀ w ∈ wsC, w < bC.gates.length) → PCListEq s (rows.map (· j)) wsC →
      ∀ (K : Nat), AllWireDepthBounded s.b K →
      ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
        s'.lines.length ≤ s.lines.length + 2 * rows.length ∧
        PCListEq s' ((emitRowZipLoop t bZ rows).2.map (· j)) (emitBalSumLoop t bC wsC).2 ∧
        AllWireDepthBounded s'.b K
  | 0, _, _, _, _, s, _, _, _, _, _, heq, _, hK =>
      ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_add_right _ _, heq, hK⟩
  | t + 1, rows, wsC, bZ, bC, s, hlen, hpZ, hpC, hr, hc, heq, K, hK => by
      let pZ := emitRowZipPass bZ rows; let pC := emitPairAddPass bC wsC
      obtain ⟨s1, hp1, hg1, hl1, heq1, hK1⟩ := pcRowZipPass_col_prop j rows.length rows wsC (Nat.le_refl _) hlen
        bZ bC s ((ht_emitRowZipLoop_pref t pZ.1 pZ.2).trans hpZ)
        ((ht_emitBalSumLoop_pref t pC.1 pC.2).trans hpC) (fun f hf => hr f hf j) hc heq K hK
      have hlen_p : pC.2.length = pZ.2.length := by
        dsimp only [pC, pZ]; rw [ht_emitPairAddPass_len, ht_emitRowZipPass_len, hlen]
      obtain ⟨s', hp', hg', hl', heq', hK'⟩ := pcRowZipLoop_col_prop j t pZ.2 pC.2 pZ.1 pC.1 s1 hlen_p
        (hpZ.trans hp1.1) (hpC.trans hp1.1) (ht_emitRowZipPass_mem_lt bZ rows hr)
        (ht_emitPairAddPass_mem_lt bC wsC hc) heq1 K hK1
      have hlpZ : pZ.2.length = (rows.length + 1) / 2 := ht_emitRowZipPass_len bZ rows
      have hdiv : rows.length / 2 + 2 * ((rows.length + 1) / 2) ≤ 2 * rows.length := by
        rcases (by omega : rows.length = 0 ∨ rows.length = 1 ∨ rows.length = 2 ∨ rows.length = 3 ∨
          4 ≤ rows.length) with h | h | h | h | h <;> omega
      rw [hlpZ] at hl'
      exact ⟨s', hp1.trans hp', by omega, by omega, heq', hK'⟩

private theorem pcListEq_refl {R : Type} [CommRing R] {n : Nat} {hyps : List (Nat × Nat)} :
    ∀ (ws : List Nat) (s : PCState R n hyps) (K : Nat),
      (∀ w ∈ ws, w < s.b.gates.length) → AllWireDepthBounded s.b K →
      ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
        s'.lines.length ≤ s.lines.length + ws.length ∧ PCListEq s' ws ws ∧ AllWireDepthBounded s'.b K
  | [], s, _, _, hK =>
      ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_refl _, ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩, hK⟩
  | w :: ws, s, K, hw, hK => by
      let rf := pcRefl s w (hw w List.mem_cons_self); have hrb : rf.s.b = s.b := pcZeroGates_b_eq rf.pref rf.gates_le
      obtain ⟨s', hp', hg', hl', heq', hK'⟩ := pcListEq_refl ws rf.s K
        (fun u hu => PCState.pref_lt rf.pref (hw u (by simp [hu]))) (hrb ▸ hK)
      refine ⟨s', rf.pref.trans hp', by have g1 := rf.gates_le; omega,
        by have l1 := rf.lines_le; simp only [List.length_cons]; omega, ⟨rfl, fun k h₁ _ => ?_⟩, hK'⟩
      cases k with
      | zero => exact ⟨rf.idx, rf.hasEq.mono hp'⟩
      | succ k' => exact heq'.2 k' (by simpa using h₁) (by simpa using h₁)

private theorem pcRowZipLoop_allCols_eq {R : Type} [CommRing R] {n r c : Nat} {hyps : List (Nat × Nat)}
    (M : Fin r → Fin c → Nat) (bZ : AlgBuilder R n) (hrPos : 1 ≤ r)
    (colSums : List Nat) (hcLen : colSums.length = c)
    (hCol : ∀ j : Fin c, ∃ bC : AlgBuilder R n,
      (emitBalSum bC ((List.finRange r).map (fun i => M i j))).1.IsPrefix bZ ∧
      (∀ i : Fin r, M i j < bC.gates.length) ∧
      colSums[j.val]'(by omega) = (emitBalSum bC ((List.finRange r).map (fun i => M i j))).2) :
    ∀ (k : Nat) (s : PCState R n hyps), k ≤ c →
      (emitRowZipLoop (Nat.log2 r + 1) bZ ((List.finRange r).map M)).1.IsPrefix s.b →
      (∀ i j, M i j < bZ.gates.length) → ∀ (K : Nat), AllWireDepthBounded s.b K →
      ∃ s' : PCState R n hyps, s.IsPrefix s' ∧ s'.b.gates.length ≤ s.b.gates.length ∧
        s'.lines.length ≤ s.lines.length + 3 * r * k ∧
        (∀ j : Fin c, j.val < k → ∃ idx, s'.HasEq idx
          (((emitRowZipLoop (Nat.log2 r + 1) bZ ((List.finRange r).map M)).2[0]'(by
            rw [ht_emitRowZipLoop_len_one (Nat.log2 r + 1) bZ ((List.finRange r).map M)
              (by simp; omega) (by simp; exact Nat.le_of_lt Nat.lt_log2_self)]; decide)) j)
          (colSums[j.val]'(by omega))) ∧
        AllWireDepthBounded s'.b K
  | 0, s, _, _, _, _, hK =>
      ⟨s, PCState.IsPrefix.refl s, Nat.le_refl _, Nat.le_refl _, fun _ h => False.elim (Nat.not_lt_zero _ h), hK⟩
  | k + 1, s, hk, hpZ, hM, K, hK => by
      let t := Nat.log2 r + 1
      obtain ⟨s1, hp1, hg1, hl1, hrec, hK1⟩ := pcRowZipLoop_allCols_eq M bZ hrPos colSums hcLen hCol k s
        (Nat.le_of_succ_le hk) hpZ hM K hK
      let j : Fin c := ⟨k, hk⟩
      obtain ⟨bC, hpC, hltC, heqC⟩ := hCol j
      let rows₀ := (List.finRange r).map M; let colⱼ := (List.finRange r).map (fun i => M i j)
      obtain ⟨s2, hp2, hg2, hl2, heqR, hK2⟩ := pcListEq_refl colⱼ s1 K
        (fun w hw => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
          exact Nat.lt_of_lt_of_le (hM i j) ((ht_emitRowZipLoop_pref t bZ rows₀).trans (hpZ.trans hp1.1)).length_le)
        hK1
      have heqMap : rows₀.map (· j) = colⱼ := by simp [rows₀, colⱼ, List.map_map, Function.comp]
      have hlen_col : colⱼ.length = rows₀.length := by simp [colⱼ, rows₀]
      have hpow : r ≤ 2 ^ t := Nat.le_of_lt Nat.lt_log2_self
      cases hcol_c : colⱼ with
      | nil =>
          exact False.elim
            (by have hl : colⱼ.length = r := (by simp [colⱼ]); rw [hcol_c, List.length_nil] at hl; omega)
      | cons c₀ cTail =>
          have hrew : Nat.log2 (c₀ :: cTail).length + 1 = t := by rw [← hcol_c]; simp [colⱼ, t]
          have hpC' : (emitBalSumLoop t bC colⱼ).1.IsPrefix s2.b := by
            have hp0 : (emitBalSum bC colⱼ).1.IsPrefix s2.b :=
              (hpC.trans (ht_emitRowZipLoop_pref t bZ rows₀)).trans (hpZ.trans (hp1.trans hp2).1)
            rw [hcol_c] at hp0 ⊢; rw [← hrew]; exact hp0
          obtain ⟨s3, hp3, hg3, hl3, heq3, hK3⟩ := pcRowZipLoop_col_prop j t rows₀ colⱼ bZ bC s2 hlen_col
            (hpZ.trans (hp1.trans hp2).1) hpC'
            (fun f hf j' => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf; exact hM i j')
            (fun w hw => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact hltC i)
            (heqMap ▸ heqR) K hK2
          have hz1 := ht_emitRowZipLoop_len_one t bZ rows₀ (by simp [rows₀]; omega) (by simp [rows₀]; exact hpow)
          have hb_len := ht_emitBalSumLoop_len_one t bC colⱼ (by simp [colⱼ]; omega) (by simp [colⱼ]; exact hpow)
          obtain ⟨i_j, hi_j⟩ := heq3.2 0 (by simp [hz1]) (by rw [hb_len]; decide)
          have hgetC : (emitBalSumLoop t bC colⱼ).2[0]'(by rw [hb_len]; decide) = (emitBalSum bC colⱼ).2 := by
            have hh := ht_emitBalSum_loop_get bC c₀ cTail hrew.symm (by rw [← hcol_c]; exact hb_len)
            simpa [hcol_c] using hh
          rw [List.getElem_map, hgetC, ← heqC] at hi_j
          have hl_tot : s3.lines.length ≤ s.lines.length + 3 * r * (k + 1) := by
            have hc_len : colⱼ.length = r := by simp [colⱼ]
            have hr_len : rows₀.length = r := by simp [rows₀]
            rw [hc_len] at hl2; rw [hr_len] at hl3
            have h3 : 3 * r * k + r + 2 * r = 3 * r * (k + 1) := by ring
            omega
          refine ⟨s3, hp1.trans (hp2.trans hp3), by omega, hl_tot, fun j' hj' => ?_, hK3⟩
          by_cases hjk : j'.val < k
          · obtain ⟨idx, hq⟩ := hrec j' hjk; exact ⟨idx, hq.mono (hp2.trans hp3)⟩
          · have hjeq : j' = j := Fin.ext (by dsimp only [j]; omega)
            subst hjeq; exact ⟨i_j, hi_j⟩

private theorem ht_emitFinFun_add_valid {R : Type} [CommRing R] {V : Nat} :
    ∀ (k : Nat) (f₁ f₂ : Fin k → Nat) (b : AlgBuilder R V) (Kall Kws : Nat),
      algGatesValid 0 b.gates = true → AllWireDepthBounded b Kall →
      (∀ j : Fin k, f₁ j < b.gates.length ∧ b.wireDepth (f₁ j) ≤ Kws) →
      (∀ j : Fin k, f₂ j < b.gates.length ∧ b.wireDepth (f₂ j) ≤ Kws) →
      let res := emitFinFun k (fun b' u => b'.emitAdd (f₁ u) (f₂ u)) b
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧ res.1.gates.length ≤ b.gates.length + k ∧
      AllWireDepthBounded res.1 (max Kall (Kws + 1))
  | 0, _, _, b, _, _, hwf, hK, _, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, hwf, Nat.le_refl _, allWireDepthBounded_weaken (le_max_left _ _) hK⟩
  | k + 1, f₁, f₂, b, Kall, Kws, hwf, hK, h1, h2 => by
      dsimp only [emitFinFun]
      have hd1 := h1 0; have hd2 := h2 0
      let s0 := b.emitAdd (f₁ 0) (f₂ 0); have hp0 := ht_emitAdd_pref b (f₁ 0) (f₂ 0)
      have ih := ht_emitFinFun_add_valid k (fun j => f₁ j.succ) (fun j => f₂ j.succ) s0.1 (max Kall (Kws + 1)) Kws
        (algGatesValid_emitAdd hwf hd1.1 hd2.1)
        (allWireDepthBounded_push hK (.add _ _) (Nat.succ_le_succ (max_le hd1.2 hd2.2)))
        (fun j => ⟨Nat.lt_of_lt_of_le (h1 j.succ).1 hp0.length_le,
          by rw [wireDepth_eq_of_isPrefix hp0 (h1 j.succ).1]; exact (h1 j.succ).2⟩)
        (fun j => ⟨Nat.lt_of_lt_of_le (h2 j.succ).1 hp0.length_le,
          by rw [wireDepth_eq_of_isPrefix hp0 (h2 j.succ).1]; exact (h2 j.succ).2⟩)
      have hs0_len : s0.1.gates.length = b.gates.length + 1 := by simp [s0, AlgBuilder.emitAdd, AlgBuilder.push]
      have ih_len := ih.2.2.1; dsimp only [s0] at hs0_len ih_len
      have hmax : max (max Kall (Kws + 1)) (Kws + 1) = max Kall (Kws + 1) := by omega
      exact ⟨hp0.trans ih.1, ih.2.1, by omega, hmax ▸ ih.2.2.2⟩

private theorem ht_emitRowZipLoop_valid_depth {R : Type} [CommRing R] {V c : Nat} :
    ∀ (t : Nat) (rows : List (Fin c → Nat)) (b : AlgBuilder R V) (Kall Kws : Nat),
      algGatesValid 0 b.gates = true → AllWireDepthBounded b Kall →
      (∀ f ∈ rows, ∀ j : Fin c, f j < b.gates.length ∧ b.wireDepth (f j) ≤ Kws) →
      let res := emitRowZipLoop t b rows
      b.IsPrefix res.1 ∧ algGatesValid 0 res.1.gates = true ∧
      res.1.gates.length ≤ b.gates.length + 2 * c * rows.length ∧ AllWireDepthBounded res.1 (max Kall (Kws + t))
  | 0, _, b, _, _, hwf, hK, _ =>
      ⟨AlgBuilder.IsPrefix.refl b, hwf, Nat.le_add_right _ _, allWireDepthBounded_weaken (le_max_left _ _) hK⟩
  | t + 1, rows, b, Kall, Kws, hwf, hK, hr => by
      have hpass : ∀ (m : Nat) (rs : List (Fin c → Nat)), rs.length ≤ m → ∀ (b₀ : AlgBuilder R V) (Ka : Nat),
          algGatesValid 0 b₀.gates = true → AllWireDepthBounded b₀ Ka →
          (∀ f ∈ rs, ∀ j : Fin c, f j < b₀.gates.length ∧ b₀.wireDepth (f j) ≤ Kws) →
          let p := emitRowZipPass b₀ rs
          b₀.IsPrefix p.1 ∧ algGatesValid 0 p.1.gates = true ∧
          p.1.gates.length ≤ b₀.gates.length + c * (rs.length / 2) ∧ AllWireDepthBounded p.1 (max Ka (Kws + 1)) := by
        intro m; induction m with
        | zero =>
            intro rs hm b₀ Ka hwf₀ hK₀ _
            have h0 : rs = [] := List.eq_nil_of_length_eq_zero (by omega); subst h0
            exact ⟨AlgBuilder.IsPrefix.refl b₀, hwf₀, by simp [emitRowZipPass],
              allWireDepthBounded_weaken (le_max_left _ _) hK₀⟩
        | succ m' ihP =>
            intro rs hm b₀ Ka hwf₀ hK₀ hrs₀
            rcases rs with _ | ⟨f₁, _ | ⟨f₂, rest⟩⟩
            · exact ⟨AlgBuilder.IsPrefix.refl b₀, hwf₀, by simp [emitRowZipPass],
                allWireDepthBounded_weaken (le_max_left _ _) hK₀⟩
            · exact ⟨AlgBuilder.IsPrefix.refl b₀, hwf₀, by simp [emitRowZipPass],
                allWireDepthBounded_weaken (le_max_left _ _) hK₀⟩
            · have hP := ht_emitFinFun_add_valid c f₁ f₂ b₀ Ka Kws hwf₀ hK₀ (hrs₀ f₁ (by simp)) (hrs₀ f₂ (by simp))
              let sP := emitFinFun c (fun b' u => b'.emitAdd (f₁ u) (f₂ u)) b₀
              have ih := ihP rest (by simp at hm; omega) sP.1 (max Ka (Kws + 1)) hP.2.1 hP.2.2.2
                (fun f hf j =>
                  let h := hrs₀ f (by simp [hf]) j; ht_wireDepth_pref_lt (AlgBuilder.IsPrefix.refl _) hP.1 h.1 h.2)
              have hdiv : (f₁ :: f₂ :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
              have hmax : max (max Ka (Kws + 1)) (Kws + 1) = max Ka (Kws + 1) := by omega
              have g1 := hP.2.2.1; have g2 := ih.2.2.1
              exact ⟨hP.1.trans ih.1, ih.2.1,
                by dsimp only [emitRowZipPass]; dsimp only [sP] at g2; nlinarith, hmax ▸ ih.2.2.2⟩
      have hp := hpass rows.length rows (Nat.le_refl _) b Kall hwf hK hr
      let p := emitRowZipPass b rows
      have hmem := ht_emitRowZipPass_mem_lt b rows (fun f hf j => (hr f hf j).1)
      have hdep := ht_emitRowZipPass_depth rows b p.1 Kws (AlgBuilder.IsPrefix.refl _) hp.2.1
        (fun f hf j => by rw [wireDepth_eq_of_isPrefix hp.1 (hr f hf j).1]; exact (hr f hf j).2)
      have ih := ht_emitRowZipLoop_valid_depth t p.2 p.1 (max Kall (Kws + 1)) (Kws + 1) hp.2.1 hp.2.2.2
        (fun f hf j => ⟨hmem f hf j, hdep f hf j⟩)
      have hlen := ht_emitRowZipPass_len b rows
      have hdiv : rows.length / 2 + 2 * ((rows.length + 1) / 2) ≤ 2 * rows.length := by
        rcases (by omega : rows.length = 0 ∨ rows.length = 1 ∨ rows.length = 2 ∨ rows.length = 3 ∨
          4 ≤ rows.length) with h | h | h | h | h <;> omega
      have hmul : c * (rows.length / 2) + 2 * c * ((rows.length + 1) / 2) ≤ 2 * c * rows.length := by nlinarith [hdiv]
      have g1 := hp.2.2.1; have g2 := ih.2.2.1; rw [hlen] at g2
      have hmax : max (max Kall (Kws + 1)) (Kws + 1 + t) = max Kall (Kws + (t + 1)) := by omega
      exact ⟨hp.1.trans ih.1, ih.2.1, by dsimp only [emitRowZipLoop]; dsimp only [p] at g1 g2; omega, hmax ▸ ih.2.2.2⟩

private theorem pcBalSum_fubini_prop {R : Type} [CommRing R] {n r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (M : Fin r → Fin c → Nat) (bOR bOC : AlgBuilder R n) (rowSums colSums : List Nat)
    (hrLen : rowSums.length = r) (hcLen : colSums.length = c)
    (hpOR : (emitBalSum bOR rowSums).1.IsPrefix s.b) (hpOC : (emitBalSum bOC colSums).1.IsPrefix s.b)
    (hrowS : ∀ w ∈ rowSums, w < bOR.gates.length) (hcolS : ∀ w ∈ colSums, w < bOC.gates.length)
    (hM : ∀ i j, M i j < s.b.gates.length)
    (hRow : ∀ i : Fin r, ∃ bR : AlgBuilder R n,
      (emitBalSum bR ((List.finRange c).map (M i))).1.IsPrefix s.b ∧ (∀ j : Fin c, M i j < bR.gates.length) ∧
      rowSums[i.val]'(by omega) = (emitBalSum bR ((List.finRange c).map (M i))).2)
    (hCol : ∀ j : Fin c, ∃ bC : AlgBuilder R n,
      (emitBalSum bC ((List.finRange r).map (fun i => M i j))).1.IsPrefix s.b ∧
      (∀ i : Fin r, M i j < bC.gates.length) ∧
      colSums[j.val]'(by omega) = (emitBalSum bC ((List.finRange r).map (fun i => M i j))).2)
    {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall) (hdM : ∀ i j, s.b.wireDepth (M i j) ≤ Kws) :
    ∃ s' : PCState R n hyps, s.IsPrefix s' ∧
      s'.b.gates.length ≤ s.b.gates.length + (44 * r * c + 6 * r + 1) ∧
      s'.lines.length ≤ s.lines.length + (105 * r * c + 15 * r + 6 * c + 12) ∧
      (emitBalSum bOR rowSums).2 < s'.b.gates.length ∧ (emitBalSum bOC colSums).2 < s'.b.gates.length ∧
      (∃ idx, s'.HasEq idx (emitBalSum bOR rowSums).2 (emitBalSum bOC colSums).2) ∧
      AllWireDepthBounded s'.b (max Kall (Kws + Nat.log2 r + Nat.log2 c + 6)) := by
  rcases r with _ | r'
  · have hrow_nil : rowSums = [] := List.eq_nil_of_length_eq_zero hrLen
    let r0 := pcRefl s 0 (pcZeroLt s); have hrb0 : r0.s.b = s.b := pcZeroGates_b_eq r0.pref r0.gates_le
    have hcZ : PCListZero r0.s colSums := fun k hk => by
      obtain ⟨bC, _, _, heqC⟩ := hCol ⟨k, by omega⟩; rw [heqC]; exact ⟨r0.idx, r0.hasEq⟩
    let rZ := pcBalSum_allZero r0.s bOC colSums (hrb0 ▸ hpOC) hcolS hcZ (hrb0 ▸ hK)
    let rb := (pcbWithSetup r0.pref 0 1 r0.gates_le r0.lines_le rZ.symm).weaken
      (G₂ := 44 * 0 * c + 6 * 0 + 1) (L₂ := 105 * 0 * c + 15 * 0 + 6 * c + 12)
      (K₂ := max Kall (Kws + Nat.log2 0 + Nat.log2 c + 6))
      (by simp) (by rw [hcLen]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]; omega)
      (max_le (le_max_left _ _) (le_trans (by omega : 1 ≤ Kws + Nat.log2 0 + Nat.log2 c + 6) (le_max_right _ _)))
    rw [hrow_nil]
    exact ⟨rb.res.s, rb.res.pref, rb.res.gates_le, rb.res.lines_le, pcZeroLt rb.res.s, rb.res.w2_lt,
      ⟨rb.res.idx, rb.res.hasEq⟩, rb.allDepth⟩
  · let t := Nat.log2 (r' + 1) + 1; let rows₀ : List (Fin c → Nat) := (List.finRange (r' + 1)).map M
    let sZ := emitRowZipLoop t s.b rows₀
    have hZ_spec := ht_emitRowZipLoop_valid_depth t rows₀ s.b Kall Kws s.wf hK
      (fun f hf j => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf; exact ⟨hM i j, hdM i j⟩)
    let sLift := s.liftEmit sZ.1 hZ_spec.1 hZ_spec.2.1
    let s1 := sLift.1; have hp1 := sLift.2.1; have hb1 : s1.b = sZ.1 := sLift.2.2.1
    have hK1 : AllWireDepthBounded s1.b (max Kall (Kws + t + Nat.log2 c + 4)) := by
      rw [hb1]; exact hk_weaken _ (by omega) hZ_spec.2.2.2
    have hrows_len : rows₀.length = r' + 1 := by simp [rows₀]
    have hpow : rows₀.length ≤ 2 ^ t := by rw [hrows_len]; exact Nat.le_of_lt Nat.lt_log2_self
    rcases hrow_c : rowSums with _ | ⟨rw₀, rwTl⟩
    · exact False.elim (by rw [hrow_c] at hrLen; cases hrLen)
    · have hpOR_t : (emitBalSumLoop t bOR rowSums).1.IsPrefix s1.b := by
        have hrew : Nat.log2 (rw₀ :: rwTl).length + 1 = t := by rw [← hrow_c, hrLen]
        have hp' : (emitBalSum bOR rowSums).1.IsPrefix s1.b := hpOR.trans hp1.1
        rw [hrow_c] at hp' ⊢; rw [← hrew]; exact hp'
      obtain ⟨s2, rzSum, hp2, hg2, hl2, ⟨i_r, heq_r⟩, ⟨bR_fin, hpR_fin, hltR_fin, heqR_fin⟩, hK2⟩ :=
        pcRowZipLoop_row_prop t rows₀ rowSums (by omega) hpow (hrLen.trans hrows_len.symm) bOR s.b s1
          hpOR_t (by rw [hb1]; exact AlgBuilder.IsPrefix.refl _)
          (fun f hf j => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf; exact hM i j) hrowS
          (fun k hk1 _ => by
            obtain ⟨bR, hpR, hltR, heqR⟩ := hRow ⟨k, by omega⟩
            simp only [rows₀, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            exact ⟨bR, hpR.trans hp1.1, hltR, heqR⟩)
          Kall Kws hK1 (fun f hf j => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
            rw [wireDepth_eq_of_isPrefix hp1.1 (hM i j)]; exact hdM i j)
      obtain ⟨s3, hp3, hg3, hl3, hallC, hK3⟩ := pcRowZipLoop_allCols_eq M s.b (Nat.le_add_left 1 r') colSums hcLen
        hCol c s2 (Nat.le_refl _) (by rw [← hb1]; exact hp2.1) hM (max Kall (Kws + t + Nat.log2 c + 4)) hK2
      let fFin := (emitRowZipLoop t s.b rows₀).2[0]'(by
        rw [ht_emitRowZipLoop_len_one t s.b rows₀ (by simp [rows₀])
          (by simp [rows₀]; exact Nat.le_of_lt Nat.lt_log2_self)]; decide)
      have hlistEq : PCListEq s3 ((List.finRange c).map fFin) colSums :=
        ⟨by simp [hcLen], fun k hk1 _ => by
          have hk_c : k < c := by simpa using hk1
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]; exact hallC ⟨k, hk_c⟩ hk_c⟩
      let rCgr := pcBalSum_congr s3 bR_fin bOC ((List.finRange c).map fFin) colSums
        (hpR_fin.trans hp3.1) (hpOC.trans (hp1.trans (hp2.trans hp3)).1)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu; exact hltR_fin j) hcolS hlistEq hK3
      have hrow_t : Nat.log2 (rw₀ :: rwTl).length + 1 = t := by rw [← hrow_c, hrLen]
      have hbR_len := ht_emitBalSumLoop_len_one t bOR rowSums (by rw [hrLen]; omega)
        (by rw [hrLen]; exact Nat.le_of_lt Nat.lt_log2_self)
      have hgetR : (emitBalSumLoop t bOR rowSums).2[0]'(by rw [hbR_len]; decide) = (emitBalSum bOR rowSums).2 := by
        have hh := ht_emitBalSum_loop_get bOR rw₀ rwTl hrow_t.symm (by rw [← hrow_c]; exact hbR_len)
        simpa [hrow_c] using hh
      rw [hgetR] at heq_r
      have hOR_lt : (emitBalSum bOR rowSums).2 < rCgr.res.s.b.gates.length := by
        rw [← hgetR]
        exact Nat.lt_of_lt_of_le (ht_emitBalSumLoop_mem_lt t bOR rowSums hrowS _ (List.getElem_mem _))
          (hpOR_t.trans (hp2.trans (hp3.trans rCgr.res.pref)).1).length_le
      have hCgr_eq : rCgr.res.s.HasEq rCgr.res.idx rzSum (emitBalSum bOC colSums).2 := by
        rw [heqR_fin]; exact rCgr.res.hasEq
      let rt := pcTrans rCgr.res.s hOR_lt rCgr.res.w2_lt (heq_r.mono (hp3.trans rCgr.res.pref)) hCgr_eq
      have hrb_t : rt.s.b = rCgr.res.s.b := pcZeroGates_b_eq rt.pref rt.gates_le
      have hg_s1 : s1.b.gates.length ≤ s.b.gates.length + 2 * ((r' + 1) * c) := by
        have h1 : s1.b.gates.length ≤ s.b.gates.length + 2 * c * (r' + 1) := by
          simpa [sZ, rows₀, hb1] using hZ_spec.2.2.1
        have he : 2 * c * (r' + 1) = 2 * ((r' + 1) * c) := by ring
        rw [he] at h1; exact h1
      have hl1 : s1.lines.length = s.lines.length := congrArg List.length sLift.2.2.2
      have hlg : rCgr.res.s.lines.length ≤ s3.lines.length + (2 * c + 1) := by simpa using rCgr.res.lines_le
      have hg_cgr := rCgr.res.gates_le; have g_rt := rt.gates_le; have l_rt := rt.lines_le
      rw [hrows_len] at hg2 hl2
      have he_g2 : (40 * c + 6) * (r' + 1) = 40 * ((r' + 1) * c) + 6 * (r' + 1) := by ring
      have he_l2 : (96 * c + 12) * (r' + 1) = 96 * ((r' + 1) * c) + 12 * (r' + 1) := by ring
      have he_l3 : 3 * (r' + 1) * c = 3 * ((r' + 1) * c) := by ring
      have he_tg : 44 * (r' + 1) * c = 44 * ((r' + 1) * c) := by ring
      have he_tl : 105 * (r' + 1) * c = 105 * ((r' + 1) * c) := by ring
      rw [he_g2] at hg2; rw [he_l2] at hl2; rw [he_l3] at hl3; rw [← hrow_c]
      exact ⟨rt.s, hp1.trans (hp2.trans (hp3.trans (rCgr.res.pref.trans rt.pref))),
        by rw [he_tg]; omega, by rw [he_tl]; omega, hOR_lt, rCgr.res.w2_lt, ⟨rt.idx, rt.hasEq⟩,
        hrb_t ▸ hk_weaken _ (by dsimp only [t]; omega) rCgr.allDepth⟩

/-- Double-sum interchange (`∑_i ∑_j M i j = ∑_j ∑_i M i j`) in `O(r * c)` gates/lines
and `O(log r + log c)` all-gate depth (`pcBalSum_fubini`). -/
noncomputable def pcBalSum_fubini {R : Type} [CommRing R] {n r c : Nat} {hyps : List (Nat × Nat)}
    (s : PCState R n hyps) (M : Fin r → Fin c → Nat) (bOR bOC : AlgBuilder R n) (rowSums colSums : List Nat)
    (hrLen : rowSums.length = r) (hcLen : colSums.length = c)
    (hpOR : (emitBalSum bOR rowSums).1.IsPrefix s.b) (hpOC : (emitBalSum bOC colSums).1.IsPrefix s.b)
    (hrowS : ∀ w ∈ rowSums, w < bOR.gates.length) (hcolS : ∀ w ∈ colSums, w < bOC.gates.length)
    (hM : ∀ i j, M i j < s.b.gates.length)
    (hRow : ∀ i : Fin r, ∃ bR : AlgBuilder R n,
      (emitBalSum bR ((List.finRange c).map (M i))).1.IsPrefix s.b ∧ (∀ j : Fin c, M i j < bR.gates.length) ∧
      rowSums[i.val]'(by omega) = (emitBalSum bR ((List.finRange c).map (M i))).2)
    (hCol : ∀ j : Fin c, ∃ bC : AlgBuilder R n,
      (emitBalSum bC ((List.finRange r).map (fun i => M i j))).1.IsPrefix s.b ∧
      (∀ i : Fin r, M i j < bC.gates.length) ∧
      colSums[j.val]'(by omega) = (emitBalSum bC ((List.finRange r).map (fun i => M i j))).2)
    {Kall Kws : Nat} (hK : AllWireDepthBounded s.b Kall) (hdM : ∀ i j, s.b.wireDepth (M i j) ≤ Kws) :
    PCBnd s (emitBalSum bOR rowSums).2 (emitBalSum bOC colSums).2
      (44 * r * c + 6 * r + 1) (105 * r * c + 15 * r + 6 * c + 12) (max Kall (Kws + Nat.log2 r + Nat.log2 c + 6)) :=
  pcbOfExists (pcBalSum_fubini_prop s M bOR bOC rowSums colSums hrLen hcLen hpOR hpOC hrowS hcolS
    hM hRow hCol hK hdM)

/-! ## Section 2: General `O(log² n)`-to-Quasipolynomial Compilation, VSBR, & Schur Bridges -/

/-- General `P_c(R)` all-gate depth to `P_f(R)` size bridge over any variable count `V`:
if `AllWireDepthBounded π.b K`, then `π.maxDepth ≤ K` and `(pcProof_to_pfProof π).size` is
`O(π.lines.length · 2 ^ K)`. -/
theorem pcProof_allDepth_pfProof_bound {R : Type} [CommRing R] {V : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R V hyps lhs rhs)
    {K : Nat} (hK : AllWireDepthBounded π.b K) :
    π.maxDepth ≤ K ∧
    (pcProof_to_pfProof π).size ≤ π.lines.length * (900 * 2 ^ (K + 1) + 2000) + 4 * 2 ^ (K + 1) + 6 := by
  have hm := π.maxDepth_le_of_allWireDepthBounded hK
  have hpow : 2 ^ (π.maxDepth + 1) ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hm, le_trans (pcProof_to_pfProof_size_le π) ?_⟩
  nlinarith

/-- Quasipolynomial `n^{O(log n)}` formula proof size bound: any `P_c(R)` proof of
`π.lines.length ≤ L` lines and all-gate depth `≤ C * (Nat.log2 (m + 2) + 1) ^ 2` unfolds to
a `P_f(R)` proof of size bounded by `O(L · 2 ^ (C · (Nat.log2 (m + 2) + 1) ^ 2))`. -/
theorem pcProof_log2Sq_to_quasipoly_pfProof {R : Type} [CommRing R] {V m C L : Nat}
    {hyps : List (Nat × Nat)} {lhs rhs : Nat} (π : PCProof R V hyps lhs rhs)
    (hlen : π.lines.length ≤ L) (hK : AllWireDepthBounded π.b (C * (Nat.log2 (m + 2) + 1) ^ 2)) :
    let K := C * (Nat.log2 (m + 2) + 1) ^ 2
    π.maxDepth ≤ K ∧
    (pcProof_to_pfProof π).size ≤ L * (900 * 2 ^ (K + 1) + 2000) + 4 * 2 ^ (K + 1) + 6 := by
  obtain ⟨hm, hsz⟩ := pcProof_allDepth_pfProof_bound π hK
  refine ⟨hm, le_trans hsz ?_⟩
  have hmul : π.lines.length * (900 * 2 ^ (C * (Nat.log2 (m + 2) + 1) ^ 2 + 1) + 2000) ≤
      L * (900 * 2 ^ (C * (Nat.log2 (m + 2) + 1) ^ 2 + 1) + 2000) := Nat.mul_le_mul_right _ hlen
  exact Nat.add_le_add_right (Nat.add_le_add_right hmul _) _

section VSBRBridge
open PNP.AlgebraicNaturalProofsCore PNP.VSBRDepthReduction PNP.VSBRBalancedCompilation

/-- VSBR low-depth circuit balancing semantic bridge (`vsbr_pc_semantic_bridge`):
every well-formed `AlgCircuit F n` homogeneous of degree `d` compiles via Strassen homogenization
and VSBR balancing to an equivalent `ArithDAG F n` (`D.toMvPoly = C.toMvPoly`) with polynomial
size and `O(log d · log(C.numGates · d))` binary depth. -/
theorem vsbr_pc_semantic_bridge {F : Type} [CommRing F] {n : Nat}
    (C : AlgCircuit F n) (hWF : C.WellFormed = true) (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) :
    let H := strassenHomogenizeAt (algCircuitToArithDAG C) d d
    let D := balancedHomogToArithDAG (vsbrCompile H)
    D.WellFormed ∧
    D.size ≤ (H.size + H.size ^ 2) * (9 * (H.size ^ 4 + H.size ^ 2 + H.size + 1) + 9) ∧
    H.size ≤ C.numGates * (d + 1) ^ 2 + 1 ∧
    arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
    arithDAGBinaryDepth D ≤
      (3 + ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2)) * ceilLog2 d +
        ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2) + 1 ∧
    D.toMvPoly = C.toMvPoly :=
  vsbr_alg_circuit_log_depth_reduction C hWF d hhom

end VSBRBridge

/-- Schur-complement block inverse semantic tie (`schurInvBlock_pc_semantic_inv`):
over any `[CommRing R]`, `schurInvBlock AInv B C SInv` is a two-sided inverse of
`Matrix.fromBlocks A B C D` whenever `AInv` inverts `A` and `SInv` inverts
`schurComplement AInv B C D`. -/
theorem schurInvBlock_pc_semantic_inv {α β R : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (A AInv : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D SInv : Matrix β β R)
    (hAA_r : A * AInv = 1) (hAA_l : AInv * A = 1)
    (hSS_r : schurComplement AInv B C D * SInv = 1) (hSS_l : SInv * schurComplement AInv B C D = 1) :
    Matrix.fromBlocks A B C D * schurInvBlock AInv B C SInv = 1 ∧
    schurInvBlock AInv B C SInv * Matrix.fromBlocks A B C D = 1 :=
  ⟨fromBlocks_mul_schurInvBlock B C D hAA_r hSS_r, schurInvBlock_mul_fromBlocks B C D hAA_l hSS_l⟩

end PNP.HrubesTzameretMatrixInverseCore
