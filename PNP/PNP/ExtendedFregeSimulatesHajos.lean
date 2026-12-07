/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HajosCalculusCore
import PNP.ExtendedResEquivEF

/-!
# Extended Resolution and Extended Frege Polynomially Simulate the Hajós Calculus

This module formalizes the forward direction of Pitassi & Urquhart (1995, *SIAM J. Discrete Math.*
8(3):464–483): both Tseitin Extended Resolution (`ERProof`) and Cook–Reckhow Extended Frege
(`EFProof`, in both step size and symbol size) polynomially simulate the Hajós DAG proof calculus
(`HajosDAGProof`) with respect to the standard `3`-coloring CNF encoding `threeColorCNF`.

## Proof Architecture (Top-Down MUX Witness Simulation)

Given a Hajós DAG proof `π : HajosDAGProof G` with `L` lines `G_0, ..., G_{L-1} = G` and
representation size `S = π.size = ∑ (G_i.numV + 1)`:

1. **Tseitin Wire & Guarded-Coloring Combinators (`Section 1`):**
   - Reusable `RawGate` allocators (`allocAnd`, `allocOr`, `allocMux`) extending a base Tseitin
     gate list while maintaining acyclicity (`rawListValid`).
   - Constant-size resolution combinators for `AND`/`OR`/`MUX` Tseitin clauses, guarded `K₄`
     refutation (`emitK4GuardedRefutation`, `≤ 45` steps), and guarded Hajós-join edge transfer
     (`emitJoinLeftEdge`, `emitJoinRightEdge`, `emitMuxMerge`).
2. **Pass 1 — Top-Down DAG Gate Allocation (`Section 2`):**
   - Walks `π.trace` top-down (`L - 1` down to `0`), assigning each reached DAG line `i` an
     activation wire `act_i` and `3 * G_i.numV` coloring wires `col_i`.
   - Whenever multiple descendants reuse line `i` (possibly under different contractions or joins),
     a binary `MUX` merges their candidate colorings into one shared `(act_i, col_i)` without
     duplicating the subproof of line `i`. Across all `L` lines, at most `2 * L` merges occur,
     allocating `O(S^2)` Tseitin extension variables.
3. **Pass 2 — Guarded-Coloring Replay & Bottom-Up Unwind (`Section 3`):**
   - Top-down replay emits guarded `threeColorCNF G_i` clauses (`[¬act_i, ...]`) and merge
     implications `[¬e_old, e_merged]`, `[¬e_cand, e_merged]` in `O(S^3)` resolution steps.
   - Bottom-up replay (`0` up to `L - 1`) derives `[¬act_i]` for every active line (using
     `emitK4GuardedRefutation` at `K₄` axioms and unwinding each line's merge stack to its
     parents), finishing with `[¬wTrue]` resolved against `[wTrue]` to obtain `[]`.
4. **Main Simulation Theorems (`Section 4`):**
   - `hajosToER` and `er_p_simulates_hajos`: polynomial-size `ERProof (threeColorCNF G)` of size
     `≤ 550 * (π.size + 1) ^ 3`.
   - `hajosToEF`, `ef_p_simulates_hajos_steps`, and `ef_p_simulates_hajos`: composing with
     `erToEF` (`PNP.ExtendedResEquivEF`) yields polynomial-size `EFProof (threeColorCNF G)` in
     both line count and Cook–Reckhow AST symbol size.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.HajosEF

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.ExtendedResAndPR
open PNP.BussFregePHP
open PNP.HajosCalculus

/-! ## Section 1: Tseitin Wire Allocators and Guarded-Coloring Resolution Combinators -/

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

/-- Raw Tseitin gate allocation buffer over `n` base variables (`raw.length` extension vars). -/
structure GateBuf (n : Nat) where
  raw : List RawGate
  valid : rawListValid n 0 raw = true

/-- Helper proving `rawListValid` when appending one valid gate at the end of `raw`. -/
private theorem rawListValid_snoc (n : Nat) (raw : List RawGate) (g : RawGate)
    (hv : rawListValid n 0 raw = true)
    (hg1 : g.1.1 < n + raw.length) (hg2 : g.2.1 < n + raw.length) :
    rawListValid n 0 (raw ++ [g]) = true := by
  rw [rawListValid_append]
  refine Bool.and_eq_true _ _ |>.mpr ⟨hv, ?_⟩
  simp only [Nat.zero_add, rawListValid, rawGateValid, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hg1, hg2⟩, trivial⟩

/-- Initial `GateBuf` containing gate `0 := ((0, true), (0, false))` (`wFalse = (n, true)`). -/
def GateBuf.init (n : Nat) (hn : 0 < n) : GateBuf n where
  raw := [((0, true), (0, false))]
  valid := by
    simp only [rawListValid, rawGateValid, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hn, hn⟩, trivial⟩

/-- Wire `wFalse := (n, true)` forced to `false` by gate `0`. -/
def wFalse (n : Nat) : RawWire := (n, true)

/-- Wire `wTrue := (n, false)` forced to `true` by gate `0`. -/
def wTrue (n : Nat) : RawWire := (n, false)

@[simp] private theorem negRawWire_fst (w : RawWire) : (negRawWire w).1 = w.1 := rfl

/-- Allocate one Tseitin `AND` gate `z ↔ a ∧ b`, returning `(buf', z, gateIdx)`. -/
def GateBuf.allocAnd {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    GateBuf n × RawWire × Nat :=
  let idx := gb.raw.length
  let gb' : GateBuf n :=
    { raw := gb.raw ++ [(a, b)]
      valid := rawListValid_snoc n gb.raw (a, b) gb.valid ha hb }
  (gb', (n + idx, true), idx)

/-- Allocate one Tseitin `OR` gate `out ↔ a ∨ b` (encoded as `¬(¬a ∧ ¬b)`), returning
`(buf', out, gateIdx)`. -/
def GateBuf.allocOr {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    GateBuf n × RawWire × Nat :=
  let idx := gb.raw.length
  let gb' : GateBuf n :=
    { raw := gb.raw ++ [(negRawWire a, negRawWire b)]
      valid := rawListValid_snoc n gb.raw (negRawWire a, negRawWire b) gb.valid ha hb }
  (gb', (n + idx, false), idx)

private theorem allocAnd_raw_length {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    (gb.allocAnd a b ha hb).1.raw.length = gb.raw.length + 1 := by
  dsimp only [GateBuf.allocAnd]; rw [List.length_append, List.length_singleton]

private theorem allocOr_raw_length {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    (gb.allocOr a b ha hb).1.raw.length = gb.raw.length + 1 := by
  dsimp only [GateBuf.allocOr]; rw [List.length_append, List.length_singleton]

private theorem allocAnd_wire_fst {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    (gb.allocAnd a b ha hb).2.1.1 = n + gb.raw.length := rfl

private theorem allocOr_wire_fst {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    (gb.allocOr a b ha hb).2.1.1 = n + gb.raw.length := rfl

/-- Record of a `3`-gate MUX `out ↔ (sel ∧ a) ∨ (¬sel ∧ b)` for replay in Pass 2. -/
structure MuxGateRec where
  sel : RawWire
  wA : RawWire
  wB : RawWire
  g1Idx : Nat
  g2Idx : Nat
  g3Idx : Nat
  out : RawWire

/-- A `GateBuf` extension witness: `rawFinal` starts with `raw` (`∃ sfx, rawFinal = raw ++ sfx`). -/
def ExtendsRaw (raw rawFinal : List RawGate) : Prop :=
  ∃ sfx : List RawGate, rawFinal = raw ++ sfx

private theorem extendsRaw_refl (raw : List RawGate) : ExtendsRaw raw raw :=
  ⟨[], (List.append_nil raw).symm⟩

private theorem extendsRaw_trans {r1 r2 r3 : List RawGate}
    (h12 : ExtendsRaw r1 r2) (h23 : ExtendsRaw r2 r3) : ExtendsRaw r1 r3 := by
  obtain ⟨s1, rfl⟩ := h12
  obtain ⟨s2, rfl⟩ := h23
  exact ⟨s1 ++ s2, List.append_assoc r1 s1 s2⟩

private theorem extendsRaw_getElem? {r1 r2 : List RawGate} (h : ExtendsRaw r1 r2)
    {i : Nat} {g : RawGate} (hget : r1[i]? = some g) : r2[i]? = some g := by
  obtain ⟨sfx, rfl⟩ := h
  have hlt : i < r1.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [List.getElem?_append_left hlt]
  exact hget

private theorem extendsRaw_length_le {r1 r2 : List RawGate} (h : ExtendsRaw r1 r2) :
    r1.length ≤ r2.length := by
  obtain ⟨sfx, rfl⟩ := h
  rw [List.length_append]; omega

/-- Access any Tseitin clause of raw gate `idx` inside `erExtendedCNF cnf (raw.map ...)`. -/
theorem mem_tseitin_of_rawGet {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {idx : Nat} {a b : RawWire}
    (hget : raw[idx]? = some (a, b)) :
    let defs := raw.map (rawGateToERDef hN)
    let z : Fin (n + raw.length) := ⟨n + idx, by
      have hi := (List.getElem?_eq_some_iff.mp hget).1; omega⟩
    let la := rawWireToLit hN a
    let lb := rawWireToLit hN b
    [⟨z, false⟩, la] ∈ erExtendedCNF cnf defs ∧
    [⟨z, false⟩, lb] ∈ erExtendedCNF cnf defs ∧
    [⟨z, true⟩, la.neg, lb.neg] ∈ erExtendedCNF cnf defs := by
  intro defs z la lb
  have hgetD : defs[idx]? = some (rawGateToERDef hN (a, b)) := by
    dsimp only [defs]; rw [List.getElem?_map, hget]; rfl
  have hlen : 0 + defs.length ≤ raw.length := by dsimp only [defs]; rw [List.length_map, Nat.zero_add]
  have hi : idx < defs.length := (List.getElem?_eq_some_iff.mp hgetD).1
  have hsub := tseitin_sub_erAllExtClauses (n := n) (K := raw.length) 0 idx defs
    (rawGateToERDef hN (a, b)) hlen hgetD
  have hz_eq : (⟨n + (0 + idx), by omega⟩ : Fin (n + raw.length)) = z := Fin.ext (by dsimp only [z]; omega)
  refine ⟨List.mem_append_right _ ?_, List.mem_append_right _ ?_, List.mem_append_right _ ?_⟩
  · have h := hsub [⟨⟨n + (0 + idx), by omega⟩, false⟩, la] (by simp [tseitinAndClauses, rawGateToERDef, la])
    rwa [hz_eq] at h
  · have h := hsub [⟨⟨n + (0 + idx), by omega⟩, false⟩, lb] (by simp [tseitinAndClauses, rawGateToERDef, lb])
    rwa [hz_eq] at h
  · have h := hsub [⟨⟨n + (0 + idx), by omega⟩, true⟩, la.neg, lb.neg]
      (by simp [tseitinAndClauses, rawGateToERDef, la, lb])
    rwa [hz_eq] at h

/-- Semantic witness that raw gate `idx` encodes `out ↔ a ∧ b` in `raw`. -/
def IsAndGateAt (n : Nat) (raw : List RawGate) (idx : Nat) (a b out : RawWire) : Prop :=
  raw[idx]? = some (a, b) ∧ out = (n + idx, true)

/-- Semantic witness that raw gate `idx` encodes `out ↔ a ∨ b` in `raw`. -/
def IsOrGateAt (n : Nat) (raw : List RawGate) (idx : Nat) (a b out : RawWire) : Prop :=
  raw[idx]? = some (negRawWire a, negRawWire b) ∧ out = (n + idx, false)

/-- Semantic witness that a `MuxGateRec` is correctly wired inside `raw`. -/
def MuxRecValid (n : Nat) (raw : List RawGate) (m : MuxGateRec) : Prop :=
  IsAndGateAt n raw m.g1Idx m.sel m.wA (n + m.g1Idx, true) ∧
  IsAndGateAt n raw m.g2Idx (negRawWire m.sel) m.wB (n + m.g2Idx, true) ∧
  IsOrGateAt n raw m.g3Idx (n + m.g1Idx, true) (n + m.g2Idx, true) m.out

private theorem muxRecValid_extends {n : Nat} {r1 r2 : List RawGate} (hext : ExtendsRaw r1 r2)
    {m : MuxGateRec} (hm : MuxRecValid n r1 m) : MuxRecValid n r2 m :=
  ⟨⟨extendsRaw_getElem? hext hm.1.1, hm.1.2⟩,
   ⟨extendsRaw_getElem? hext hm.2.1.1, hm.2.1.2⟩,
   ⟨extendsRaw_getElem? hext hm.2.2.1, hm.2.2.2⟩⟩

private theorem allocAnd_ext {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    ExtendsRaw gb.raw (gb.allocAnd a b ha hb).1.raw :=
  ⟨[(a, b)], rfl⟩

private theorem allocOr_ext {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    ExtendsRaw gb.raw (gb.allocOr a b ha hb).1.raw :=
  ⟨[(negRawWire a, negRawWire b)], rfl⟩

private theorem allocAnd_valid {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    IsAndGateAt n (gb.allocAnd a b ha hb).1.raw (gb.allocAnd a b ha hb).2.2 a b
      (gb.allocAnd a b ha hb).2.1 :=
  ⟨by dsimp only [GateBuf.allocAnd]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl⟩

private theorem allocOr_valid {n : Nat} (gb : GateBuf n) (a b : RawWire)
    (ha : a.1 < n + gb.raw.length) (hb : b.1 < n + gb.raw.length) :
    IsOrGateAt n (gb.allocOr a b ha hb).1.raw (gb.allocOr a b ha hb).2.2 a b
      (gb.allocOr a b ha hb).2.1 :=
  ⟨by dsimp only [GateBuf.allocOr]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl⟩

private theorem lt_of_eq_succ {a b : Nat} (h : b = a + 1) : a < b := h ▸ Nat.lt_succ_self _

private theorem lt_n_of_lt {a n x l : Nat} (ha : a < n + x) (hxl : x < l) : a < n + l :=
  Nat.lt_trans ha (Nat.add_lt_add_left hxl n)

private theorem lt_wire_of_lt {w n x l : Nat} (hw : w = n + x) (hxl : x < l) : w < n + l :=
  hw ▸ Nat.add_lt_add_left hxl n

/-- Output of `GateBuf.allocMux` bundled with its validity and length invariants. -/
structure AllocMuxOut {n : Nat} (gb : GateBuf n) (sel a b : RawWire) where
  buf : GateBuf n
  mux : MuxGateRec
  ext : ExtendsRaw gb.raw buf.raw
  len : buf.raw.length = gb.raw.length + 3
  valid : MuxRecValid n buf.raw mux
  hsel : mux.sel = sel
  hwA : mux.wA = a
  hwB : mux.wB = b
  outLt : mux.out.1 < n + buf.raw.length

/-- Allocate a `3`-gate MUX `out ↔ (sel ∧ a) ∨ (¬sel ∧ b)` into `gb`. -/
def GateBuf.allocMux {n : Nat} (gb : GateBuf n) (sel a b : RawWire)
    (hs : sel.1 < n + gb.raw.length) (ha : a.1 < n + gb.raw.length)
    (hb : b.1 < n + gb.raw.length) :
    AllocMuxOut gb sel a b :=
  let r1 := gb.allocAnd sel a hs ha
  have hl1 := allocAnd_raw_length gb sel a hs ha
  have lt1 := lt_of_eq_succ hl1
  have hs2 : (negRawWire sel).1 < n + r1.1.raw.length := by rw [negRawWire_fst]; exact lt_n_of_lt hs lt1
  have hb2 := lt_n_of_lt hb lt1
  let r2 := r1.1.allocAnd (negRawWire sel) b hs2 hb2
  have hl2_1 := allocAnd_raw_length r1.1 (negRawWire sel) b hs2 hb2
  have lt2 := lt_of_eq_succ hl2_1
  have h13 := lt_wire_of_lt (allocAnd_wire_fst gb sel a hs ha) (Nat.lt_trans lt1 lt2)
  have h23 := lt_wire_of_lt (allocAnd_wire_fst r1.1 (negRawWire sel) b hs2 hb2) lt2
  let r3 := r2.1.allocOr r1.2.1 r2.2.1 h13 h23
  have hl3_2 := allocOr_raw_length r2.1 r1.2.1 r2.2.1 h13 h23
  have he3 := allocOr_ext r2.1 r1.2.1 r2.2.1 h13 h23
  have he23 := extendsRaw_trans (allocAnd_ext r1.1 (negRawWire sel) b hs2 hb2) he3
  { buf := r3.1
    mux := { sel := sel, wA := a, wB := b, g1Idx := r1.2.2, g2Idx := r2.2.2, g3Idx := r3.2.2, out := r3.2.1 }
    ext := extendsRaw_trans (allocAnd_ext gb sel a hs ha) he23
    len := by rw [hl3_2, hl2_1, hl1, Nat.add_assoc]
    valid :=
      ⟨⟨extendsRaw_getElem? he23 (allocAnd_valid gb sel a hs ha).1, rfl⟩,
       ⟨extendsRaw_getElem? he3 (allocAnd_valid r1.1 (negRawWire sel) b hs2 hb2).1, rfl⟩,
       allocOr_valid r2.1 r1.2.1 r2.2.1 h13 h23⟩
    hsel := rfl, hwA := rfl, hwB := rfl
    outLt := lt_wire_of_lt (allocOr_wire_fst r2.1 r1.2.1 r2.2.1 h13 h23) (lt_of_eq_succ hl3_2) }

/-- Helper rewriting the clause inside `DAGResBuilder.HasClause` without touching builder types. -/
private theorem hasClause_eq {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {i : Nat} {C₁ C₂ : Clause N} (h : b.HasClause i C₁) (heq : C₁ = C₂) :
    b.HasClause i C₂ := heq ▸ h

private theorem mem0 {α : Type _} {a : α} {xs : List α} : a ∈ a :: xs := List.mem_cons_self
private theorem mem1 {α : Type _} {a b : α} {xs : List α} : b ∈ a :: b :: xs :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem mem2 {α : Type _} {a b c : α} {xs : List α} : c ∈ a :: b :: c :: xs :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
private theorem mem3 {α : Type _} {a b c d : α} {xs : List α} : d ∈ a :: b :: c :: d :: xs :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
private theorem mem4 {α : Type _} {a b c d e : α} {xs : List α} :
    e ∈ a :: b :: c :: d :: e :: xs :=
  List.mem_cons_of_mem _ mem3

private theorem inP {α : Type _} {p : α} {C : List α} : p = p ∨ p ∈ C := Or.inl rfl
private theorem in0 {α : Type _} {p a : α} {C : List α} : a = p ∨ a ∈ a :: C := Or.inr mem0
private theorem in1 {α : Type _} {p a b : α} {C : List α} : b = p ∨ b ∈ a :: b :: C := Or.inr mem1
private theorem in2 {α : Type _} {p a b c : α} {C : List α} : c = p ∨ c ∈ a :: b :: c :: C :=
  Or.inr mem2
private theorem in3 {α : Type _} {p a b c d : α} {C : List α} :
    d = p ∨ d ∈ a :: b :: c :: d :: C := Or.inr mem3
private theorem in4 {α : Type _} {p a b c d e : α} {C : List α} :
    e = p ∨ e ∈ a :: b :: c :: d :: e :: C :=
  Or.inr mem4

private theorem sub1 {α : Type _} {p a : α} {C : List α} (ha : a = p ∨ a ∈ C) :
    ∀ x, x ∈ [a] → x = p ∨ x ∈ C := fun _ hx => match hx with | .head _ => ha

private theorem sub2 {α : Type _} {p a b : α} {C : List α}
    (ha : a = p ∨ a ∈ C) (hb : b = p ∨ b ∈ C) :
    ∀ x, x ∈ [a, b] → x = p ∨ x ∈ C := fun _ hx =>
  match hx with | .head _ => ha | .tail _ (.head _) => hb

private theorem sub3 {α : Type _} {p a b c : α} {C : List α}
    (ha : a = p ∨ a ∈ C) (hb : b = p ∨ b ∈ C) (hc : c = p ∨ c ∈ C) :
    ∀ x, x ∈ [a, b, c] → x = p ∨ x ∈ C := fun _ hx =>
  match hx with | .head _ => ha | .tail _ (.head _) => hb | .tail _ (.tail _ (.head _)) => hc

private theorem sub4 {α : Type _} {p a b c d : α} {C : List α}
    (ha : a = p ∨ a ∈ C) (hb : b = p ∨ b ∈ C) (hc : c = p ∨ c ∈ C) (hd : d = p ∨ d ∈ C) :
    ∀ x, x ∈ [a, b, c, d] → x = p ∨ x ∈ C := fun _ hx =>
  match hx with
  | .head _ => ha
  | .tail _ (.head _) => hb
  | .tail _ (.tail _ (.head _)) => hc
  | .tail _ (.tail _ (.tail _ (.head _))) => hd

private theorem sub5 {α : Type _} {p a b c d e : α} {C : List α}
    (ha : a = p ∨ a ∈ C) (hb : b = p ∨ b ∈ C) (hc : c = p ∨ c ∈ C)
    (hd : d = p ∨ d ∈ C) (he : e = p ∨ e ∈ C) :
    ∀ x, x ∈ [a, b, c, d, e] → x = p ∨ x ∈ C := fun _ hx =>
  match hx with
  | .head _ => ha
  | .tail _ (.head _) => hb
  | .tail _ (.tail _ (.head _)) => hc
  | .tail _ (.tail _ (.tail _ (.head _))) => hd
  | .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) => he

private theorem subTail {α : Type _} {p b : α} {xs : List α} :
    ∀ x, x ∈ p :: xs → x = p ∨ x ∈ b :: xs := fun _ hx =>
  match hx with
  | .head _ => Or.inl rfl
  | .tail _ ht => Or.inr (List.mem_cons_of_mem b ht)

private theorem mem_swap3_23 {α : Type _} {a b c : α} :
    ∀ x, x ∈ [a, b, c] → x ∈ [a, c, b] := fun _ hx =>
  match hx with | .head _ => mem0 | .tail _ (.head _) => mem2 | .tail _ (.tail _ (.head _)) => mem1

private def stepSeq {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {k₁ k₂ : Nat} {C₁ C₂ : Clause N}
    (s₁ : DAGResStepOut b k₁ C₁) (s₂ : DAGResStepOut s₁.out k₂ C₂) :
    DAGResStepOut b (k₁ + k₂) C₂ where
  out := s₂.out
  lt := Nat.lt_trans s₁.lt s₂.lt
  up := Nat.le_trans s₂.up (Nat.le_trans (Nat.add_le_add_right s₁.up k₂) (Nat.add_assoc _ _ _).le)
  idx := s₂.idx
  hasC := s₂.hasC
  mono := fun i X h => s₂.mono i X (s₁.mono i X h)
  lastEq := s₂.lastEq

/-- Derive unit clause `[rawWireToLit hN (wTrue n)]` (`= [(wFalse n).neg]`) in `3` steps from
gate `0 := ((0, true), (0, false))`. -/
def emitWTrue {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (hraw0 : raw[0]? = some ((0, true), (0, false)))
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) :
    DAGResStepOut b 3 [rawWireToLit hN (wTrue n)] :=
  have h0lt : 0 < raw.length := (List.getElem?_eq_some_iff.mp hraw0).1
  have hcls := mem_tseitin_of_rawGet (cnf := cnf) hN hraw0
  let z0 : Fin (n + raw.length) := ⟨n + 0, by omega⟩
  let l0 : Lit (n + raw.length) := ⟨⟨0, by omega⟩, true⟩
  have h1mem : [⟨z0, false⟩, l0] ∈ erExtendedCNF cnf (raw.map (rawGateToERDef hN)) := by
    have h := hcls.1
    rw [rawWireToLit_eq_of_lt hN (0, true) (by omega)] at h
    exact h
  have h2mem : [⟨z0, false⟩, l0.neg] ∈ erExtendedCNF cnf (raw.map (rawGateToERDef hN)) := by
    have h := hcls.2.1
    rw [rawWireToLit_eq_of_lt hN (0, false) (by omega)] at h
    exact h
  have hEq : (⟨z0, false⟩ : Lit (n + raw.length)) = rawWireToLit hN (wTrue n) := by
    rw [rawWireToLit_eq_of_lt hN (wTrue n) (by dsimp only [wTrue]; omega)]
    rfl
  let s1 := dagPushAx b [⟨z0, false⟩, l0] h1mem
  let s2 := dagPushAx s1.out [⟨z0, false⟩, l0.neg] h2mem
  let s3 := dagPushResLit s2.out l0 s1.idx s2.idx [⟨z0, false⟩, l0] [⟨z0, false⟩, l0.neg]
    [⟨z0, false⟩] (s2.mono _ _ s1.hasC) s2.hasC
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hx'))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hx'))
  { out := s3.out
    lt := Nat.lt_trans s1.lt (Nat.lt_trans s2.lt s3.lt)
    up := by have h1 := s1.up; have h2 := s2.up; have h3 := s3.up; omega
    idx := s3.idx
    hasC := hEq ▸ s3.hasC
    mono := fun i X hi => s3.mono i X (s2.mono i X (s1.mono i X hi))
    lastEq := fun hne => by rw [s3.lastEq hne, hEq] }

/-- Output of emitting the three Tseitin clauses of an `AND` gate `out ↔ a ∧ b`. -/
structure AndClausesOut {N : Nat} {extCNF : CNF N} (buf : DAGResBuilder extCNF)
    (lA lB lOut : Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ buf.steps.length + 3
  i1 : Nat
  i2 : Nat
  i3 : Nat
  h1 : out.HasClause i1 [lOut.neg, lA]
  h2 : out.HasClause i2 [lOut.neg, lB]
  h3 : out.HasClause i3 [lOut, lA.neg, lB.neg]
  mono : ∀ i X, buf.HasClause i X → out.HasClause i X

/-- Emit the three Tseitin clauses of an `AND` gate `out ↔ a ∧ b` (`[¬out, a]`, `[¬out, b]`,
`[out, ¬a, ¬b]`), each in `1` axiom step. -/
def emitAndClauses {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {idx : Nat} {a b out : RawWire}
    (hAnd : IsAndGateAt n raw idx a b out)
    (buf : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) :
    AndClausesOut buf (rawWireToLit hN a) (rawWireToLit hN b) (rawWireToLit hN out) := by
  have hi : idx < raw.length := (List.getElem?_eq_some_iff.mp hAnd.1).1
  have hcls := mem_tseitin_of_rawGet (cnf := cnf) hN hAnd.1
  have hout : rawWireToLit hN out = ⟨⟨n + idx, by omega⟩, true⟩ := by
    rw [hAnd.2, rawWireToLit_eq_of_lt hN _ (by omega)]
  have houtNeg : (rawWireToLit hN out).neg = ⟨⟨n + idx, by omega⟩, false⟩ := by
    rw [hout]; rfl
  let s1 := dagPushAx buf [(rawWireToLit hN out).neg, rawWireToLit hN a] (by rw [houtNeg]; exact hcls.1)
  let s2 := dagPushAx s1.out [(rawWireToLit hN out).neg, rawWireToLit hN b] (by rw [houtNeg]; exact hcls.2.1)
  let s3 := dagPushAx s2.out [rawWireToLit hN out, (rawWireToLit hN a).neg, (rawWireToLit hN b).neg]
    (by rw [hout]; exact hcls.2.2)
  exact
    { out := s3.out
      up := by have h1 := s1.up; have h2 := s2.up; have h3 := s3.up; omega
      i1 := s1.idx, i2 := s2.idx, i3 := s3.idx
      h1 := s3.mono _ _ (s2.mono _ _ s1.hasC)
      h2 := s3.mono _ _ s2.hasC
      h3 := s3.hasC
      mono := fun i X hi => s3.mono i X (s2.mono i X (s1.mono i X hi)) }

/-- Output of emitting the three Tseitin clauses of an `OR` gate `out ↔ a ∨ b`. -/
structure OrClausesOut {N : Nat} {extCNF : CNF N} (buf : DAGResBuilder extCNF)
    (lA lB lOut : Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ buf.steps.length + 3
  i1 : Nat
  i2 : Nat
  i3 : Nat
  h1 : out.HasClause i1 [lOut, lA.neg]
  h2 : out.HasClause i2 [lOut, lB.neg]
  h3 : out.HasClause i3 [lOut.neg, lA, lB]
  mono : ∀ i X, buf.HasClause i X → out.HasClause i X

/-- Emit the three Tseitin clauses of an `OR` gate `out ↔ a ∨ b` (`[out, ¬a]`, `[out, ¬b]`,
`[¬out, a, b]`), each in `1` axiom step. -/
def emitOrClauses {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {idx : Nat} {a b out : RawWire}
    (hOr : IsOrGateAt n raw idx a b out)
    (buf : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) :
    OrClausesOut buf (rawWireToLit hN a) (rawWireToLit hN b) (rawWireToLit hN out) := by
  have hi : idx < raw.length := (List.getElem?_eq_some_iff.mp hOr.1).1
  have hcls := mem_tseitin_of_rawGet (cnf := cnf) hN hOr.1
  have hout : rawWireToLit hN out = ⟨⟨n + idx, by omega⟩, false⟩ := by
    rw [hOr.2, rawWireToLit_eq_of_lt hN _ (by omega)]
  have houtNeg : (rawWireToLit hN out).neg = ⟨⟨n + idx, by omega⟩, true⟩ := by
    rw [hout]; rfl
  have hna : rawWireToLit hN (negRawWire a) = (rawWireToLit hN a).neg := rawWireToLit_neg hN a
  have hnb : rawWireToLit hN (negRawWire b) = (rawWireToLit hN b).neg := rawWireToLit_neg hN b
  have hna2 : (rawWireToLit hN (negRawWire a)).neg = rawWireToLit hN a := by
    rw [hna, lit_neg_neg]
  have hnb2 : (rawWireToLit hN (negRawWire b)).neg = rawWireToLit hN b := by
    rw [hnb, lit_neg_neg]
  let s1 := dagPushAx buf [rawWireToLit hN out, (rawWireToLit hN a).neg]
    (by rw [hout, ← hna]; exact hcls.1)
  let s2 := dagPushAx s1.out [rawWireToLit hN out, (rawWireToLit hN b).neg]
    (by rw [hout, ← hnb]; exact hcls.2.1)
  let s3 := dagPushAx s2.out [(rawWireToLit hN out).neg, rawWireToLit hN a, rawWireToLit hN b]
    (by rw [houtNeg, ← hna2, ← hnb2]; exact hcls.2.2)
  exact
    { out := s3.out
      up := by have h1 := s1.up; have h2 := s2.up; have h3 := s3.up; omega
      i1 := s1.idx, i2 := s2.idx, i3 := s3.idx
      h1 := s3.mono _ _ (s2.mono _ _ s1.hasC)
      h2 := s3.mono _ _ s2.hasC
      h3 := s3.hasC
      mono := fun i X hi => s3.mono i X (s2.mono i X (s1.mono i X hi)) }

/-- Four-clause bundle derived for a single MUX gate `out ↔ (sel ? wA : wB)`. -/
structure MuxClausesOut {N : Nat} {extCNF : CNF N} (buf : DAGResBuilder extCNF)
    (lSel lA lB lOut : Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ buf.steps.length + 15
  iPosFwd : Nat
  iPosBwd : Nat
  iNegFwd : Nat
  iNegBwd : Nat
  hPosFwd : out.HasClause iPosFwd [lSel.neg, lOut.neg, lA]
  hPosBwd : out.HasClause iPosBwd [lSel.neg, lA.neg, lOut]
  hNegFwd : out.HasClause iNegFwd [lSel, lOut.neg, lB]
  hNegBwd : out.HasClause iNegBwd [lSel, lB.neg, lOut]
  mono : ∀ i X, buf.HasClause i X → out.HasClause i X

/-- Derive all four MUX equivalence clauses (`sel → (out ↔ a)` and `¬sel → (out ↔ b)`) in `≤ 15`
resolution steps from a valid `MuxGateRec`. -/
def emitMuxClauses {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (m : MuxGateRec) (hm : MuxRecValid n raw m)
    (buf : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) :
    MuxClausesOut buf (rawWireToLit hN m.sel) (rawWireToLit hN m.wA)
      (rawWireToLit hN m.wB) (rawWireToLit hN m.out) := by
  let lSel := rawWireToLit hN m.sel
  let lA := rawWireToLit hN m.wA
  let lB := rawWireToLit hN m.wB
  let lOut := rawWireToLit hN m.out
  let lG1 := rawWireToLit hN (n + m.g1Idx, true)
  let lG2 := rawWireToLit hN (n + m.g2Idx, true)
  obtain ⟨b1, hr1, i11, i12, i13, h11, h12, h13, hm1⟩ := emitAndClauses hN hm.1 buf
  obtain ⟨b2, hr2, i21, i22, i23, h21, h22, h23, hm2⟩ := emitAndClauses hN hm.2.1 b1
  obtain ⟨b3, hr3, i31, i32, i33, h31, h32, h33, hm3⟩ := emitOrClauses hN hm.2.2 b2
  have hns : rawWireToLit hN (negRawWire m.sel) = lSel.neg := rawWireToLit_neg hN m.sel
  have hns2 : (rawWireToLit hN (negRawWire m.sel)).neg = lSel := by rw [hns, lit_neg_neg]
  have h1_sel : b3.HasClause i11 [lG1.neg, lSel] := hm3 _ _ (hm2 _ _ h11)
  have h1_a : b3.HasClause i12 [lG1.neg, lA] := hm3 _ _ (hm2 _ _ h12)
  have h1_3 : b3.HasClause i13 [lG1, lSel.neg, lA.neg] := hm3 _ _ (hm2 _ _ h13)
  have h2_nsel : b3.HasClause i21 [lG2.neg, lSel.neg] := hasClause_eq (hm3 _ _ h21) (by rw [hns])
  have h2_b : b3.HasClause i22 [lG2.neg, lB] := hm3 _ _ h22
  have h2_3 : b3.HasClause i23 [lG2, lSel, lB.neg] := hasClause_eq (hm3 _ _ h23) (by rw [hns2])
  let s1 := dagPushResLit b3 lG2 i33 i21
    [lOut.neg, lG1, lG2] [lG2.neg, lSel.neg] [lSel.neg, lOut.neg, lG1]
    h33 h2_nsel mem2 mem0 (sub3 in1 in2 inP) (sub2 inP in0)
  let s2 := dagPushResLit s1.out lG1 s1.idx i12
    [lSel.neg, lOut.neg, lG1] [lG1.neg, lA] [lSel.neg, lOut.neg, lA]
    s1.hasC (s1.mono _ _ h1_a) mem2 mem0 (sub3 in0 in1 inP) (sub2 inP in2)
  let s3 := dagPushResLit s2.out lG1 i13 i31
    [lG1, lSel.neg, lA.neg] [lOut, lG1.neg] [lSel.neg, lA.neg, lOut]
    (s2.mono _ _ (s1.mono _ _ h1_3)) (s2.mono _ _ (s1.mono _ _ h31))
    mem0 mem1 (sub3 inP in0 in1) (sub2 in2 inP)
  let s4 := dagPushResLit s3.out lG1 i33 i11
    [lOut.neg, lG1, lG2] [lG1.neg, lSel] [lSel, lOut.neg, lG2]
    (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ h33)))
    (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ h1_sel)))
    mem1 mem0 (sub3 in1 inP in2) (sub2 inP in0)
  let s5 := dagPushResLit s4.out lG2 s4.idx i22
    [lSel, lOut.neg, lG2] [lG2.neg, lB] [lSel, lOut.neg, lB]
    s4.hasC (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ h2_b))))
    mem2 mem0 (sub3 in0 in1 inP) (sub2 inP in2)
  let s6 := dagPushResLit s5.out lG2 i23 i32
    [lG2, lSel, lB.neg] [lOut, lG2.neg] [lSel, lB.neg, lOut]
    (s5.mono _ _ (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ h2_3)))))
    (s5.mono _ _ (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ h32)))))
    mem0 mem1 (sub3 inP in0 in1) (sub2 in2 inP)
  exact
    { out := s6.out
      up := by
        have h := hr1; have h' := hr2; have h'' := hr3
        have u1 := s1.up; have u2 := s2.up; have u3 := s3.up
        have u4 := s4.up; have u5 := s5.up; have u6 := s6.up
        omega
      iPosFwd := s2.idx, iPosBwd := s3.idx, iNegFwd := s5.idx, iNegBwd := s6.idx
      hPosFwd := s6.mono _ _ (s5.mono _ _ (s4.mono _ _ (s3.mono _ _ s2.hasC)))
      hPosBwd := s6.mono _ _ (s5.mono _ _ (s4.mono _ _ s3.hasC))
      hNegFwd := s6.mono _ _ s5.hasC
      hNegBwd := s6.hasC
      mono := fun i X hi =>
        s6.mono _ _ (s5.mono _ _ (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _
          (hm3 _ _ (hm2 _ _ (hm1 _ _ hi)))))))) }

/-- Guarded coloring certificate for a graph `G` inside a `DAGResBuilder`: holds derived indices
for at-least-one, at-most-one, and edge-conflict clauses guarded by `act.neg`. -/
structure GuardedColorCert {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (G : HajosGraph) (act : Lit N) (col : Fin G.numV → Fin 3 → Lit N) where
  alo : (v : Fin G.numV) →
    { idx : Nat // b.HasClause idx [act.neg, col v ⟨0, by omega⟩, col v ⟨1, by omega⟩, col v ⟨2, by omega⟩] }
  amo : (v : Fin G.numV) → (c₁ c₂ : Fin 3) → c₁.val < c₂.val →
    { idx : Nat // b.HasClause idx [act.neg, (col v c₁).neg, (col v c₂).neg] }
  edge : (u v : Fin G.numV) → u.val < v.val → G.adj u v = true → (c : Fin 3) →
    { idx : Nat // b.HasClause idx [act.neg, (col u c).neg, (col v c).neg] }

/-- Transport a `GuardedColorCert` monotonically along a `DAGResBuilder` extension. -/
def GuardedColorCert.mono {N : Nat} {extCNF : CNF N} {b b' : DAGResBuilder extCNF}
    {G : HajosGraph} {act : Lit N} {col : Fin G.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b G act col)
    (hmono : ∀ i X, b.HasClause i X → b'.HasClause i X) :
    GuardedColorCert b' G act col where
  alo := fun v => ⟨(cert.alo v).1, hmono _ _ (cert.alo v).2⟩
  amo := fun v c₁ c₂ h => ⟨(cert.amo v c₁ c₂ h).1, hmono _ _ (cert.amo v c₁ c₂ h).2⟩
  edge := fun u v hlt hadj c => ⟨(cert.edge u v hlt hadj c).1, hmono _ _ (cert.edge u v hlt hadj c).2⟩

/-- Symmetric at-most-one lookup (`c₁ ≠ c₂`, deriving swapped order in `1` weaken step if needed). -/
def emitAmoSym {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {G : HajosGraph} {act : Lit N} {col : Fin G.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b G act col) (v : Fin G.numV) (c₁ c₂ : Fin 3) (hne : c₁ ≠ c₂) :
    DAGResStepOut b 1 [act.neg, (col v c₁).neg, (col v c₂).neg] :=
  if hlt : c₁.val < c₂.val then
    let p := cert.amo v c₁ c₂ hlt
    dagPushWeaken b p.1 _ _ p.2 (fun _ hx => hx)
  else
    have hgt : c₂.val < c₁.val := by
      have hneV : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h); omega
    let p := cert.amo v c₂ c₁ hgt
    dagPushWeaken b p.1 _ _ p.2 mem_swap3_23

/-- Symmetric edge-conflict lookup for any adjacent pair `(u, v)` (`u < v` or `v < u`). -/
def emitEdgeSym {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {G : HajosGraph} {act : Lit N} {col : Fin G.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b G act col) (u v : Fin G.numV) (hadj : G.adj u v = true) (c : Fin 3) :
    DAGResStepOut b 1 [act.neg, (col u c).neg, (col v c).neg] :=
  if hlt : u.val < v.val then
    let p := cert.edge u v hlt hadj c
    dagPushWeaken b p.1 _ _ p.2 (fun _ hx => hx)
  else
    have hgt : v.val < u.val := by
      have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
      have hneV : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
    let p := cert.edge v u hgt (by rw [G.symm]; exact hadj) c
    dagPushWeaken b p.1 _ _ p.2 mem_swap3_23

private theorem k4_alo_mem {N : Nat} {g n3c : Lit N} {col : Fin 3 → Lit N}
    {c c₁ c₂ : Fin 3} (hc : ∀ x : Fin 3, x = c ∨ x = c₁ ∨ x = c₂) (k : Fin 3) :
    col k = col c ∨ col k ∈ [g, n3c, col c₁, col c₂] :=
  match hc k with
  | .inl h => Or.inl (congrArg col h)
  | .inr (.inl h) => Or.inr (h ▸ mem2)
  | .inr (.inr h) => Or.inr (h ▸ mem3)

private def emitK4PairElim {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {act : Lit N} {col : Fin k4Graph.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b k4Graph act col) (c c₁ c₂ cA cB : Fin 3)
    (iB0 iB1 : Nat)
    (hB0 : b.HasClause iB0 [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
      col ⟨0, by dsimp only [k4Graph]; omega⟩ c₁, col ⟨0, by dsimp only [k4Graph]; omega⟩ c₂])
    (hB1 : b.HasClause iB1 [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
      col ⟨1, by dsimp only [k4Graph]; omega⟩ c₁, col ⟨1, by dsimp only [k4Graph]; omega⟩ c₂])
    (hm0 : col ⟨0, by dsimp only [k4Graph]; omega⟩ cA ∈
      [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
        col ⟨0, by dsimp only [k4Graph]; omega⟩ c₁, col ⟨0, by dsimp only [k4Graph]; omega⟩ c₂])
    (hm1 : col ⟨1, by dsimp only [k4Graph]; omega⟩ cA ∈
      [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
        col ⟨1, by dsimp only [k4Graph]; omega⟩ c₁, col ⟨1, by dsimp only [k4Graph]; omega⟩ c₂])
    (hs0 : ∀ x, x ∈ [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
        col ⟨0, by dsimp only [k4Graph]; omega⟩ c₁, col ⟨0, by dsimp only [k4Graph]; omega⟩ c₂] →
      x = col ⟨0, by dsimp only [k4Graph]; omega⟩ cA ∨
        x ∈ [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
          (col ⟨2, by dsimp only [k4Graph]; omega⟩ cA).neg,
          col ⟨0, by dsimp only [k4Graph]; omega⟩ cB])
    (hs1 : ∀ x, x ∈ [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
        col ⟨1, by dsimp only [k4Graph]; omega⟩ c₁, col ⟨1, by dsimp only [k4Graph]; omega⟩ c₂] →
      x = col ⟨1, by dsimp only [k4Graph]; omega⟩ cA ∨
        x ∈ [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
          (col ⟨2, by dsimp only [k4Graph]; omega⟩ cA).neg,
          col ⟨1, by dsimp only [k4Graph]; omega⟩ cB]) :
    DAGResStepOut b 4 [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg,
      (col ⟨2, by dsimp only [k4Graph]; omega⟩ cA).neg] :=
  let v0 : Fin k4Graph.numV := ⟨0, by dsimp only [k4Graph]; omega⟩
  let v1 : Fin k4Graph.numV := ⟨1, by dsimp only [k4Graph]; omega⟩
  let v2 : Fin k4Graph.numV := ⟨2, by dsimp only [k4Graph]; omega⟩
  let g := act.neg
  let n3c := (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg
  let e02 := cert.edge v0 v2 (by decide) (by decide) cA
  let e12 := cert.edge v1 v2 (by decide) (by decide) cA
  let e01 := cert.edge v0 v1 (by decide) (by decide) cB
  let r1 := dagPushResLit b (col v0 cA) iB0 e02.1
    [g, n3c, col v0 c₁, col v0 c₂] [g, (col v0 cA).neg, (col v2 cA).neg]
    [g, n3c, (col v2 cA).neg, col v0 cB]
    hB0 e02.2 hm0 mem1 hs0 (sub3 in0 inP in2)
  let r2 := dagPushResLit r1.out (col v1 cA) iB1 e12.1
    [g, n3c, col v1 c₁, col v1 c₂] [g, (col v1 cA).neg, (col v2 cA).neg]
    [g, n3c, (col v2 cA).neg, col v1 cB]
    (r1.mono _ _ hB1) (r1.mono _ _ e12.2) hm1 mem1 hs1 (sub3 in0 inP in2)
  let r3 := dagPushResLit r2.out (col v0 cB) r1.idx e01.1
    [g, n3c, (col v2 cA).neg, col v0 cB] [g, (col v0 cB).neg, (col v1 cB).neg]
    [g, n3c, (col v2 cA).neg, (col v1 cB).neg]
    (r2.mono _ _ r1.hasC) (r2.mono _ _ (r1.mono _ _ e01.2))
    mem3 mem1 (sub4 in0 in1 in2 inP) (sub3 in0 inP in3)
  let r4 := dagPushResLit r3.out (col v1 cB) r2.idx r3.idx
    [g, n3c, (col v2 cA).neg, col v1 cB] [g, n3c, (col v2 cA).neg, (col v1 cB).neg]
    [g, n3c, (col v2 cA).neg]
    (r3.mono _ _ r2.hasC) r3.hasC mem3 mem3 (sub4 in0 in1 in2 inP) (sub4 in0 in1 in2 inP)
  stepSeq r1 (stepSeq r2 (stepSeq r3 r4))

/-- Eliminate one fixed color `c` of vertex `3` in a guarded `K₄` certificate in `≤ 14` steps,
deriving `[act.neg, (col 3 c).neg]`. -/
def emitK4ElimColor {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {act : Lit N} {col : Fin k4Graph.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b k4Graph act col) (c c₁ c₂ : Fin 3)
    (hc : ∀ x : Fin 3, x = c ∨ x = c₁ ∨ x = c₂) :
    DAGResStepOut b 14 [act.neg, (col ⟨3, by dsimp only [k4Graph]; omega⟩ c).neg] := by
  let v0 : Fin k4Graph.numV := ⟨0, by dsimp only [k4Graph]; omega⟩
  let v1 : Fin k4Graph.numV := ⟨1, by dsimp only [k4Graph]; omega⟩
  let v2 : Fin k4Graph.numV := ⟨2, by dsimp only [k4Graph]; omega⟩
  let v3 : Fin k4Graph.numV := ⟨3, by dsimp only [k4Graph]; omega⟩
  let g := act.neg
  let n3c := (col v3 c).neg
  have hsubAlo : ∀ (v : Fin k4Graph.numV) (x : Lit N),
      x ∈ [g, col v ⟨0, by omega⟩, col v ⟨1, by omega⟩, col v ⟨2, by omega⟩] →
      x = col v c ∨ x ∈ [g, n3c, col v c₁, col v c₂] := fun v =>
    sub4 in0 (k4_alo_mem hc ⟨0, by omega⟩) (k4_alo_mem hc ⟨1, by omega⟩) (k4_alo_mem hc ⟨2, by omega⟩)
  have hmemAlo : ∀ v : Fin k4Graph.numV,
      col v c ∈ [g, col v ⟨0, by omega⟩, col v ⟨1, by omega⟩, col v ⟨2, by omega⟩] := fun v => by
    rcases c with ⟨cv, hcv⟩
    match cv with | 0 => exact mem1 | 1 => exact mem2 | 2 => exact mem3
  let sB0 := dagPushResLit b (col v0 c) (cert.alo v0).1 (cert.edge v0 v3 (by decide) (by decide) c).1
    _ _ [g, n3c, col v0 c₁, col v0 c₂]
    (cert.alo v0).2 (cert.edge v0 v3 (by decide) (by decide) c).2
    (hmemAlo v0) mem1 (hsubAlo v0) (sub3 in0 inP in1)
  let sB1 := dagPushResLit sB0.out (col v1 c) (cert.alo v1).1 (cert.edge v1 v3 (by decide) (by decide) c).1
    _ _ [g, n3c, col v1 c₁, col v1 c₂]
    (sB0.mono _ _ (cert.alo v1).2) (sB0.mono _ _ (cert.edge v1 v3 (by decide) (by decide) c).2)
    (hmemAlo v1) mem1 (hsubAlo v1) (sub3 in0 inP in1)
  let sB2 := dagPushResLit sB1.out (col v2 c) (cert.alo v2).1 (cert.edge v2 v3 (by decide) (by decide) c).1
    _ _ [g, n3c, col v2 c₁, col v2 c₂]
    (sB1.mono _ _ (sB0.mono _ _ (cert.alo v2).2))
    (sB1.mono _ _ (sB0.mono _ _ (cert.edge v2 v3 (by decide) (by decide) c).2))
    (hmemAlo v2) mem1 (hsubAlo v2) (sub3 in0 inP in1)
  have mB02 : ∀ i X, b.HasClause i X → sB2.out.HasClause i X := fun i X h =>
    sB2.mono _ _ (sB1.mono _ _ (sB0.mono _ _ h))
  let p1 := emitK4PairElim (cert.mono mB02) c c₁ c₂ c₁ c₂ sB0.idx sB1.idx
    (sB2.mono _ _ (sB1.mono _ _ sB0.hasC)) (sB2.mono _ _ sB1.hasC)
    mem2 mem2 (sub4 in0 in1 inP in3) (sub4 in0 in1 inP in3)
  let p2 := emitK4PairElim (cert.mono (fun i X h => p1.mono _ _ (mB02 _ _ h))) c c₁ c₂ c₂ c₁ sB0.idx sB1.idx
    (p1.mono _ _ (sB2.mono _ _ (sB1.mono _ _ sB0.hasC))) (p1.mono _ _ (sB2.mono _ _ sB1.hasC))
    mem3 mem3 (sub4 in0 in1 in3 inP) (sub4 in0 in1 in3 inP)
  let s9 := dagPushResLit p2.out (col v2 c₁) sB2.idx p1.idx
    [g, n3c, col v2 c₁, col v2 c₂] [g, n3c, (col v2 c₁).neg] [g, n3c, col v2 c₂]
    (p2.mono _ _ (p1.mono _ _ sB2.hasC)) (p2.mono _ _ p1.hasC)
    mem2 mem2 (sub4 in0 in1 inP in2) (sub3 in0 in1 inP)
  let s10 := dagPushResLit s9.out (col v2 c₂) s9.idx p2.idx
    [g, n3c, col v2 c₂] [g, n3c, (col v2 c₂).neg] [g, n3c]
    s9.hasC (s9.mono _ _ p2.hasC) mem2 mem2 (sub3 in0 in1 inP) (sub3 in0 in1 inP)
  exact dagStepWeakenBound
    (stepSeq sB0 (stepSeq sB1 (stepSeq sB2 (stepSeq p1 (stepSeq p2 (stepSeq s9 s10)))))) (by decide)

/-- Derive `[act.neg]` from any guarded `K₄` certificate in `≤ 45` resolution steps. -/
def emitK4GuardedRefutation {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {act : Lit N} {col : Fin k4Graph.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b k4Graph act col) :
    DAGResStepOut b 45 [act.neg] := by
  let v3 : Fin k4Graph.numV := ⟨3, by dsimp only [k4Graph]; omega⟩
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let s0 := emitK4ElimColor cert c0 c1 c2
    (fun x => by rcases x with ⟨v, hv⟩; match v with | 0 | 1 | 2 => simp [c0, c1, c2])
  let s1 := emitK4ElimColor (cert.mono s0.mono) c1 c0 c2
    (fun x => by rcases x with ⟨v, hv⟩; match v with | 0 | 1 | 2 => simp [c0, c1, c2])
  have m01 : ∀ i X, b.HasClause i X → s1.out.HasClause i X := fun i X h => s1.mono _ _ (s0.mono _ _ h)
  let s2 := emitK4ElimColor (cert.mono m01) c2 c0 c1
    (fun x => by rcases x with ⟨v, hv⟩; match v with | 0 | 1 | 2 => simp [c0, c1, c2])
  let r0 := dagPushResLit s2.out (col v3 c0) (cert.alo v3).1 s0.idx
    [act.neg, col v3 c0, col v3 c1, col v3 c2] [act.neg, (col v3 c0).neg]
    [act.neg, col v3 c1, col v3 c2]
    (s2.mono _ _ (m01 _ _ (cert.alo v3).2)) (s2.mono _ _ (s1.mono _ _ s0.hasC))
    mem1 mem1 (sub4 in0 inP in1 in2) (sub2 in0 inP)
  let r1 := dagPushResLit r0.out (col v3 c1) r0.idx s1.idx
    [act.neg, col v3 c1, col v3 c2] [act.neg, (col v3 c1).neg] [act.neg, col v3 c2]
    r0.hasC (r0.mono _ _ (s2.mono _ _ s1.hasC))
    mem1 mem1 (sub3 in0 inP in1) (sub2 in0 inP)
  let r2 := dagPushResLit r1.out (col v3 c2) r1.idx s2.idx
    [act.neg, col v3 c2] [act.neg, (col v3 c2).neg] [act.neg]
    r1.hasC (r1.mono _ _ (r0.mono _ _ s2.hasC))
    mem1 mem1 (sub2 in0 inP) (sub2 in0 inP)
  exact dagStepWeakenBound (stepSeq s0 (stepSeq s1 (stepSeq s2 (stepSeq r0 (stepSeq r1 r2))))) (by decide)

/-- Output of building a `GuardedColorCert` for `G` under guard `act` and coloring `col`. -/
structure GuardedCertOut {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (bound : Nat) (G : HajosGraph) (act : Lit N) (col : Fin G.numV → Fin 3 → Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + bound
  cert : GuardedColorCert out G act col
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

/-- Helper: replace guard `act.neg` by `act'.neg` in any clause `[act.neg] ++ rest` in `1` step
given `[act'.neg, act]`. -/
private def swapGuardClause {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (act act' : Lit N) (rest : Clause N) (iImp iC : Nat)
    (hImp : b.HasClause iImp [act'.neg, act]) (hC : b.HasClause iC (act.neg :: rest)) :
    DAGResStepOut b 1 (act'.neg :: rest) :=
  dagPushResLit b act iImp iC [act'.neg, act] (act.neg :: rest) (act'.neg :: rest)
    hImp hC mem1 mem0 (sub2 in0 inP) subTail

/-- Helper looping over `m` indices (`0 .. m - 1`) to emit a derived clause for each `v < m`. -/
private structure FinClauseTable {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (m bound : Nat) (P : Fin m → Clause N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + bound
  get : (v : Fin m) → { idx : Nat // out.HasClause idx (P v) }
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private structure FinTablePrefix {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (m k t : Nat) (P : Fin m → Clause N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + t * k
  get : (v : Fin m) → v.val < t → { idx : Nat // out.HasClause idx (P v) }
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

/-- Construct a `FinClauseTable` over all `v : Fin m` by running `emitOne` `m` times (`m * k` steps). -/
private def mkFinClauseTable {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (m k : Nat) (P : Fin m → Clause N)
    (emitOne : (v : Fin m) → (b' : DAGResBuilder extCNF) →
      (∀ i X, b.HasClause i X → b'.HasClause i X) → DAGResStepOut b' k (P v)) :
    FinClauseTable b m (m * k) P :=
  let rec go : (t : Nat) → t ≤ m → FinTablePrefix b m k t P
    | 0, _ =>
        { out := b, up := by simp
          get := fun _ hv => False.elim (Nat.not_lt_zero _ hv)
          mono := fun _ _ hx => hx }
    | t + 1, ht =>
        let prev := go t (Nat.le_of_succ_le ht)
        let vCur : Fin m := ⟨t, ht⟩
        let s := emitOne vCur prev.out prev.mono
        { out := s.out
          up := by have h1 := prev.up; have h2 := s.up; rw [Nat.add_mul, Nat.one_mul]; omega
          get := fun v hv =>
            if hlt : v.val < t then
              let p := prev.get v hlt
              ⟨p.1, s.mono _ _ p.2⟩
            else
              have heq : v = vCur := Fin.ext (by dsimp only [vCur]; omega)
              ⟨s.idx, by rw [heq]; exact s.hasC⟩
          mono := fun i X hi => s.mono _ _ (prev.mono _ _ hi) }
  let res := go m (Nat.le_refl m)
  { out := res.out, up := res.up, get := fun v => res.get v v.isLt, mono := res.mono }

/-- Emit a `2D` clause table over `(u, v) : Fin m × Fin m` (`m * m * k` steps) for a decidable
predicate `cond u v` (skipping entries where `cond u v = false`). -/
private structure PairClauseTable {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (m bound : Nat) (cond : Fin m → Fin m → Bool) (P : Fin m → Fin m → Clause N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + bound
  get : (u v : Fin m) → cond u v = true → { idx : Nat // out.HasClause idx (P u v) }
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private structure PairRowPrefix {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (m k : Nat) (cond : Fin m → Fin m → Bool) (P : Fin m → Fin m → Clause N)
    (u : Fin m) (t : Nat) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + t * k
  get : (v : Fin m) → v.val < t → cond u v = true → { idx : Nat // out.HasClause idx (P u v) }
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private structure PairAllPrefix {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (m k : Nat) (cond : Fin m → Fin m → Bool) (P : Fin m → Fin m → Clause N) (r : Nat) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + r * (m * k)
  get : (u v : Fin m) → u.val < r → cond u v = true → { idx : Nat // out.HasClause idx (P u v) }
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private def mkPairClauseTable {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (m k : Nat) (cond : Fin m → Fin m → Bool) (P : Fin m → Fin m → Clause N)
    (emitOne : (u v : Fin m) → cond u v = true → (b' : DAGResBuilder extCNF) →
      (∀ i X, b.HasClause i X → b'.HasClause i X) → DAGResStepOut b' k (P u v)) :
    PairClauseTable b m (m * m * k) cond P :=
  let rec goRow (u : Fin m) (b0 : DAGResBuilder extCNF)
      (hmb : ∀ i X, b.HasClause i X → b0.HasClause i X) :
      (t : Nat) → t ≤ m → PairRowPrefix b0 m k cond P u t
    | 0, _ =>
        { out := b0, up := by simp
          get := fun _ hv _ => False.elim (Nat.not_lt_zero _ hv)
          mono := fun _ _ hx => hx }
    | t + 1, ht =>
        let prev := goRow u b0 hmb t (Nat.le_of_succ_le ht)
        let vCur : Fin m := ⟨t, ht⟩
        if hc : cond u vCur = true then
          let s := emitOne u vCur hc prev.out (fun i X h => prev.mono i X (hmb i X h))
          { out := s.out
            up := by have h1 := prev.up; have h2 := s.up; rw [Nat.add_mul, Nat.one_mul]; omega
            get := fun v hv hcv =>
              if hlt : v.val < t then
                let p := prev.get v hlt hcv
                ⟨p.1, s.mono _ _ p.2⟩
              else
                have heq : v = vCur := Fin.ext (by dsimp only [vCur]; omega)
                ⟨s.idx, by rw [heq]; exact s.hasC⟩
            mono := fun i X hi => s.mono _ _ (prev.mono _ _ hi) }
        else
          { out := prev.out
            up := by have h1 := prev.up; rw [Nat.add_mul, Nat.one_mul]; omega
            get := fun v hv hcv =>
              if hlt : v.val < t then prev.get v hlt hcv
              else
                have heq : v = vCur := Fin.ext (by dsimp only [vCur]; omega)
                False.elim (hc (heq ▸ hcv))
            mono := prev.mono }
  let rec goAll : (r : Nat) → r ≤ m → PairAllPrefix b m k cond P r
    | 0, _ =>
        { out := b, up := by simp
          get := fun _ _ hu _ => False.elim (Nat.not_lt_zero _ hu)
          mono := fun _ _ hx => hx }
    | r + 1, hr =>
        let prev := goAll r (Nat.le_of_succ_le hr)
        let uCur : Fin m := ⟨r, hr⟩
        let row := goRow uCur prev.out prev.mono m (Nat.le_refl m)
        { out := row.out
          up := by have h1 := prev.up; have h2 := row.up; rw [Nat.add_mul, Nat.one_mul]; omega
          get := fun u v hu hcv =>
            if hlt : u.val < r then
              let p := prev.get u v hlt hcv
              ⟨p.1, row.mono _ _ p.2⟩
            else
              have heq : u = uCur := Fin.ext (by dsimp only [uCur]; omega)
              have hcv' : cond uCur v = true := heq ▸ hcv
              let p := row.get v v.isLt hcv'
              ⟨p.1, by rw [heq]; exact p.2⟩
          mono := fun i X hi => row.mono _ _ (prev.mono _ _ hi) }
  let res := goAll m (Nat.le_refl m)
  { out := res.out
    up := by have h := res.up; rwa [← Nat.mul_assoc] at h
    get := fun u v h => res.get u v u.isLt h
    mono := res.mono }

/-- Emit a full `GuardedColorCert` for `G` whenever we have step-bounded emitters for `alo`
(`kA` steps), `amo` (`kM` steps), and `edge` (`kE` steps). -/
private def buildGuardedColorCert {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (G : HajosGraph) (act : Lit N) (col : Fin G.numV → Fin 3 → Lit N)
    (kA kM kE : Nat)
    (emitAlo : (v : Fin G.numV) → (b' : DAGResBuilder extCNF) →
      (∀ i X, b.HasClause i X → b'.HasClause i X) →
      DAGResStepOut b' kA [act.neg, col v ⟨0, by omega⟩, col v ⟨1, by omega⟩, col v ⟨2, by omega⟩])
    (emitAmo : (v : Fin G.numV) → (c₁ c₂ : Fin 3) → c₁.val < c₂.val →
      (b' : DAGResBuilder extCNF) → (∀ i X, b.HasClause i X → b'.HasClause i X) →
      DAGResStepOut b' kM [act.neg, (col v c₁).neg, (col v c₂).neg])
    (emitEdge : (u v : Fin G.numV) → u.val < v.val → G.adj u v = true → (c : Fin 3) →
      (b' : DAGResBuilder extCNF) → (∀ i X, b.HasClause i X → b'.HasClause i X) →
      DAGResStepOut b' kE [act.neg, (col u c).neg, (col v c).neg]) :
    GuardedCertOut b (G.numV * kA + 3 * (G.numV * kM) + 3 * (G.numV * G.numV * kE)) G act col := by
  let tAlo := mkFinClauseTable b G.numV kA
    (fun v => [act.neg, col v ⟨0, by omega⟩, col v ⟨1, by omega⟩, col v ⟨2, by omega⟩]) emitAlo
  let tAmo01 := mkFinClauseTable tAlo.out G.numV kM
    (fun v => [act.neg, (col v ⟨0, by omega⟩).neg, (col v ⟨1, by omega⟩).neg])
    (fun v b' hm => emitAmo v ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) b' (fun i X h => hm i X (tAlo.mono i X h)))
  let tAmo02 := mkFinClauseTable tAmo01.out G.numV kM
    (fun v => [act.neg, (col v ⟨0, by omega⟩).neg, (col v ⟨2, by omega⟩).neg])
    (fun v b' hm => emitAmo v ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) b'
      (fun i X h => hm i X (tAmo01.mono i X (tAlo.mono i X h))))
  let tAmo12 := mkFinClauseTable tAmo02.out G.numV kM
    (fun v => [act.neg, (col v ⟨1, by omega⟩).neg, (col v ⟨2, by omega⟩).neg])
    (fun v b' hm => emitAmo v ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) b'
      (fun i X h => hm i X (tAmo02.mono i X (tAmo01.mono i X (tAlo.mono i X h)))))
  let cond : Fin G.numV → Fin G.numV → Bool := fun u v => decide (u.val < v.val) && G.adj u v
  let tE0 := mkPairClauseTable tAmo12.out G.numV kE cond
    (fun u v => [act.neg, (col u ⟨0, by omega⟩).neg, (col v ⟨0, by omega⟩).neg])
    (fun u v hcond b' hm =>
      have hp := (Bool.and_eq_true _ _).mp hcond
      emitEdge u v (of_decide_eq_true hp.1) hp.2 ⟨0, by omega⟩ b'
        (fun i X h => hm i X (tAmo12.mono i X (tAmo02.mono i X (tAmo01.mono i X (tAlo.mono i X h))))))
  let tE1 := mkPairClauseTable tE0.out G.numV kE cond
    (fun u v => [act.neg, (col u ⟨1, by omega⟩).neg, (col v ⟨1, by omega⟩).neg])
    (fun u v hcond b' hm =>
      have hp := (Bool.and_eq_true _ _).mp hcond
      emitEdge u v (of_decide_eq_true hp.1) hp.2 ⟨1, by omega⟩ b'
        (fun i X h => hm i X (tE0.mono i X (tAmo12.mono i X (tAmo02.mono i X (tAmo01.mono i X (tAlo.mono i X h)))))))
  let tE2 := mkPairClauseTable tE1.out G.numV kE cond
    (fun u v => [act.neg, (col u ⟨2, by omega⟩).neg, (col v ⟨2, by omega⟩).neg])
    (fun u v hcond b' hm =>
      have hp := (Bool.and_eq_true _ _).mp hcond
      emitEdge u v (of_decide_eq_true hp.1) hp.2 ⟨2, by omega⟩ b'
        (fun i X h => hm i X (tE1.mono i X (tE0.mono i X (tAmo12.mono i X (tAmo02.mono i X
          (tAmo01.mono i X (tAlo.mono i X h))))))))
  refine
    { out := tE2.out
      up := by
        have h1 := tAlo.up; have h2 := tAmo01.up; have h3 := tAmo02.up; have h4 := tAmo12.up
        have h5 := tE0.up; have h6 := tE1.up; have h7 := tE2.up
        omega
      cert :=
        { alo := fun v =>
            let p := tAlo.get v
            ⟨p.1, tE2.mono _ _ (tE1.mono _ _ (tE0.mono _ _
              (tAmo12.mono _ _ (tAmo02.mono _ _ (tAmo01.mono _ _ p.2)))))⟩
          amo := fun v c₁ c₂ hlt => by
            rcases c₁ with ⟨a, ha⟩; rcases c₂ with ⟨c, hc⟩
            match a, c with
            | 0, 1 =>
                let p := tAmo01.get v
                exact ⟨p.1, tE2.mono _ _ (tE1.mono _ _ (tE0.mono _ _ (tAmo12.mono _ _ (tAmo02.mono _ _ p.2))))⟩
            | 0, 2 =>
                let p := tAmo02.get v
                exact ⟨p.1, tE2.mono _ _ (tE1.mono _ _ (tE0.mono _ _ (tAmo12.mono _ _ p.2)))⟩
            | 1, 2 =>
                let p := tAmo12.get v
                exact ⟨p.1, tE2.mono _ _ (tE1.mono _ _ (tE0.mono _ _ p.2))⟩
            | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => dsimp only at hlt; omega
          edge := fun u v hlt hadj c => by
            have hcond : cond u v = true := by
              dsimp only [cond]; rw [decide_eq_true hlt, hadj]; rfl
            rcases c with ⟨cv, hcv⟩
            match cv with
            | 0 =>
                let p := tE0.get u v hcond
                exact ⟨p.1, tE2.mono _ _ (tE1.mono _ _ p.2)⟩
            | 1 =>
                let p := tE1.get u v hcond
                exact ⟨p.1, tE2.mono _ _ p.2⟩
            | 2 => exact tE2.get u v hcond }
      mono := fun i X hi =>
        tE2.mono _ _ (tE1.mono _ _ (tE0.mono _ _
          (tAmo12.mono _ _ (tAmo02.mono _ _ (tAmo01.mono _ _ (tAlo.mono _ _ hi)))))) }

/-- Emit the root `GuardedColorCert` for `G` from the lifted base clauses of `threeColorCNF G`. -/
def emitRootGuardedCert {G : HajosGraph} {raw : List RawGate}
    (hN : 0 < 3 * G.numV + raw.length) (act : Lit (3 * G.numV + raw.length))
    (b : DAGResBuilder (erExtendedCNF (threeColorCNF G) (raw.map (rawGateToERDef hN)))) :
    GuardedCertOut b (G.numV * 2 + 3 * (G.numV * 2) + 3 * (G.numV * G.numV * 2))
      G act (fun v c => liftLit raw.length ⟨colorVar G.numV v c, true⟩) :=
  let defs := raw.map (rawGateToERDef hN)
  have hmemLift : ∀ c ∈ threeColorCNF G, liftClause raw.length c ∈ erExtendedCNF (threeColorCNF G) defs :=
    fun c hc => List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  buildGuardedColorCert b G act (fun v c => liftLit raw.length ⟨colorVar G.numV v c, true⟩) 2 2 2
    (fun v b' _ =>
      let s1 := dagPushAx b' (liftClause raw.length (atLeastOneClause G.numV v))
        (hmemLift _ (mem_atLeastOne_threeColorCNF G v))
      let s2 := dagPushWeaken s1.out s1.idx _ _ s1.hasC (fun x hx => List.mem_cons_of_mem _ hx)
      { out := s2.out
        lt := Nat.lt_trans s1.lt s2.lt
        up := by have h1 := s1.up; have h2 := s2.up; omega
        idx := s2.idx
        hasC := s2.hasC
        mono := fun i X h => s2.mono _ _ (s1.mono _ _ h)
        lastEq := s2.lastEq })
    (fun v c₁ c₂ hlt b' _ =>
      let s1 := dagPushAx b'
        (liftClause raw.length [⟨colorVar G.numV v c₁, false⟩, ⟨colorVar G.numV v c₂, false⟩])
        (hmemLift _ (mem_atMostOne_threeColorCNF G v c₁ c₂ hlt))
      let s2 := dagPushWeaken s1.out s1.idx _ _ s1.hasC (fun x hx => List.mem_cons_of_mem _ hx)
      { out := s2.out
        lt := Nat.lt_trans s1.lt s2.lt
        up := by have h1 := s1.up; have h2 := s2.up; omega
        idx := s2.idx
        hasC := s2.hasC
        mono := fun i X h => s2.mono _ _ (s1.mono _ _ h)
        lastEq := s2.lastEq })
    (fun u v hlt hadj c b' _ =>
      let s1 := dagPushAx b'
        (liftClause raw.length [⟨colorVar G.numV u c, false⟩, ⟨colorVar G.numV v c, false⟩])
        (hmemLift _ (mem_edgeConflict_threeColorCNF G u v hlt hadj c))
      let s2 := dagPushWeaken s1.out s1.idx _ _ s1.hasC (fun x hx => List.mem_cons_of_mem _ hx)
      { out := s2.out
        lt := Nat.lt_trans s1.lt s2.lt
        up := by have h1 := s1.up; have h2 := s2.up; omega
        idx := s2.idx
        hasC := s2.hasC
        mono := fun i X h => s2.mono _ _ (s1.mono _ _ h)
        lastEq := s2.lastEq })

/-- Pull a `GuardedColorCert` back along any graph homomorphism `f : G₁ → G₂` in `≤ 3 * G₁.numV^2`
weakening steps (zero new Tseitin variables!). Covers `addVertex`, `addEdge`, and `contract` in
one unified combinator. -/
def emitCertPullbackHom {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {G₁ G₂ : HajosGraph} (f : Fin G₁.numV → Fin G₂.numV) (hf : IsHomomorphism G₁ G₂ f)
    {act : Lit N} {col : Fin G₂.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b G₂ act col) :
    GuardedCertOut b (G₁.numV * 1 + 3 * (G₁.numV * 1) + 3 * (G₁.numV * G₁.numV * 1))
      G₁ act (fun v c => col (f v) c) :=
  buildGuardedColorCert b G₁ act (fun v c => col (f v) c) 1 1 1
    (fun v b' hm =>
      let p := cert.alo (f v)
      dagPushWeaken b' p.1 _ _ (hm _ _ p.2) (fun _ hx => hx))
    (fun v c₁ c₂ hlt b' hm =>
      let p := cert.amo (f v) c₁ c₂ hlt
      dagPushWeaken b' p.1 _ _ (hm _ _ p.2) (fun _ hx => hx))
    (fun u v _ hadj c _ hm =>
      emitEdgeSym (cert.mono hm) (f u) (f v) (hf u v hadj) c)

/-- Record of the `7` Tseitin gates allocated for a `hajosJoin` step:
`same_c ↔ a_c ∧ b_c` (`c = 0,1,2`), `s01 ↔ same_0 ∨ same_1`, `split ↔ s01 ∨ same_2`,
`eL ↔ act ∧ ¬split`, `eR ↔ act ∧ split`. -/
structure JoinGateRec where
  act : RawWire
  a0 : RawWire
  a1 : RawWire
  a2 : RawWire
  b0 : RawWire
  b1 : RawWire
  b2 : RawWire
  same0Idx : Nat
  same1Idx : Nat
  same2Idx : Nat
  s01Idx : Nat
  splitIdx : Nat
  eLIdx : Nat
  eRIdx : Nat
  wSame0 : RawWire
  wSame1 : RawWire
  wSame2 : RawWire
  wS01 : RawWire
  wSplit : RawWire
  wEL : RawWire
  wER : RawWire

/-- Validity of a `JoinGateRec` inside `raw`. -/
def JoinRecValid (n : Nat) (raw : List RawGate) (j : JoinGateRec) : Prop :=
  IsAndGateAt n raw j.same0Idx j.a0 j.b0 j.wSame0 ∧
  IsAndGateAt n raw j.same1Idx j.a1 j.b1 j.wSame1 ∧
  IsAndGateAt n raw j.same2Idx j.a2 j.b2 j.wSame2 ∧
  IsOrGateAt n raw j.s01Idx j.wSame0 j.wSame1 j.wS01 ∧
  IsOrGateAt n raw j.splitIdx j.wS01 j.wSame2 j.wSplit ∧
  IsAndGateAt n raw j.eLIdx j.act (negRawWire j.wSplit) j.wEL ∧
  IsAndGateAt n raw j.eRIdx j.act j.wSplit j.wER

private theorem joinRecValid_extends {n : Nat} {r1 r2 : List RawGate} (hext : ExtendsRaw r1 r2)
    {j : JoinGateRec} (hj : JoinRecValid n r1 j) : JoinRecValid n r2 j :=
  ⟨⟨extendsRaw_getElem? hext hj.1.1, hj.1.2⟩,
   ⟨extendsRaw_getElem? hext hj.2.1.1, hj.2.1.2⟩,
   ⟨extendsRaw_getElem? hext hj.2.2.1.1, hj.2.2.1.2⟩,
   ⟨extendsRaw_getElem? hext hj.2.2.2.1.1, hj.2.2.2.1.2⟩,
   ⟨extendsRaw_getElem? hext hj.2.2.2.2.1.1, hj.2.2.2.2.1.2⟩,
   ⟨extendsRaw_getElem? hext hj.2.2.2.2.2.1.1, hj.2.2.2.2.2.1.2⟩,
   ⟨extendsRaw_getElem? hext hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩⟩

/-- Output of `GateBuf.allocJoin` bundled with its validity and length invariants. -/
structure AllocJoinOut {n : Nat} (gb : GateBuf n) (act a0 a1 a2 b0 b1 b2 : RawWire) where
  buf : GateBuf n
  join : JoinGateRec
  ext : ExtendsRaw gb.raw buf.raw
  len : buf.raw.length = gb.raw.length + 7
  valid : JoinRecValid n buf.raw join
  hact : join.act = act
  ha0 : join.a0 = a0
  ha1 : join.a1 = a1
  ha2 : join.a2 = a2
  hb0 : join.b0 = b0
  hb1 : join.b1 = b1
  hb2 : join.b2 = b2
  wELLt : join.wEL.1 < n + buf.raw.length
  wERLt : join.wER.1 < n + buf.raw.length

/-- Allocate the `7` gates of a `hajosJoin` split into `gb`. -/
def GateBuf.allocJoin {n : Nat} (gb : GateBuf n) (act a0 a1 a2 b0 b1 b2 : RawWire)
    (hact : act.1 < n + gb.raw.length)
    (ha0 : a0.1 < n + gb.raw.length) (ha1 : a1.1 < n + gb.raw.length) (ha2 : a2.1 < n + gb.raw.length)
    (hb0 : b0.1 < n + gb.raw.length) (hb1 : b1.1 < n + gb.raw.length) (hb2 : b2.1 < n + gb.raw.length) :
    AllocJoinOut gb act a0 a1 a2 b0 b1 b2 :=
  let r0 := gb.allocAnd a0 b0 ha0 hb0
  have hl0 := allocAnd_raw_length gb a0 b0 ha0 hb0
  have lt01 := lt_of_eq_succ hl0
  have ha1' := lt_n_of_lt ha1 lt01; have hb1' := lt_n_of_lt hb1 lt01
  let r1 := r0.1.allocAnd a1 b1 ha1' hb1'
  have hl1_0 := allocAnd_raw_length r0.1 a1 b1 ha1' hb1'
  have lt12 := lt_of_eq_succ hl1_0
  have lt02 := Nat.lt_trans lt01 lt12
  have ha2' := lt_n_of_lt ha2 lt02; have hb2' := lt_n_of_lt hb2 lt02
  let r2 := r1.1.allocAnd a2 b2 ha2' hb2'
  have hl2_1 := allocAnd_raw_length r1.1 a2 b2 ha2' hb2'
  have lt23 := lt_of_eq_succ hl2_1
  have lt13 := Nat.lt_trans lt12 lt23
  have lt03 := Nat.lt_trans lt02 lt23
  have h03 := lt_wire_of_lt (allocAnd_wire_fst gb a0 b0 ha0 hb0) lt03
  have h13 := lt_wire_of_lt (allocAnd_wire_fst r0.1 a1 b1 ha1' hb1') lt13
  let r3 := r2.1.allocOr r0.2.1 r1.2.1 h03 h13
  have hl3_2 := allocOr_raw_length r2.1 r0.2.1 r1.2.1 h03 h13
  have lt34 := lt_of_eq_succ hl3_2
  have lt04 := Nat.lt_trans lt03 lt34
  have h34 := lt_wire_of_lt (allocOr_wire_fst r2.1 r0.2.1 r1.2.1 h03 h13) lt34
  have h24 := lt_wire_of_lt (allocAnd_wire_fst r1.1 a2 b2 ha2' hb2') (Nat.lt_trans lt23 lt34)
  let r4 := r3.1.allocOr r3.2.1 r2.2.1 h34 h24
  have hl4_3 := allocOr_raw_length r3.1 r3.2.1 r2.2.1 h34 h24
  have lt45 := lt_of_eq_succ hl4_3
  have lt05 := Nat.lt_trans lt04 lt45
  have hact5 := lt_n_of_lt hact lt05
  have hn45 := lt_wire_of_lt ((negRawWire_fst r4.2.1).trans (allocOr_wire_fst r3.1 r3.2.1 r2.2.1 h34 h24)) lt45
  let r5 := r4.1.allocAnd act (negRawWire r4.2.1) hact5 hn45
  have hl5_4 := allocAnd_raw_length r4.1 act (negRawWire r4.2.1) hact5 hn45
  have lt56 := lt_of_eq_succ hl5_4
  have hact6 := lt_n_of_lt hact (Nat.lt_trans lt05 lt56)
  have h46 := lt_wire_of_lt (allocOr_wire_fst r3.1 r3.2.1 r2.2.1 h34 h24) (Nat.lt_trans lt45 lt56)
  let r6 := r5.1.allocAnd act r4.2.1 hact6 h46
  have hl6_5 := allocAnd_raw_length r5.1 act r4.2.1 hact6 h46
  have lt67 := lt_of_eq_succ hl6_5
  have he56 := allocAnd_ext r5.1 act r4.2.1 hact6 h46
  have he46 := extendsRaw_trans (allocAnd_ext r4.1 act (negRawWire r4.2.1) hact5 hn45) he56
  have he36 := extendsRaw_trans (allocOr_ext r3.1 r3.2.1 r2.2.1 h34 h24) he46
  have he26 := extendsRaw_trans (allocOr_ext r2.1 r0.2.1 r1.2.1 h03 h13) he36
  have he16 := extendsRaw_trans (allocAnd_ext r1.1 a2 b2 ha2' hb2') he26
  have he06 := extendsRaw_trans (allocAnd_ext r0.1 a1 b1 ha1' hb1') he16
  { buf := r6.1
    join :=
      { act := act, a0 := a0, a1 := a1, a2 := a2, b0 := b0, b1 := b1, b2 := b2
        same0Idx := r0.2.2, same1Idx := r1.2.2, same2Idx := r2.2.2
        s01Idx := r3.2.2, splitIdx := r4.2.2, eLIdx := r5.2.2, eRIdx := r6.2.2
        wSame0 := r0.2.1, wSame1 := r1.2.1, wSame2 := r2.2.1
        wS01 := r3.2.1, wSplit := r4.2.1, wEL := r5.2.1, wER := r6.2.1 }
    ext := extendsRaw_trans (allocAnd_ext gb a0 b0 ha0 hb0) he06
    len := by rw [hl6_5, hl5_4, hl4_3, hl3_2, hl2_1, hl1_0, hl0, Nat.add_assoc]
    valid :=
      ⟨⟨extendsRaw_getElem? he06 (allocAnd_valid gb a0 b0 ha0 hb0).1,
        (allocAnd_valid gb a0 b0 ha0 hb0).2⟩,
       ⟨extendsRaw_getElem? he16 (allocAnd_valid r0.1 a1 b1 ha1' hb1').1,
        (allocAnd_valid r0.1 a1 b1 ha1' hb1').2⟩,
       ⟨extendsRaw_getElem? he26 (allocAnd_valid r1.1 a2 b2 ha2' hb2').1,
        (allocAnd_valid r1.1 a2 b2 ha2' hb2').2⟩,
       ⟨extendsRaw_getElem? he36 (allocOr_valid r2.1 r0.2.1 r1.2.1 h03 h13).1,
        (allocOr_valid r2.1 r0.2.1 r1.2.1 h03 h13).2⟩,
       ⟨extendsRaw_getElem? he46 (allocOr_valid r3.1 r3.2.1 r2.2.1 h34 h24).1,
        (allocOr_valid r3.1 r3.2.1 r2.2.1 h34 h24).2⟩,
       ⟨extendsRaw_getElem? he56 (allocAnd_valid r4.1 act (negRawWire r4.2.1) hact5 hn45).1,
        (allocAnd_valid r4.1 act (negRawWire r4.2.1) hact5 hn45).2⟩,
       allocAnd_valid r5.1 act r4.2.1 hact6 h46⟩
    hact := rfl, ha0 := rfl, ha1 := rfl, ha2 := rfl, hb0 := rfl, hb1 := rfl, hb2 := rfl
    wELLt := lt_wire_of_lt (allocAnd_wire_fst r4.1 act (negRawWire r4.2.1) hact5 hn45)
      (Nat.lt_trans lt56 lt67)
    wERLt := lt_wire_of_lt (allocAnd_wire_fst r5.1 act r4.2.1 hact6 h46) lt67 }

/-- Output of replaying a `hajosJoin` step on `G_j = hajosJoin G₁ G₂ u₁ v₁ u₂ v₂`:
derives `GuardedColorCert` for both `G₁` (under `eL`) and `G₂` (under `eR`), plus the backward
split clause `[eL, eR, act.neg]`. -/
structure JoinReplayOut {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (G₁ G₂ : HajosGraph) (act eL eR : Lit N)
    (col₁ : Fin G₁.numV → Fin 3 → Lit N) (col₂ : Fin G₂.numV → Fin 3 → Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length +
    (4 * G₁.numV + 3 * G₁.numV * G₁.numV) * 16 +
    (4 * G₂.numV + 3 * G₂.numV * G₂.numV) * 16 + 40
  cert₁ : GuardedColorCert out G₁ eL col₁
  cert₂ : GuardedColorCert out G₂ eR col₂
  iBack : Nat
  hBack : out.HasClause iBack [eL, eR, act.neg]
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private theorem cert_bound_mul_16 (m : Nat) :
    m * 16 + 3 * (m * 16) + 3 * (m * m * 16) = (4 * m + 3 * m * m) * 16 := by
  have h1 : m * 16 + 3 * (m * 16) = 4 * m * 16 := by omega
  have h2 : 3 * (m * m * 16) = 3 * m * m * 16 := by
    rw [Nat.mul_assoc 3 m m, Nat.mul_assoc 3 (m * m) 16]
  rw [h1, h2, ← Nat.add_mul]

private abbrev joinSameLit {N : Nat} (lSame0 lSame1 lSame2 : Lit N) (c : Fin 3) : Lit N :=
  if c.val = 0 then lSame0 else if c.val = 1 then lSame1 else lSame2

private structure JoinSetupOut {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 : Lit N)
    (u₁col v₁col : Fin 3 → Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + 24
  iBack : Nat
  hBack : out.HasClause iBack [lEL, lER, lAct.neg]
  iERSp : Nat
  hERSp : out.HasClause iERSp [lER.neg, lSame0, lSame1, lSame2]
  iELAct : Nat
  hELAct : out.HasClause iELAct [lEL.neg, lAct]
  iELNsp : Nat
  hELNsp : out.HasClause iELNsp [lEL.neg, lSplit.neg]
  iERAct : Nat
  hERAct : out.HasClause iERAct [lER.neg, lAct]
  i41 : Nat
  h41 : out.HasClause i41 [lSplit, lS01.neg]
  i42 : Nat
  h42 : out.HasClause i42 [lSplit, lSame2.neg]
  i31 : Nat
  h31 : out.HasClause i31 [lS01, lSame0.neg]
  i32 : Nat
  h32 : out.HasClause i32 [lS01, lSame1.neg]
  iC1 : Fin 3 → Nat
  hC1 : ∀ c : Fin 3, out.HasClause (iC1 c) [(joinSameLit lSame0 lSame1 lSame2 c).neg, u₁col c]
  iC2 : Fin 3 → Nat
  hC2 : ∀ c : Fin 3, out.HasClause (iC2 c) [(joinSameLit lSame0 lSame1 lSame2 c).neg, v₁col c]
  iC3 : Fin 3 → Nat
  hC3 : ∀ c : Fin 3, out.HasClause (iC3 c)
    [joinSameLit lSame0 lSame1 lSame2 c, (u₁col c).neg, (v₁col c).neg]
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private def emitJoinSetup {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length)
    (G₁ G₂ : HajosGraph) (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
    (act : RawWire) (colJ : Fin (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂).numV → Fin 3 → RawWire)
    (jr : JoinGateRec) (hjr : JoinRecValid n raw jr)
    (hact : jr.act = act) (h2pos : 0 < G₂.numV)
    (ha0 : jr.a0 = colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨0, by omega⟩)
    (ha1 : jr.a1 = colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨1, by omega⟩)
    (ha2 : jr.a2 = colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨2, by omega⟩)
    (hb0 : jr.b0 = colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨0, by omega⟩)
    (hb1 : jr.b1 = colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨1, by omega⟩)
    (hb2 : jr.b2 = colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨2, by omega⟩)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) :
    JoinSetupOut b (rawWireToLit hN act) (rawWireToLit hN jr.wEL) (rawWireToLit hN jr.wER)
      (rawWireToLit hN jr.wSplit) (rawWireToLit hN jr.wS01)
      (rawWireToLit hN jr.wSame0) (rawWireToLit hN jr.wSame1) (rawWireToLit hN jr.wSame2)
      (fun c => rawWireToLit hN (colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) c))
      (fun c => rawWireToLit hN (colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) c)) := by
  let lAct := rawWireToLit hN act
  let lEL := rawWireToLit hN jr.wEL
  let lER := rawWireToLit hN jr.wER
  let lSplit := rawWireToLit hN jr.wSplit
  let lS01 := rawWireToLit hN jr.wS01
  let lSame0 := rawWireToLit hN jr.wSame0
  let lSame1 := rawWireToLit hN jr.wSame1
  let lSame2 := rawWireToLit hN jr.wSame2
  let u₁col : Fin 3 → Lit (n + raw.length) :=
    fun c => rawWireToLit hN (colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) c)
  let v₁col : Fin 3 → Lit (n + raw.length) :=
    fun c => rawWireToLit hN (colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) c)
  let r0 := emitAndClauses hN hjr.1 b
  let r1 := emitAndClauses hN hjr.2.1 r0.out
  let r2 := emitAndClauses hN hjr.2.2.1 r1.out
  let r3 := emitOrClauses hN hjr.2.2.2.1 r2.out
  let r4 := emitOrClauses hN hjr.2.2.2.2.1 r3.out
  let r5 := emitAndClauses hN hjr.2.2.2.2.2.1 r4.out
  let r6 := emitAndClauses hN hjr.2.2.2.2.2.2 r5.out
  have h5_3 : r6.out.HasClause r5.i3 [lEL, lAct.neg, lSplit] :=
    hasClause_eq (r6.mono _ _ r5.h3)
      (by simp only [lEL, lAct, lSplit, hact, rawWireToLit_neg, lit_neg_neg])
  have h6_3 : r6.out.HasClause r6.i3 [lER, lAct.neg, lSplit.neg] :=
    hasClause_eq r6.h3 (by simp only [lER, lAct, lSplit, hact])
  let sBack := dagPushResLit r6.out lSplit r5.i3 r6.i3
    [lEL, lAct.neg, lSplit] [lER, lAct.neg, lSplit.neg] [lEL, lER, lAct.neg]
    h5_3 h6_3 mem2 mem2 (sub3 in0 in2 inP) (sub3 in1 in2 inP)
  have h3_3 : sBack.out.HasClause r3.i3 [lS01.neg, lSame0, lSame1] :=
    sBack.mono _ _ (r6.mono _ _ (r5.mono _ _ (r4.mono _ _ r3.h3)))
  have h4_3 : sBack.out.HasClause r4.i3 [lSplit.neg, lS01, lSame2] :=
    sBack.mono _ _ (r6.mono _ _ (r5.mono _ _ r4.h3))
  let sSp3 := dagPushResLit sBack.out lS01 r4.i3 r3.i3
    [lSplit.neg, lS01, lSame2] [lS01.neg, lSame0, lSame1] [lSplit.neg, lSame0, lSame1, lSame2]
    h4_3 h3_3 mem1 mem0 (sub3 in0 inP in3) (sub3 inP in1 in2)
  have h6_sp : sSp3.out.HasClause r6.i2 [lER.neg, lSplit] :=
    sSp3.mono _ _ (sBack.mono _ _ r6.h2)
  let sERSp := dagPushResLit sSp3.out lSplit r6.i2 sSp3.idx
    [lER.neg, lSplit] [lSplit.neg, lSame0, lSame1, lSame2] [lER.neg, lSame0, lSame1, lSame2]
    h6_sp sSp3.hasC mem1 mem0 (sub2 in0 inP) (sub4 inP in1 in2 in3)
  let outB := sERSp.out
  have hm3 : ∀ i X, r3.out.HasClause i X → outB.HasClause i X := fun i X h =>
    sERSp.mono _ _ (sSp3.mono _ _ (sBack.mono _ _ (r6.mono _ _ (r5.mono _ _ (r4.mono _ _ h)))))
  have hm2 : ∀ i X, r2.out.HasClause i X → outB.HasClause i X := fun i X h => hm3 _ _ (r3.mono _ _ h)
  have hm1 : ∀ i X, r1.out.HasClause i X → outB.HasClause i X := fun i X h => hm2 _ _ (r2.mono _ _ h)
  have hm0 : ∀ i X, r0.out.HasClause i X → outB.HasClause i X := fun i X h => hm1 _ _ (r1.mono _ _ h)
  exact
    { out := outB
      up := by
        dsimp only [outB]
        have u0 := r0.up; have u1 := r1.up; have u2 := r2.up; have u3 := r3.up
        have u4 := r4.up; have u5 := r5.up; have u6 := r6.up
        have ub := sBack.up; have us := sSp3.up; have ue := sERSp.up; omega
      iBack := sBack.idx, hBack := sERSp.mono _ _ (sSp3.mono _ _ sBack.hasC)
      iERSp := sERSp.idx, hERSp := sERSp.hasC
      iELAct := r5.i1
      hELAct := hasClause_eq (sERSp.mono _ _ (sSp3.mono _ _ (sBack.mono _ _ (r6.mono _ _ r5.h1))))
        (by simp only [lEL, lAct, hact])
      iELNsp := r5.i2
      hELNsp := hasClause_eq (sERSp.mono _ _ (sSp3.mono _ _ (sBack.mono _ _ (r6.mono _ _ r5.h2))))
        (by simp only [lEL, lSplit, rawWireToLit_neg])
      iERAct := r6.i1
      hERAct := hasClause_eq (sERSp.mono _ _ (sSp3.mono _ _ (sBack.mono _ _ r6.h1)))
        (by simp only [lER, lAct, hact])
      i41 := r4.i1, h41 := sERSp.mono _ _ (sSp3.mono _ _ (sBack.mono _ _ (r6.mono _ _ (r5.mono _ _ r4.h1))))
      i42 := r4.i2, h42 := sERSp.mono _ _ (sSp3.mono _ _ (sBack.mono _ _ (r6.mono _ _ (r5.mono _ _ r4.h2))))
      i31 := r3.i1, h31 := hm3 _ _ r3.h1
      i32 := r3.i2, h32 := hm3 _ _ r3.h2
      iC1 := fun c => match c.val with | 0 => r0.i1 | 1 => r1.i1 | _ => r2.i1
      hC1 := fun c => match c with
        | ⟨0, _⟩ => hasClause_eq (hm0 _ _ r0.h1) (by simp only [lSame0, u₁col, ha0]; rfl)
        | ⟨1, _⟩ => hasClause_eq (hm1 _ _ r1.h1) (by simp only [lSame1, u₁col, ha1]; rfl)
        | ⟨2, _⟩ => hasClause_eq (hm2 _ _ r2.h1) (by simp only [lSame2, u₁col, ha2]; rfl)
      iC2 := fun c => match c.val with | 0 => r0.i2 | 1 => r1.i2 | _ => r2.i2
      hC2 := fun c => match c with
        | ⟨0, _⟩ => hasClause_eq (hm0 _ _ r0.h2) (by simp only [lSame0, v₁col, hb0]; rfl)
        | ⟨1, _⟩ => hasClause_eq (hm1 _ _ r1.h2) (by simp only [lSame1, v₁col, hb1]; rfl)
        | ⟨2, _⟩ => hasClause_eq (hm2 _ _ r2.h2) (by simp only [lSame2, v₁col, hb2]; rfl)
      iC3 := fun c => match c.val with | 0 => r0.i3 | 1 => r1.i3 | _ => r2.i3
      hC3 := fun c => match c with
        | ⟨0, _⟩ => hasClause_eq (hm0 _ _ r0.h3) (by simp only [lSame0, u₁col, v₁col, ha0, hb0]; rfl)
        | ⟨1, _⟩ => hasClause_eq (hm1 _ _ r1.h3) (by simp only [lSame1, u₁col, v₁col, ha1, hb1]; rfl)
        | ⟨2, _⟩ => hasClause_eq (hm2 _ _ r2.h3) (by simp only [lSame2, u₁col, v₁col, ha2, hb2]; rfl)
      mono := fun i X h => hm0 _ _ (r0.mono _ _ h) }

private def emitJoinLeft01 {N : Nat} {extCNF : CNF N} {b0 : DAGResBuilder extCNF}
    {lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 : Lit N} {u₁col v₁col : Fin 3 → Lit N}
    (js : JoinSetupOut b0 lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 u₁col v₁col)
    (c : Fin 3) (i3C : Nat)
    (h3C : js.out.HasClause i3C [lS01, (joinSameLit lSame0 lSame1 lSame2 c).neg])
    (b' : DAGResBuilder extCNF) (hm : ∀ i X, js.out.HasClause i X → b'.HasClause i X) :
    DAGResStepOut b' 4 [lEL.neg, (u₁col c).neg, (v₁col c).neg] :=
  let s1 := dagPushResLit b' (joinSameLit lSame0 lSame1 lSame2 c) (js.iC3 c) i3C
    [joinSameLit lSame0 lSame1 lSame2 c, (u₁col c).neg, (v₁col c).neg]
    [lS01, (joinSameLit lSame0 lSame1 lSame2 c).neg]
    [lS01, (u₁col c).neg, (v₁col c).neg]
    (hm _ _ (js.hC3 c)) (hm _ _ h3C) mem0 mem1 (sub3 inP in1 in2) (sub2 in0 inP)
  let s2 := dagPushResLit s1.out lS01 s1.idx js.i41
    [lS01, (u₁col c).neg, (v₁col c).neg] [lSplit, lS01.neg] [lSplit, (u₁col c).neg, (v₁col c).neg]
    s1.hasC (s1.mono _ _ (hm _ _ js.h41)) mem0 mem1 (sub3 inP in1 in2) (sub2 in0 inP)
  let s3 := dagPushResLit s2.out lSplit s2.idx js.iELNsp
    [lSplit, (u₁col c).neg, (v₁col c).neg] [lEL.neg, lSplit.neg]
    [lEL.neg, (u₁col c).neg, (v₁col c).neg]
    s2.hasC (s2.mono _ _ (s1.mono _ _ (hm _ _ js.hELNsp)))
    mem0 mem1 (sub3 inP in1 in2) (sub2 in0 inP)
  dagStepWeakenBound (stepSeq s1 (stepSeq s2 s3)) (by decide)

private def emitJoinLeftMissing {N : Nat} {extCNF : CNF N} {b0 : DAGResBuilder extCNF}
    {lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 : Lit N} {u₁col v₁col : Fin 3 → Lit N}
    (js : JoinSetupOut b0 lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 u₁col v₁col)
    (c : Fin 3) (b' : DAGResBuilder extCNF)
    (hm : ∀ i X, js.out.HasClause i X → b'.HasClause i X) :
    DAGResStepOut b' 4 [lEL.neg, (u₁col c).neg, (v₁col c).neg] :=
  match c with
  | ⟨0, _⟩ => emitJoinLeft01 js (0 : Fin 3) js.i31 js.h31 b' hm
  | ⟨1, _⟩ => emitJoinLeft01 js (1 : Fin 3) js.i32 js.h32 b' hm
  | ⟨2, _⟩ =>
      let c2 : Fin 3 := (2 : Fin 3)
      let s1 := dagPushResLit b' lSame2 (js.iC3 c2) js.i42
        [lSame2, (u₁col c2).neg, (v₁col c2).neg] [lSplit, lSame2.neg]
        [lSplit, (u₁col c2).neg, (v₁col c2).neg]
        (hm _ _ (js.hC3 c2)) (hm _ _ js.h42) mem0 mem1 (sub3 inP in1 in2) (sub2 in0 inP)
      let s2 := dagPushResLit s1.out lSplit s1.idx js.iELNsp
        [lSplit, (u₁col c2).neg, (v₁col c2).neg] [lEL.neg, lSplit.neg]
        [lEL.neg, (u₁col c2).neg, (v₁col c2).neg]
        s1.hasC (s1.mono _ _ (hm _ _ js.hELNsp)) mem0 mem1 (sub3 inP in1 in2) (sub2 in0 inP)
      dagStepWeakenBound (stepSeq s1 s2) (by decide)

private def emitJoinRightElimSame {N : Nat} {extCNF : CNF N}
    {b0 : DAGResBuilder extCNF} {J : HajosGraph}
    {lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 : Lit N}
    {u₁col v₁col : Fin 3 → Lit N} {colJ : Fin J.numV → Fin 3 → Lit N}
    (js : JoinSetupOut b0 lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 u₁col v₁col)
    (certJ : GuardedColorCert b0 J lAct colJ)
    (uJ vJ u₂J v₂J : Fin J.numV)
    (hadjCross : J.adj vJ v₂J = true)
    (hu1 : ∀ c, colJ uJ c = u₁col c) (hv1 : ∀ c, colJ vJ c = v₁col c) (huEq : u₂J = uJ)
    (c c' : Fin 3) (b1 : DAGResBuilder extCNF)
    (hm1 : ∀ i X, js.out.HasClause i X → b1.HasClause i X) :
    DAGResStepOut b1 4
      [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg,
        (joinSameLit lSame0 lSame1 lSame2 c').neg] :=
  if hEqC : c' = c then by
    subst hEqC
    let sC := emitEdgeSym (certJ.mono (fun i X h => hm1 _ _ (js.mono _ _ h))) vJ v₂J hadjCross c'
    let sSw := swapGuardClause sC.out lAct lER [(colJ vJ c').neg, (colJ v₂J c').neg]
      js.iERAct sC.idx (sC.mono _ _ (hm1 _ _ js.hERAct)) sC.hasC
    have hB : sSw.out.HasClause (js.iC2 c')
        [(joinSameLit lSame0 lSame1 lSame2 c').neg, colJ vJ c'] :=
      hasClause_eq (sSw.mono _ _ (sC.mono _ _ (hm1 _ _ (js.hC2 c')))) (by rw [hv1 c'])
    let sR := dagPushResLit sSw.out (colJ vJ c') (js.iC2 c') sSw.idx
      [(joinSameLit lSame0 lSame1 lSame2 c').neg, colJ vJ c']
      [lER.neg, (colJ vJ c').neg, (colJ v₂J c').neg]
      [lER.neg, (colJ u₂J c').neg, (colJ v₂J c').neg,
        (joinSameLit lSame0 lSame1 lSame2 c').neg]
      hB sSw.hasC mem1 mem1 (sub2 in3 inP) (sub3 in0 inP in2)
    exact dagStepWeakenBound (stepSeq sC (stepSeq sSw sR)) (by decide)
  else
    let sA := emitAmoSym (certJ.mono (fun i X h => hm1 _ _ (js.mono _ _ h))) uJ c c' (Ne.symm hEqC)
    let sSw := swapGuardClause sA.out lAct lER [(colJ uJ c).neg, (colJ uJ c').neg]
      js.iERAct sA.idx (sA.mono _ _ (hm1 _ _ js.hERAct)) sA.hasC
    have hA : sSw.out.HasClause (js.iC1 c')
        [(joinSameLit lSame0 lSame1 lSame2 c').neg, colJ uJ c'] :=
      hasClause_eq (sSw.mono _ _ (sA.mono _ _ (hm1 _ _ (js.hC1 c')))) (by rw [hu1 c'])
    have hcol21 : colJ u₂J c = colJ uJ c := congrArg (fun w => colJ w c) huEq
    let sR := dagPushResLit sSw.out (colJ uJ c') (js.iC1 c') sSw.idx
      [(joinSameLit lSame0 lSame1 lSame2 c').neg, colJ uJ c']
      [lER.neg, (colJ uJ c).neg, (colJ uJ c').neg]
      [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg,
        (joinSameLit lSame0 lSame1 lSame2 c').neg]
      hA sSw.hasC mem1 mem2 (sub2 in3 inP)
      (sub3 in0 (by rw [← hcol21]; exact in1) inP)
    dagStepWeakenBound (stepSeq sA (stepSeq sSw sR)) (by decide)

private def emitJoinRightMissing {N : Nat} {extCNF : CNF N}
    {b0 : DAGResBuilder extCNF} {J : HajosGraph}
    {lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 : Lit N}
    {u₁col v₁col : Fin 3 → Lit N} {colJ : Fin J.numV → Fin 3 → Lit N}
    (js : JoinSetupOut b0 lAct lEL lER lSplit lS01 lSame0 lSame1 lSame2 u₁col v₁col)
    (certJ : GuardedColorCert b0 J lAct colJ)
    (uJ vJ u₂J v₂J : Fin J.numV)
    (hadjCross : J.adj vJ v₂J = true)
    (hu1 : ∀ c, colJ uJ c = u₁col c) (hv1 : ∀ c, colJ vJ c = v₁col c) (huEq : u₂J = uJ)
    (c : Fin 3) (b' : DAGResBuilder extCNF)
    (hm : ∀ i X, js.out.HasClause i X → b'.HasClause i X) :
    DAGResStepOut b' 15 [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg] :=
  let e0 := emitJoinRightElimSame js certJ uJ vJ u₂J v₂J hadjCross hu1 hv1 huEq c (0 : Fin 3) b' hm
  let e1 := emitJoinRightElimSame js certJ uJ vJ u₂J v₂J hadjCross hu1 hv1 huEq c (1 : Fin 3) e0.out
    (fun i X h => e0.mono _ _ (hm _ _ h))
  let e2 := emitJoinRightElimSame js certJ uJ vJ u₂J v₂J hadjCross hu1 hv1 huEq c (2 : Fin 3) e1.out
    (fun i X h => e1.mono _ _ (e0.mono _ _ (hm _ _ h)))
  let q0 := dagPushResLit e2.out lSame0 js.iERSp e0.idx
    [lER.neg, lSame0, lSame1, lSame2] [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg, lSame0.neg]
    [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg, lSame1, lSame2]
    (e2.mono _ _ (e1.mono _ _ (e0.mono _ _ (hm _ _ js.hERSp))))
    (e2.mono _ _ (e1.mono _ _ e0.hasC))
    mem1 mem3 (sub4 in0 inP in3 in4) (sub4 in0 in1 in2 inP)
  let q1 := dagPushResLit q0.out lSame1 q0.idx e1.idx
    [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg, lSame1, lSame2]
    [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg, lSame1.neg]
    [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg, lSame2]
    q0.hasC (q0.mono _ _ (e2.mono _ _ e1.hasC))
    mem3 mem3 (sub5 in0 in1 in2 inP in3) (sub4 in0 in1 in2 inP)
  let q2 := dagPushResLit q1.out lSame2 q1.idx e2.idx
    [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg, lSame2]
    [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg, lSame2.neg]
    [lER.neg, (colJ u₂J c).neg, (colJ v₂J c).neg]
    q1.hasC (q1.mono _ _ (q0.mono _ _ e2.hasC))
    mem3 mem3 (sub4 in0 in1 in2 inP) (sub4 in0 in1 in2 inP)
  dagStepWeakenBound (stepSeq e0 (stepSeq e1 (stepSeq e2 (stepSeq q0 (stepSeq q1 q2))))) (by decide)

private def emitJoinSideCert {N : Nat} {extCNF : CNF N}
    {b0 b : DAGResBuilder extCNF} {GJ G : HajosGraph}
    {lAct lSide : Lit N} {colJ : Fin GJ.numV → Fin 3 → Lit N}
    (certJ : GuardedColorCert b0 GJ lAct colJ)
    (hm0 : ∀ i X, b0.HasClause i X → b.HasClause i X)
    (iSideAct : Nat) (hSideAct : b.HasClause iSideAct [lSide.neg, lAct])
    (toJ : Fin G.numV → Fin GJ.numV)
    (uS vS : Fin G.numV)
    (hadj : ∀ x y : Fin G.numV, G.adj x y = true → ¬(x = uS ∧ y = vS) → ¬(x = vS ∧ y = uS) →
      GJ.adj (toJ x) (toJ y) = true)
    (emitMissing : (c : Fin 3) → (b' : DAGResBuilder extCNF) →
      (∀ i X, b.HasClause i X → b'.HasClause i X) →
      DAGResStepOut b' 15 [lSide.neg, (colJ (toJ uS) c).neg, (colJ (toJ vS) c).neg]) :
    GuardedCertOut b (G.numV * 16 + 3 * (G.numV * 16) + 3 * (G.numV * G.numV * 16))
      G lSide (fun x c => colJ (toJ x) c) :=
  buildGuardedColorCert b G lSide (fun x c => colJ (toJ x) c) 16 16 16
    (fun v b' hm =>
      let p := certJ.alo (toJ v)
      dagStepWeakenBound (swapGuardClause b' lAct lSide _ iSideAct p.1
        (hm _ _ hSideAct) (hm _ _ (hm0 _ _ p.2))) (by decide))
    (fun v c₁ c₂ hlt b' hm =>
      let p := certJ.amo (toJ v) c₁ c₂ hlt
      dagStepWeakenBound (swapGuardClause b' lAct lSide _ iSideAct p.1
        (hm _ _ hSideAct) (hm _ _ (hm0 _ _ p.2))) (by decide))
    (fun x y _ hxy c b' hm =>
      if h1 : x = uS ∧ y = vS then by
        rw [h1.1, h1.2]
        exact dagStepWeakenBound (emitMissing c b' hm) (by decide)
      else if h2 : x = vS ∧ y = uS then by
        rw [h2.1, h2.2]
        let s := emitMissing c b' hm
        let sw := dagPushWeaken s.out s.idx
          [lSide.neg, (colJ (toJ uS) c).neg, (colJ (toJ vS) c).neg]
          [lSide.neg, (colJ (toJ vS) c).neg, (colJ (toJ uS) c).neg] s.hasC mem_swap3_23
        exact dagStepWeakenBound (stepSeq s sw) (by decide)
      else
        let p := emitEdgeSym (certJ.mono (fun i X h => hm _ _ (hm0 _ _ h)))
          (toJ x) (toJ y) (hadj x y hxy h1 h2) c
        let sw := swapGuardClause p.out lAct lSide _ iSideAct p.idx
          (p.mono _ _ (hm _ _ hSideAct)) p.hasC
        dagStepWeakenBound (stepSeq p sw) (by decide))

/-- Emit the complete guarded-coloring transfer for `hajosJoin G₁ G₂ u₁ v₁ u₂ v₂` in
`O(G₁.numV^2 + G₂.numV^2)` resolution steps. -/
def emitJoinReplay {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length)
    (G₁ G₂ : HajosGraph) (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
    (act : RawWire) (colJ : Fin (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂).numV → Fin 3 → RawWire)
    (jr : JoinGateRec) (hjr : JoinRecValid n raw jr)
    (hact : jr.act = act)
    (h2pos : 0 < G₂.numV)
    (ha0 : jr.a0 = colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨0, by omega⟩)
    (ha1 : jr.a1 = colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨1, by omega⟩)
    (ha2 : jr.a2 = colJ (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨2, by omega⟩)
    (hb0 : jr.b0 = colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨0, by omega⟩)
    (hb1 : jr.b1 = colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨1, by omega⟩)
    (hb2 : jr.b2 = colJ (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨2, by omega⟩)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    (certJ : GuardedColorCert b (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂)
      (rawWireToLit hN act) (fun w c => rawWireToLit hN (colJ w c))) :
    JoinReplayOut b G₁ G₂ (rawWireToLit hN act) (rawWireToLit hN jr.wEL) (rawWireToLit hN jr.wER)
      (fun x c => rawWireToLit hN (colJ (joinIn1 G₁.numV G₂.numV h2pos x) c))
      (fun y c => rawWireToLit hN (colJ (joinIn2 G₁.numV G₂.numV u₁ u₂ y) c)) :=
  let J := hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂
  let colJL : Fin J.numV → Fin 3 → Lit (n + raw.length) := fun w c => rawWireToLit hN (colJ w c)
  let js := emitJoinSetup hN G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂ act colJ jr hjr hact h2pos ha0 ha1 ha2 hb0 hb1 hb2 b
  let toJ1 : Fin G₁.numV → Fin J.numV := joinIn1 G₁.numV G₂.numV h2pos
  let toJ2 : Fin G₂.numV → Fin J.numV := joinIn2 G₁.numV G₂.numV u₁ u₂
  have huEq : toJ2 u₂ = toJ1 u₁ := Fin.ext (by simp only [toJ1, toJ2, joinIn1, joinIn2, ↓reduceDIte])
  let cG1 := emitJoinSideCert certJ js.mono js.iELAct js.hELAct toJ1 u₁ v₁
    (fun x y => hajosJoin_adj_in1 he₁ he₂ x y)
    (fun c b' hm => dagStepWeakenBound (emitJoinLeftMissing js c b' hm) (by decide))
  let cG2 := emitJoinSideCert certJ (fun i X h => cG1.mono _ _ (js.mono _ _ h))
    js.iERAct (cG1.mono _ _ js.hERAct) toJ2 u₂ v₂
    (fun x y => hajosJoin_adj_in2 he₁ he₂ x y)
    (fun c b' hm => emitJoinRightMissing js certJ (toJ1 u₁) (toJ1 v₁) (toJ2 u₂) (toJ2 v₂)
      (hajosJoin_adj_cross he₁ he₂) (fun _ => rfl) (fun _ => rfl) huEq c b'
      (fun i X h => hm _ _ (cG1.mono _ _ h)))
  { out := cG2.out
    up := by
      have h0 := js.up; have h1 := cG1.up; have h2 := cG2.up
      have hm1 := cert_bound_mul_16 G₁.numV
      have hm2 := cert_bound_mul_16 G₂.numV
      omega
    cert₁ := cG1.cert.mono cG2.mono
    cert₂ := cG2.cert
    iBack := js.iBack
    hBack := cG2.mono _ _ (cG1.mono _ _ js.hBack)
    mono := fun i X h => cG2.mono _ _ (cG1.mono _ _ (js.mono _ _ h)) }

/-- Record of merging two candidate guarded colorings `(e1, col1)` and `(e2, col2)` for a graph `G`
into `(eOut = e1 ∨ e2, colOut = e1 ? col1 : col2)`. -/
structure MergeRec (G : HajosGraph) where
  e1 : RawWire
  e2 : RawWire
  orIdx : Nat
  eOut : RawWire
  col1 : Fin G.numV → Fin 3 → RawWire
  col2 : Fin G.numV → Fin 3 → RawWire
  muxes : Fin G.numV → Fin 3 → MuxGateRec

/-- Validity of a `MergeRec G` inside `raw`. -/
def MergeRecValid (n : Nat) (raw : List RawGate) {G : HajosGraph} (mr : MergeRec G) : Prop :=
  IsOrGateAt n raw mr.orIdx mr.e1 mr.e2 mr.eOut ∧
  ∀ v c, MuxRecValid n raw (mr.muxes v c) ∧
    (mr.muxes v c).sel = mr.e1 ∧
    (mr.muxes v c).wA = mr.col1 v c ∧
    (mr.muxes v c).wB = mr.col2 v c

private theorem mergeRecValid_extends {n : Nat} {r1 r2 : List RawGate} (hext : ExtendsRaw r1 r2)
    {G : HajosGraph} {mr : MergeRec G} (hm : MergeRecValid n r1 mr) : MergeRecValid n r2 mr :=
  ⟨⟨extendsRaw_getElem? hext hm.1.1, hm.1.2⟩,
   fun v c => ⟨muxRecValid_extends hext (hm.2 v c).1, (hm.2 v c).2⟩⟩

/-- Prefix state of allocating the `3` MUX gates per vertex for `0 .. t - 1` inside `allocMerge`. -/
private structure AllocMergePrefix (n : Nat) (gb0 : GateBuf n) (G : HajosGraph)
    (e1 : RawWire) (col1 col2 : Fin G.numV → Fin 3 → RawWire) (t : Nat) where
  buf : GateBuf n
  ext : ExtendsRaw gb0.raw buf.raw
  len : buf.raw.length = gb0.raw.length + 9 * t
  muxes : (v : Fin G.numV) → v.val < t → Fin 3 → MuxGateRec
  valid : ∀ v (hv : v.val < t) c,
    MuxRecValid n buf.raw (muxes v hv c) ∧
    (muxes v hv c).sel = e1 ∧
    (muxes v hv c).wA = col1 v c ∧
    (muxes v hv c).wB = col2 v c ∧
    (muxes v hv c).out.1 < n + buf.raw.length

/-- Single non-recursive vertex step extending `AllocMergePrefix` from `t` to `t + 1` (`9` gates). -/
private def allocMergeStep {n : Nat} {gb0 : GateBuf n} {G : HajosGraph}
    {e1 : RawWire} (he1 : e1.1 < n + gb0.raw.length)
    {col1 col2 : Fin G.numV → Fin 3 → RawWire}
    (hcol1 : ∀ v c, (col1 v c).1 < n + gb0.raw.length)
    (hcol2 : ∀ v c, (col2 v c).1 < n + gb0.raw.length)
    {t : Nat} (ht : t < G.numV)
    (prev : AllocMergePrefix n gb0 G e1 col1 col2 t) :
    AllocMergePrefix n gb0 G e1 col1 col2 (t + 1) := by
  let vCur : Fin G.numV := ⟨t, ht⟩
  have hle : gb0.raw.length ≤ prev.buf.raw.length := extendsRaw_length_le prev.ext
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let m0 := prev.buf.allocMux e1 (col1 vCur c0) (col2 vCur c0)
    (by omega) (by have := hcol1 vCur c0; omega) (by have := hcol2 vCur c0; omega)
  let m1 := m0.buf.allocMux e1 (col1 vCur c1) (col2 vCur c1)
    (by have := m0.len; omega) (by have := hcol1 vCur c1; have := m0.len; omega)
    (by have := hcol2 vCur c1; have := m0.len; omega)
  let m2 := m1.buf.allocMux e1 (col1 vCur c2) (col2 vCur c2)
    (by have := m0.len; have := m1.len; omega)
    (by have := hcol1 vCur c2; have := m0.len; have := m1.len; omega)
    (by have := hcol2 vCur c2; have := m0.len; have := m1.len; omega)
  have he12 : ExtendsRaw m0.buf.raw m2.buf.raw := extendsRaw_trans m1.ext m2.ext
  have he02 : ExtendsRaw prev.buf.raw m2.buf.raw := extendsRaw_trans m0.ext he12
  exact
    { buf := m2.buf
      ext := extendsRaw_trans prev.ext he02
      len := by
        have hlen := prev.len; have hl0 := m0.len; have hl1 := m1.len; have hl2 := m2.len
        omega
      muxes := fun v hv c =>
        if hlt : v.val < t then prev.muxes v hlt c
        else match c.val with | 0 => m0.mux | 1 => m1.mux | _ => m2.mux
      valid := fun v hv c => by
        by_cases hlt : v.val < t
        · simp only [hlt, ↓reduceDIte]
          have hp := prev.valid v hlt c
          have hle02 := extendsRaw_length_le he02
          exact ⟨muxRecValid_extends he02 hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by omega⟩
        · simp only [hlt, ↓reduceDIte]
          have heq : v = vCur := Fin.ext (by dsimp only [vCur]; omega)
          subst heq
          rcases c with ⟨cv, hcv⟩
          match cv with
          | 0 =>
              have hle12 := extendsRaw_length_le he12
              exact ⟨muxRecValid_extends he12 m0.valid, m0.hsel, m0.hwA, m0.hwB,
                Nat.lt_of_lt_of_le m0.outLt (Nat.add_le_add_left hle12 n)⟩
          | 1 =>
              have hle2 := extendsRaw_length_le m2.ext
              exact ⟨muxRecValid_extends m2.ext m1.valid, m1.hsel, m1.hwA, m1.hwB,
                Nat.lt_of_lt_of_le m1.outLt (Nat.add_le_add_left hle2 n)⟩
          | 2 =>
              exact ⟨m2.valid, m2.hsel, m2.hwA, m2.hwB, m2.outLt⟩ }

private def allocMergeLoop {n : Nat} (gb0 : GateBuf n) (G : HajosGraph)
    (e1 : RawWire) (he1 : e1.1 < n + gb0.raw.length)
    (col1 col2 : Fin G.numV → Fin 3 → RawWire)
    (hcol1 : ∀ v c, (col1 v c).1 < n + gb0.raw.length)
    (hcol2 : ∀ v c, (col2 v c).1 < n + gb0.raw.length) :
    (t : Nat) → (ht : t ≤ G.numV) → AllocMergePrefix n gb0 G e1 col1 col2 t
  | 0, _ =>
      { buf := gb0
        ext := extendsRaw_refl _
        len := by simp
        muxes := fun _ hv _ => False.elim (Nat.not_lt_zero _ hv)
        valid := fun _ hv => False.elim (Nat.not_lt_zero _ hv) }
  | t + 1, ht =>
      allocMergeStep he1 hcol1 hcol2 ht
        (allocMergeLoop gb0 G e1 he1 col1 col2 hcol1 hcol2 t (Nat.le_of_succ_le ht))

/-- Output of `GateBuf.allocMerge`. -/
structure AllocMergeOut {n : Nat} (gb : GateBuf n) (G : HajosGraph)
    (e1 e2 : RawWire) (col1 col2 : Fin G.numV → Fin 3 → RawWire) where
  buf : GateBuf n
  mr : MergeRec G
  ext : ExtendsRaw gb.raw buf.raw
  len : buf.raw.length = gb.raw.length + 1 + 9 * G.numV
  valid : MergeRecValid n buf.raw mr
  he1 : mr.e1 = e1
  he2 : mr.e2 = e2
  hcol1 : mr.col1 = col1
  hcol2 : mr.col2 = col2
  heOutLt : mr.eOut.1 < n + buf.raw.length
  hmuxLt : ∀ v c, (mr.muxes v c).out.1 < n + buf.raw.length

/-- Allocate a full `MergeRec G` (`1 + 9 * G.numV` Tseitin gates) into `gb`. -/
def GateBuf.allocMerge {n : Nat} (gb : GateBuf n) (G : HajosGraph)
    (e1 e2 : RawWire) (he1 : e1.1 < n + gb.raw.length) (he2 : e2.1 < n + gb.raw.length)
    (col1 col2 : Fin G.numV → Fin 3 → RawWire)
    (hcol1 : ∀ v c, (col1 v c).1 < n + gb.raw.length)
    (hcol2 : ∀ v c, (col2 v c).1 < n + gb.raw.length) :
    AllocMergeOut gb G e1 e2 col1 col2 :=
  let rOr := gb.allocOr e1 e2 he1 he2
  have hlen0 : rOr.1.raw.length = gb.raw.length + 1 := allocOr_raw_length gb e1 e2 he1 he2
  have hext0 : ExtendsRaw gb.raw rOr.1.raw := allocOr_ext gb e1 e2 he1 he2
  have hvOr := allocOr_valid gb e1 e2 he1 he2
  let loop := allocMergeLoop rOr.1 G e1 (by rw [hlen0]; omega) col1 col2
    (fun v c => by have := hcol1 v c; rw [hlen0]; omega)
    (fun v c => by have := hcol2 v c; rw [hlen0]; omega)
    G.numV (Nat.le_refl _)
  { buf := loop.buf
    mr :=
      { e1 := e1, e2 := e2
        orIdx := rOr.2.2, eOut := rOr.2.1
        col1 := col1, col2 := col2
        muxes := fun v c => loop.muxes v v.isLt c }
    ext := extendsRaw_trans hext0 loop.ext
    len := by rw [loop.len, hlen0]
    valid :=
      ⟨⟨extendsRaw_getElem? loop.ext hvOr.1, hvOr.2⟩,
       fun v c =>
         let hv := loop.valid v v.isLt c
         ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩⟩
    he1 := rfl, he2 := rfl, hcol1 := rfl, hcol2 := rfl
    heOutLt := by
      have hw := allocOr_wire_fst gb e1 e2 he1 he2
      have hle := extendsRaw_length_le loop.ext
      dsimp only [rOr] at hw hlen0 hle ⊢; omega
    hmuxLt := fun v c => (loop.valid v v.isLt c).2.2.2.2 }

/-- Table of derived 4-clause MUX bundles over all `(v, c) : Fin G.numV × Fin 3`. -/
private structure MuxTableOut {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (G : HajosGraph) (lSel : Lit N)
    (col1 col2 colOut : Fin G.numV → Fin 3 → Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + 45 * G.numV
  iPosFwd : Fin G.numV → Fin 3 → Nat
  iPosBwd : Fin G.numV → Fin 3 → Nat
  iNegFwd : Fin G.numV → Fin 3 → Nat
  iNegBwd : Fin G.numV → Fin 3 → Nat
  hPosFwd : ∀ v c, out.HasClause (iPosFwd v c) [lSel.neg, (colOut v c).neg, col1 v c]
  hPosBwd : ∀ v c, out.HasClause (iPosBwd v c) [lSel.neg, (col1 v c).neg, colOut v c]
  hNegFwd : ∀ v c, out.HasClause (iNegFwd v c) [lSel, (colOut v c).neg, col2 v c]
  hNegBwd : ∀ v c, out.HasClause (iNegBwd v c) [lSel, (col2 v c).neg, colOut v c]
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private structure MuxTablePrefix {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (G : HajosGraph) (lSel : Lit N)
    (col1 col2 colOut : Fin G.numV → Fin 3 → Lit N) (t : Nat) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + 45 * t
  iPosFwd : (v : Fin G.numV) → v.val < t → Fin 3 → Nat
  iPosBwd : (v : Fin G.numV) → v.val < t → Fin 3 → Nat
  iNegFwd : (v : Fin G.numV) → v.val < t → Fin 3 → Nat
  iNegBwd : (v : Fin G.numV) → v.val < t → Fin 3 → Nat
  hPosFwd : ∀ v (hv : v.val < t) c, out.HasClause (iPosFwd v hv c) [lSel.neg, (colOut v c).neg, col1 v c]
  hPosBwd : ∀ v (hv : v.val < t) c, out.HasClause (iPosBwd v hv c) [lSel.neg, (col1 v c).neg, colOut v c]
  hNegFwd : ∀ v (hv : v.val < t) c, out.HasClause (iNegFwd v hv c) [lSel, (colOut v c).neg, col2 v c]
  hNegBwd : ∀ v (hv : v.val < t) c, out.HasClause (iNegBwd v hv c) [lSel, (col2 v c).neg, colOut v c]
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

private theorem muxTableClause {N : Nat} {extCNF : CNF N} {b' : DAGResBuilder extCNF}
    {t nv : Nat} (ht : t < nv)
    (iPrev : (v : Fin nv) → v.val < t → Fin 3 → Nat) (i0 i1 i2 : Nat)
    (P : Fin nv → Fin 3 → Clause N)
    (hPrev : ∀ v (hv : v.val < t) c, b'.HasClause (iPrev v hv c) (P v c))
    (h0 : b'.HasClause i0 (P ⟨t, ht⟩ ⟨0, by omega⟩))
    (h1 : b'.HasClause i1 (P ⟨t, ht⟩ ⟨1, by omega⟩))
    (h2 : b'.HasClause i2 (P ⟨t, ht⟩ ⟨2, by omega⟩))
    (v : Fin nv) (hv : v.val < t + 1) (c : Fin 3) :
    b'.HasClause
      (if hlt : v.val < t then iPrev v hlt c
       else match c.val with | 0 => i0 | 1 => i1 | _ => i2)
      (P v c) := by
  by_cases hlt : v.val < t
  · simp only [hlt, ↓reduceDIte]; exact hPrev v hlt c
  · simp only [hlt, ↓reduceDIte]
    have heq : v = ⟨t, ht⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hv) (Nat.not_lt.mp hlt))
    subst heq; rcases c with ⟨cv, hcv⟩
    match cv with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2

private def emitMuxTableStep {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {G : HajosGraph} (mr : MergeRec G) (hmr : MergeRecValid n raw mr)
    {b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))}
    {t : Nat} (ht : t < G.numV)
    (prev : MuxTablePrefix b G (rawWireToLit hN mr.e1)
      (fun v c => rawWireToLit hN (mr.col1 v c))
      (fun v c => rawWireToLit hN (mr.col2 v c))
      (fun v c => rawWireToLit hN (mr.muxes v c).out) t) :
    MuxTablePrefix b G (rawWireToLit hN mr.e1)
      (fun v c => rawWireToLit hN (mr.col1 v c))
      (fun v c => rawWireToLit hN (mr.col2 v c))
      (fun v c => rawWireToLit hN (mr.muxes v c).out) (t + 1) := by
  let vCur : Fin G.numV := ⟨t, ht⟩
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let m0 := emitMuxClauses hN (mr.muxes vCur c0) (hmr.2 vCur c0).1 prev.out
  let m1 := emitMuxClauses hN (mr.muxes vCur c1) (hmr.2 vCur c1).1 m0.out
  let m2 := emitMuxClauses hN (mr.muxes vCur c2) (hmr.2 vCur c2).1 m1.out
  have hm02 : ∀ i X, prev.out.HasClause i X → m2.out.HasClause i X :=
    fun i X h => m2.mono _ _ (m1.mono _ _ (m0.mono _ _ h))
  exact
    { out := m2.out
      up := by have h0 := prev.up; have h1 := m0.up; have h2 := m1.up; have h3 := m2.up; omega
      iPosFwd := fun v hv c => if hlt : v.val < t then prev.iPosFwd v hlt c else
        match c.val with | 0 => m0.iPosFwd | 1 => m1.iPosFwd | _ => m2.iPosFwd
      iPosBwd := fun v hv c => if hlt : v.val < t then prev.iPosBwd v hlt c else
        match c.val with | 0 => m0.iPosBwd | 1 => m1.iPosBwd | _ => m2.iPosBwd
      iNegFwd := fun v hv c => if hlt : v.val < t then prev.iNegFwd v hlt c else
        match c.val with | 0 => m0.iNegFwd | 1 => m1.iNegFwd | _ => m2.iNegFwd
      iNegBwd := fun v hv c => if hlt : v.val < t then prev.iNegBwd v hlt c else
        match c.val with | 0 => m0.iNegBwd | 1 => m1.iNegBwd | _ => m2.iNegBwd
      hPosFwd := muxTableClause ht prev.iPosFwd m0.iPosFwd m1.iPosFwd m2.iPosFwd _
        (fun v hlt c => hm02 _ _ (prev.hPosFwd v hlt c))
        (hasClause_eq (m2.mono _ _ (m1.mono _ _ m0.hPosFwd))
          (by have hr := (hmr.2 vCur c0).2; simp only [hr.1, hr.2.1, c0, vCur]))
        (hasClause_eq (m2.mono _ _ m1.hPosFwd)
          (by have hr := (hmr.2 vCur c1).2; simp only [hr.1, hr.2.1, c1, vCur]))
        (hasClause_eq m2.hPosFwd
          (by have hr := (hmr.2 vCur c2).2; simp only [hr.1, hr.2.1, c2, vCur]))
      hPosBwd := muxTableClause ht prev.iPosBwd m0.iPosBwd m1.iPosBwd m2.iPosBwd _
        (fun v hlt c => hm02 _ _ (prev.hPosBwd v hlt c))
        (hasClause_eq (m2.mono _ _ (m1.mono _ _ m0.hPosBwd))
          (by have hr := (hmr.2 vCur c0).2; simp only [hr.1, hr.2.1, c0, vCur]))
        (hasClause_eq (m2.mono _ _ m1.hPosBwd)
          (by have hr := (hmr.2 vCur c1).2; simp only [hr.1, hr.2.1, c1, vCur]))
        (hasClause_eq m2.hPosBwd
          (by have hr := (hmr.2 vCur c2).2; simp only [hr.1, hr.2.1, c2, vCur]))
      hNegFwd := muxTableClause ht prev.iNegFwd m0.iNegFwd m1.iNegFwd m2.iNegFwd _
        (fun v hlt c => hm02 _ _ (prev.hNegFwd v hlt c))
        (hasClause_eq (m2.mono _ _ (m1.mono _ _ m0.hNegFwd))
          (by have hr := (hmr.2 vCur c0).2; simp only [hr.1, hr.2.2, c0, vCur]))
        (hasClause_eq (m2.mono _ _ m1.hNegFwd)
          (by have hr := (hmr.2 vCur c1).2; simp only [hr.1, hr.2.2, c1, vCur]))
        (hasClause_eq m2.hNegFwd
          (by have hr := (hmr.2 vCur c2).2; simp only [hr.1, hr.2.2, c2, vCur]))
      hNegBwd := muxTableClause ht prev.iNegBwd m0.iNegBwd m1.iNegBwd m2.iNegBwd _
        (fun v hlt c => hm02 _ _ (prev.hNegBwd v hlt c))
        (hasClause_eq (m2.mono _ _ (m1.mono _ _ m0.hNegBwd))
          (by have hr := (hmr.2 vCur c0).2; simp only [hr.1, hr.2.2, c0, vCur]))
        (hasClause_eq (m2.mono _ _ m1.hNegBwd)
          (by have hr := (hmr.2 vCur c1).2; simp only [hr.1, hr.2.2, c1, vCur]))
        (hasClause_eq m2.hNegBwd
          (by have hr := (hmr.2 vCur c2).2; simp only [hr.1, hr.2.2, c2, vCur]))
      mono := fun i X h => hm02 _ _ (prev.mono _ _ h) }

private def emitMuxTableLoop {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {G : HajosGraph} (mr : MergeRec G) (hmr : MergeRecValid n raw mr)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) :
    (t : Nat) → (ht : t ≤ G.numV) →
    MuxTablePrefix b G (rawWireToLit hN mr.e1)
      (fun v c => rawWireToLit hN (mr.col1 v c))
      (fun v c => rawWireToLit hN (mr.col2 v c))
      (fun v c => rawWireToLit hN (mr.muxes v c).out) t
  | 0, _ =>
      { out := b, up := by simp
        iPosFwd := fun _ hv _ => False.elim (Nat.not_lt_zero _ hv)
        iPosBwd := fun _ hv _ => False.elim (Nat.not_lt_zero _ hv)
        iNegFwd := fun _ hv _ => False.elim (Nat.not_lt_zero _ hv)
        iNegBwd := fun _ hv _ => False.elim (Nat.not_lt_zero _ hv)
        hPosFwd := fun _ hv => False.elim (Nat.not_lt_zero _ hv)
        hPosBwd := fun _ hv => False.elim (Nat.not_lt_zero _ hv)
        hNegFwd := fun _ hv => False.elim (Nat.not_lt_zero _ hv)
        hNegBwd := fun _ hv => False.elim (Nat.not_lt_zero _ hv)
        mono := fun _ _ h => h }
  | t + 1, ht =>
      emitMuxTableStep hN mr hmr ht
        (emitMuxTableLoop hN mr hmr b t (Nat.le_of_succ_le ht))

/-- Helper: merge two guarded binary conflict clauses `[e1.neg, a1.neg, b1.neg]` and
`[e2.neg, a2.neg, b2.neg]` into `[eOut.neg, aOut.neg, bOut.neg]` in `6` resolution steps. -/
private def emitMergeNeg2 {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (lE1 lE2 lOut a1 b1 a2 b2 aOut bOut : Lit N)
    (iOr3 iC1 iC2 iPFa iPFb iNFa iNFb : Nat)
    (hOr3 : b.HasClause iOr3 [lOut.neg, lE1, lE2])
    (hC1 : b.HasClause iC1 [lE1.neg, a1.neg, b1.neg])
    (hC2 : b.HasClause iC2 [lE2.neg, a2.neg, b2.neg])
    (hPFa : b.HasClause iPFa [lE1.neg, aOut.neg, a1])
    (hPFb : b.HasClause iPFb [lE1.neg, bOut.neg, b1])
    (hNFa : b.HasClause iNFa [lE1, aOut.neg, a2])
    (hNFb : b.HasClause iNFb [lE1, bOut.neg, b2]) :
    DAGResStepOut b 6 [lOut.neg, aOut.neg, bOut.neg] :=
  let r1 := dagPushResLit b a1 iPFa iC1
    [lE1.neg, aOut.neg, a1] [lE1.neg, a1.neg, b1.neg] [lE1.neg, aOut.neg, b1.neg]
    hPFa hC1 mem2 mem1 (sub3 in0 in1 inP) (sub3 in0 inP in2)
  let r2 := dagPushResLit r1.out b1 iPFb r1.idx
    [lE1.neg, bOut.neg, b1] [lE1.neg, aOut.neg, b1.neg] [lE1.neg, aOut.neg, bOut.neg]
    (r1.mono _ _ hPFb) r1.hasC mem2 mem2 (sub3 in0 in2 inP) (sub3 in0 in1 inP)
  let r3 := dagPushResLit r2.out lE2 iOr3 iC2
    [lOut.neg, lE1, lE2] [lE2.neg, a2.neg, b2.neg] [lOut.neg, lE1, a2.neg, b2.neg]
    (r2.mono _ _ (r1.mono _ _ hOr3)) (r2.mono _ _ (r1.mono _ _ hC2))
    mem2 mem0 (sub3 in0 in1 inP) (sub3 inP in2 in3)
  let r4 := dagPushResLit r3.out a2 iNFa r3.idx
    [lE1, aOut.neg, a2] [lOut.neg, lE1, a2.neg, b2.neg] [lOut.neg, lE1, aOut.neg, b2.neg]
    (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hNFa))) r3.hasC
    mem2 mem2 (sub3 in1 in2 inP) (sub4 in0 in1 inP in3)
  let r5 := dagPushResLit r4.out b2 iNFb r4.idx
    [lE1, bOut.neg, b2] [lOut.neg, lE1, aOut.neg, b2.neg] [lOut.neg, lE1, aOut.neg, bOut.neg]
    (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hNFb)))) r4.hasC
    mem2 mem3 (sub3 in1 in3 inP) (sub4 in0 in1 in2 inP)
  let r6 := dagPushResLit r5.out lE1 r5.idx r2.idx
    [lOut.neg, lE1, aOut.neg, bOut.neg] [lE1.neg, aOut.neg, bOut.neg] [lOut.neg, aOut.neg, bOut.neg]
    r5.hasC (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ r2.hasC)))
    mem1 mem0 (sub4 in0 inP in1 in2) (sub3 inP in1 in2)
  dagStepWeakenBound
    (stepSeq r1 (stepSeq r2 (stepSeq r3 (stepSeq r4 (stepSeq r5 r6))))) (by decide)

/-- Helper: merge two guarded at-least-one clauses `[e1.neg, a0, a1, a2]` and
`[e2.neg, b0, b1, b2]` into `[eOut.neg, o0, o1, o2]` in `8` resolution steps. -/
private def emitMergeAlo {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (lE1 lE2 lOut a0 a1 a2 b0 b1 b2 o0 o1 o2 : Lit N)
    (iOr3 iC1 iC2 iPB0 iPB1 iPB2 iNB0 iNB1 iNB2 : Nat)
    (hOr3 : b.HasClause iOr3 [lOut.neg, lE1, lE2])
    (hC1 : b.HasClause iC1 [lE1.neg, a0, a1, a2])
    (hC2 : b.HasClause iC2 [lE2.neg, b0, b1, b2])
    (hPB0 : b.HasClause iPB0 [lE1.neg, a0.neg, o0])
    (hPB1 : b.HasClause iPB1 [lE1.neg, a1.neg, o1])
    (hPB2 : b.HasClause iPB2 [lE1.neg, a2.neg, o2])
    (hNB0 : b.HasClause iNB0 [lE1, b0.neg, o0])
    (hNB1 : b.HasClause iNB1 [lE1, b1.neg, o1])
    (hNB2 : b.HasClause iNB2 [lE1, b2.neg, o2]) :
    DAGResStepOut b 8 [lOut.neg, o0, o1, o2] :=
  let r1 := dagPushResLit b a0 iC1 iPB0
    [lE1.neg, a0, a1, a2] [lE1.neg, a0.neg, o0] [lE1.neg, o0, a1, a2]
    hC1 hPB0 mem1 mem1 (sub4 in0 inP in2 in3) (sub3 in0 inP in1)
  let r2 := dagPushResLit r1.out a1 r1.idx iPB1
    [lE1.neg, o0, a1, a2] [lE1.neg, a1.neg, o1] [lE1.neg, o0, o1, a2]
    r1.hasC (r1.mono _ _ hPB1) mem2 mem1 (sub4 in0 in1 inP in3) (sub3 in0 inP in2)
  let r3 := dagPushResLit r2.out a2 r2.idx iPB2
    [lE1.neg, o0, o1, a2] [lE1.neg, a2.neg, o2] [lE1.neg, o0, o1, o2]
    r2.hasC (r2.mono _ _ (r1.mono _ _ hPB2)) mem3 mem1 (sub4 in0 in1 in2 inP) (sub3 in0 inP in3)
  let r4 := dagPushResLit r3.out lE2 iOr3 iC2
    [lOut.neg, lE1, lE2] [lE2.neg, b0, b1, b2] [lOut.neg, lE1, b0, b1, b2]
    (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hOr3))) (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hC2)))
    mem2 mem0 (sub3 in0 in1 inP) (sub4 inP in2 in3 in4)
  let r5 := dagPushResLit r4.out b0 r4.idx iNB0
    [lOut.neg, lE1, b0, b1, b2] [lE1, b0.neg, o0] [lOut.neg, lE1, o0, b1, b2]
    r4.hasC (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hNB0))))
    mem2 mem1 (sub5 in0 in1 inP in3 in4) (sub3 in1 inP in2)
  let r6 := dagPushResLit r5.out b1 r5.idx iNB1
    [lOut.neg, lE1, o0, b1, b2] [lE1, b1.neg, o1] [lOut.neg, lE1, o0, o1, b2]
    r5.hasC (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hNB1)))))
    mem3 mem1 (sub5 in0 in1 in2 inP in4) (sub3 in1 inP in3)
  let r7 := dagPushResLit r6.out b2 r6.idx iNB2
    [lOut.neg, lE1, o0, o1, b2] [lE1, b2.neg, o2] [lOut.neg, lE1, o0, o1, o2]
    r6.hasC (r6.mono _ _ (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hNB2))))))
    mem4 mem1 (sub5 in0 in1 in2 in3 inP) (sub3 in1 inP in4)
  let r8 := dagPushResLit r7.out lE1 r7.idx r3.idx
    [lOut.neg, lE1, o0, o1, o2] [lE1.neg, o0, o1, o2] [lOut.neg, o0, o1, o2]
    r7.hasC (r7.mono _ _ (r6.mono _ _ (r5.mono _ _ (r4.mono _ _ r3.hasC))))
    mem1 mem0 (sub5 in0 inP in1 in2 in3) (sub4 inP in1 in2 in3)
  dagStepWeakenBound
    (stepSeq r1 (stepSeq r2 (stepSeq r3 (stepSeq r4 (stepSeq r5 (stepSeq r6 (stepSeq r7 r8)))))))
    (by decide)

/-- Output of `emitMuxMerge`: merged `GuardedColorCert` for `G` plus backward unwind implications
`[lOut, lE1.neg]` and `[lOut, lE2.neg]`. -/
structure MuxMergeOut {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (G : HajosGraph) (lE1 lE2 lOut : Lit N) (colOut : Fin G.numV → Fin 3 → Lit N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b.steps.length + 71 * G.numV + 18 * G.numV * G.numV + 3
  cert : GuardedColorCert out G lOut colOut
  iImp1 : Nat
  iImp2 : Nat
  hImp1 : out.HasClause iImp1 [lOut, lE1.neg]
  hImp2 : out.HasClause iImp2 [lOut, lE2.neg]
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

/-- Merge two guarded coloring certificates `(e1, col1)` and `(e2, col2)` for the same graph `G`
via a `MergeRec G` in `≤ 71 * G.numV + 18 * G.numV^2 + 3` resolution steps. -/
def emitMuxMerge {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {G : HajosGraph} (mr : MergeRec G) (hmr : MergeRecValid n raw mr)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    (cert1 : GuardedColorCert b G (rawWireToLit hN mr.e1) (fun v c => rawWireToLit hN (mr.col1 v c)))
    (cert2 : GuardedColorCert b G (rawWireToLit hN mr.e2) (fun v c => rawWireToLit hN (mr.col2 v c))) :
    MuxMergeOut b G (rawWireToLit hN mr.e1) (rawWireToLit hN mr.e2) (rawWireToLit hN mr.eOut)
      (fun v c => rawWireToLit hN (mr.muxes v c).out) := by
  let lE1 := rawWireToLit hN mr.e1
  let lE2 := rawWireToLit hN mr.e2
  let lOut := rawWireToLit hN mr.eOut
  let col1 : Fin G.numV → Fin 3 → Lit (n + raw.length) := fun v c => rawWireToLit hN (mr.col1 v c)
  let col2 : Fin G.numV → Fin 3 → Lit (n + raw.length) := fun v c => rawWireToLit hN (mr.col2 v c)
  let colOut : Fin G.numV → Fin 3 → Lit (n + raw.length) := fun v c => rawWireToLit hN (mr.muxes v c).out
  let rOr := emitOrClauses hN hmr.1 b
  let tab := emitMuxTableLoop hN mr hmr rOr.out G.numV (Nat.le_refl _)
  have hm0 : ∀ i X, b.HasClause i X → tab.out.HasClause i X :=
    fun i X h => tab.mono _ _ (rOr.mono _ _ h)
  have hOr3 : tab.out.HasClause rOr.i3 [lOut.neg, lE1, lE2] := tab.mono _ _ rOr.h3
  let c0 : Fin 3 := ⟨0, by omega⟩
  let c1 : Fin 3 := ⟨1, by omega⟩
  let c2 : Fin 3 := ⟨2, by omega⟩
  let built := buildGuardedColorCert tab.out G lOut colOut 8 6 6
    (fun v b' hm =>
      emitMergeAlo b' lE1 lE2 lOut
        (col1 v c0) (col1 v c1) (col1 v c2)
        (col2 v c0) (col2 v c1) (col2 v c2)
        (colOut v c0) (colOut v c1) (colOut v c2)
        rOr.i3 (cert1.alo v).1 (cert2.alo v).1
        (tab.iPosBwd v v.isLt c0) (tab.iPosBwd v v.isLt c1) (tab.iPosBwd v v.isLt c2)
        (tab.iNegBwd v v.isLt c0) (tab.iNegBwd v v.isLt c1) (tab.iNegBwd v v.isLt c2)
        (hm _ _ hOr3) (hm _ _ (hm0 _ _ (cert1.alo v).2)) (hm _ _ (hm0 _ _ (cert2.alo v).2))
        (hm _ _ (tab.hPosBwd v v.isLt c0)) (hm _ _ (tab.hPosBwd v v.isLt c1)) (hm _ _ (tab.hPosBwd v v.isLt c2))
        (hm _ _ (tab.hNegBwd v v.isLt c0)) (hm _ _ (tab.hNegBwd v v.isLt c1)) (hm _ _ (tab.hNegBwd v v.isLt c2)))
    (fun v ca cb hlt b' hm =>
      emitMergeNeg2 b' lE1 lE2 lOut
        (col1 v ca) (col1 v cb) (col2 v ca) (col2 v cb) (colOut v ca) (colOut v cb)
        rOr.i3 (cert1.amo v ca cb hlt).1 (cert2.amo v ca cb hlt).1
        (tab.iPosFwd v v.isLt ca) (tab.iPosFwd v v.isLt cb)
        (tab.iNegFwd v v.isLt ca) (tab.iNegFwd v v.isLt cb)
        (hm _ _ hOr3) (hm _ _ (hm0 _ _ (cert1.amo v ca cb hlt).2))
        (hm _ _ (hm0 _ _ (cert2.amo v ca cb hlt).2))
        (hm _ _ (tab.hPosFwd v v.isLt ca)) (hm _ _ (tab.hPosFwd v v.isLt cb))
        (hm _ _ (tab.hNegFwd v v.isLt ca)) (hm _ _ (tab.hNegFwd v v.isLt cb)))
    (fun u v hlt hadj c b' hm =>
      emitMergeNeg2 b' lE1 lE2 lOut
        (col1 u c) (col1 v c) (col2 u c) (col2 v c) (colOut u c) (colOut v c)
        rOr.i3 (cert1.edge u v hlt hadj c).1 (cert2.edge u v hlt hadj c).1
        (tab.iPosFwd u u.isLt c) (tab.iPosFwd v v.isLt c)
        (tab.iNegFwd u u.isLt c) (tab.iNegFwd v v.isLt c)
        (hm _ _ hOr3) (hm _ _ (hm0 _ _ (cert1.edge u v hlt hadj c).2))
        (hm _ _ (hm0 _ _ (cert2.edge u v hlt hadj c).2))
        (hm _ _ (tab.hPosFwd u u.isLt c)) (hm _ _ (tab.hPosFwd v v.isLt c))
        (hm _ _ (tab.hNegFwd u u.isLt c)) (hm _ _ (tab.hNegFwd v v.isLt c)))
  exact
    { out := built.out
      up := by
        have h1 := rOr.up; have h2 := tab.up; have h3 := built.up
        have hmul : 3 * (G.numV * G.numV * 6) = 18 * G.numV * G.numV := by
          rw [Nat.mul_comm (G.numV * G.numV) 6, ← Nat.mul_assoc 3 6, Nat.mul_assoc 18 G.numV G.numV]
        omega
      cert := built.cert
      iImp1 := rOr.i1
      iImp2 := rOr.i2
      hImp1 := built.mono _ _ (tab.mono _ _ rOr.h1)
      hImp2 := built.mono _ _ (tab.mono _ _ rOr.h2)
      mono := fun i X h => built.mono _ _ (hm0 _ _ h) }

/-! ## Section 2: Pass 1 — Top-Down DAG Gate Allocation -/

/-- Totalized graph lookup `gs[i]?` (defaulting to `k4Graph` out of bounds). -/
def graphAt (gs : List HajosGraph) (i : Nat) : HajosGraph :=
  gs[i]?.getD k4Graph

private theorem graphAt_eq_of_getElem? {gs : List HajosGraph} {i : Nat} {G : HajosGraph}
    (h : gs[i]? = some G) : graphAt gs i = G := by
  dsimp only [graphAt]; rw [h]; rfl

private theorem graphAt_append_left {gs : List HajosGraph} {G : HajosGraph} {i : Nat}
    (h : i < gs.length) : graphAt (gs ++ [G]) i = graphAt gs i := by
  dsimp only [graphAt]; rw [List.getElem?_append_left h]

private theorem graphAt_append_last (gs : List HajosGraph) (G : HajosGraph) :
    graphAt (gs ++ [G]) gs.length = G := by
  dsimp only [graphAt]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- Activation and `3`-coloring Tseitin wires assigned to one reached DAG line `G`. -/
structure LineWireSlot (G : HajosGraph) where
  act : RawWire
  col : Fin G.numV → Fin 3 → RawWire

/-- Transport a `LineWireSlot` across a graph equality. -/
def LineWireSlot.cast {G₁ G₂ : HajosGraph} (h : G₁ = G₂) (s : LineWireSlot G₁) :
    LineWireSlot G₂ :=
  h ▸ s

/-- Every wire inside `s` lies strictly below `bound`. -/
def LineWireSlot.InBounds {G : HajosGraph} (bound : Nat) (s : LineWireSlot G) : Prop :=
  s.act.1 < bound ∧ ∀ v c, (s.col v c).1 < bound

private theorem lineWireSlot_cast_inBounds {G₁ G₂ : HajosGraph} (h : G₁ = G₂)
    {bound : Nat} {s : LineWireSlot G₁} (hb : s.InBounds bound) :
    (s.cast h).InBounds bound := by
  subst h; exact hb

private theorem lineWireSlot_inBounds_mono {G : HajosGraph} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂)
    {s : LineWireSlot G} (hb : s.InBounds b₁) : s.InBounds b₂ :=
  ⟨Nat.lt_of_lt_of_le hb.1 hle, fun v c => Nat.lt_of_lt_of_le (hb.2 v c) hle⟩

/-- Pull back a `LineWireSlot G₂` along a map `f : Fin G₁.numV → Fin G₂.numV`. -/
def LineWireSlot.pullback {G₁ G₂ : HajosGraph} (f : Fin G₁.numV → Fin G₂.numV)
    (s : LineWireSlot G₂) : LineWireSlot G₁ :=
  ⟨s.act, fun v c => s.col (f v) c⟩

private theorem lineWireSlot_pullback_inBounds {G₁ G₂ : HajosGraph}
    (f : Fin G₁.numV → Fin G₂.numV) {bound : Nat} {s : LineWireSlot G₂} (hb : s.InBounds bound) :
    (s.pullback f).InBounds bound :=
  ⟨hb.1, fun v c => hb.2 (f v) c⟩

/-- Per-line optional active slot environment across a Hajós DAG prefix `gs`. -/
abbrev SlotEnv (gs : List HajosGraph) := (i : Nat) → Option (LineWireSlot (graphAt gs i))

/-- All active slots in `env` at valid indices `< gs.length` have wires `< bound`. -/
def SlotEnv.InBounds {gs : List HajosGraph} (bound : Nat) (env : SlotEnv gs) : Prop :=
  ∀ i, i < gs.length → ∀ s, env i = some s → s.InBounds bound

private theorem slotEnv_inBounds_mono {gs : List HajosGraph} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂)
    {env : SlotEnv gs} (hb : env.InBounds b₁) : env.InBounds b₂ :=
  fun i hi s hs => lineWireSlot_inBounds_mono hle (hb i hi s hs)

/-- Restrict a `SlotEnv (prev ++ [G])` to the prefix `prev`. -/
def SlotEnv.restrict {prev : List HajosGraph} {G : HajosGraph}
    (env : SlotEnv (prev ++ [G])) : SlotEnv prev :=
  fun i => if h : i < prev.length then (env i).map (LineWireSlot.cast (graphAt_append_left h)) else none

private theorem slotEnv_restrict_inBounds {prev : List HajosGraph} {G : HajosGraph}
    {bound : Nat} {env : SlotEnv (prev ++ [G])} (hb : env.InBounds bound) :
    env.restrict.InBounds bound := by
  intro i hi s hs
  dsimp only [SlotEnv.restrict] at hs
  simp only [hi, ↓reduceDIte] at hs
  cases he : env i with
  | none => rw [he] at hs; cases hs
  | some s0 =>
      rw [he] at hs; simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      exact lineWireSlot_cast_inBounds _ (hb i (by rw [List.length_append, List.length_singleton]; omega) s0 he)

/-- Whether inserting a candidate coloring into a parent DAG line was its first arrival or
triggered a MUX merge. -/
inductive MergeChoice (H : HajosGraph) where
  | first
  | merged (mr : MergeRec H)

/-- Deterministic update of `env` at index `j` (`prev[j]? = some H`) by `cand` and `ch`. -/
def applyInsertEnv {prev : List HajosGraph} (env : SlotEnv prev) (j : Nat) {H : HajosGraph}
    (hj : prev[j]? = some H) (cand : LineWireSlot H) (ch : MergeChoice H) : SlotEnv prev :=
  fun i =>
    if hi : i = j then
      let sNew : LineWireSlot H := match ch with
        | .first => cand
        | .merged mr => ⟨mr.eOut, fun v c => (mr.muxes v c).out⟩
      some (sNew.cast (by rw [hi, graphAt_eq_of_getElem? hj]))
    else env i

/-- Validity invariant linking `env`, `cand`, `ch`, and `applyInsertEnv env j hj cand ch` inside `raw`. -/
def InsertChoiceValid {prev : List HajosGraph} (n : Nat) (raw : List RawGate)
    (env : SlotEnv prev) (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H)
    (cand : LineWireSlot H) (ch : MergeChoice H) : Prop :=
  match ch with
  | .first => env j = none
  | .merged mr =>
      MergeRecValid n raw mr ∧
      ∃ sOld : LineWireSlot H,
        env j = some (sOld.cast (graphAt_eq_of_getElem? hj).symm) ∧
        mr.e1 = sOld.act ∧ mr.col1 = sOld.col ∧
        mr.e2 = cand.act ∧ mr.col2 = cand.col

private theorem insertChoiceValid_extends {prev : List HajosGraph} {n : Nat} {r1 r2 : List RawGate}
    (hext : ExtendsRaw r1 r2) {env : SlotEnv prev} {j : Nat} {H : HajosGraph}
    {hj : prev[j]? = some H} {cand : LineWireSlot H} {ch : MergeChoice H}
    (hv : InsertChoiceValid n r1 env j hj cand ch) :
    InsertChoiceValid n r2 env j hj cand ch := by
  cases ch with
  | first => exact hv
  | merged mr => exact ⟨mergeRecValid_extends hext hv.1, hv.2⟩

/-- Output of inserting one candidate slot into parent index `j` during Pass 1. -/
private structure AllocInsertOut {n : Nat} {prev : List HajosGraph} (gb : GateBuf n)
    (env : SlotEnv prev) (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H)
    (cand : LineWireSlot H) where
  buf : GateBuf n
  ch : MergeChoice H
  ext : ExtendsRaw gb.raw buf.raw
  lenLe : buf.raw.length ≤ gb.raw.length + 1 + 9 * H.numV
  valid : InsertChoiceValid n buf.raw env j hj cand ch
  inBounds : (applyInsertEnv env j hj cand ch).InBounds (n + buf.raw.length)

private def allocInsertSlot {n : Nat} {prev : List HajosGraph} (gb : GateBuf n)
    (env : SlotEnv prev) (henv : env.InBounds (n + gb.raw.length))
    (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H)
    (cand : LineWireSlot H) (hcand : cand.InBounds (n + gb.raw.length)) :
    AllocInsertOut gb env j hj cand := by
  have hjLt : j < prev.length := (List.getElem?_eq_some_iff.mp hj).1
  have hgj : graphAt prev j = H := graphAt_eq_of_getElem? hj
  cases hcur : env j with
  | none =>
      exact
        { buf := gb, ch := .first, ext := extendsRaw_refl _, lenLe := by omega
          valid := hcur
          inBounds := fun i hi s hs => by
            dsimp only [applyInsertEnv] at hs
            by_cases hij : i = j
            · simp only [hij, ↓reduceDIte, Option.some.injEq] at hs
              subst hs
              exact lineWireSlot_cast_inBounds _ hcand
            · simp only [hij, ↓reduceDIte] at hs
              exact henv i hi s hs }
  | some sOldRaw =>
      let sOld : LineWireSlot H := sOldRaw.cast hgj
      have hsOldB : sOld.InBounds (n + gb.raw.length) :=
        lineWireSlot_cast_inBounds hgj (henv j hjLt sOldRaw hcur)
      have hsOldBack : sOld.cast hgj.symm = sOldRaw := by
        dsimp only [sOld, LineWireSlot.cast]; cases hgj; rfl
      let am := gb.allocMerge H sOld.act cand.act hsOldB.1 hcand.1 sOld.col cand.col hsOldB.2 hcand.2
      exact
        { buf := am.buf, ch := .merged am.mr, ext := am.ext, lenLe := by rw [am.len]
          valid := ⟨am.valid, sOld, by rw [hsOldBack]; exact hcur, am.he1, am.hcol1, am.he2, am.hcol2⟩
          inBounds := fun i hi s hs => by
            dsimp only [applyInsertEnv] at hs
            by_cases hij : i = j
            · simp only [hij, ↓reduceDIte, Option.some.injEq] at hs
              subst hs
              exact lineWireSlot_cast_inBounds _ ⟨am.heOutLt, am.hmuxLt⟩
            · simp only [hij, ↓reduceDIte] at hs
              have hle := extendsRaw_length_le am.ext
              exact lineWireSlot_inBounds_mono (by omega) (henv i hi s hs) }

/-- Per-step Pass-1 gate allocation record mirroring a `HajosDAGRule`. -/
inductive StepPlan {prev : List HajosGraph} : {G : HajosGraph} → HajosDAGRule prev G → Type where
  | unused {G : HajosGraph} (step : HajosDAGRule prev G) : StepPlan step
  | k4 : StepPlan .k4
  | addVertex (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H) (ch : MergeChoice H) :
      StepPlan (.addVertex j hj)
  | addEdge (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H) (u v : Fin H.numV) (huv : u ≠ v)
      (ch : MergeChoice H) : StepPlan (.addEdge j hj u v huv)
  | contract (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H) (u v : Fin H.numV)
      (huv : u ≠ v) (hnon : H.adj u v = false) (ch : MergeChoice H) :
      StepPlan (.contract j hj u v huv hnon)
  | hajosJoin (j₁ j₂ : Nat) {G₁ G₂ : HajosGraph}
      (hj₁ : prev[j₁]? = some G₁) (hj₂ : prev[j₂]? = some G₂)
      (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
      (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
      (jr : JoinGateRec) (ch₁ : MergeChoice G₁) (ch₂ : MergeChoice G₂) :
      StepPlan (.hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂)

/-- Complete Pass-1 allocation plan mirroring a `HajosDAGTrace`. -/
inductive TracePlan : {gs : List HajosGraph} → HajosDAGTrace gs → Type where
  | nil : TracePlan .nil
  | snoc {prev : List HajosGraph} {G : HajosGraph} {tr : HajosDAGTrace prev}
      {step : HajosDAGRule prev G} (sp : StepPlan step) (rest : TracePlan tr) :
      TracePlan (.snoc tr step)

/-- Explicit identity vertex map `Fin H.numV → Fin (addEdge H u v huv).numV` preserving the target
graph index for `LineWireSlot.pullback`. -/
private def addEdgeMap (H : HajosGraph) (u v : Fin H.numV) (huv : u ≠ v) :
    Fin H.numV → Fin (addEdge H u v huv).numV :=
  fun x => x

/-- Compute the `SlotEnv prev` produced after one top-down step of `sp` on `env`. -/
def stepNextEnv {prev : List HajosGraph} {G : HajosGraph} {step : HajosDAGRule prev G}
    (env : SlotEnv (prev ++ [G])) (sp : StepPlan step) : SlotEnv prev :=
  match sp with
  | .unused _ => env.restrict
  | .k4 => env.restrict
  | @StepPlan.addVertex _ j H hj ch =>
      match env prev.length with
      | none => env.restrict
      | some sGRaw =>
          let sG : LineWireSlot (addVertex H) := sGRaw.cast (graphAt_append_last prev _)
          let cand : LineWireSlot H := sG.pullback (fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
          applyInsertEnv env.restrict j hj cand ch
  | @StepPlan.addEdge _ j H hj u v huv ch =>
      match env prev.length with
      | none => env.restrict
      | some sGRaw =>
          let sG : LineWireSlot (addEdge H u v huv) := sGRaw.cast (graphAt_append_last prev _)
          let cand : LineWireSlot H := sG.pullback (addEdgeMap H u v huv)
          applyInsertEnv env.restrict j hj cand ch
  | @StepPlan.contract _ j H hj u v huv hnon ch =>
      match env prev.length with
      | none => env.restrict
      | some sGRaw =>
          let sG : LineWireSlot (contract H u v huv hnon) := sGRaw.cast (graphAt_append_last prev _)
          let cand : LineWireSlot H := sG.pullback (contractMap H.numV u v huv)
          applyInsertEnv env.restrict j hj cand ch
  | @StepPlan.hajosJoin _ j₁ j₂ G₁ G₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂ =>
      match env prev.length with
      | none => env.restrict
      | some sGRaw =>
          let sG : LineWireSlot (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂) :=
            sGRaw.cast (graphAt_append_last prev _)
          have h2pos : 0 < G₂.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt
          let cand₁ : LineWireSlot G₁ := ⟨jr.wEL, fun x c => sG.col (joinIn1 G₁.numV G₂.numV h2pos x) c⟩
          let cand₂ : LineWireSlot G₂ := ⟨jr.wER, fun y c => sG.col (joinIn2 G₁.numV G₂.numV u₁ u₂ y) c⟩
          let env1 := applyInsertEnv env.restrict j₁ hj₁ cand₁ ch₁
          applyInsertEnv env1 j₂ hj₂ cand₂ ch₂

/-- Validity of a single `StepPlan` inside `raw` relative to `env`. -/
def StepPlanValid {prev : List HajosGraph} {G : HajosGraph} {step : HajosDAGRule prev G}
    (n : Nat) (raw : List RawGate) (env : SlotEnv (prev ++ [G])) (sp : StepPlan step) : Prop :=
  match sp with
  | .unused _ => env prev.length = none
  | .k4 => (env prev.length).isSome = true
  | @StepPlan.addVertex _ j H hj ch =>
      match env prev.length with
      | none => False
      | some sGRaw =>
          let sG : LineWireSlot (addVertex H) := sGRaw.cast (graphAt_append_last prev _)
          let cand : LineWireSlot H := sG.pullback (fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
          InsertChoiceValid n raw env.restrict j hj cand ch
  | @StepPlan.addEdge _ j H hj u v huv ch =>
      match env prev.length with
      | none => False
      | some sGRaw =>
          let sG : LineWireSlot (addEdge H u v huv) := sGRaw.cast (graphAt_append_last prev _)
          let cand : LineWireSlot H := sG.pullback (addEdgeMap H u v huv)
          InsertChoiceValid n raw env.restrict j hj cand ch
  | @StepPlan.contract _ j H hj u v huv hnon ch =>
      match env prev.length with
      | none => False
      | some sGRaw =>
          let sG : LineWireSlot (contract H u v huv hnon) := sGRaw.cast (graphAt_append_last prev _)
          let cand : LineWireSlot H := sG.pullback (contractMap H.numV u v huv)
          InsertChoiceValid n raw env.restrict j hj cand ch
  | @StepPlan.hajosJoin _ j₁ j₂ G₁ G₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂ =>
      match env prev.length with
      | none => False
      | some sGRaw =>
          let sG : LineWireSlot (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂) :=
            sGRaw.cast (graphAt_append_last prev _)
          have h2pos : 0 < G₂.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt
          let cand₁ : LineWireSlot G₁ := ⟨jr.wEL, fun x c => sG.col (joinIn1 G₁.numV G₂.numV h2pos x) c⟩
          let cand₂ : LineWireSlot G₂ := ⟨jr.wER, fun y c => sG.col (joinIn2 G₁.numV G₂.numV u₁ u₂ y) c⟩
          let env1 := applyInsertEnv env.restrict j₁ hj₁ cand₁ ch₁
          JoinRecValid n raw jr ∧
          jr.act = sG.act ∧
          jr.a0 = sG.col (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨0, by omega⟩ ∧
          jr.a1 = sG.col (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨1, by omega⟩ ∧
          jr.a2 = sG.col (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨2, by omega⟩ ∧
          jr.b0 = sG.col (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨0, by omega⟩ ∧
          jr.b1 = sG.col (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨1, by omega⟩ ∧
          jr.b2 = sG.col (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨2, by omega⟩ ∧
          InsertChoiceValid n raw env.restrict j₁ hj₁ cand₁ ch₁ ∧
          InsertChoiceValid n raw env1 j₂ hj₂ cand₂ ch₂

private theorem stepPlanValid_extends {prev : List HajosGraph} {G : HajosGraph}
    {step : HajosDAGRule prev G} {n : Nat} {r1 r2 : List RawGate} (hext : ExtendsRaw r1 r2)
    {env : SlotEnv (prev ++ [G])} {sp : StepPlan step} (hv : StepPlanValid n r1 env sp) :
    StepPlanValid n r2 env sp := by
  cases sp with
  | unused _ => exact hv
  | k4 => exact hv
  | addVertex _ _ _ | addEdge _ _ _ _ _ _ | contract _ _ _ _ _ _ _ =>
      dsimp only [StepPlanValid] at hv ⊢
      cases h : env prev.length with
      | none => rw [h] at hv; exact hv
      | some sGRaw => rw [h] at hv; exact insertChoiceValid_extends hext hv
  | hajosJoin _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      dsimp only [StepPlanValid] at hv ⊢
      cases h : env prev.length with
      | none => rw [h] at hv; exact hv
      | some sGRaw =>
          rw [h] at hv
          exact ⟨joinRecValid_extends hext hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1,
            hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1,
            insertChoiceValid_extends hext hv.2.2.2.2.2.2.2.2.1,
            insertChoiceValid_extends hext hv.2.2.2.2.2.2.2.2.2⟩

/-- Full validity of a `TracePlan` inside `raw` relative to top-level `env`. -/
def TracePlanValid {gs : List HajosGraph} {tr : HajosDAGTrace gs}
    (n : Nat) (raw : List RawGate) (env : SlotEnv gs) : TracePlan tr → Prop
  | .nil => True
  | .snoc sp rest =>
      StepPlanValid n raw env sp ∧ TracePlanValid n raw (stepNextEnv env sp) rest

private theorem tracePlanValid_extends {gs : List HajosGraph} {tr : HajosDAGTrace gs}
    {n : Nat} {r1 r2 : List RawGate} (hext : ExtendsRaw r1 r2)
    {env : SlotEnv gs} {tp : TracePlan tr} (hv : TracePlanValid n r1 env tp) :
    TracePlanValid n r2 env tp := by
  induction tp with
  | nil => trivial
  | snoc sp rest ih => exact ⟨stepPlanValid_extends hext hv.1, ih hv.2⟩

/-- Output of Pass-1 gate allocation for one single step `step : HajosDAGRule prev G`. -/
private structure Pass1StepOut {n : Nat} {prev : List HajosGraph} {G : HajosGraph}
    (M : Nat) (gb : GateBuf n) (env : SlotEnv (prev ++ [G])) (step : HajosDAGRule prev G) where
  buf : GateBuf n
  sp : StepPlan step
  ext : ExtendsRaw gb.raw buf.raw
  lenLe : buf.raw.length ≤ gb.raw.length + (9 + 18 * M)
  valid : StepPlanValid n buf.raw env sp
  nextInBounds : (stepNextEnv env sp).InBounds (n + buf.raw.length)

private def pass1HomStep {n : Nat} {prev : List HajosGraph} {G : HajosGraph}
    (M : Nat) (hM : ∀ H ∈ prev, H.numV ≤ M)
    (gb : GateBuf n) (env : SlotEnv (prev ++ [G]))
    (hRestB : env.restrict.InBounds (n + gb.raw.length))
    (sGRaw : LineWireSlot (graphAt (prev ++ [G]) prev.length))
    (hsGB : sGRaw.InBounds (n + gb.raw.length))
    (j : Nat) (H : HajosGraph) (hj : prev[j]? = some H)
    (f : Fin H.numV → Fin G.numV)
    {step : HajosDAGRule prev G} (mkStep : MergeChoice H → StepPlan step)
    (hValid : ∀ ch : MergeChoice H,
      InsertChoiceValid n (allocInsertSlot gb env.restrict hRestB j hj
        ((sGRaw.cast (graphAt_append_last prev _)).pullback f)
        (lineWireSlot_pullback_inBounds _ (lineWireSlot_cast_inBounds _ hsGB))).buf.raw
        env.restrict j hj ((sGRaw.cast (graphAt_append_last prev _)).pullback f) ch →
      StepPlanValid n (allocInsertSlot gb env.restrict hRestB j hj
        ((sGRaw.cast (graphAt_append_last prev _)).pullback f)
        (lineWireSlot_pullback_inBounds _ (lineWireSlot_cast_inBounds _ hsGB))).buf.raw
        env (mkStep ch))
    (hNext : ∀ ch : MergeChoice H,
      stepNextEnv env (mkStep ch) =
        applyInsertEnv env.restrict j hj ((sGRaw.cast (graphAt_append_last prev _)).pullback f) ch) :
    Pass1StepOut M gb env step :=
  have hHM : H.numV ≤ M := hM H (List.mem_of_getElem? hj)
  let cand := (sGRaw.cast (graphAt_append_last prev _)).pullback f
  have hcandB : cand.InBounds (n + gb.raw.length) :=
    lineWireSlot_pullback_inBounds _ (lineWireSlot_cast_inBounds _ hsGB)
  let ins := allocInsertSlot gb env.restrict hRestB j hj cand hcandB
  { buf := ins.buf, sp := mkStep ins.ch, ext := ins.ext
    lenLe := by have := ins.lenLe; omega
    valid := hValid ins.ch ins.valid
    nextInBounds := by rw [hNext ins.ch]; exact ins.inBounds }

private def pass1JoinStep {n : Nat} {prev : List HajosGraph} {G : HajosGraph}
    (M : Nat) (hM : ∀ H ∈ prev, H.numV ≤ M)
    (gb : GateBuf n) (env : SlotEnv (prev ++ [G]))
    (hRestB : env.restrict.InBounds (n + gb.raw.length))
    (sGRaw : LineWireSlot (graphAt (prev ++ [G]) prev.length))
    (hcur : env prev.length = some sGRaw) (hsGB : sGRaw.InBounds (n + gb.raw.length))
    (j₁ j₂ : Nat) (G₁ G₂ : HajosGraph) (hj₁ : prev[j₁]? = some G₁) (hj₂ : prev[j₂]? = some G₂)
    (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
    (hEq : G = hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂) :
    Pass1StepOut M gb env
      (hEq ▸ HajosDAGRule.hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂) := by
  subst hEq
  have hM1 : G₁.numV ≤ M := hM G₁ (List.mem_of_getElem? hj₁)
  have hM2 : G₂.numV ≤ M := hM G₂ (List.mem_of_getElem? hj₂)
  let sG : LineWireSlot (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂) :=
    sGRaw.cast (graphAt_append_last prev _)
  have hsG : sG.InBounds (n + gb.raw.length) := lineWireSlot_cast_inBounds _ hsGB
  have h2pos : 0 < G₂.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt
  let aj := gb.allocJoin sG.act
    (sG.col (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨0, by omega⟩)
    (sG.col (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨1, by omega⟩)
    (sG.col (joinIn1 G₁.numV G₂.numV h2pos u₁) ⟨2, by omega⟩)
    (sG.col (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨0, by omega⟩)
    (sG.col (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨1, by omega⟩)
    (sG.col (joinIn1 G₁.numV G₂.numV h2pos v₁) ⟨2, by omega⟩)
    hsG.1 (hsG.2 _ _) (hsG.2 _ _) (hsG.2 _ _) (hsG.2 _ _) (hsG.2 _ _) (hsG.2 _ _)
  have hleJ := extendsRaw_length_le aj.ext
  have hRestB1 : env.restrict.InBounds (n + aj.buf.raw.length) :=
    slotEnv_inBounds_mono (by omega) hRestB
  let cand₁ : LineWireSlot G₁ := ⟨aj.join.wEL, fun x c => sG.col (joinIn1 G₁.numV G₂.numV h2pos x) c⟩
  have hc1B : cand₁.InBounds (n + aj.buf.raw.length) :=
    ⟨aj.wELLt, fun x c => Nat.lt_of_lt_of_le (hsG.2 _ _) (by omega)⟩
  let ins1 := allocInsertSlot aj.buf env.restrict hRestB1 j₁ hj₁ cand₁ hc1B
  have hle1 := extendsRaw_length_le ins1.ext
  let cand₂ : LineWireSlot G₂ := ⟨aj.join.wER, fun y c => sG.col (joinIn2 G₁.numV G₂.numV u₁ u₂ y) c⟩
  have hc2B : cand₂.InBounds (n + ins1.buf.raw.length) :=
    ⟨Nat.lt_of_lt_of_le aj.wERLt (by omega),
     fun y c => Nat.lt_of_lt_of_le (hsG.2 _ _) (by omega)⟩
  let ins2 := allocInsertSlot ins1.buf (applyInsertEnv env.restrict j₁ hj₁ cand₁ ins1.ch)
    ins1.inBounds j₂ hj₂ cand₂ hc2B
  have hext12 : ExtendsRaw aj.buf.raw ins2.buf.raw := extendsRaw_trans ins1.ext ins2.ext
  exact
    { buf := ins2.buf
      sp := .hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ aj.join ins1.ch ins2.ch
      ext := extendsRaw_trans aj.ext hext12
      lenLe := by have h0 := aj.len; have h1 := ins1.lenLe; have h2 := ins2.lenLe; omega
      valid := by
        dsimp only [StepPlanValid]; rw [hcur]
        exact ⟨joinRecValid_extends hext12 aj.valid,
          aj.hact, aj.ha0, aj.ha1, aj.ha2, aj.hb0, aj.hb1, aj.hb2,
          insertChoiceValid_extends ins2.ext ins1.valid, ins2.valid⟩
      nextInBounds := by dsimp only [stepNextEnv]; rw [hcur]; exact ins2.inBounds }

private def pass1OneStep {n : Nat} {prev : List HajosGraph} {G : HajosGraph}
    (M : Nat) (hM : ∀ H ∈ prev, H.numV ≤ M)
    (gb : GateBuf n) (env : SlotEnv (prev ++ [G])) (henv : env.InBounds (n + gb.raw.length))
    (step : HajosDAGRule prev G) :
    Pass1StepOut M gb env step := by
  have hLastLt : prev.length < (prev ++ [G]).length := by
    rw [List.length_append, List.length_singleton]; omega
  cases hcur : env prev.length with
  | none =>
      exact
        { buf := gb, sp := .unused step, ext := extendsRaw_refl _, lenLe := by omega
          valid := hcur
          nextInBounds := slotEnv_restrict_inBounds henv }
  | some sGRaw =>
      have hsGB : sGRaw.InBounds (n + gb.raw.length) := henv prev.length hLastLt sGRaw hcur
      have hRestB : env.restrict.InBounds (n + gb.raw.length) := slotEnv_restrict_inBounds henv
      cases step with
      | k4 =>
          exact
            { buf := gb, sp := .k4, ext := extendsRaw_refl _, lenLe := by omega
              valid := by dsimp only [StepPlanValid]; rw [hcur]; rfl
              nextInBounds := hRestB }
      | @addVertex j H hj =>
          exact pass1HomStep M hM gb env hRestB sGRaw hsGB j H hj
            (fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) (StepPlan.addVertex j hj)
            (fun ch h => by dsimp only [StepPlanValid]; rw [hcur]; exact h)
            (fun ch => by dsimp only [stepNextEnv]; rw [hcur])
      | @addEdge j H hj u v huv =>
          exact pass1HomStep M hM gb env hRestB sGRaw hsGB j H hj
            (addEdgeMap H u v huv) (StepPlan.addEdge j hj u v huv)
            (fun ch h => by dsimp only [StepPlanValid]; rw [hcur]; exact h)
            (fun ch => by dsimp only [stepNextEnv]; rw [hcur])
      | @contract j H hj u v huv hnon =>
          exact pass1HomStep M hM gb env hRestB sGRaw hsGB j H hj
            (contractMap H.numV u v huv) (StepPlan.contract j hj u v huv hnon)
            (fun ch h => by dsimp only [StepPlanValid]; rw [hcur]; exact h)
            (fun ch => by dsimp only [stepNextEnv]; rw [hcur])
      | @hajosJoin j₁ j₂ G₁ G₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ =>
          exact pass1JoinStep M hM gb env hRestB sGRaw hcur hsGB
            j₁ j₂ G₁ G₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ rfl

/-- Output of Pass-1 gate allocation across an entire `HajosDAGTrace gs`. -/
structure Pass1TraceOut {n : Nat} {gs : List HajosGraph} (M : Nat) (gb : GateBuf n)
    (env : SlotEnv gs) (tr : HajosDAGTrace gs) where
  buf : GateBuf n
  plan : TracePlan tr
  ext : ExtendsRaw gb.raw buf.raw
  lenLe : buf.raw.length ≤ gb.raw.length + gs.length * (9 + 18 * M)
  valid : TracePlanValid n buf.raw env plan

/-- Combine one Pass-1 step output `st` with the recursive Pass-1 trace output `sub` (opaque
parameter wrapper keeping the kernel from unfolding `pass1OneStep`). -/
private def pass1Combine {n : Nat} {prev : List HajosGraph} {G : HajosGraph}
    {tr : HajosDAGTrace prev} {step : HajosDAGRule prev G}
    {M : Nat} {gb : GateBuf n} {env : SlotEnv (prev ++ [G])}
    (st : Pass1StepOut M gb env step)
    (sub : Pass1TraceOut M st.buf (stepNextEnv env st.sp) tr) :
    Pass1TraceOut M gb env (.snoc tr step) where
  buf := sub.buf
  plan := .snoc st.sp sub.plan
  ext := extendsRaw_trans st.ext sub.ext
  lenLe := by
    have h1 := st.lenLe; have h2 := sub.lenLe
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
  valid := ⟨stepPlanValid_extends sub.ext st.valid, sub.valid⟩

/-- Pass 1: top-down allocation of all `hajosJoin` and `MUX`-merge Tseitin gates across `tr`
(`≤ gs.length * (9 + 18 * M)` gates). -/
def pass1Trace {n : Nat} (M : Nat) :
    {gs : List HajosGraph} → (tr : HajosDAGTrace gs) → (∀ H ∈ gs, H.numV ≤ M) →
    (gb : GateBuf n) → (env : SlotEnv gs) → env.InBounds (n + gb.raw.length) →
    Pass1TraceOut M gb env tr
  | _, .nil, _, gb, _, _ =>
      { buf := gb, plan := .nil, ext := extendsRaw_refl _, lenLe := by simp, valid := trivial }
  | _, @HajosDAGTrace.snoc prev _ tr step, hM, gb, env, henv =>
      have hMprev : ∀ H ∈ prev, H.numV ≤ M := fun H hH => hM H (List.mem_append_left _ hH)
      let st := pass1OneStep M hMprev gb env henv step
      pass1Combine st (pass1Trace M tr hMprev st.buf (stepNextEnv env st.sp) st.nextInBounds)

/-! ## Section 3: Pass 2 — Top-Down Guarded-Coloring Replay and Bottom-Up Unwind -/

/-- Guarded coloring certificates for all active lines in `env` at valid indices `< gs.length`. -/
def CertEnv {n : Nat} {cnf : CNF n} {raw : List RawGate} (hN : 0 < n + raw.length)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    {gs : List HajosGraph} (env : SlotEnv gs) : Type :=
  (i : Nat) → i < gs.length → (s : LineWireSlot (graphAt gs i)) → env i = some s →
    GuardedColorCert b (graphAt gs i) (rawWireToLit hN s.act) (fun v c => rawWireToLit hN (s.col v c))

/-- Monotonicity transport of `CertEnv` along a `DAGResBuilder` extension. -/
def CertEnv.mono {n : Nat} {cnf : CNF n} {raw : List RawGate} {hN : 0 < n + raw.length}
    {b b' : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))}
    {gs : List HajosGraph} {env : SlotEnv gs}
    (ce : CertEnv hN b env) (hm : ∀ i X, b.HasClause i X → b'.HasClause i X) :
    CertEnv hN b' env :=
  fun i hi s hs => (ce i hi s hs).mono hm

/-- Derived negated-activation unit clauses `[act_i.neg]` for all active lines in `env`. -/
def NegActEnv {n : Nat} {cnf : CNF n} {raw : List RawGate} (hN : 0 < n + raw.length)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    {gs : List HajosGraph} (env : SlotEnv gs) : Type :=
  (i : Nat) → i < gs.length → (s : LineWireSlot (graphAt gs i)) → env i = some s →
    { idx : Nat // b.HasClause idx [(rawWireToLit hN s.act).neg] }

/-- Monotonicity transport of `NegActEnv` along a `DAGResBuilder` extension. -/
def NegActEnv.mono {n : Nat} {cnf : CNF n} {raw : List RawGate} {hN : 0 < n + raw.length}
    {b b' : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))}
    {gs : List HajosGraph} {env : SlotEnv gs}
    (na : NegActEnv hN b env) (hm : ∀ i X, b.HasClause i X → b'.HasClause i X) :
    NegActEnv hN b' env :=
  fun i hi s hs => ⟨(na i hi s hs).1, hm _ _ (na i hi s hs).2⟩

private def certCast {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {G₁ G₂ : HajosGraph} (h : G₁ = G₂) {act : Lit N} {col : Fin G₁.numV → Fin 3 → Lit N}
    (cert : GuardedColorCert b G₁ act col) :
    GuardedColorCert b G₂ act (fun v c => col (h ▸ v) c) := by
  subst h; exact cert

private theorem slotCast_act {G₁ G₂ : HajosGraph} (h : G₁ = G₂) (s : LineWireSlot G₁) :
    (s.cast h).act = s.act := by subst h; rfl

private theorem slotCast_col {G₁ G₂ : HajosGraph} (h : G₁ = G₂) (s : LineWireSlot G₁)
    (v : Fin G₂.numV) (c : Fin 3) :
    (s.cast h).col v c = s.col (h ▸ v) c := by subst h; rfl

private def certOfSlotCast {n : Nat} {cnf : CNF n} {raw : List RawGate} {hN : 0 < n + raw.length}
    {b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))}
    {G₁ G₂ : HajosGraph} (h : G₁ = G₂) {s : LineWireSlot G₁}
    (cert : GuardedColorCert b G₁ (rawWireToLit hN s.act) (fun v c => rawWireToLit hN (s.col v c))) :
    GuardedColorCert b G₂ (rawWireToLit hN (s.cast h).act) (fun v c => rawWireToLit hN ((s.cast h).col v c)) := by
  subst h; exact cert

private def certEnvRestrict {n : Nat} {cnf : CNF n} {raw : List RawGate} {hN : 0 < n + raw.length}
    {b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))}
    {prev : List HajosGraph} {G : HajosGraph} {env : SlotEnv (prev ++ [G])}
    (ce : CertEnv hN b env) : CertEnv hN b env.restrict := fun i hi s hs => by
  dsimp only [SlotEnv.restrict] at hs
  simp only [hi, ↓reduceDIte] at hs
  cases he : env i with
  | none => rw [he] at hs; cases hs
  | some s0 =>
      rw [he] at hs; simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      exact certOfSlotCast (graphAt_append_left hi)
        (ce i (by rw [List.length_append, List.length_singleton]; omega) s0 he)

private def negActEnvExtend {n : Nat} {cnf : CNF n} {raw : List RawGate} {hN : 0 < n + raw.length}
    {b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))}
    {prev : List HajosGraph} {G : HajosGraph} {env : SlotEnv (prev ++ [G])}
    (naPrev : NegActEnv hN b env.restrict)
    (hLast : ∀ s, env prev.length = some s → { idx : Nat // b.HasClause idx [(rawWireToLit hN s.act).neg] }) :
    NegActEnv hN b env := fun i hi s hs => by
  by_cases hlt : i < prev.length
  · have hr : env.restrict i = some (s.cast (graphAt_append_left hlt)) := by
      dsimp only [SlotEnv.restrict]; simp only [hlt, ↓reduceDIte, hs, Option.map_some]
    let p := naPrev i hlt (s.cast (graphAt_append_left hlt)) hr
    exact ⟨p.1, hasClause_eq p.2 (by rw [slotCast_act])⟩
  · have heq : i = prev.length := by
      rw [List.length_append, List.length_singleton] at hi; omega
    subst heq
    exact hLast s hs

/-- Output of unwinding one `replayInsert` step during the bottom-up pass. -/
private structure UnwindInsertOut {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (b2 : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    {prev : List HajosGraph} (env : SlotEnv prev) {H : HajosGraph} (cand : LineWireSlot H) where
  out : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
  up : out.steps.length ≤ b2.steps.length + 2
  iCand : Nat
  hCand : out.HasClause iCand [(rawWireToLit hN cand.act).neg]
  naEnv : NegActEnv hN out env
  mono : ∀ i X, b2.HasClause i X → out.HasClause i X

private structure ReplayInsertRes {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    {prev : List HajosGraph} (env : SlotEnv prev) (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H)
    (cand : LineWireSlot H) (ch : MergeChoice H) where
  out : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
  up : out.steps.length ≤ b.steps.length + 71 * H.numV + 18 * H.numV * H.numV + 3
  certs : CertEnv hN out (applyInsertEnv env j hj cand ch)
  mono : ∀ i X, b.HasClause i X → out.HasClause i X
  unwind : ∀ (b2 : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))),
    (∀ i X, out.HasClause i X → b2.HasClause i X) →
    NegActEnv hN b2 (applyInsertEnv env j hj cand ch) →
    UnwindInsertOut hN b2 env cand

private def replayInsert {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    {prev : List HajosGraph} (env : SlotEnv prev) (ce : CertEnv hN b env)
    (j : Nat) {H : HajosGraph} (hj : prev[j]? = some H)
    (cand : LineWireSlot H) (ch : MergeChoice H)
    (hv : InsertChoiceValid n raw env j hj cand ch)
    (certCand : GuardedColorCert b H (rawWireToLit hN cand.act)
      (fun v c => rawWireToLit hN (cand.col v c))) :
    ReplayInsertRes hN b env j hj cand ch := by
  have hjLt : j < prev.length := (List.getElem?_eq_some_iff.mp hj).1
  have hgj : graphAt prev j = H := graphAt_eq_of_getElem? hj
  cases ch with
  | first =>
      exact
        { out := b, up := by omega
          certs := fun i hi s hs => by
            dsimp only [applyInsertEnv] at hs
            by_cases hij : i = j
            · simp only [hij, ↓reduceDIte, Option.some.injEq] at hs
              subst hs
              exact certOfSlotCast _ certCand
            · simp only [hij, ↓reduceDIte] at hs
              exact ce i hi s hs
          mono := fun _ _ h => h
          unwind := fun b2 _ naOut => by
            have hAtJ : applyInsertEnv env j hj cand .first j =
                some (cand.cast hgj.symm) := by
              dsimp only [applyInsertEnv]; simp only [↓reduceDIte]
            let pCand := naOut j hjLt (cand.cast hgj.symm) hAtJ
            exact
              { out := b2, up := by omega
                iCand := pCand.1
                hCand := hasClause_eq pCand.2 (by rw [slotCast_act])
                naEnv := fun i hi s hs => by
                  by_cases hij : i = j
                  · subst hij; rw [hv] at hs; cases hs
                  · have hAtI : applyInsertEnv env j hj cand .first i = some s := by
                      dsimp only [applyInsertEnv]; simp only [hij, ↓reduceDIte, hs]
                    exact naOut i hi s hAtI
                mono := fun _ _ h => h } }
  | merged mr =>
      have hmrValid : MergeRecValid n raw mr := hv.1
      have hEx : ∃ sOld : LineWireSlot H, env j = some (sOld.cast hgj.symm) ∧
          mr.e1 = sOld.act ∧ mr.col1 = sOld.col ∧ mr.e2 = cand.act ∧ mr.col2 = cand.col := hv.2
      let sOld : LineWireSlot H := ⟨mr.e1, mr.col1⟩
      have hsOldEq : env j = some (sOld.cast hgj.symm) := by
        obtain ⟨s0, hs0, he1, hc1, _, _⟩ := hEx
        have hEq : s0 = sOld := by
          cases s0; dsimp only [sOld] at he1 hc1 ⊢; rw [he1, hc1]
        rwa [← hEq]
      have hmrE2 : mr.e2 = cand.act := by obtain ⟨_, _, _, _, h, _⟩ := hEx; exact h
      have hmrC2 : mr.col2 = cand.col := by obtain ⟨_, _, _, _, _, h⟩ := hEx; exact h
      have hCertOldRaw := ce j hjLt (sOld.cast hgj.symm) hsOldEq
      have hCertOld : GuardedColorCert b H (rawWireToLit hN mr.e1)
          (fun v c => rawWireToLit hN (mr.col1 v c)) := by
        have h := certOfSlotCast hgj hCertOldRaw
        have hback : (sOld.cast hgj.symm).cast hgj = sOld := by
          dsimp only [LineWireSlot.cast]; cases hgj; rfl
        rw [hback] at h; exact h
      have hCertCand : GuardedColorCert b H (rawWireToLit hN mr.e2)
          (fun v c => rawWireToLit hN (mr.col2 v c)) := by
        rw [hmrE2, hmrC2]; exact certCand
      let mm := emitMuxMerge hN mr hmrValid b hCertOld hCertCand
      exact
        { out := mm.out, up := mm.up
          certs := fun i hi s hs => by
            dsimp only [applyInsertEnv] at hs
            by_cases hij : i = j
            · simp only [hij, ↓reduceDIte, Option.some.injEq] at hs
              subst hs
              exact certOfSlotCast _ mm.cert
            · simp only [hij, ↓reduceDIte] at hs
              exact (ce i hi s hs).mono mm.mono
          mono := mm.mono
          unwind := fun b2 hm2 naOut => by
            let sMerged : LineWireSlot H := ⟨mr.eOut, fun v c => (mr.muxes v c).out⟩
            have hAtJ : applyInsertEnv env j hj cand (.merged mr) j =
                some (sMerged.cast hgj.symm) := by
              dsimp only [applyInsertEnv]; simp only [↓reduceDIte]; rfl
            let pOut := naOut j hjLt (sMerged.cast hgj.symm) hAtJ
            have hOutNeg : b2.HasClause pOut.1 [(rawWireToLit hN mr.eOut).neg] :=
              hasClause_eq pOut.2 (by rw [slotCast_act])
            let ru1 := dagPushResLit b2 (rawWireToLit hN mr.eOut) mm.iImp1 pOut.1
              [rawWireToLit hN mr.eOut, (rawWireToLit hN mr.e1).neg]
              [(rawWireToLit hN mr.eOut).neg] [(rawWireToLit hN mr.e1).neg]
              (hm2 _ _ mm.hImp1) hOutNeg mem0 mem0 (sub2 inP in0) (sub1 inP)
            let ru2 := dagPushResLit ru1.out (rawWireToLit hN mr.eOut) mm.iImp2 pOut.1
              [rawWireToLit hN mr.eOut, (rawWireToLit hN mr.e2).neg]
              [(rawWireToLit hN mr.eOut).neg] [(rawWireToLit hN mr.e2).neg]
              (ru1.mono _ _ (hm2 _ _ mm.hImp2)) (ru1.mono _ _ hOutNeg) mem0 mem0
              (sub2 inP in0) (sub1 inP)
            exact
              { out := ru2.out
                up := by have u1 := ru1.up; have u2 := ru2.up; omega
                iCand := ru2.idx
                hCand := hasClause_eq ru2.hasC (by rw [hmrE2])
                naEnv := fun i hi s hs => by
                  by_cases hij : i = j
                  · subst hij
                    rw [hsOldEq, Option.some.injEq] at hs
                    subst hs
                    exact ⟨ru1.idx, hasClause_eq (ru2.mono _ _ ru1.hasC) (by rw [slotCast_act])⟩
                  · have hAtI : applyInsertEnv env j hj cand (.merged mr) i = some s := by
                      dsimp only [applyInsertEnv]; simp only [hij, ↓reduceDIte, hs]
                    let p := naOut i hi s hAtI
                    exact ⟨p.1, ru2.mono _ _ (ru1.mono _ _ p.2)⟩
                mono := fun i X h => ru2.mono _ _ (ru1.mono _ _ h) } }

/-- Per-step Pass-2 resolution budget as a function of max vertex count `M`. -/
def pass2StepBudget (M : Nat) : Nat :=
  140 * (M * M) + 280 * M + 60

/-- Output of Pass-2 replay + bottom-up unwind across a `HajosDAGTrace gs`. -/
structure Pass2TraceOut {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (M : Nat)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    {gs : List HajosGraph} (env : SlotEnv gs) where
  out : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
  up : out.steps.length ≤ b.steps.length + gs.length * pass2StepBudget M
  negActs : NegActEnv hN out env
  mono : ∀ i X, b.HasClause i X → out.HasClause i X

/-- Helper for any single-parent homomorphism step (`addVertex`, `addEdge`, `contract`) in Pass 2. -/
private def pass2HomStep {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (M : Nat)
    {prev : List HajosGraph} {G H : HajosGraph} (hHM : H.numV ≤ M)
    {env : SlotEnv (prev ++ [G])}
    (j : Nat) (hj : prev[j]? = some H)
    (f : Fin H.numV → Fin G.numV) (hf : IsHomomorphism H G f)
    (ch : MergeChoice H)
    (sGRaw : LineWireSlot (graphAt (prev ++ [G]) prev.length))
    (hcur : env prev.length = some sGRaw)
    (hvIns : InsertChoiceValid n raw env.restrict j hj
      ((sGRaw.cast (graphAt_append_last prev G)).pullback f) ch)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    (ce : CertEnv hN b env)
    (recCall : ∀ (b1 : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))),
      CertEnv hN b1 (applyInsertEnv env.restrict j hj
        ((sGRaw.cast (graphAt_append_last prev G)).pullback f) ch) →
      Pass2TraceOut hN M b1 (applyInsertEnv env.restrict j hj
        ((sGRaw.cast (graphAt_append_last prev G)).pullback f) ch)) :
    Pass2TraceOut hN M b env := by
  have hLastLt : prev.length < (prev ++ [G]).length := by
    rw [List.length_append, List.length_singleton]; omega
  let sG : LineWireSlot G := sGRaw.cast (graphAt_append_last prev G)
  let cand : LineWireSlot H := sG.pullback f
  let certG : GuardedColorCert b G (rawWireToLit hN sG.act) (fun v c => rawWireToLit hN (sG.col v c)) :=
    certOfSlotCast (graphAt_append_last prev G) (ce prev.length hLastLt sGRaw hcur)
  let pb := emitCertPullbackHom b f hf certG
  let ins := replayInsert hN pb.out env.restrict ((certEnvRestrict ce).mono pb.mono) j hj cand ch hvIns pb.cert
  let sub := recCall ins.out ins.certs
  let unw := ins.unwind sub.out sub.mono sub.negActs
  exact
    { out := unw.out
      up := by
        have h1 := pb.up; have h2 := ins.up; have h3 := sub.up; have h4 := unw.up
        have hsq : H.numV * H.numV ≤ M * M := Nat.mul_le_mul hHM hHM
        have hbud : H.numV * 1 + 3 * (H.numV * 1) + 3 * (H.numV * H.numV * 1) +
            (71 * H.numV + 18 * H.numV * H.numV + 3) + 2 ≤ pass2StepBudget M := by
          dsimp only [pass2StepBudget]
          have hm1 : 3 * (H.numV * H.numV * 1) = 3 * (H.numV * H.numV) := by simp
          have hm2 : 18 * H.numV * H.numV = 18 * (H.numV * H.numV) := Nat.mul_assoc 18 H.numV H.numV
          rw [hm1, hm2]; omega
        rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
      negActs := negActEnvExtend unw.naEnv (fun s hs => by
        rw [hcur, Option.some.injEq] at hs; subst hs
        exact ⟨unw.iCand, hasClause_eq unw.hCand (by dsimp only [cand, LineWireSlot.pullback, sG]; rw [slotCast_act])⟩)
      mono := fun i X h => unw.mono _ _ (sub.mono _ _ (ins.mono _ _ (pb.mono _ _ h))) }

/-- Helper for one `hajosJoin` step in Pass 2. -/
private def pass2JoinStep {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (M : Nat)
    {prev : List HajosGraph} {G₁ G₂ : HajosGraph} (hM1 : G₁.numV ≤ M) (hM2 : G₂.numV ≤ M)
    (j₁ j₂ : Nat) (hj₁ : prev[j₁]? = some G₁) (hj₂ : prev[j₂]? = some G₂)
    (u₁ v₁ : Fin G₁.numV) (u₂ v₂ : Fin G₂.numV)
    (he₁ : G₁.adj u₁ v₁ = true) (he₂ : G₂.adj u₂ v₂ = true)
    (jr : JoinGateRec) (ch₁ : MergeChoice G₁) (ch₂ : MergeChoice G₂)
    {env : SlotEnv (prev ++ [hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂])}
    (sGRaw : LineWireSlot (graphAt (prev ++ [hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂]) prev.length))
    (hcur : env prev.length = some sGRaw)
    (hvStep : StepPlanValid n raw env (.hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂))
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    (ce : CertEnv hN b env)
    (recCall : ∀ (b1 : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))),
      CertEnv hN b1 (stepNextEnv env (.hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂)) →
      Pass2TraceOut hN M b1 (stepNextEnv env (.hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂))) :
    Pass2TraceOut hN M b env := by
  let J := hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂
  have hLastLt : prev.length < (prev ++ [J]).length := by
    rw [List.length_append, List.length_singleton]; omega
  have h2pos : 0 < G₂.numV := Nat.lt_of_le_of_lt (Nat.zero_le _) u₂.isLt
  let sG : LineWireSlot J := sGRaw.cast (graphAt_append_last prev J)
  dsimp only [StepPlanValid] at hvStep
  rw [hcur] at hvStep
  let certG : GuardedColorCert b J (rawWireToLit hN sG.act) (fun v c => rawWireToLit hN (sG.col v c)) :=
    certOfSlotCast (graphAt_append_last prev J) (ce prev.length hLastLt sGRaw hcur)
  let repJ := emitJoinReplay hN G₁ G₂ u₁ v₁ u₂ v₂ he₁ he₂ sG.act sG.col jr hvStep.1 hvStep.2.1 h2pos
    hvStep.2.2.1 hvStep.2.2.2.1 hvStep.2.2.2.2.1 hvStep.2.2.2.2.2.1 hvStep.2.2.2.2.2.2.1
    hvStep.2.2.2.2.2.2.2.1 b certG
  let cand₁ : LineWireSlot G₁ := ⟨jr.wEL, fun x c => sG.col (joinIn1 G₁.numV G₂.numV h2pos x) c⟩
  let cand₂ : LineWireSlot G₂ := ⟨jr.wER, fun y c => sG.col (joinIn2 G₁.numV G₂.numV u₁ u₂ y) c⟩
  let ins1 := replayInsert hN repJ.out env.restrict ((certEnvRestrict ce).mono repJ.mono) j₁ hj₁
    cand₁ ch₁ hvStep.2.2.2.2.2.2.2.2.1 repJ.cert₁
  let ins2 := replayInsert hN ins1.out (applyInsertEnv env.restrict j₁ hj₁ cand₁ ch₁) ins1.certs j₂ hj₂
    cand₂ ch₂ hvStep.2.2.2.2.2.2.2.2.2 (repJ.cert₂.mono ins1.mono)
  have hNextEq : stepNextEnv env (.hajosJoin j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂) =
      applyInsertEnv (applyInsertEnv env.restrict j₁ hj₁ cand₁ ch₁) j₂ hj₂ cand₂ ch₂ := by
    dsimp only [stepNextEnv]; rw [hcur]
  let sub := recCall ins2.out (hNextEq.symm ▸ ins2.certs)
  let unw2 := ins2.unwind sub.out sub.mono (hNextEq ▸ sub.negActs)
  let unw1 := ins1.unwind unw2.out (fun i X h => unw2.mono _ _ (sub.mono _ _ (ins2.mono _ _ h))) unw2.naEnv
  let lEL := rawWireToLit hN jr.wEL
  let lER := rawWireToLit hN jr.wER
  let lAct := rawWireToLit hN sG.act
  have hBackW : unw1.out.HasClause repJ.iBack [lEL, lER, lAct.neg] :=
    unw1.mono _ _ (unw2.mono _ _ (sub.mono _ _ (ins2.mono _ _ (ins1.mono _ _ repJ.hBack))))
  let r1 := dagPushResLit unw1.out lEL repJ.iBack unw1.iCand
    [lEL, lER, lAct.neg] [lEL.neg] [lER, lAct.neg]
    hBackW unw1.hCand mem0 mem0 (sub3 inP in0 in1) (sub1 inP)
  let r2 := dagPushResLit r1.out lER r1.idx unw2.iCand
    [lER, lAct.neg] [lER.neg] [lAct.neg]
    r1.hasC (r1.mono _ _ (unw1.mono _ _ unw2.hCand)) mem0 mem0 (sub2 inP in0) (sub1 inP)
  exact
    { out := r2.out
      up := by
        have h1 := repJ.up; have h2 := ins1.up; have h3 := ins2.up
        have h4 := sub.up; have h5 := unw2.up; have h6 := unw1.up
        have u1 := r1.up; have u2 := r2.up
        have hsq1 : G₁.numV * G₁.numV ≤ M * M := Nat.mul_le_mul hM1 hM1
        have hsq2 : G₂.numV * G₂.numV ≤ M * M := Nat.mul_le_mul hM2 hM2
        have hbud : (4 * G₁.numV + 3 * G₁.numV * G₁.numV) * 16 +
            (4 * G₂.numV + 3 * G₂.numV * G₂.numV) * 16 + 40 +
            (71 * G₁.numV + 18 * G₁.numV * G₁.numV + 3) +
            (71 * G₂.numV + 18 * G₂.numV * G₂.numV + 3) + 6 ≤ pass2StepBudget M := by
          dsimp only [pass2StepBudget]
          have ha1 : (4 * G₁.numV + 3 * G₁.numV * G₁.numV) * 16 =
              64 * G₁.numV + 48 * (G₁.numV * G₁.numV) := by
            rw [Nat.add_mul, Nat.mul_assoc 3 G₁.numV G₁.numV, Nat.mul_comm (3 * (G₁.numV * G₁.numV)) 16,
              ← Nat.mul_assoc 16 3]; omega
          have ha2 : (4 * G₂.numV + 3 * G₂.numV * G₂.numV) * 16 =
              64 * G₂.numV + 48 * (G₂.numV * G₂.numV) := by
            rw [Nat.add_mul, Nat.mul_assoc 3 G₂.numV G₂.numV, Nat.mul_comm (3 * (G₂.numV * G₂.numV)) 16,
              ← Nat.mul_assoc 16 3]; omega
          have hb1 : 18 * G₁.numV * G₁.numV = 18 * (G₁.numV * G₁.numV) := Nat.mul_assoc 18 G₁.numV G₁.numV
          have hb2 : 18 * G₂.numV * G₂.numV = 18 * (G₂.numV * G₂.numV) := Nat.mul_assoc 18 G₂.numV G₂.numV
          rw [ha1, ha2, hb1, hb2]; omega
        rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
      negActs := negActEnvExtend (unw1.naEnv.mono (fun i X h => r2.mono _ _ (r1.mono _ _ h)))
        (fun s hs => by
          rw [hcur, Option.some.injEq] at hs; subst hs
          exact ⟨r2.idx, hasClause_eq r2.hasC (by dsimp only [lAct, sG]; rw [slotCast_act])⟩)
      mono := fun i X h =>
        r2.mono _ _ (r1.mono _ _ (unw1.mono _ _ (unw2.mono _ _
          (sub.mono _ _ (ins2.mono _ _ (ins1.mono _ _ (repJ.mono _ _ h))))))) }

/-- Non-recursive single-step dispatcher for Pass 2, keeping `pass2Trace` to two clean arms. -/
private def pass2OneStep {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (M : Nat) {prev : List HajosGraph}
    (hMprev : ∀ H ∈ prev, H.numV ≤ M) :
    {G : HajosGraph} → {step : HajosDAGRule prev G} → (sp : StepPlan step) →
    (env : SlotEnv (prev ++ [G])) → StepPlanValid n raw env sp →
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) →
    CertEnv hN b env →
    (∀ b1 : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))),
      CertEnv hN b1 (stepNextEnv env sp) → Pass2TraceOut hN M b1 (stepNextEnv env sp)) →
    Pass2TraceOut hN M b env
  | _, _, .unused _, env, hv1, b, ce, recCall =>
      let sub := recCall b (certEnvRestrict ce)
      { out := sub.out
        up := by
          have h1 := sub.up
          rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
        negActs := negActEnvExtend sub.negActs (fun _ hs => by
          have hnone : env prev.length = none := hv1
          rw [hnone] at hs; cases hs)
        mono := sub.mono }
  | _, _, .k4, env, hv1, b, ce, recCall =>
      match hcur : env prev.length with
      | none => False.elim (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; cases hv1)
      | some sGRaw =>
          have hLastLt : prev.length < (prev ++ [k4Graph]).length := by
            rw [List.length_append, List.length_singleton]; omega
          let certK4 := certOfSlotCast (graphAt_append_last prev k4Graph) (ce prev.length hLastLt sGRaw hcur)
          let ref := emitK4GuardedRefutation certK4
          let sub := recCall ref.out ((certEnvRestrict ce).mono ref.mono)
          { out := sub.out
            up := by
              have h1 := ref.up; have h2 := sub.up
              have hbud : 45 ≤ pass2StepBudget M := by dsimp only [pass2StepBudget]; omega
              rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
            negActs := negActEnvExtend sub.negActs (fun s hs => by
              rw [hcur, Option.some.injEq] at hs; subst hs
              exact ⟨ref.idx, hasClause_eq (sub.mono _ _ ref.hasC) (by rw [slotCast_act])⟩)
            mono := fun i X h => sub.mono _ _ (ref.mono _ _ h) }
  | _, _, @StepPlan.addVertex _ j H hj ch, env, hv1, b, ce, recCall =>
      match hcur : env prev.length with
      | none => False.elim (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; exact hv1)
      | some sGRaw =>
          have hNextEq : stepNextEnv env (.addVertex j hj ch) =
              applyInsertEnv env.restrict j hj
                ((sGRaw.cast (graphAt_append_last prev _)).pullback
                  (fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)) ch := by
            dsimp only [stepNextEnv]; rw [hcur]
          pass2HomStep hN M (hMprev H (List.mem_of_getElem? hj)) j hj
            (fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) (addVertex_hom H) ch sGRaw hcur
            (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; exact hv1) b ce
            (fun b1 ce1 => hNextEq ▸ recCall b1 (hNextEq.symm ▸ ce1))
  | _, _, @StepPlan.addEdge _ j H hj u v huv ch, env, hv1, b, ce, recCall =>
      match hcur : env prev.length with
      | none => False.elim (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; exact hv1)
      | some sGRaw =>
          have hNextEq : stepNextEnv env (.addEdge j hj u v huv ch) =
              applyInsertEnv env.restrict j hj
                ((sGRaw.cast (graphAt_append_last prev _)).pullback (addEdgeMap H u v huv)) ch := by
            dsimp only [stepNextEnv]; rw [hcur]
          pass2HomStep hN M (hMprev H (List.mem_of_getElem? hj)) j hj
            (addEdgeMap H u v huv) (addEdge_hom H u v huv) ch sGRaw hcur
            (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; exact hv1) b ce
            (fun b1 ce1 => hNextEq ▸ recCall b1 (hNextEq.symm ▸ ce1))
  | _, _, @StepPlan.contract _ j H hj u v huv hnon ch, env, hv1, b, ce, recCall =>
      match hcur : env prev.length with
      | none => False.elim (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; exact hv1)
      | some sGRaw =>
          have hNextEq : stepNextEnv env (.contract j hj u v huv hnon ch) =
              applyInsertEnv env.restrict j hj
                ((sGRaw.cast (graphAt_append_last prev _)).pullback (contractMap H.numV u v huv)) ch := by
            dsimp only [stepNextEnv]; rw [hcur]
          pass2HomStep hN M (hMprev H (List.mem_of_getElem? hj)) j hj
            (contractMap H.numV u v huv) (contract_hom H u v huv hnon) ch sGRaw hcur
            (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; exact hv1) b ce
            (fun b1 ce1 => hNextEq ▸ recCall b1 (hNextEq.symm ▸ ce1))
  | _, _, @StepPlan.hajosJoin _ j₁ j₂ G₁ G₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂,
      env, hv1, b, ce, recCall =>
      match hcur : env prev.length with
      | none => False.elim (by dsimp only [StepPlanValid] at hv1; rw [hcur] at hv1; exact hv1)
      | some sGRaw =>
          pass2JoinStep hN M (hMprev G₁ (List.mem_of_getElem? hj₁)) (hMprev G₂ (List.mem_of_getElem? hj₂))
            j₁ j₂ hj₁ hj₂ u₁ v₁ u₂ v₂ he₁ he₂ jr ch₁ ch₂ sGRaw hcur hv1 b ce recCall

/-- Pass 2: unified top-down guarded-coloring replay and bottom-up negated-activation unwind
across `tr` (`≤ gs.length * pass2StepBudget M` resolution steps). -/
def pass2Trace {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (M : Nat) :
    {gs : List HajosGraph} → {tr : HajosDAGTrace gs} → (tp : TracePlan tr) →
    (∀ H ∈ gs, H.numV ≤ M) →
    (env : SlotEnv gs) → TracePlanValid n raw env tp →
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) →
    CertEnv hN b env →
    Pass2TraceOut hN M b env
  | _, _, .nil, _, _, _, b, _ =>
      { out := b, up := by simp
        negActs := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
        mono := fun _ _ h => h }
  | _, _, @TracePlan.snoc prev _ _ _ sp rest, hM, env, hv, b, ce =>
      have hMprev : ∀ H ∈ prev, H.numV ≤ M := fun H hH => hM H (List.mem_append_left _ hH)
      pass2OneStep hN M hMprev sp env hv.1 b ce
        (fun b1 ce1 => pass2Trace hN M rest hMprev (stepNextEnv env sp) hv.2 b1 ce1)

/-! ## Section 4: Main `Hajos → ER` and `Hajos → EF` Polynomial Simulation Theorems -/

/-- Constructive compiler from any Hajós DAG proof `π : HajosDAGProof G` to an Extended Resolution
refutation `ERProof (threeColorCNF G)` with explicit cubic size bound `≤ 550 * (π.size + 1) ^ 3`. -/
def hajosToERWithBounds {G : HajosGraph} (π : HajosDAGProof G) :
    { π' : ERProof (threeColorCNF G) // π'.size ≤ 550 * (π.size + 1) ^ 3 } := by
  have hNot3 : ¬ Is3Colorable G := hajosDAGProof_sound π
  have h4le : 4 ≤ G.numV := four_le_numV_of_not_3colorable hNot3
  let n : Nat := 3 * G.numV
  have hnPos : 0 < n := by dsimp only [n]; omega
  let S : Nat := π.size
  have hS1 : 1 ≤ S := π.one_le_size
  have hLleS : π.graphs.length ≤ S := length_le_graphListSize π.graphs
  have hLpos : 0 < π.graphs.length := List.length_pos_of_ne_nil π.nonempty
  have hM : ∀ H ∈ π.graphs, H.numV ≤ S := fun H hH => by
    have h := mem_numV_le_graphListSize hH; dsimp only [S, HajosDAGProof.size]; omega
  have hLastGet : π.graphs[π.graphs.length - 1]? = some G := by
    rw [List.getElem?_eq_getElem (Nat.sub_lt hLpos Nat.one_pos),
      ← List.getLast_eq_getElem π.nonempty, π.last_eq]
  have hLastGraph : graphAt π.graphs (π.graphs.length - 1) = G := graphAt_eq_of_getElem? hLastGet
  let gb0 : GateBuf n := GateBuf.init n hnPos
  let rootSlot : LineWireSlot G :=
    ⟨wTrue n, fun v c => ((colorVar G.numV v c).val, true)⟩
  let rootEnv : SlotEnv π.graphs := fun i =>
    if hi : i = π.graphs.length - 1 then
      some (rootSlot.cast (by rw [hi, hLastGraph]))
    else none
  have hRootB : rootEnv.InBounds (n + gb0.raw.length) := fun i _ s hs => by
    dsimp only [rootEnv] at hs
    by_cases hi : i = π.graphs.length - 1
    · simp only [hi, ↓reduceDIte, Option.some.injEq] at hs
      subst hs
      refine lineWireSlot_cast_inBounds _ ⟨?_, fun v c => ?_⟩
      · dsimp only [rootSlot, wTrue, gb0, GateBuf.init]; rw [List.length_singleton]; omega
      · dsimp only [rootSlot, gb0, GateBuf.init]
        have hv := (colorVar G.numV v c).isLt; dsimp only [n]; omega
    · simp only [hi, ↓reduceDIte] at hs; cases hs
  let p1 := pass1Trace S π.trace hM gb0 rootEnv hRootB
  let rawF := p1.buf.raw
  let K := rawF.length
  have hKpos : 1 ≤ K := by
    have hle := extendsRaw_length_le p1.ext
    dsimp only [K, rawF, gb0, GateBuf.init] at hle ⊢
    rw [List.length_singleton] at hle; exact hle
  have hN : 0 < n + K := by omega
  have hRaw0 : rawF[0]? = some ((0, true), (0, false)) :=
    extendsRaw_getElem? p1.ext (by dsimp only [gb0, GateBuf.init]; rfl)
  let erDefs := rawF.map (rawGateToERDef hN)
  have hExtLen : erDefs.length = K := List.length_map _
  have hExtVal : erExtDefsValid n K 0 erDefs = true :=
    rawListValid_to_erExtDefsValid hN 0 rawF (by omega) p1.buf.valid
  let b0 := DAGResBuilder.empty (erExtendedCNF (threeColorCNF G) erDefs)
  let wTrueStep := emitWTrue (cnf := threeColorCNF G) hN hRaw0 b0
  let rootCertOut := emitRootGuardedCert (G := G) (raw := rawF) hN
    (rawWireToLit hN (wTrue n)) wTrueStep.out
  have hRootCert : GuardedColorCert rootCertOut.out G (rawWireToLit hN rootSlot.act)
      (fun v c => rawWireToLit hN (rootSlot.col v c)) := by
    have hColEq : (fun v c => rawWireToLit hN (rootSlot.col v c)) =
        (fun v c => liftLit K ⟨colorVar G.numV v c, true⟩) := by
      funext v c
      dsimp only [rootSlot, liftLit]
      rw [rawWireToLit_eq_of_lt hN _ (by have := (colorVar G.numV v c).isLt; dsimp only [n]; omega)]
      rfl
    rw [hColEq]; exact rootCertOut.cert
  let rootCE : CertEnv hN rootCertOut.out rootEnv := fun i _ s hs => by
    dsimp only [rootEnv] at hs
    by_cases hi : i = π.graphs.length - 1
    · simp only [hi, ↓reduceDIte, Option.some.injEq] at hs
      subst hs
      exact certOfSlotCast _ hRootCert
    · simp only [hi, ↓reduceDIte] at hs; cases hs
  let p2 := pass2Trace hN S p1.plan hM rootEnv p1.valid rootCertOut.out rootCE
  have hRootAtLast : rootEnv (π.graphs.length - 1) = some (rootSlot.cast hLastGraph.symm) := by
    dsimp only [rootEnv]; simp only [↓reduceDIte]
  let pNegTrue := p2.negActs (π.graphs.length - 1) (Nat.sub_lt hLpos Nat.one_pos)
    (rootSlot.cast hLastGraph.symm) hRootAtLast
  have hNegTrueC : p2.out.HasClause pNegTrue.1 [(rawWireToLit hN (wTrue n)).neg] :=
    hasClause_eq pNegTrue.2 (by rw [slotCast_act])
  have hPosTrueC : p2.out.HasClause wTrueStep.idx [rawWireToLit hN (wTrue n)] :=
    p2.mono _ _ (rootCertOut.mono _ _ wTrueStep.hasC)
  let finStep := dagPushResLit p2.out (rawWireToLit hN (wTrue n)) wTrueStep.idx pNegTrue.1
    [rawWireToLit hN (wTrue n)] [(rawWireToLit hN (wTrue n)).neg] []
    hPosTrueC hNegTrueC mem0 mem0 (sub1 inP) (sub1 inP)
  have hFinNe : finStep.out.steps ≠ [] := fun h => by
    have hlt := finStep.lt; rw [h] at hlt; exact Nat.not_lt_zero _ hlt
  let π' : ERProof (threeColorCNF G) :=
    { extCount := K
      extDefs := erDefs
      extLen := hExtLen
      extValid := hExtVal
      resProof :=
        { steps := finStep.out.steps
          valid := finStep.out.valid
          nonempty := hFinNe
          last_nil := finStep.lastEq hFinNe } }
  refine ⟨π', ?_⟩
  have hGltS : G.numV ≤ S := by have := π.numV_lt_size; dsimp only [S]; omega
  have hKle : K ≤ 1 + S * (9 + 18 * S) := by
    have h := p1.lenLe; dsimp only [gb0, GateBuf.init, List.length_singleton] at h
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLleS) 1)
  have hSsq : S ≤ S * S := Nat.le_mul_of_pos_left S hS1
  have hScu : S * S ≤ S * (S * S) := Nat.le_mul_of_pos_left (S * S) hS1
  have hK_S3 : K ≤ 28 * (S * (S * S)) := by
    have h1 : S * (9 + 18 * S) = 9 * S + 18 * (S * S) := by
      rw [Nat.mul_add, Nat.mul_comm S 9, ← Nat.mul_left_comm]
    rw [h1] at hKle
    have h2 : 1 ≤ S * (S * S) := Nat.le_trans hS1 (Nat.le_trans hSsq hScu)
    omega
  have hWt : wTrueStep.out.steps.length ≤ 3 := by
    have h := wTrueStep.up
    simpa only [b0, DAGResBuilder.empty, List.length_nil, Nat.zero_add] using h
  have hRc : rootCertOut.out.steps.length ≤ wTrueStep.out.steps.length + 14 * (S * (S * S)) := by
    have hGsq : G.numV * G.numV ≤ S * S := Nat.mul_le_mul hGltS hGltS
    have hm : G.numV * 2 + 3 * (G.numV * 2) + 3 * (G.numV * G.numV * 2) ≤ 14 * (S * (S * S)) := by
      have hmul : 3 * (G.numV * G.numV * 2) = 6 * (G.numV * G.numV) := by
        rw [Nat.mul_comm (G.numV * G.numV) 2, ← Nat.mul_assoc 3 2]
      rw [hmul]; omega
    exact Nat.le_trans rootCertOut.up (Nat.add_le_add_left hm _)
  have hP2 : p2.out.steps.length ≤ rootCertOut.out.steps.length + 480 * (S * (S * S)) := by
    have h := p2.up
    have hBud : pass2StepBudget S ≤ 480 * (S * S) := by
      dsimp only [pass2StepBudget]
      have h1sq : 1 ≤ S * S := Nat.le_trans hS1 hSsq
      omega
    have hmul : π.graphs.length * pass2StepBudget S ≤ S * (480 * (S * S)) :=
      Nat.mul_le_mul hLleS hBud
    rw [Nat.mul_left_comm] at hmul
    omega
  have hFin := finStep.up
  have hPow3 : (S + 1) ^ 3 = (S + 1) * ((S + 1) * (S + 1)) := by
    rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm ((S + 1) * (S + 1)) (S + 1)]
  have hS3_le : S * (S * S) ≤ (S + 1) ^ 3 := by
    rw [hPow3]
    exact Nat.mul_le_mul (Nat.le_succ S) (Nat.mul_le_mul (Nat.le_succ S) (Nat.le_succ S))
  have h1_le : 1 ≤ (S + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos S)
  dsimp only [π', ERProof.size, DAGResProof.size]
  dsimp only [S] at hK_S3 hRc hP2 hS3_le h1_le
  omega

/-- Constructive polynomial-size compiler from Hajós DAG proofs to Tseitin Extended Resolution. -/
def hajosToER {G : HajosGraph} (π : HajosDAGProof G) : ERProof (threeColorCNF G) :=
  (hajosToERWithBounds π).1

/-- **Pitassi–Urquhart (1995) Forward Simulation (`ER` `p`-Simulates Hajós):**
every `HajosDAGProof G` compiles constructively into an `ERProof (threeColorCNF G)` of size
`≤ 550 * (π.size + 1) ^ 3` (`[propext, Quot.sound]`). -/
theorem er_p_simulates_hajos {G : HajosGraph} (π : HajosDAGProof G) :
    (hajosToER π).size ≤ 550 * (π.size + 1) ^ 3 :=
  (hajosToERWithBounds π).2

/-- Constructive compiler from any Hajós DAG proof `π : HajosDAGProof G` to a Cook–Reckhow
Extended Frege refutation `EFProof (threeColorCNF G)` (via `erToEF ∘ hajosToER`). -/
def hajosToEF {G : HajosGraph} (π : HajosDAGProof G) : EFProof (threeColorCNF G) :=
  erToEF (hajosToER π)

private theorem erInputZ_bound {G : HajosGraph} (π : HajosDAGProof G) :
    (hajosToER π).size + cnfSize (threeColorCNF G) + 3 * G.numV + 2 ≤
      600 * (π.size + 1) ^ 3 := by
  have hER := er_p_simulates_hajos π
  have hCNF := threeColorCNF_size_bound G
  have hG : G.numV ≤ π.size := by have := π.numV_lt_size; omega
  have hP1 : π.size + 1 ≤ (π.size + 1) ^ 3 := by
    have hpos : 1 ≤ (π.size + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    calc π.size + 1 = (π.size + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (π.size + 1) * (π.size + 1) ^ 2 := Nat.mul_le_mul_left _ hpos
      _ = (π.size + 1) ^ 2 * (π.size + 1) := Nat.mul_comm _ _
      _ = (π.size + 1) ^ 3 := (Nat.pow_succ (π.size + 1) 2).symm
  have hP2 : (π.size + 1) * (π.size + 1) ≤ (π.size + 1) ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hGsq : G.numV * G.numV ≤ (π.size + 1) * (π.size + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1 : 1 ≤ (π.size + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  omega

/-- **Pitassi–Urquhart (1995) Forward Step-Size Simulation (`EF` `p`-Simulates Hajós in Steps):**
there exist fixed constants `C, d` such that every `HajosDAGProof G` compiles constructively into
an `EFProof (threeColorCNF G)` with step count `≤ C * (π.size + 1) ^ d`. -/
theorem ef_p_simulates_hajos_steps :
    ∃ C d : Nat, ∀ {G : HajosGraph} (π : HajosDAGProof G),
      ∃ π' : EFProof (threeColorCNF G), π'.size ≤ C * (π.size + 1) ^ d := by
  obtain ⟨c1, d1, hSim⟩ := ef_p_simulates_er_steps
  refine ⟨c1 * 600 ^ d1, 3 * d1, fun {G} π => ?_⟩
  obtain ⟨π', hπ'⟩ := hSim (hajosToER π)
  refine ⟨π', ?_⟩
  have hZ := erInputZ_bound π
  have hpow := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left hZ d1)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hpow
  exact Nat.le_trans hπ' hpow

/-- **Pitassi–Urquhart (1995) Forward Symbol-Size Simulation (`EF` `p`-Simulates Hajós):**
there exist fixed constants `C, d` such that every `HajosDAGProof G` compiles constructively into
a Cook–Reckhow `EFProof (threeColorCNF G)` with AST symbol size `≤ C * (π.size + 1) ^ d`. -/
theorem ef_p_simulates_hajos :
    ∃ C d : Nat, ∀ {G : HajosGraph} (π : HajosDAGProof G),
      ∃ π' : EFProof (threeColorCNF G), π'.symbolSize ≤ C * (π.size + 1) ^ d := by
  obtain ⟨c1, d1, hSim⟩ := ef_p_simulates_er
  refine ⟨c1 * 600 ^ d1, 3 * d1, fun {G} π => ?_⟩
  obtain ⟨π', hπ'⟩ := hSim (hajosToER π)
  refine ⟨π', ?_⟩
  have hZ := erInputZ_bound π
  have hpow := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left hZ d1)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hpow
  exact Nat.le_trans hπ' hpow

end PNP.HajosEF
