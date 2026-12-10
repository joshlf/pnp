/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedCook74ReductionBase

/-!
# Clocked Cook (1974) Log-Space Transducer: Setup, Source, and Target Phases

Constructs the uniform 5-worktape log-space transducer `tsMT` for Stephen Cook's (1974)
reduction (`doi:10.1016/s0022-0000(74)80046-2`) and verifies Phases 1–3 (`ts_setup_phase1_sim`
and `ts_phase23_sim`), emitting the vertex count prefix and the `S`/`T` bitvectors.
-/

set_option autoImplicit false

namespace PNP.ClockedCook74ReductionEvalPhases

open PNP.ClockedCook74SpaceTimeTMRepairCore
open PNP.ClockedCook74PathSystemsCompletenessCore
open PNP.ClockedCook74ReductionBase
open PNP.Cook74PathSystemCore
open PNP.Cook74PCompletenessAndTradeoffTheorem
open PNP.Hart78LogSpaceTransducerAndPadCore hiding Word LogSpaceFn InLogSpace LogSpaceRed
  pigeonhole_nat

section Cook74StToPathSystemEvalPhases

/-! ### Uniform Log-Space Transducer `tsMT` for `encodePathSystem ∘ stToPathSystem` -/

private def pkB (b : Bool) (r : Nat) : Nat := (if b then 1 else 0) + 2 * r
@[simp] private theorem pkB_mod (b : Bool) (r : Nat) : decide (pkB b r % 2 = 1) = b := by
  cases b <;> simp [pkB]
@[simp] private theorem pkB_div (b : Bool) (r : Nat) : pkB b r / 2 = r := by
  cases b
  · simp [pkB]
  · simp [pkB]; omega
private theorem pkB_lt {b : Bool} {r k : Nat} (hr : r < 2 ^ k) : pkB b r < 2 ^ (k + 1) := by
  rw [Nat.pow_succ]; cases b <;> simp [pkB] <;> omega

/-- Construct a 5-element vector `Fin 5 → α`. -/
def vec5 {α : Type} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4
/-- Projection `0` of `vec5`. -/
@[simp] theorem vec5_0 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 0 = a0 := rfl
/-- Projection `1` of `vec5`. -/
@[simp] theorem vec5_1 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 1 = a1 := rfl
/-- Projection `2` of `vec5`. -/
@[simp] theorem vec5_2 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 2 = a2 := rfl
/-- Projection `3` of `vec5`. -/
@[simp] theorem vec5_3 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 3 = a3 := rfl
/-- Projection `4` of `vec5`. -/
@[simp] theorem vec5_4 {α : Type} (a0 a1 a2 a3 a4 : α) : vec5 a0 a1 a2 a3 a4 4 = a4 := rfl

/-- Pointwise extensionality for `Fin 5 → α` vectors. -/
theorem vec5_ext {α : Type} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

private class FinEnc (α : Type) where
  bnd : Nat
  hpos : 0 < bnd
  enc : α → Nat
  dec : Nat → α
  lt : ∀ a, enc a < bnd
  inv : ∀ a, dec (enc a) = a

private instance : FinEnc Unit where
  bnd := 1; hpos := by decide
  enc _ := 0; dec _ := ()
  lt _ := by decide
  inv _ := rfl

private instance : FinEnc Bool where
  bnd := 2; hpos := by decide
  enc b := if b then 1 else 0; dec n := decide (n = 1)
  lt b := by cases b <;> decide
  inv b := by cases b <;> decide

private instance (n : Nat) [NeZero n] : FinEnc (Fin n) where
  bnd := n; hpos := Nat.pos_of_ne_zero (NeZero.ne n)
  enc x := x.val; dec k := ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  lt x := x.isLt; inv x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

private instance (k : Nat) : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩

private instance (α β : Type) [FinEnc α] [FinEnc β] : FinEnc (α × β) where
  bnd := FinEnc.bnd α * FinEnc.bnd β
  hpos := Nat.mul_pos (FinEnc.hpos (α := α)) (FinEnc.hpos (α := β))
  enc p := FinEnc.enc p.1 * FinEnc.bnd β + FinEnc.enc p.2
  dec k := (FinEnc.dec (k / FinEnc.bnd β), FinEnc.dec (k % FinEnc.bnd β))
  lt p := by have h1 := FinEnc.lt p.1; have h2 := FinEnc.lt p.2; nlinarith
  inv p := by
    have h := cmp_mul_add_div_mod (FinEnc.hpos (α := β)) (FinEnc.lt p.2) (k := FinEnc.enc p.1)
    exact Prod.ext (by rw [h.1, FinEnc.inv]) (by rw [h.2, FinEnc.inv])

private instance (α β : Type) [FinEnc α] [FinEnc β] : FinEnc (α ⊕ β) where
  bnd := FinEnc.bnd α + FinEnc.bnd β
  hpos := Nat.add_pos_left (FinEnc.hpos (α := α)) _
  enc | .inl a => FinEnc.enc a | .inr b => FinEnc.bnd α + FinEnc.enc b
  dec k := if k < FinEnc.bnd α then .inl (FinEnc.dec k) else .inr (FinEnc.dec (k - FinEnc.bnd α))
  lt | .inl a => lt_of_lt_of_le (FinEnc.lt a) (Nat.le_add_right _ _)
     | .inr b => Nat.add_lt_add_left (FinEnc.lt b) _
  inv | .inl a => by simp [FinEnc.lt a, FinEnc.inv]
      | .inr b => by simp [Nat.not_lt_of_ge (Nat.le_add_right _ _), FinEnc.inv]

@[instance_reducible]
private def equivFinEnc {α β : Type} [FinEnc β] (toF : α → β) (ofF : β → α)
    (hl : ∀ a, ofF (toF a) = a) : FinEnc α where
  bnd := FinEnc.bnd β; hpos := FinEnc.hpos (α := β)
  enc a := FinEnc.enc (toF a); dec k := ofF (FinEnc.dec k)
  lt a := FinEnc.lt (toF a); inv a := by simp [FinEnc.inv, hl]

/-- Map a Boolean bit to its 8-symbol work-tape alphabet token (`1` or `2`). -/
def tsBitSym (b : Bool) : Fin 8 := if b then ⟨2, by decide⟩ else ⟨1, by decide⟩

/-- Place an LSB bit list onto cells `1..len` of a work tape surrounded by blanks. -/
def tsBitsTape (bs : List Bool) (j : Nat) : Fin 8 :=
  match j with
  | 0 => ⟨0, by decide⟩
  | k + 1 => match bs[k]? with | none => ⟨0, by decide⟩ | some b => tsBitSym b

/-- Cell `0` of `tsBitsTape bs` is blank (`0`). -/
theorem tsBitsTape_zero (bs : List Bool) : tsBitsTape bs 0 = ⟨0, by decide⟩ := rfl
/-- Cell `bs.length + 1` of `tsBitsTape bs` is blank (`0`). -/
theorem tsBitsTape_end (bs : List Bool) : tsBitsTape bs (bs.length + 1) = ⟨0, by decide⟩ := by
  simp [tsBitsTape]
private theorem tsBitsTape_at {bs : List Bool} {k : Nat} (hk : k < bs.length) :
    tsBitsTape bs (k + 1) = tsBitSym bs[k] := by simp [tsBitsTape, hk]
/-- Every cell in `1..bs.length` of `tsBitsTape bs` is nonzero. -/
theorem tsBitsTape_ne_zero {bs : List Bool} {j : Nat} (hj1 : 1 ≤ j) (hj2 : j ≤ bs.length) :
    tsBitsTape bs j ≠ ⟨0, by decide⟩ := by
  cases j with | zero => omega | succ k => rw [tsBitsTape_at (by omega)]; cases bs[k] <;> decide

/-- Read-only field-marker tape (`1..6`) partitioning packed node fields on work tapes `0..2`. -/
def tsMapTape (M : ClockedSpaceTimeTM) (c d n j : Nat) : Fin 8 :=
  let W := tsWidth c d n; let kQ := tsQBits M; let kG := tsABits M
  if j = 0 then ⟨0, by decide⟩
  else if j = 1 then ⟨1, by decide⟩
  else if j ≤ 1 + W then ⟨2, by decide⟩
  else if j ≤ 1 + 2 * W then ⟨3, by decide⟩
  else if j ≤ 1 + 3 * W then ⟨4, by decide⟩
  else if j ≤ 1 + 3 * W + kQ then ⟨5, by decide⟩
  else if j ≤ 1 + 3 * W + kQ + kG then ⟨6, by decide⟩
  else ⟨0, by decide⟩

/-- Field markers `1..tsNodeBits` on `tsMapTape` are nonzero. -/
theorem tsMapTape_ne_zero (M : ClockedSpaceTimeTM) (c d n j : Nat)
    (h1 : 1 ≤ j) (h2 : j ≤ tsNodeBits M c d n) : tsMapTape M c d n j ≠ ⟨0, by decide⟩ := by
  dsimp only [tsMapTape, tsNodeBits] at h2 ⊢
  split_ifs <;> first | decide | omega

private theorem tsScanBitsAcc : ∀ (bs : List Bool) (acc k : Nat),
    bs.foldl (fun (p : Nat × Nat) b => (p.1 + (if b then 2 ^ p.2 else 0), p.2 + 1)) (acc, k) =
      (acc + 2 ^ k * bitsVal bs, k + bs.length)
  | [], acc, k => by simp [bitsVal]
  | b :: bs, acc, k => by
      dsimp only [List.foldl, bitsVal]
      rw [tsScanBitsAcc bs (acc + if b then 2 ^ k else 0) (k + 1), Nat.pow_succ]
      cases b
      · exact Prod.ext (by simp; ring) (by simp; omega)
      · exact Prod.ext (by simp; ring) (by simp; omega)

/-- Compact 25-bit control record accumulated during one pass over `(u, v, w)`. -/
structure TsRelFlags where
  kU : Bool := false
  kV : Bool := false
  kW : Bool := false
  aU_0 : Bool := true
  qV_0 : Bool := true
  f0VU : Bool := true
  f0W_succ : Bool := true
  f0W_c : Bool := true
  f0U_allT : Bool := true
  f1V_0 : Bool := true
  f1W_0 : Bool := true
  f1W_U : Bool := true
  f1W_succ : Bool := true
  f1W_c : Bool := true
  f1U_succ : Bool := true
  f1U_c : Bool := true
  f2U_0 : Bool := true
  f2W_0 : Bool := true
  f2VU : Bool := true
  f2WV : Bool := true
  f2WU : Bool := true
  f2W_succ : Bool := true
  f2W_c : Bool := true
  f2U_succ : Bool := true
  f2U_c : Bool := true
  deriving DecidableEq

private def pk5 (a b c d e : Bool) : Fin 32 :=
  ⟨pkB a (pkB b (pkB c (pkB d (pkB e 0)))), pkB_lt (pkB_lt (pkB_lt (pkB_lt (pkB_lt (by decide : 0 < 2 ^ 0)))))⟩

private instance : FinEnc TsRelFlags :=
  let bit := fun (n : Fin 32) (k : Nat) => decide ((n.val / 2 ^ k) % 2 = 1)
  let un5 : Fin 32 → Bool × Bool × Bool × Bool × Bool := fun n =>
    (bit n 0, bit n 1, bit n 2, bit n 3, bit n 4)
  let encF : TsRelFlags → (Fin 32 × Fin 32) × (Fin 32 × Fin 32) × Fin 32 := fun f =>
    ((pk5 f.kU f.kV f.kW f.aU_0 f.qV_0, pk5 f.f0VU f.f0W_succ f.f0W_c f.f0U_allT f.f1V_0),
     (pk5 f.f1W_0 f.f1W_U f.f1W_succ f.f1W_c f.f1U_succ, pk5 f.f1U_c f.f2U_0 f.f2W_0 f.f2VU f.f2WV),
     pk5 f.f2WU f.f2W_succ f.f2W_c f.f2U_succ f.f2U_c)
  let decF : (Fin 32 × Fin 32) × (Fin 32 × Fin 32) × Fin 32 → TsRelFlags := fun ((n0, n1), (n2, n3), n4) =>
    let (kU, kV, kW, aU_0, qV_0) := un5 n0
    let (f0VU, f0W_succ, f0W_c, f0U_allT, f1V_0) := un5 n1
    let (f1W_0, f1W_U, f1W_succ, f1W_c, f1U_succ) := un5 n2
    let (f1U_c, f2U_0, f2W_0, f2VU, f2WV) := un5 n3
    let (f2WU, f2W_succ, f2W_c, f2U_succ, f2U_c) := un5 n4
    ⟨kU, kV, kW, aU_0, qV_0, f0VU, f0W_succ, f0W_c, f0U_allT, f1V_0, f1W_0, f1W_U, f1W_succ,
     f1W_c, f1U_succ, f1U_c, f2U_0, f2W_0, f2VU, f2WV, f2WU, f2W_succ, f2W_c, f2U_succ, f2U_c⟩
  have hun5 : ∀ a b c d e, un5 (pk5 a b c d e) = (a, b, c, d, e) := by
    intro a b c d e; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
  equivFinEnc encF decF (fun f => by
    rcases f with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12,
      x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24⟩
    dsimp only [decF, encF]; rw [hun5, hun5, hun5, hun5, hun5])

/-- Compress the 4-way input-symbol dependence of `tsRelPred` into a 4-bit lookup table. -/
def tsRelEvalTable (M : ClockedSpaceTimeTM) (fl : TsRelFlags) (qU qW aV aW : Nat) : Fin 16 :=
  let evalSym := fun sym : TapeSym =>
    if hqU : qU < M.numStates then
      if haV : aV < M.numWorkSym then
        let baseOK := fl.kU && (!fl.kV) && fl.aU_0 && fl.f1V_0 && fl.qV_0 &&
          fl.f0VU && (fl.f0W_succ && !fl.f0W_c) && (!fl.f0U_allT)
        if baseOK then
          let qF : Fin M.numStates := ⟨qU, hqU⟩; let aF : Fin M.numWorkSym := ⟨aV, haV⟩
          if M.haltedState qF then
            if fl.kW then (aW == 0) && (qW == qU) && fl.f1W_U && fl.f2WU && fl.f2VU
            else fl.f1W_0 && (qW == 0) && fl.f2WV && (aW == aV)
          else
            let res := M.delta qF sym aF
            let mv1 := match res.2.1 with
              | .stay => fl.f1W_U
              | .right => if sym == .rightEnd then fl.f1W_U else (fl.f1W_succ && !fl.f1W_c)
              | .left => if sym == .leftEnd then fl.f1W_0 else (fl.f1U_succ && !fl.f1U_c)
            let mv2 := match res.2.2.2 with
              | .stay => fl.f2WU
              | .right => fl.f2W_succ && !fl.f2W_c
              | .left => if fl.f2U_0 then fl.f2W_0 else (fl.f2U_succ && !fl.f2U_c)
            if fl.kW then fl.f2VU && (aW == 0) && (qW == res.1.val) && mv1 && mv2
            else fl.f1W_0 && (qW == 0) && fl.f2WV && (if fl.f2VU then aW == res.2.2.1.val else aW == aV)
        else false
      else false
    else false
  let v := pkB (evalSym .leftEnd) (pkB (evalSym (.bit false))
    (pkB (evalSym (.bit true)) (pkB (evalSym .rightEnd) 0)))
  ⟨v, pkB_lt (pkB_lt (pkB_lt (pkB_lt (by decide : 0 < 2 ^ 0))))⟩

/-- Look up a `TapeSym` result bit inside a 4-bit `Fin 16` table. -/
def tsTblLookup (tbl : Fin 16) : TapeSym → Bool
  | .leftEnd => decide (tbl.val % 2 = 1)
  | .bit false => decide ((tbl.val / 2) % 2 = 1)
  | .bit true => decide ((tbl.val / 4) % 2 = 1)
  | .rightEnd => decide ((tbl.val / 8) % 2 = 1)

/-- Exact correspondence between `tsTblLookup (tsRelEvalTable ...)` and node relation checks. -/
theorem tsTblLookup_eval (M : ClockedSpaceTimeTM) (fl : TsRelFlags) (qU qW aV aW : Nat)
    (sym : TapeSym) :
    tsTblLookup (tsRelEvalTable M fl qU qW aV aW) sym =
      if hqU : qU < M.numStates then
        if haV : aV < M.numWorkSym then
          let baseOK := fl.kU && (!fl.kV) && fl.aU_0 && fl.f1V_0 && fl.qV_0 &&
            fl.f0VU && (fl.f0W_succ && !fl.f0W_c) && (!fl.f0U_allT)
          if baseOK then
            let qF : Fin M.numStates := ⟨qU, hqU⟩; let aF : Fin M.numWorkSym := ⟨aV, haV⟩
            if M.haltedState qF then
              if fl.kW then (aW == 0) && (qW == qU) && fl.f1W_U && fl.f2WU && fl.f2VU
              else fl.f1W_0 && (qW == 0) && fl.f2WV && (aW == aV)
            else
              let res := M.delta qF sym aF
              let mv1 := match res.2.1 with
                | .stay => fl.f1W_U
                | .right => if sym == .rightEnd then fl.f1W_U else (fl.f1W_succ && !fl.f1W_c)
                | .left => if sym == .leftEnd then fl.f1W_0 else (fl.f1U_succ && !fl.f1U_c)
              let mv2 := match res.2.2.2 with
                | .stay => fl.f2WU
                | .right => fl.f2W_succ && !fl.f2W_c
                | .left => if fl.f2U_0 then fl.f2W_0 else (fl.f2U_succ && !fl.f2U_c)
              if fl.kW then fl.f2VU && (aW == 0) && (qW == res.1.val) && mv1 && mv2
              else fl.f1W_0 && (qW == 0) && fl.f2WV && (if fl.f2VU then aW == res.2.2.1.val else aW == aV)
          else false
        else false
      else false := by
  cases sym with
  | leftEnd => simp only [tsRelEvalTable, tsTblLookup, pkB_mod]
  | bit b =>
      cases b
      · simp only [tsRelEvalTable, tsTblLookup, pkB_div, pkB_mod]
      · simp only [tsRelEvalTable, tsTblLookup]
        rw [show (4 : Nat) = 2 * 2 by rfl, ← Nat.div_div_eq_div_mul]
        simp only [pkB_div, pkB_mod]
  | rightEnd =>
      simp only [tsRelEvalTable, tsTblLookup]
      rw [show (8 : Nat) = 2 * 2 * 2 by rfl, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      simp only [pkB_div, pkB_mod]

/-- Bounded setup counter ceiling for `TsAct.setup`. -/
def tsSetupCntCap (M : ClockedSpaceTimeTM) (c d : Nat) : Nat :=
  max (c + d + 5) (max d (max (tsQBits M) (tsABits M))) + 1
private instance (M : ClockedSpaceTimeTM) (c d : Nat) : NeZero (tsSetupCntCap M c d) :=
  ⟨by dsimp only [tsSetupCntCap]; omega⟩

/-- Finite action-state alphabet of the 5-worktape log-space transducer `tsMT`. -/
inductive TsAct (M : ClockedSpaceTimeTM) (c d : Nat)
  | setup (sub : Fin 13) (blk : Fin 3) (cnt : Fin (tsSetupCntCap M c d))
  | setupRew4 | emitOnes | emitDelim
  | evalST (isT hdr kF f0Z f0T f1Z f2Z : Bool)
      (qP : Fin (tsQBits M + 1)) (aP : Fin (tsABits M + 1))
      (qV : Fin (2 ^ tsQBits M)) (aV : Fin (2 ^ tsABits M))
  | evalSTRew (isT b : Bool)
  | relSweep (hdr : Bool) (fl : TsRelFlags)
      (qP : Fin (tsQBits M + 1)) (aP : Fin (tsABits M + 1))
      (qU qW : Fin (2 ^ tsQBits M)) (aV aW : Fin (2 ^ tsABits M))
  | relRew5 (tbl : Fin 16)
  | relDec (sub : Fin 2) (tbl : Fin 16)
  | relClearRight (out : Bool) | relClearLeft (out : Bool) | relRewIn (out : Bool)
  | incTape (tape : Fin 3) (ret0 retC : Fin 8)
  | incRew (tape : Fin 3) (ret : Fin 8)

private def pk7 (a b c d e f g : Bool) : Fin 128 :=
  ⟨pkB a (pkB b (pkB c (pkB d (pkB e (pkB f (pkB g 0)))))),
    pkB_lt (pkB_lt (pkB_lt (pkB_lt (pkB_lt (pkB_lt (pkB_lt (by decide : 0 < 2 ^ 0)))))))⟩

private abbrev TsActLeft (M : ClockedSpaceTimeTM) (c d : Nat) :=
  (Fin 13 × (Fin 3 × Fin (tsSetupCntCap M c d))) ⊕ (Fin 3 ⊕ (Bool × Bool))

private abbrev TsActMid (M : ClockedSpaceTimeTM) :=
  (Fin 128 × (Fin (tsQBits M + 1) × Fin (tsABits M + 1)) × (Fin (2 ^ tsQBits M) × Fin (2 ^ tsABits M))) ⊕
  ((Bool × TsRelFlags) × ((Fin (tsQBits M + 1) × Fin (tsABits M + 1)) ×
    ((Fin (2 ^ tsQBits M) × Fin (2 ^ tsQBits M)) × (Fin (2 ^ tsABits M) × Fin (2 ^ tsABits M)))))

private abbrev TsActRight :=
  (Fin 16 ⊕ (Fin 2 × Fin 16)) ⊕ ((Fin 3 × Bool) ⊕ ((Fin 3 × (Fin 8 × Fin 8)) ⊕ (Fin 3 × Fin 8)))

private abbrev TsActSum (M : ClockedSpaceTimeTM) (c d : Nat) :=
  TsActLeft M c d ⊕ (TsActMid M ⊕ TsActRight)

private instance (M : ClockedSpaceTimeTM) (c d : Nat) : FinEnc (TsAct M c d) :=
  let b7 := fun (n : Fin 128) (k : Nat) => decide ((n.val / 2 ^ k) % 2 = 1)
  have hpk7 : ∀ a b c d e f g,
      (b7 (pk7 a b c d e f g) 0, b7 (pk7 a b c d e f g) 1, b7 (pk7 a b c d e f g) 2,
       b7 (pk7 a b c d e f g) 3, b7 (pk7 a b c d e f g) 4, b7 (pk7 a b c d e f g) 5,
       b7 (pk7 a b c d e f g) 6) = (a, b, c, d, e, f, g) := by
    intro a b c d e f g
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl
  equivFinEnc (β := TsActSum M c d)
    (fun
      | .setup s b k => .inl (.inl (s, (b, k)))
      | .setupRew4 => .inl (.inr (.inl 0))
      | .emitOnes => .inl (.inr (.inl 1))
      | .emitDelim => .inl (.inr (.inl 2))
      | .evalSTRew isT b => .inl (.inr (.inr (isT, b)))
      | .evalST isT hdr kF f0Z f0T f1Z f2Z qP aP qV aV =>
          .inr (.inl (.inl (pk7 isT hdr kF f0Z f0T f1Z f2Z, (qP, aP), (qV, aV))))
      | .relSweep hdr fl qP aP qU qW aV aW =>
          .inr (.inl (.inr ((hdr, fl), ((qP, aP), ((qU, qW), (aV, aW))))))
      | .relRew5 tbl => .inr (.inr (.inl (.inl tbl)))
      | .relDec s tbl => .inr (.inr (.inl (.inr (s, tbl))))
      | .relClearRight b => .inr (.inr (.inr (.inl (0, b))))
      | .relClearLeft b => .inr (.inr (.inr (.inl (1, b))))
      | .relRewIn b => .inr (.inr (.inr (.inl (2, b))))
      | .incTape t r0 rc => .inr (.inr (.inr (.inr (.inl (t, (r0, rc))))))
      | .incRew t r => .inr (.inr (.inr (.inr (.inr (t, r))))))
    (fun
      | .inl (.inl (s, (b, k))) => .setup s b k
      | .inl (.inr (.inl ⟨0, _⟩)) => .setupRew4
      | .inl (.inr (.inl ⟨1, _⟩)) => .emitOnes
      | .inl (.inr (.inl ⟨_, _⟩)) => .emitDelim
      | .inl (.inr (.inr (isT, b))) => .evalSTRew isT b
      | .inr (.inl (.inl (n7, (qP, aP), (qV, aV)))) =>
          .evalST (b7 n7 0) (b7 n7 1) (b7 n7 2) (b7 n7 3) (b7 n7 4) (b7 n7 5) (b7 n7 6) qP aP qV aV
      | .inr (.inl (.inr ((hdr, fl), ((qP, aP), ((qU, qW), (aV, aW)))))) =>
          .relSweep hdr fl qP aP qU qW aV aW
      | .inr (.inr (.inl (.inl tbl))) => .relRew5 tbl
      | .inr (.inr (.inl (.inr (s, tbl)))) => .relDec s tbl
      | .inr (.inr (.inr (.inl (⟨0, _⟩, b)))) => .relClearRight b
      | .inr (.inr (.inr (.inl (⟨1, _⟩, b)))) => .relClearLeft b
      | .inr (.inr (.inr (.inl (_, b)))) => .relRewIn b
      | .inr (.inr (.inr (.inr (.inl (t, (r0, rc)))))) => .incTape t r0 rc
      | .inr (.inr (.inr (.inr (.inr (t, r))))) => .incRew t r)
    (fun s => by
      cases s with
      | evalST a b c d e f g qP aP qV aV =>
          have h := hpk7 a b c d e f g
          injection h with h0 h12; injection h12 with h1 h23; injection h23 with h2 h34
          injection h34 with h3 h45; injection h45 with h4 h56; injection h56 with h5 h6
          dsimp only; rw [h0, h1, h2, h3, h4, h5, h6]
      | _ => rfl)

/-- Complete control-state inductive of `tsMT` (`init`, `halt`, `rej`, or `act`). -/
inductive TsSt (M : ClockedSpaceTimeTM) (c d : Nat) | init | halt | rej | act (a : TsAct M c d)

/-- Encode `TsSt` as a natural number state index of `tsMT`. -/
def tsToNat {M : ClockedSpaceTimeTM} {c d : Nat} : TsSt M c d → Nat
  | .init => 0 | .halt => 1 | .rej => 2 | .act a => FinEnc.enc a + 3
private def tsOfNat (M : ClockedSpaceTimeTM) (c d : Nat) : Nat → TsSt M c d
  | 0 => .init | 1 => .halt | 2 => .rej | n + 3 => .act (FinEnc.dec n)
private theorem tsOfNat_tsToNat {M : ClockedSpaceTimeTM} {c d : Nat} (s : TsSt M c d) :
    tsOfNat M c d (tsToNat s) = s := by
  cases s with
  | init => rfl
  | halt => rfl
  | rej => rfl
  | act a => simp [tsToNat, tsOfNat, FinEnc.inv]
private theorem tsToNat_lt {M : ClockedSpaceTimeTM} {c d : Nat} (s : TsSt M c d) :
    tsToNat s < FinEnc.bnd (TsAct M c d) + 3 := by
  cases s with
  | init => exact Nat.zero_lt_succ _
  | halt => exact Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_left _ _)
  | rej => exact Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_add_left _ _)
  | act a => exact Nat.add_lt_add_right (FinEnc.lt a) 3

private def tsStayW (w : Fin 5 → Fin 8) : Fin 5 → Fin 8 × HeadMove := fun i => (w i, .stay)

/-- Return-label jump table for shared binary-counter increment subroutines. -/
def tsJumpRet (M : ClockedSpaceTimeTM) (c d : Nat) : Fin 8 → TsSt M c d
  | ⟨0, _⟩ => .act .emitOnes
  | ⟨1, _⟩ => .act .emitDelim
  | ⟨2, _⟩ => .act (.evalST false true false true true true true 0 0 0 0)
  | ⟨3, _⟩ => .act (.evalST true true false true true true true 0 0 0 0)
  | ⟨4, _⟩ => .act (.relSweep true {} 0 0 0 0 0 0)
  | ⟨5, _⟩ => .act (.incTape 1 4 6)
  | ⟨6, _⟩ => .act (.incTape 0 4 7)
  | ⟨_, _⟩ => .halt

/-- Deterministic transition function for active states of `tsMT`. -/
def tsDeltaAct (M : ClockedSpaceTimeTM) (c d : Nat) (st : TsAct M c d)
    (inS : TapeSym) (w : Fin 5 → Fin 8) :
    TsSt M c d × HeadMove × (Fin 5 → Fin 8 × HeadMove) × Option Bool :=
  let mkSetup := fun (sub : Nat) (h : sub < 13) (blk : Fin 3) (cnt : Nat) =>
    TsSt.act (.setup ⟨sub, h⟩ blk ⟨min cnt (tsSetupCntCap M c d - 1), by dsimp only [tsSetupCntCap]; omega⟩)
  let wr04 := fun (s3 : Fin 8) (m3 : HeadMove) (tag : Fin 8) =>
    vec5 (⟨1, by decide⟩, HeadMove.right) (⟨1, by decide⟩, HeadMove.right)
      (⟨1, by decide⟩, HeadMove.right) (s3, m3) (tag, HeadMove.right)
  let mv3 := fun (s3 : Fin 8) (m3 : HeadMove) =>
    vec5 (w 0, HeadMove.stay) (w 1, HeadMove.stay) (w 2, HeadMove.stay) (s3, m3) (w 4, HeadMove.stay)
  match st with
  | .setup sub blk cnt =>
      match sub.val with
      | 11 => (mkSetup 0 (by decide) 0 0, .stay, mv3 ⟨2, by decide⟩ .stay, none)
      | 0 => if inS == .rightEnd then (mkSetup 3 (by decide) 0 0, .left, tsStayW w, none)
             else (mkSetup 1 (by decide) 0 0, .right, tsStayW w, none)
      | 1 => if w 3 == ⟨2, by decide⟩ then (mkSetup 1 (by decide) 0 0, .stay, mv3 ⟨1, by decide⟩ .right, none)
             else (mkSetup 2 (by decide) 0 0, .stay, mv3 ⟨2, by decide⟩ .left, none)
      | 2 => if w 3 == ⟨0, by decide⟩ then (mkSetup 0 (by decide) 0 0, .stay, mv3 (w 3) .right, none)
             else (mkSetup 2 (by decide) 0 0, .stay, mv3 (w 3) .left, none)
      | 3 => if inS == .leftEnd then (mkSetup 12 (by decide) 0 0, .stay,
               vec5 (w 0, .right) (w 1, .right) (w 2, .right) (w 3, .stay) (w 4, .right), none)
             else (mkSetup 3 (by decide) 0 0, .left, tsStayW w, none)
      | 12 => (mkSetup 4 (by decide) 0 (c + d + 5), .stay, wr04 (w 3) .stay ⟨1, by decide⟩, none)
      | 4 => match cnt.val with
          | 0 => (mkSetup 5 (by decide) blk d, .stay, tsStayW w, none)
          | k + 1 => (mkSetup 4 (by decide) blk k, .stay, wr04 (w 3) .stay ⟨blk.val + 2, by omega⟩, none)
      | 5 => if w 3 == ⟨0, by decide⟩ then (mkSetup 6 (by decide) blk cnt.val, .stay, mv3 (w 3) .left, none)
             else (mkSetup 5 (by decide) blk cnt.val, .stay, wr04 (w 3) .right ⟨blk.val + 2, by omega⟩, none)
      | 6 => if w 3 == ⟨0, by decide⟩ then
               let nxt := match cnt.val with
                 | k + 1 => mkSetup 5 (by decide) blk k
                 | 0 => if h : blk.val < 2 then mkSetup 4 (by decide) ⟨blk.val + 1, by omega⟩ (c + d + 5)
                        else mkSetup 7 (by decide) 0 (tsQBits M)
               (nxt, .stay, mv3 (w 3) .right, none)
             else (mkSetup 6 (by decide) blk cnt.val, .stay, mv3 (w 3) .left, none)
      | 7 => match cnt.val with
          | 0 => (mkSetup 8 (by decide) 0 (tsABits M), .stay, tsStayW w, none)
          | k + 1 => (mkSetup 7 (by decide) 0 k, .stay, wr04 (w 3) .stay ⟨5, by decide⟩, none)
      | 8 => match cnt.val with
          | 0 => (mkSetup 9 (by decide) 0 0, .stay, tsStayW w, none)
          | k + 1 => (mkSetup 8 (by decide) 0 k, .stay, wr04 (w 3) .stay ⟨6, by decide⟩, none)
      | 9 => if w 3 == ⟨0, by decide⟩ then (mkSetup 10 (by decide) 0 0, .stay, mv3 (w 3) .left, none)
             else (mkSetup 9 (by decide) 0 0, .stay, mv3 (w 3) .right, none)
      | _ => if w 3 == ⟨0, by decide⟩ then (.act .setupRew4, .stay,
               vec5 (w 0, .left) (w 1, .left) (w 2, .left) (w 3, .right) (w 4, .left), none)
             else (mkSetup 10 (by decide) 0 0, .stay, mv3 ⟨0, by decide⟩ .left, none)
  | .setupRew4 =>
      let mv := fun i : Fin 5 => if w i == ⟨0, by decide⟩ then .stay else .left
      if (w 0 == ⟨0, by decide⟩) && (w 1 == ⟨0, by decide⟩) && (w 2 == ⟨0, by decide⟩) && (w 4 == ⟨0, by decide⟩) then
        (.act .emitOnes, .stay, vec5 (w 0, .right) (w 1, .right) (w 2, .right) (w 3, .stay) (w 4, .right), none)
      else (.act .setupRew4, .stay, vec5 (w 0, mv 0) (w 1, mv 1) (w 2, mv 2) (w 3, .stay) (w 4, mv 4), none)
  | .emitOnes => (.act (.incTape 0 0 1), .stay, tsStayW w, some true)
  | .emitDelim => (tsJumpRet M c d 2, .stay, tsStayW w, some false)
  | .evalST isT hdr kF f0Z f0T f1Z f2Z qP aP qV aV =>
      let adv := vec5 (w 0, .right) (w 1, .stay) (w 2, .stay) (w 3, .stay) (w 4, .right)
      if hdr then (.act (.evalST isT false (w 0 == ⟨2, by decide⟩) true true true true 0 0 0 0), .stay, adv, none)
      else
        let bU := w 0 == ⟨2, by decide⟩
        match (w 4).val with
        | 2 => (.act (.evalST isT false kF (f0Z && !bU) (f0T && bU) f1Z f2Z qP aP qV aV), .stay, adv, none)
        | 3 => (.act (.evalST isT false kF f0Z f0T (f1Z && !bU) f2Z qP aP qV aV), .stay, adv, none)
        | 4 => (.act (.evalST isT false kF f0Z f0T f1Z (f2Z && !bU) qP aP qV aV), .stay, adv, none)
        | 5 =>
            let qP' : Fin (tsQBits M + 1) := if h : qP.val < tsQBits M then ⟨qP.val + 1, by omega⟩ else qP
            let qV' : Fin (2 ^ tsQBits M) :=
              if h : qP.val < tsQBits M then
                if hlt : qV.val + (if bU then 2 ^ qP.val else 0) < 2 ^ tsQBits M then
                  ⟨qV.val + (if bU then 2 ^ qP.val else 0), hlt⟩ else qV
              else qV
            (.act (.evalST isT false kF f0Z f0T f1Z f2Z qP' aP qV' aV), .stay, adv, none)
        | 6 =>
            let aP' : Fin (tsABits M + 1) := if h : aP.val < tsABits M then ⟨aP.val + 1, by omega⟩ else aP
            let aV' : Fin (2 ^ tsABits M) :=
              if h : aP.val < tsABits M then
                if hlt : aV.val + (if bU then 2 ^ aP.val else 0) < 2 ^ tsABits M then
                  ⟨aV.val + (if bU then 2 ^ aP.val else 0), hlt⟩ else aV
              else aV
            (.act (.evalST isT false kF f0Z f0T f1Z f2Z qP aP' qV aV'), .stay, adv, none)
        | _ =>
            let out := if isT then (kF && f0T && (qV.val == M.accState.val) && (aV.val == 0))
              else (((!kF) && f0Z && f1Z && (qV.val == 0) && (aV.val == M.blankSym.val)) ||
                (kF && f0Z && f1Z && f2Z && (qV.val == M.initState.val) && (aV.val == 0)))
            (.act (.evalSTRew isT out), .stay,
              vec5 (w 0, .left) (w 1, .stay) (w 2, .stay) (w 3, .stay) (w 4, .left), none)
  | .evalSTRew isT b =>
      if (w 0 == ⟨0, by decide⟩) && (w 4 == ⟨0, by decide⟩) then
        (.act (.incTape 0 (if isT then 3 else 2) (if isT then 4 else 3)), .stay,
          vec5 (w 0, .right) (w 1, .stay) (w 2, .stay) (w 3, .stay) (w 4, .right), some b)
      else
        let mv0 := if w 0 == ⟨0, by decide⟩ then .stay else .left
        let mv4 := if w 4 == ⟨0, by decide⟩ then .stay else .left
        (.act (.evalSTRew isT b), .stay, vec5 (w 0, mv0) (w 1, .stay) (w 2, .stay) (w 3, .stay) (w 4, mv4), none)
  | .relSweep hdr fl qP aP qU qW aV aW =>
      let bU := w 0 == ⟨2, by decide⟩; let bV := w 1 == ⟨2, by decide⟩; let bW := w 2 == ⟨2, by decide⟩
      let adv := vec5 (w 0, .right) (w 1, .right) (w 2, .right) (w 3, .stay) (w 4, .right)
      if hdr then (.act (.relSweep false { kU := bU, kV := bV, kW := bW } 0 0 0 0 0 0), .stay, adv, none)
      else match (w 4).val with
        | 2 =>
            let fl' : TsRelFlags :=
              { fl with
                f0VU := fl.f0VU && (bV == bU),
                f0W_succ := fl.f0W_succ && (bW == xor bU fl.f0W_c), f0W_c := bU && fl.f0W_c,
                f0U_allT := fl.f0U_allT && bU }
            (.act (.relSweep false fl' qP aP qU qW aV aW), .stay, adv, none)
        | 3 =>
            let fl' : TsRelFlags :=
              { fl with
                f1V_0 := fl.f1V_0 && !bV, f1W_0 := fl.f1W_0 && !bW,
                f1W_U := fl.f1W_U && (bW == bU),
                f1W_succ := fl.f1W_succ && (bW == xor bU fl.f1W_c), f1W_c := bU && fl.f1W_c,
                f1U_succ := fl.f1U_succ && (bU == xor bW fl.f1U_c), f1U_c := bW && fl.f1U_c }
            (.act (.relSweep false fl' qP aP qU qW aV aW), .stay,
              vec5 (w 0, .right) (w 1, .right) (w 2, .right) (tsBitSym bU, .right) (w 4, .right), none)
        | 4 =>
            let fl' : TsRelFlags :=
              { fl with
                f2U_0 := fl.f2U_0 && !bU, f2W_0 := fl.f2W_0 && !bW,
                f2VU := fl.f2VU && (bV == bU), f2WV := fl.f2WV && (bW == bV), f2WU := fl.f2WU && (bW == bU),
                f2W_succ := fl.f2W_succ && (bW == xor bU fl.f2W_c), f2W_c := bU && fl.f2W_c,
                f2U_succ := fl.f2U_succ && (bU == xor bW fl.f2U_c), f2U_c := bW && fl.f2U_c }
            (.act (.relSweep false fl' qP aP qU qW aV aW), .stay, adv, none)
        | 5 =>
            let fl' := { fl with qV_0 := fl.qV_0 && !bV }
            let qP' : Fin (tsQBits M + 1) := if h : qP.val < tsQBits M then ⟨qP.val + 1, by omega⟩ else qP
            let qU' : Fin (2 ^ tsQBits M) := if h : qP.val < tsQBits M then
              if hlt : qU.val + (if bU then 2 ^ qP.val else 0) < 2 ^ tsQBits M then
                ⟨qU.val + (if bU then 2 ^ qP.val else 0), hlt⟩ else qU else qU
            let qW' : Fin (2 ^ tsQBits M) := if h : qP.val < tsQBits M then
              if hlt : qW.val + (if bW then 2 ^ qP.val else 0) < 2 ^ tsQBits M then
                ⟨qW.val + (if bW then 2 ^ qP.val else 0), hlt⟩ else qW else qW
            (.act (.relSweep false fl' qP' aP qU' qW' aV aW), .stay, adv, none)
        | 6 =>
            let fl' := { fl with aU_0 := fl.aU_0 && !bU }
            let aP' : Fin (tsABits M + 1) := if h : aP.val < tsABits M then ⟨aP.val + 1, by omega⟩ else aP
            let aV' : Fin (2 ^ tsABits M) := if h : aP.val < tsABits M then
              if hlt : aV.val + (if bV then 2 ^ aP.val else 0) < 2 ^ tsABits M then
                ⟨aV.val + (if bV then 2 ^ aP.val else 0), hlt⟩ else aV else aV
            let aW' : Fin (2 ^ tsABits M) := if h : aP.val < tsABits M then
              if hlt : aW.val + (if bW then 2 ^ aP.val else 0) < 2 ^ tsABits M then
                ⟨aW.val + (if bW then 2 ^ aP.val else 0), hlt⟩ else aW else aW
            (.act (.relSweep false fl' qP aP' qU qW aV' aW'), .stay, adv, none)
        | _ => (.act (.relRew5 (tsRelEvalTable M fl qU.val qW.val aV.val aW.val)), .stay,
            vec5 (w 0, .left) (w 1, .left) (w 2, .left) (w 3, .left) (w 4, .left), none)
  | .relRew5 tbl =>
      let mv := fun i : Fin 5 => if w i == ⟨0, by decide⟩ then .stay else .left
      if (w 0 == ⟨0, by decide⟩) && (w 1 == ⟨0, by decide⟩) && (w 2 == ⟨0, by decide⟩) &&
         (w 3 == ⟨0, by decide⟩) && (w 4 == ⟨0, by decide⟩) then
        (.act (.relDec 0 tbl), .stay,
          vec5 (w 0, .right) (w 1, .right) (w 2, .right) (w 3, .right) (w 4, .right), none)
      else (.act (.relRew5 tbl), .stay, vec5 (w 0, mv 0) (w 1, mv 1) (w 2, mv 2) (w 3, mv 3) (w 4, mv 4), none)
  | .relDec sub tbl =>
      match sub.val with
      | 0 => if w 3 == ⟨1, by decide⟩ then (.act (.relDec 0 tbl), .stay, mv3 ⟨2, by decide⟩ .right, none)
             else if w 3 == ⟨2, by decide⟩ then (.act (.relDec 1 tbl), .stay, mv3 ⟨1, by decide⟩ .left, none)
             else (.act (.relClearLeft (tsTblLookup tbl inS)), .stay, mv3 (w 3) .left, none)
      | _ => if w 3 == ⟨0, by decide⟩ then
               if inS == .rightEnd then (.act (.relClearRight false), .left, mv3 (w 3) .right, none)
               else (.act (.relDec 0 tbl), .right, mv3 (w 3) .right, none)
             else (.act (.relDec 1 tbl), .stay, mv3 (w 3) .left, none)
  | .relClearRight out =>
      if w 3 == ⟨0, by decide⟩ then (.act (.relClearLeft out), .stay, mv3 (w 3) .left, none)
      else (.act (.relClearRight out), .stay, mv3 (w 3) .right, none)
  | .relClearLeft out =>
      if w 3 == ⟨0, by decide⟩ then (.act (.relRewIn out), .stay, mv3 (w 3) .right, none)
      else (.act (.relClearLeft out), .stay, mv3 ⟨0, by decide⟩ .left, none)
  | .relRewIn out =>
      if inS == .leftEnd then (.act (.incTape 2 4 5), .stay, tsStayW w, some out)
      else (.act (.relRewIn out), .left, tsStayW w, none)
  | .incTape tape ret0 retC =>
      let wi := w ⟨tape.val, by omega⟩
      let modW := fun s m (j : Fin 5) => if j.val == tape.val then (s, m) else (w j, .stay)
      if wi == ⟨1, by decide⟩ then (.act (.incRew tape ret0), .stay, modW ⟨2, by decide⟩ .left, none)
      else if wi == ⟨2, by decide⟩ then (.act (.incTape tape ret0 retC), .stay, modW ⟨1, by decide⟩ .right, none)
      else (.act (.incRew tape retC), .stay, modW wi .left, none)
  | .incRew tape ret =>
      let wi := w ⟨tape.val, by omega⟩
      let modW := fun m (j : Fin 5) => if j.val == tape.val then (w j, m) else (w j, .stay)
      if wi == ⟨0, by decide⟩ then (tsJumpRet M c d ret, .stay, modW .right, none)
      else (.act (.incRew tape ret), .stay, modW .left, none)

/-- Top-level deterministic transition function of `tsMT`. -/
def tsDeltaSt (M : ClockedSpaceTimeTM) (c d : Nat) (st : TsSt M c d)
    (inS : TapeSym) (w : Fin 5 → Fin 8) :
    TsSt M c d × HeadMove × (Fin 5 → Fin 8 × HeadMove) × Option Bool :=
  match st with
  | .halt | .rej => (.halt, .stay, tsStayW w, none)
  | .init => (.act (.setup ⟨11, by decide⟩ 0 0), .right,
      vec5 (w 0, .stay) (w 1, .stay) (w 2, .stay) (w 3, .right) (w 4, .stay), none)
  | .act a => tsDeltaAct M c d a inS w

/-- Uniform 5-worktape transducer computing `encodePathSystem ∘ stToPathSystem`. -/
def tsMT (M : ClockedSpaceTimeTM) (c d : Nat) : MultiTapeMachine 5 8 where
  hK := by decide
  hg := by decide
  numStates := FinEnc.bnd (TsAct M c d) + 3
  hQ := Nat.le_add_left 3 _
  delta q inS w :=
    let res := tsDeltaSt M c d (tsOfNat M c d q.val) inS w
    (⟨tsToNat res.1, tsToNat_lt res.1⟩, res.2)

private theorem ts_step (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool)
    (st : TsSt M c d) (hnh : ¬ (tsToNat st = 1 ∨ tsToNat st = 2))
    (inH : Nat) (wH : Fin 5 → Nat) (wT : Fin 5 → Nat → Fin 8) :
    let w := fun i => wT i (wH i)
    let res := tsDeltaSt M c d st (readInput x inH) w
    (tsMT M c d).stepCfg x ⟨tsToNat st, inH, wH, wT⟩ =
      ({ state := tsToNat res.1, inHead := applyMove x.length inH res.2.1,
         workHeads := fun i => applyWorkMove (wH i) (res.2.2.1 i).2,
         workTapes := fun i j => if j = wH i then (res.2.2.1 i).1 else wT i j }, res.2.2.2) := by
  intro w res
  refine mt_step_of (tsMT M c d) x ⟨tsToNat st, inH, wH, wT⟩
    ⟨tsToNat res.1, tsToNat_lt res.1⟩ res.2.1 res.2.2.1 res.2.2.2
    (tsToNat_lt st) hnh ?_
  refine Prod.ext (Fin.ext ?_) ?_
  · dsimp only [tsMT, res]; rw [tsOfNat_tsToNat]
  · dsimp only [tsMT, res]; rw [tsOfNat_tsToNat]

/-- Convert `Option Bool` emission to a `List Bool` chunk. -/
def tsEmit (em : Option Bool) : List Bool := match em with | none => [] | some b => [b]

/-- Active states encode strictly outside halting indices `{1, 2}`. -/
theorem tsToNat_act_ne12 {M : ClockedSpaceTimeTM} {c d : Nat} (a : TsAct M c d) :
    ¬ (tsToNat (M := M) (c := c) (d := d) (.act a) = 1 ∨
       tsToNat (M := M) (c := c) (d := d) (.act a) = 2) := by
  dsimp only [tsToNat]; omega

private theorem ts_step_emit {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    {st st' : TsSt M c d} {inH inH' : Nat} {wH wH' : Fin 5 → Nat} {wT wT' : Fin 5 → Nat → Fin 8}
    {mvIn : HeadMove} {ops : Fin 5 → Fin 8 × HeadMove} {em : Option Bool}
    (hd : tsDeltaSt M c d st (readInput x inH) (fun i => wT i (wH i)) = (st', mvIn, ops, em))
    (hnh : ¬ (tsToNat st = 1 ∨ tsToNat st = 2))
    (hin : applyMove x.length inH mvIn = inH')
    (hwH : (fun i => applyWorkMove (wH i) (ops i).2) = wH')
    (hwT : (fun i j => if j = wH i then (ops i).1 else wT i j) = wT')
    (hm0 : ∀ i, wH i ≤ maxH) (hm1 : ∀ i, wH' i ≤ maxH) :
    (∀ s ≤ 1, ∀ i, ((tsMT M c d).runSteps x s ⟨tsToNat st, inH, wH, wT⟩).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x 1 ⟨tsToNat st, inH, wH, wT⟩ =
        (⟨tsToNat st', inH', wH', wT'⟩, tsEmit em) := by
  have hs := ts_step M c d x st hnh inH wH wT
  dsimp only at hs; rw [hd] at hs; dsimp only at hs; rw [hin, hwH, hwT] at hs
  refine ⟨fun s hs1 i => ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with rfl | rfl
    · exact hm0 i
    · dsimp only [MultiTapeMachine.runSteps]; rw [hs]; cases em <;> exact hm1 i
  · dsimp only [MultiTapeMachine.runSteps, tsEmit]; rw [hs]; cases em <;> rfl

/-- Sequential composition of space-bounded `tsMT` execution traces with output concatenation. -/
theorem ts_seq_emit {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH t₁ t₂ : Nat}
    {c₀ c₁ c₂ : MultiTapeConfig 5 8} {e₁ e₂ : List Bool}
    (h1 : (∀ s ≤ t₁, ∀ i, ((tsMT M c d).runSteps x s c₀).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x t₁ c₀ = (c₁, e₁))
    (h2 : (∀ s ≤ t₂, ∀ i, ((tsMT M c d).runSteps x s c₁).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x t₂ c₁ = (c₂, e₂)) :
    (∀ s ≤ t₁ + t₂, ∀ i, ((tsMT M c d).runSteps x s c₀).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x (t₁ + t₂) c₀ = (c₂, e₁ ++ e₂) := by
  refine ⟨fun s hs i => ?_, by rw [mt_runSteps_add, h1.2]; dsimp only; rw [h2.2]⟩
  by_cases hs1 : s ≤ t₁
  · exact h1.1 s hs1 i
  · rw [show s = t₁ + (s - t₁) by omega, mt_runSteps_add, h1.2]
    exact h2.1 (s - t₁) (by omega) i

/-- Iterate a silent single-step transition `k` times while preserving space bounds. -/
theorem ts_loop_silent {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (cfg : Nat → MultiTapeConfig 5 8) :
    ∀ k : Nat, (∀ i, (cfg 0).workHeads i ≤ maxH) →
      (∀ j < k, (∀ s ≤ 1, ∀ i, ((tsMT M c d).runSteps x s (cfg j)).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x 1 (cfg j) = (cfg (j + 1), [])) →
      (∀ s ≤ k, ∀ i, ((tsMT M c d).runSteps x s (cfg 0)).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x k (cfg 0) = (cfg k, [])
  | 0, hm0, _ => ⟨fun s hs i => by rw [Nat.le_zero.mp hs]; exact hm0 i, rfl⟩
  | k + 1, hm0, hstep => by
      have hpre := ts_seq_emit (ts_loop_silent cfg k hm0 fun j hj => hstep j (Nat.lt_succ_of_lt hj))
        (hstep k (Nat.lt_succ_self k))
      simpa only [List.nil_append] using hpre

/-- Writing a bit symbol at `k + 1` updates `tsBitsTape bs` to `tsBitsTape (bs.set k b)`. -/
theorem ts_bitsTape_set (bs : List Bool) (k : Nat) (hk : k < bs.length) (b : Bool) :
    (fun j => if j = k + 1 then tsBitSym b else tsBitsTape bs j) = tsBitsTape (bs.set k b) := by
  funext j; cases j with
  | zero => simp [tsBitsTape]
  | succ j =>
      dsimp only [tsBitsTape]; by_cases hjk : j = k
      · subst hjk; simp [hk]
      · simp [hjk, List.getElem?_set_ne (by omega : k ≠ j)]

/-- Appending a bit symbol at `bs.length + 1` yields `tsBitsTape (bs ++ [b])`. -/
theorem ts_bitsTape_snoc (bs : List Bool) (b : Bool) :
    (fun j => if j = bs.length + 1 then tsBitSym b else tsBitsTape bs j) = tsBitsTape (bs ++ [b]) := by
  funext j; cases j with
  | zero => simp [tsBitsTape]
  | succ j =>
      dsimp only [tsBitsTape]
      rcases lt_trichotomy j bs.length with hlt | rfl | hgt
      · simp [Nat.ne_of_lt hlt, List.getElem?_append_left hlt]
      · simp
      · simp [Nat.ne_of_gt hgt, List.getElem?_eq_none (by omega : bs.length ≤ j),
          List.getElem?_eq_none (by simp; omega : (bs ++ [b]).length ≤ j)]

private theorem ts_incBits_rep (k : Nat) (rest : List Bool) :
    tsIncBits (List.replicate k true ++ rest) =
      (List.replicate k false ++ (tsIncBits rest).1, (tsIncBits rest).2) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, tsIncBits, ih]

/-- Functional head update at tape index `tape : Fin 3`. -/
def tsUpdH (tape : Fin 3) (h : Nat) (wH : Fin 5 → Nat) : Fin 5 → Nat :=
  fun j => if j.val = tape.val then h else wH j

/-- Functional tape update at tape index `tape : Fin 3`. -/
def tsUpdT (tape : Fin 3) (t : Nat → Fin 8) (wT : Fin 5 → Nat → Fin 8) :
    Fin 5 → Nat → Fin 8 :=
  fun j => if j.val = tape.val then t else wT j

private theorem ts_updH_self (tape : Fin 3) (h : Nat) (wH : Fin 5 → Nat) :
    tsUpdH tape h wH ⟨tape.val, by omega⟩ = h := by simp [tsUpdH]

private theorem ts_updT_self (tape : Fin 3) (t : Nat → Fin 8) (wT : Fin 5 → Nat → Fin 8) :
    tsUpdT tape t wT ⟨tape.val, by omega⟩ = t := by simp [tsUpdT]

private theorem ts_updH_le (tape : Fin 3) {h maxH : Nat} {wH : Fin 5 → Nat}
    (hh : h ≤ maxH) (hw : ∀ i, tsUpdH tape 1 wH i ≤ maxH) (_hm1 : 1 ≤ maxH) :
    ∀ i, tsUpdH tape h wH i ≤ maxH := by
  intro i; dsimp only [tsUpdH]; split_ifs with h1
  · exact hh
  · have := hw i; dsimp only [tsUpdH] at this; simp [h1] at this; exact this

private theorem ts_updH_step (tape : Fin 3) {h h' : Nat} {m : HeadMove} (hm : applyWorkMove h m = h')
    (wH : Fin 5 → Nat) (f : Fin 5 → Fin 8 × HeadMove)
    (hf : ∀ i : Fin 5, (f i).2 = if i.val == tape.val then m else .stay) :
    (fun i => applyWorkMove (tsUpdH tape h wH i) (f i).2) = tsUpdH tape h' wH := by
  funext i; rw [hf i]; dsimp only [tsUpdH]
  by_cases hi : i.val = tape.val
  · simp [hi, hm]
  · simp [hi, applyWorkMove_stay]

private theorem ts_updT_step (tape : Fin 3) (h : Nat) (s : Fin 8) (m : HeadMove)
    (wH : Fin 5 → Nat) (t : Nat → Fin 8) (wT : Fin 5 → Nat → Fin 8) :
    (fun i j => if j = tsUpdH tape h wH i then
        (if i.val == tape.val then (s, m) else (tsUpdT tape t wT i (tsUpdH tape h wH i), .stay)).1
      else tsUpdT tape t wT i j) = tsUpdT tape (fun j => if j = h then s else t j) wT := by
  funext i j; dsimp only [tsUpdT, tsUpdH]; split_ifs with h1 h2 h3 <;> try simp_all

private theorem ts_updT_const (tape : Fin 3) (h : Nat) (wH : Fin 5 → Nat)
    (t : Nat → Fin 8) (wT : Fin 5 → Nat → Fin 8) (m : HeadMove) :
    (fun i j => if j = tsUpdH tape h wH i then
        (if i.val == tape.val then (tsUpdT tape t wT i (tsUpdH tape h wH i), m)
         else (tsUpdT tape t wT i (tsUpdH tape h wH i), .stay)).1
      else tsUpdT tape t wT i j) = tsUpdT tape t wT := by
  funext i j; split_ifs with h1 h2 <;> simp [h1]

private theorem ts_incRew_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (tape : Fin 3) (ret : Fin 8) (inH : Nat) (wH : Fin 5 → Nat) (wT : Fin 5 → Nat → Fin 8)
    (bs : List Bool) (k : Nat) (hk : k ≤ bs.length)
    (hm : ∀ i, tsUpdH tape 1 wH i ≤ maxH) (hmk : max 1 k ≤ maxH) :
    (∀ s ≤ k + 1, ∀ i, ((tsMT M c d).runSteps x s
        ⟨tsToNat (M := M) (c := c) (d := d) (.act (.incRew tape ret)),
          inH, tsUpdH tape k wH, tsUpdT tape (tsBitsTape bs) wT⟩).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x (k + 1)
        ⟨tsToNat (M := M) (c := c) (d := d) (.act (.incRew tape ret)),
          inH, tsUpdH tape k wH, tsUpdT tape (tsBitsTape bs) wT⟩ =
        (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d ret),
          inH, tsUpdH tape 1 wH, tsUpdT tape (tsBitsTape bs) wT⟩, []) := by
  have hm1 : 1 ≤ maxH := le_trans (le_max_left 1 k) hmk
  have hl := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.incRew tape ret)),
      inH, tsUpdH tape (k - j) wH, tsUpdT tape (tsBitsTape bs) wT⟩) k
    (ts_updH_le tape (by omega) hm hm1) (fun j hj => by
      have hnz : tsBitsTape bs (k - j) ≠ ⟨0, by decide⟩ := tsBitsTape_ne_zero (by omega) (by omega)
      have hwi : tsUpdT tape (tsBitsTape bs) wT ⟨tape.val, by omega⟩
          (tsUpdH tape (k - j) wH ⟨tape.val, by omega⟩) = tsBitsTape bs (k - j) := by
        simp [tsUpdH, tsUpdT]
      have hst : tsDeltaSt M c d (.act (.incRew tape ret)) (readInput x inH)
          (fun i => tsUpdT tape (tsBitsTape bs) wT i (tsUpdH tape (k - j) wH i)) =
          (.act (.incRew tape ret), .stay, fun i : Fin 5 => if i.val == tape.val then
            (tsUpdT tape (tsBitsTape bs) wT i (tsUpdH tape (k - j) wH i), .left) else
            (tsUpdT tape (tsBitsTape bs) wT i (tsUpdH tape (k - j) wH i), .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [hwi, beq_iff_eq, hnz, ↓reduceIte]
      exact ts_step_emit hst (tsToNat_act_ne12 _) (applyMove_stay_eq x inH)
        (ts_updH_step tape (show applyWorkMove (k - j) .left = k - (j + 1) by
          rw [show k - j = (k - (j + 1)) + 1 by omega]; rfl) wH _ fun i => by split_ifs <;> rfl)
        (ts_updT_const tape (k - j) wH (tsBitsTape bs) wT .left)
        (ts_updH_le tape (by omega) hm hm1) (ts_updH_le tape (by omega) hm hm1))
  simp only [Nat.sub_zero, Nat.sub_self] at hl
  have hwi0 : tsUpdT tape (tsBitsTape bs) wT ⟨tape.val, by omega⟩
      (tsUpdH tape 0 wH ⟨tape.val, by omega⟩) = ⟨0, by decide⟩ := by
    simp [tsUpdH, tsUpdT, tsBitsTape]
  have hfin_st : tsDeltaSt M c d (.act (.incRew tape ret)) (readInput x inH)
      (fun i => tsUpdT tape (tsBitsTape bs) wT i (tsUpdH tape 0 wH i)) =
      (tsJumpRet M c d ret, .stay, fun i : Fin 5 => if i.val == tape.val then
        (tsUpdT tape (tsBitsTape bs) wT i (tsUpdH tape 0 wH i), .right) else
        (tsUpdT tape (tsBitsTape bs) wT i (tsUpdH tape 0 wH i), .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [hwi0, beq_self_eq_true, ↓reduceIte]
  have hfin := ts_step_emit hfin_st (tsToNat_act_ne12 _) (applyMove_stay_eq x inH)
    (ts_updH_step tape (show applyWorkMove 0 .right = 1 by rfl) wH _ fun i => by split_ifs <;> rfl)
    (ts_updT_const tape 0 wH (tsBitsTape bs) wT .right)
    (ts_updH_le tape (by omega) hm hm1) hm
  simpa only [List.nil_append, tsEmit] using ts_seq_emit hl hfin

/-- Simulation correctness of the in-place binary increment subroutine `.incTape`. -/
theorem ts_inc_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (tape : Fin 3) (ret0 retC : Fin 8) (inH : Nat) (wH : Fin 5 → Nat) (wT : Fin 5 → Nat → Fin 8)
    (B u : Nat) (_hu : u < 2 ^ B) (hm1 : ∀ i, tsUpdH tape 1 wH i ≤ maxH) (hmB : B + 1 ≤ maxH) :
    let r := tsIncBits (tsBitsOfNat B u)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.incTape tape ret0 retC)), inH, tsUpdH tape 1 wH,
            tsUpdT tape (tsBitsTape (tsBitsOfNat B u)) wT⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.incTape tape ret0 retC)), inH, tsUpdH tape 1 wH,
            tsUpdT tape (tsBitsTape (tsBitsOfNat B u)) wT⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d (if r.2 then retC else ret0)),
            inH, tsUpdH tape 1 wH, tsUpdT tape (tsBitsTape r.1) wT⟩, []) := by
  have h1le : 1 ≤ maxH := by omega
  have hgen : ∀ (rest : List Bool) (k : Nat), k + rest.length = B →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.incTape tape ret0 retC)), inH, tsUpdH tape (k + 1) wH,
              tsUpdT tape (tsBitsTape (List.replicate k false ++ rest)) wT⟩).1.workHeads i ≤ maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.incTape tape ret0 retC)), inH, tsUpdH tape (k + 1) wH,
              tsUpdT tape (tsBitsTape (List.replicate k false ++ rest)) wT⟩ =
            (⟨tsToNat (M := M) (c := c) (d := d) (tsJumpRet M c d (if (tsIncBits rest).2 then retC else ret0)),
              inH, tsUpdH tape 1 wH,
              tsUpdT tape (tsBitsTape (List.replicate k false ++ (tsIncBits rest).1)) wT⟩, []) := by
    intro rest
    induction rest with
    | nil =>
        intro k hk; simp only [List.append_nil] at hk ⊢
        have hend : tsBitsTape (List.replicate k false) (k + 1) = ⟨0, by decide⟩ := by
          have := tsBitsTape_end (List.replicate k false); simpa using this
        have hwi : tsUpdT tape (tsBitsTape (List.replicate k false)) wT ⟨tape.val, by omega⟩
            (tsUpdH tape (k + 1) wH ⟨tape.val, by omega⟩) = ⟨0, by decide⟩ := by
          simp [tsUpdH, tsUpdT, hend]
        have hd : tsDeltaSt M c d (.act (.incTape tape ret0 retC)) (readInput x inH)
            (fun i => tsUpdT tape (tsBitsTape (List.replicate k false)) wT i (tsUpdH tape (k + 1) wH i)) =
            (.act (.incRew tape retC), .stay, fun i : Fin 5 => if i.val == tape.val then
              (⟨0, by decide⟩, .left) else
              (tsUpdT tape (tsBitsTape (List.replicate k false)) wT i (tsUpdH tape (k + 1) wH i), .stay), none) := by
          dsimp only [tsDeltaSt, tsDeltaAct]; simp only [hwi]; rfl
        have h0 : (fun j => if j = k + 1 then (⟨0, by decide⟩ : Fin 8)
            else tsBitsTape (List.replicate k false) j) = tsBitsTape (List.replicate k false) := by
          funext j; split_ifs with hj
          · rw [hj, hend]
          · rfl
        have hwT := (ts_updT_step tape (k + 1) ⟨0, by decide⟩ .left wH
          (tsBitsTape (List.replicate k false)) wT).trans (congrArg (fun t => tsUpdT tape t wT) h0)
        have hstep := ts_step_emit hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH)
          (ts_updH_step tape (awm_l1 k) wH _ fun i => by split_ifs <;> rfl) hwT
          (ts_updH_le tape (by omega) hm1 h1le) (ts_updH_le tape (by omega) hm1 h1le)
        have hrew := ts_incRew_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          tape retC inH wH wT (List.replicate k false) k (by simp) hm1 (by omega)
        have hs := ts_seq_emit hstep hrew
        refine ⟨1 + (k + 1), hs.1, ?_⟩; simpa [tsIncBits, tsEmit] using hs.2
    | cons b tl ih =>
        intro k hk
        have hlen_at : k < (List.replicate k false ++ b :: tl).length := by simp
        have hat : tsBitsTape (List.replicate k false ++ b :: tl) (k + 1) = tsBitSym b := by
          rw [tsBitsTape_at hlen_at]; simp
        have hwi : tsUpdT tape (tsBitsTape (List.replicate k false ++ b :: tl)) wT ⟨tape.val, by omega⟩
            (tsUpdH tape (k + 1) wH ⟨tape.val, by omega⟩) = tsBitSym b := by
          simp [tsUpdH, tsUpdT, hat]
        cases b
        · have hset : tsBitsTape ((List.replicate k false ++ false :: tl).set k true) =
              tsBitsTape (List.replicate k false ++ true :: tl) := by
            congr 1; simp [List.set_append_right]
          have hd : tsDeltaSt M c d (.act (.incTape tape ret0 retC)) (readInput x inH)
              (fun i => tsUpdT tape (tsBitsTape (List.replicate k false ++ false :: tl)) wT i
                (tsUpdH tape (k + 1) wH i)) =
              (.act (.incRew tape ret0), .stay, fun i : Fin 5 => if i.val == tape.val then
                (⟨2, by decide⟩, .left) else
                (tsUpdT tape (tsBitsTape (List.replicate k false ++ false :: tl)) wT i
                  (tsUpdH tape (k + 1) wH i), .stay), none) := by
            dsimp only [tsDeltaSt, tsDeltaAct]; simp only [hwi, tsBitSym]; rfl
          have ht : (fun j => if j = k + 1 then (⟨2, by decide⟩ : Fin 8)
              else tsBitsTape (List.replicate k false ++ false :: tl) j) =
              tsBitsTape (List.replicate k false ++ true :: tl) := by
            calc (fun j => if j = k + 1 then tsBitSym true else
                    tsBitsTape (List.replicate k false ++ false :: tl) j)
                = tsBitsTape ((List.replicate k false ++ false :: tl).set k true) :=
                  ts_bitsTape_set _ k hlen_at true
              _ = tsBitsTape (List.replicate k false ++ true :: tl) := hset
          have hwT := (ts_updT_step tape (k + 1) ⟨2, by decide⟩ .left wH
            (tsBitsTape (List.replicate k false ++ false :: tl)) wT).trans
            (congrArg (fun t => tsUpdT tape t wT) ht)
          have hstep := ts_step_emit hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH)
            (ts_updH_step tape (awm_l1 k) wH _ fun i => by split_ifs <;> rfl) hwT
            (ts_updH_le tape (by omega) hm1 h1le) (ts_updH_le tape (by omega) hm1 h1le)
          have hrew := ts_incRew_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
            tape ret0 inH wH wT (List.replicate k false ++ true :: tl) k (by simp) hm1 (by omega)
          have hs := ts_seq_emit hstep hrew
          refine ⟨1 + (k + 1), hs.1, ?_⟩; simpa [tsIncBits, tsEmit] using hs.2
        · have hset : tsBitsTape ((List.replicate k false ++ true :: tl).set k false) =
              tsBitsTape (List.replicate (k + 1) false ++ tl) := by
            congr 1; simp [List.set_append_right, List.replicate_succ']
          have hd : tsDeltaSt M c d (.act (.incTape tape ret0 retC)) (readInput x inH)
              (fun i => tsUpdT tape (tsBitsTape (List.replicate k false ++ true :: tl)) wT i
                (tsUpdH tape (k + 1) wH i)) =
              (.act (.incTape tape ret0 retC), .stay, fun i : Fin 5 => if i.val == tape.val then
                (⟨1, by decide⟩, .right) else
                (tsUpdT tape (tsBitsTape (List.replicate k false ++ true :: tl)) wT i
                  (tsUpdH tape (k + 1) wH i), .stay), none) := by
            dsimp only [tsDeltaSt, tsDeltaAct]; simp only [hwi, tsBitSym]; rfl
          have ht : (fun j => if j = k + 1 then (⟨1, by decide⟩ : Fin 8)
              else tsBitsTape (List.replicate k false ++ true :: tl) j) =
              tsBitsTape (List.replicate (k + 1) false ++ tl) := by
            calc (fun j => if j = k + 1 then tsBitSym false else
                    tsBitsTape (List.replicate k false ++ true :: tl) j)
                = tsBitsTape ((List.replicate k false ++ true :: tl).set k false) :=
                  ts_bitsTape_set _ k hlen_at false
              _ = tsBitsTape (List.replicate (k + 1) false ++ tl) := hset
          have hwT := (ts_updT_step tape (k + 1) ⟨1, by decide⟩ .right wH
            (tsBitsTape (List.replicate k false ++ true :: tl)) wT).trans
            (congrArg (fun t => tsUpdT tape t wT) ht)
          have hstep := ts_step_emit hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH)
            (ts_updH_step tape (applyWorkMove_right (k + 1)) wH _ fun i => by split_ifs <;> rfl) hwT
            (ts_updH_le tape (by omega) hm1 h1le)
            (ts_updH_le tape (by simp at hk; omega) hm1 h1le)
          obtain ⟨t2, h2⟩ := ih (k + 1) (by simp at hk ⊢; omega)
          have hs := ts_seq_emit hstep h2
          refine ⟨1 + t2, hs.1, ?_⟩
          have hrep : List.replicate (k + 1) false ++ (tsIncBits tl).1 =
              List.replicate k false ++ false :: (tsIncBits tl).1 := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have hhs := hs.2
          simp only [tsEmit, List.nil_append, hrep] at hhs
          simp only [tsIncBits]
          exact hhs
  simpa using hgen (tsBitsOfNat B u) 0 (by simp [tsBitsOfNat_length])

/-- Explicit `O(log n)` work-space upper bound for `tsMT`. -/
def tsMaxH (M : ClockedSpaceTimeTM) (c d n : Nat) : Nat :=
  (3 * (c + 2 * d + 6) + tsQBits M + tsABits M + 2) * (Nat.log 2 (n + 2) + 1)

/-- Lower bounds showing `tsMaxH` dominates both `tsNodeBits + 1` and `tsLogLen + 1`. -/
theorem ts_maxH_bounds (M : ClockedSpaceTimeTM) (c d n : Nat) :
    tsNodeBits M c d n + 1 ≤ tsMaxH M c d n ∧ tsLogLen n + 1 ≤ tsMaxH M c d n := by
  have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  set L := Nat.log 2 (n + 2) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hW : tsWidth c d n ≤ (c + 2 * d + 6) * L := by
    have hll : tsLogLen n + 1 ≤ L + 1 := by dsimp only [tsLogLen, L]; omega
    have hl_le : (d + 1) * (tsLogLen n + 1) ≤ (d + 1) * L + (d + 1) := by nlinarith
    have hc : c + 2 * d + 6 ≤ (c + 2 * d + 6) * L := Nat.le_mul_of_pos_right _ hL
    have hdm : d * L ≤ (2 * d + 6) * L := Nat.mul_le_mul_right L (by omega)
    dsimp only [tsWidth]; nlinarith
  have hkQ : tsQBits M ≤ tsQBits M * L := Nat.le_mul_of_pos_right _ hL
  have hkG : tsABits M ≤ tsABits M * L := Nat.le_mul_of_pos_right _ hL
  have h2 : 2 ≤ 2 * L := Nat.le_mul_of_pos_right _ hL
  have hnd : tsNodeBits M c d n + 1 ≤ tsMaxH M c d n := by
    calc tsNodeBits M c d n + 1 = 3 * tsWidth c d n + tsQBits M + tsABits M + 2 := by
          dsimp only [tsNodeBits]; omega
      _ ≤ 3 * ((c + 2 * d + 6) * L) + tsQBits M * L + tsABits M * L + 2 * L := by
          have h3W : 3 * tsWidth c d n ≤ 3 * ((c + 2 * d + 6) * L) := Nat.mul_le_mul_left 3 hW
          omega
      _ = tsMaxH M c d n := by dsimp only [tsMaxH, L]; ring
  have hll2 : tsLogLen n + 1 ≤ 2 * L := by dsimp only [tsLogLen, L]; omega
  have h2max : 2 ≤ 3 * (c + 2 * d + 6) + tsQBits M + tsABits M + 2 := by omega
  have hlogMax : tsLogLen n + 1 ≤ tsMaxH M c d n :=
    le_trans hll2 (Nat.mul_le_mul_right L h2max)
  exact ⟨hnd, hlogMax⟩

private def tsBinInc : List Bool → List Bool
  | [] => [true] | false :: bs => true :: bs | true :: bs => false :: tsBinInc bs

private theorem tsBinInc_bitsVal : ∀ bs : List Bool, bitsVal (tsBinInc bs) = bitsVal bs + 1
  | [] => rfl
  | false :: bs => by dsimp only [tsBinInc, bitsVal]; simp; omega
  | true :: bs => by
      have ih := tsBinInc_bitsVal bs
      dsimp only [tsBinInc, bitsVal]; rw [ih]; simp; omega

private theorem tsBinInc_ne_nil (bs : List Bool) : tsBinInc bs ≠ [] := by
  cases bs with | nil => decide | cons b tl => cases b <;> simp [tsBinInc]

private theorem tsBinInc_last : ∀ bs : List Bool, bs.getLast? = some true →
    (tsBinInc bs).getLast? = some true
  | [], h => by simp at h
  | [false], h => by simp at h
  | [true], _ => rfl
  | false :: a :: tl, h => by simpa [tsBinInc, List.getLast?_cons_cons] using h
  | true :: a :: tl, h => by
      have ih := tsBinInc_last (a :: tl) (by simpa [List.getLast?_cons_cons] using h)
      cases hts : tsBinInc (a :: tl) with
      | nil => exact absurd hts (tsBinInc_ne_nil _)
      | cons c cs => rw [tsBinInc, hts, List.getLast?_cons_cons]; rwa [hts] at ih

private theorem bitsVal_last_true : ∀ bs : List Bool, bs.getLast? = some true →
    2 ^ (bs.length - 1) ≤ bitsVal bs ∧ bitsVal bs < 2 ^ bs.length
  | [], h => by simp at h
  | [true], _ => by simp [bitsVal]
  | [false], h => by simp at h
  | b :: a :: tl, h => by
      have ih := bitsVal_last_true (a :: tl) (by simpa [List.getLast?_cons_cons] using h)
      have h1 : (a :: tl).length - 1 = tl.length := rfl
      have h2 : (a :: tl).length = tl.length + 1 := rfl
      have h3 : (b :: a :: tl).length - 1 = tl.length + 1 := rfl
      have h4 : (b :: a :: tl).length = tl.length + 2 := rfl
      rw [h1, h2, Nat.pow_succ] at ih
      rw [h3, h4, Nat.pow_succ, Nat.pow_succ]
      dsimp only [bitsVal] at ih ⊢
      cases b <;> simp <;> omega

private theorem bitsVal_len_of_last_true {bs : List Bool} (h : bs.getLast? = some true) :
    bs.length = Nat.log 2 (bitsVal bs) + 1 := by
  rcases bitsVal_last_true bs h with ⟨hlo, hhi⟩
  have hp1 : 1 ≤ 2 ^ (bs.length - 1) := Nat.one_le_two_pow
  have hne : bs ≠ [] := by intro h0; subst h0; simp at h
  have hpos : 0 < bs.length := List.length_pos_of_ne_nil hne
  have hlg : Nat.log 2 (bitsVal bs) = bs.length - 1 := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega)
        (by rw [Nat.succ_eq_add_one, show bs.length - 1 + 1 = bs.length by omega]; exact hhi))
    · exact Nat.le_log_of_pow_le (by decide) hlo
  omega

private def tsBinSucc (k : Nat) : List Bool := Nat.iterate tsBinInc k [true]

private theorem tsBinSucc_spec (k : Nat) :
    bitsVal (tsBinSucc k) = k + 1 ∧ (tsBinSucc k).length = tsLogLen k ∧
      1 ≤ (tsBinSucc k).length := by
  have hmain : ∀ m : Nat, bitsVal (tsBinSucc m) = m + 1 ∧ (tsBinSucc m).getLast? = some true := by
    intro m; induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
        dsimp only [tsBinSucc] at ih ⊢
        rw [Function.iterate_succ_apply', tsBinInc_bitsVal, ih.1]
        exact ⟨rfl, tsBinInc_last _ ih.2⟩
  have hl := bitsVal_len_of_last_true (hmain k).2
  rw [(hmain k).1] at hl
  have hne : tsBinSucc k ≠ [] := by intro h0; have := (hmain k).2; rw [h0] at this; simp at this
  exact ⟨(hmain k).1, hl, List.length_pos_of_ne_nil hne⟩

private def tsMapPrefix (M : ClockedSpaceTimeTM) (c d n len j : Nat) : Fin 8 :=
  if j ≤ len then tsMapTape M c d n j else ⟨0, by decide⟩

private theorem ts_mapPrefix_zero (M : ClockedSpaceTimeTM) (c d n : Nat) :
    (fun _ => (⟨0, by decide⟩ : Fin 8)) = tsMapPrefix M c d n 0 := by
  funext j; dsimp only [tsMapPrefix]; split_ifs with h
  · have : j = 0 := Nat.eq_zero_of_le_zero h; subst this; rfl
  · rfl

private theorem ts_mapPrefix_snoc (M : ClockedSpaceTimeTM) (c d n len : Nat) (s : Fin 8)
    (hs : s = tsMapTape M c d n (len + 1)) :
    (fun j => if j = len + 1 then s else tsMapPrefix M c d n len j) =
      tsMapPrefix M c d n (len + 1) := by
  funext j; dsimp only [tsMapPrefix]
  by_cases hj : j = len + 1
  · subst hj; simp [hs]
  · simp [hj, show (j ≤ len) ↔ (j ≤ len + 1) by omega]

private theorem ts_mapPrefix_full (M : ClockedSpaceTimeTM) (c d n : Nat) :
    tsMapPrefix M c d n (tsNodeBits M c d n) = tsMapTape M c d n := by
  funext j; dsimp only [tsMapPrefix]; split_ifs with h
  · rfl
  · dsimp only [tsMapTape, tsNodeBits] at h ⊢
    split_ifs <;> first | rfl | omega

private theorem ts_rep_false_snoc (k : Nat) :
    (fun j => if j = k + 1 then (⟨1, by decide⟩ : Fin 8)
      else tsBitsTape (List.replicate k false) j) =
      tsBitsTape (List.replicate (k + 1) false) := by
  have h1 := ts_bitsTape_snoc (List.replicate k false) false
  simpa [tsBitSym, List.replicate_succ'] using h1

private theorem ts_rep_bitsOfNat_zero (B : Nat) :
    tsBitsOfNat B 0 = List.replicate B false := by
  induction B with | zero => rfl | succ B ih => simp [tsBitsOfNat, ih, List.replicate_succ]

/-- Construct a pointwise bound on `Fin 5 → Nat` from 5 explicit inequalities. -/
theorem vec5_le_of {a0 a1 a2 a3 a4 B : Nat}
    (h0 : a0 ≤ B) (h1 : a1 ≤ B) (h2 : a2 ≤ B) (h3 : a3 ≤ B) (h4 : a4 ≤ B) :
    ∀ i : Fin 5, vec5 a0 a1 a2 a3 a4 i ≤ B
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3 | ⟨4, _⟩ => h4

/-- Single-step trace lemma for 5-worktape `tsMT` configurations. -/
theorem ts_step_vec5 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    {st st' : TsSt M c d} {inH inH' : Nat}
    (h0 h1 h2 h3 h4 h0' h1' h2' h3' h4' : Nat)
    (t0 t1 t2 t3 t4 t0' t1' t2' t3' t4' : Nat → Fin 8)
    {mvIn : HeadMove} {ops : Fin 5 → Fin 8 × HeadMove} {em : Option Bool}
    (hd : tsDeltaSt M c d st (readInput x inH) (vec5 (t0 h0) (t1 h1) (t2 h2) (t3 h3) (t4 h4)) =
      (st', mvIn, ops, em))
    (hnh : ¬ (tsToNat st = 1 ∨ tsToNat st = 2)) (hin : applyMove x.length inH mvIn = inH')
    (hh0 : applyWorkMove h0 (ops 0).2 = h0') (hh1 : applyWorkMove h1 (ops 1).2 = h1')
    (hh2 : applyWorkMove h2 (ops 2).2 = h2') (hh3 : applyWorkMove h3 (ops 3).2 = h3')
    (hh4 : applyWorkMove h4 (ops 4).2 = h4')
    (ht0 : (fun j => if j = h0 then (ops 0).1 else t0 j) = t0')
    (ht1 : (fun j => if j = h1 then (ops 1).1 else t1 j) = t1')
    (ht2 : (fun j => if j = h2 then (ops 2).1 else t2 j) = t2')
    (ht3 : (fun j => if j = h3 then (ops 3).1 else t3 j) = t3')
    (ht4 : (fun j => if j = h4 then (ops 4).1 else t4 j) = t4')
    (hb0 : max h0 h0' ≤ maxH) (hb1 : max h1 h1' ≤ maxH) (hb2 : max h2 h2' ≤ maxH)
    (hb3 : max h3 h3' ≤ maxH) (hb4 : max h4 h4' ≤ maxH) :
    (∀ s ≤ 1, ∀ i, ((tsMT M c d).runSteps x s
        ⟨tsToNat st, inH, vec5 h0 h1 h2 h3 h4, vec5 t0 t1 t2 t3 t4⟩).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x 1
        ⟨tsToNat st, inH, vec5 h0 h1 h2 h3 h4, vec5 t0 t1 t2 t3 t4⟩ =
        (⟨tsToNat st', inH', vec5 h0' h1' h2' h3' h4', vec5 t0' t1' t2' t3' t4'⟩, tsEmit em) := by
  have hr : (fun i : Fin 5 => vec5 t0 t1 t2 t3 t4 i (vec5 h0 h1 h2 h3 h4 i)) =
      vec5 (t0 h0) (t1 h1) (t2 h2) (t3 h3) (t4 h4) := by apply vec5_ext <;> rfl
  rw [← hr] at hd
  exact ts_step_emit (maxH := maxH) (wH' := vec5 h0' h1' h2' h3' h4') (wT' := vec5 t0' t1' t2' t3' t4')
    hd hnh hin
    (vec5_ext (by simpa only [vec5] using hh0) (by simpa only [vec5] using hh1)
      (by simpa only [vec5] using hh2) (by simpa only [vec5] using hh3) (by simpa only [vec5] using hh4))
    (by funext i; match i with
      | ⟨0, _⟩ => exact ht0 | ⟨1, _⟩ => exact ht1 | ⟨2, _⟩ => exact ht2
      | ⟨3, _⟩ => exact ht3 | ⟨4, _⟩ => exact ht4)
    (vec5_le_of (le_trans (le_max_left _ _) hb0) (le_trans (le_max_left _ _) hb1)
      (le_trans (le_max_left _ _) hb2) (le_trans (le_max_left _ _) hb3) (le_trans (le_max_left _ _) hb4))
    (vec5_le_of (le_trans (le_max_right _ _) hb0) (le_trans (le_max_right _ _) hb1)
      (le_trans (le_max_right _ _) hb2) (le_trans (le_max_right _ _) hb3) (le_trans (le_max_right _ _) hb4))

private theorem ts_wr04_step {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    {st st' : TsSt M c d} (inH len h3 h3' : Nat) (m3 : HeadMove) (t3 : Nat → Fin 8) (tag : Fin 8)
    (hs : tag = tsMapTape M c d x.length (len + 1)) (hh3 : applyWorkMove h3 m3 = h3')
    (hd : tsDeltaSt M c d st (readInput x inH)
        (vec5 (tsBitsTape (List.replicate len false) (len + 1))
          (tsBitsTape (List.replicate len false) (len + 1))
          (tsBitsTape (List.replicate len false) (len + 1)) (t3 h3)
          (tsMapPrefix M c d x.length len (len + 1))) =
        (st', .stay, vec5 (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right)
          (⟨1, by decide⟩, .right) (t3 h3, m3) (tag, .right), none))
    (hnh : ¬ (tsToNat st = 1 ∨ tsToNat st = 2))
    (hm0 : len + 1 ≤ maxH) (hm1 : len + 2 ≤ maxH) (hm3 : max h3 h3' ≤ maxH) :
    (∀ s ≤ 1, ∀ i, ((tsMT M c d).runSteps x s
        ⟨tsToNat st, inH, vec5 (len + 1) (len + 1) (len + 1) h3 (len + 1),
          vec5 (tsBitsTape (List.replicate len false)) (tsBitsTape (List.replicate len false))
            (tsBitsTape (List.replicate len false)) t3 (tsMapPrefix M c d x.length len)⟩).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x 1
        ⟨tsToNat st, inH, vec5 (len + 1) (len + 1) (len + 1) h3 (len + 1),
          vec5 (tsBitsTape (List.replicate len false)) (tsBitsTape (List.replicate len false))
            (tsBitsTape (List.replicate len false)) t3 (tsMapPrefix M c d x.length len)⟩ =
        (⟨tsToNat st', inH, vec5 (len + 2) (len + 2) (len + 2) h3' (len + 2),
          vec5 (tsBitsTape (List.replicate (len + 1) false)) (tsBitsTape (List.replicate (len + 1) false))
            (tsBitsTape (List.replicate (len + 1) false)) t3 (tsMapPrefix M c d x.length (len + 1))⟩, []) :=
  ts_step_vec5 maxH (len + 1) (len + 1) (len + 1) h3 (len + 1) (len + 2) (len + 2) (len + 2) h3' (len + 2)
    (tsBitsTape (List.replicate len false)) (tsBitsTape (List.replicate len false))
    (tsBitsTape (List.replicate len false)) t3 (tsMapPrefix M c d x.length len)
    (tsBitsTape (List.replicate (len + 1) false)) (tsBitsTape (List.replicate (len + 1) false))
    (tsBitsTape (List.replicate (len + 1) false)) t3 (tsMapPrefix M c d x.length (len + 1))
    hd hnh (applyMove_stay_eq x inH) rfl rfl rfl hh3 rfl
    (ts_rep_false_snoc len) (ts_rep_false_snoc len) (ts_rep_false_snoc len) (setCell_self t3 h3)
    (ts_mapPrefix_snoc M c d x.length len tag hs)
    (max_le hm0 hm1) (max_le hm0 hm1) (max_le hm0 hm1) hm3 (max_le hm0 hm1)

private theorem ts_setup2_rew {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (inH : Nat) (bs : List Bool) (k : Nat) (hk : k ≤ bs.length) (hm : max 1 bs.length ≤ maxH) :
    (∀ s ≤ k + 1, ∀ i, ((tsMT M c d).runSteps x s
        ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨2, by decide⟩ 0 0)), inH, vec5 0 0 0 k 0,
          vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)⟩).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x (k + 1)
        ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨2, by decide⟩ 0 0)), inH, vec5 0 0 0 k 0,
          vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)⟩ =
        (⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨0, by decide⟩ 0 0)), inH, vec5 0 0 0 1 0,
          vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)⟩, []) := by
  have h0m : (0 : Nat) ≤ maxH := Nat.zero_le _
  have hkm : k ≤ maxH := le_trans hk (le_trans (le_max_right 1 bs.length) hm)
  have h1m : 1 ≤ maxH := le_trans (le_max_left 1 bs.length) hm
  have hl := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨2, by decide⟩ 0 0)),
      inH, vec5 0 0 0 (k - j) 0,
      vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)⟩) k
    (vec5_le_of h0m h0m h0m hkm h0m)
    (fun j hj => by
      have hnz : tsBitsTape bs (k - j) ≠ ⟨0, by decide⟩ := tsBitsTape_ne_zero (by omega) (by omega)
      have hst : tsDeltaSt M c d (.act (.setup ⟨2, by decide⟩ 0 0)) (readInput x inH)
          (vec5 0 0 0 (tsBitsTape bs (k - j)) 0) =
          (.act (.setup ⟨2, by decide⟩ 0 0), .stay,
            vec5 (0, .stay) (0, .stay) (0, .stay) (tsBitsTape bs (k - j), .left) (0, .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_iff_eq, hnz, ↓reduceIte]; rfl
      exact ts_step_vec5 maxH 0 0 0 (k - j) 0 0 0 0 (k - (j + 1)) 0
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)
        hst (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl
        (by dsimp only [vec5_3, applyWorkMove]; rw [show k - j = (k - (j + 1)) + 1 by omega]; rfl) rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  simp only [Nat.sub_zero, Nat.sub_self] at hl
  have hd0 : tsDeltaSt M c d (.act (.setup ⟨2, by decide⟩ 0 0)) (readInput x inH)
      (vec5 0 0 0 (tsBitsTape bs 0) 0) =
      (.act (.setup ⟨0, by decide⟩ 0 0), .stay,
        vec5 (0, .stay) (0, .stay) (0, .stay) (tsBitsTape bs 0, .right) (0, .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, tsBitsTape, beq_self_eq_true, ↓reduceIte]; rfl
  have hfin := ts_step_vec5 maxH 0 0 0 0 0 0 0 0 1 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)
    hd0 (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa only [List.nil_append, tsEmit] using ts_seq_emit hl hfin

private theorem ts_setup_bin_inc_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} {maxH : Nat}
    (inH : Nat) (bs : List Bool) (hm : max 1 (tsBinInc bs).length ≤ maxH) :
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨1, by decide⟩ 0 0)), inH, vec5 0 0 0 1 0,
            vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨1, by decide⟩ 0 0)), inH, vec5 0 0 0 1 0,
            vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape bs) (fun _ => 0)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨0, by decide⟩ 0 0)), inH, vec5 0 0 0 1 0,
            vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinInc bs)) (fun _ => 0)⟩, []) := by
  have hgen : ∀ (rest : List Bool) (k : Nat), k + (tsBinInc rest).length ≤ maxH →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨1, by decide⟩ 0 0)), inH, vec5 0 0 0 (k + 1) 0,
              vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate k false ++ rest))
                (fun _ => 0)⟩).1.workHeads i ≤ maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨1, by decide⟩ 0 0)), inH, vec5 0 0 0 (k + 1) 0,
              vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate k false ++ rest))
                (fun _ => 0)⟩ =
            (⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨0, by decide⟩ 0 0)), inH, vec5 0 0 0 1 0,
              vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0)
                (tsBitsTape (List.replicate k false ++ tsBinInc rest)) (fun _ => 0)⟩, []) := by
    intro rest
    induction rest with
    | nil =>
        intro k hk; simp only [tsBinInc, List.length_singleton, List.append_nil] at hk ⊢
        have hend : tsBitsTape (List.replicate k false) (k + 1) = ⟨0, by decide⟩ := by
          simpa using tsBitsTape_end (List.replicate k false)
        have hsnoc : (fun j => if j = k + 1 then (⟨2, by decide⟩ : Fin 8)
              else tsBitsTape (List.replicate k false) j) =
            tsBitsTape (List.replicate k false ++ [true]) := by
          simpa [tsBitSym] using ts_bitsTape_snoc (List.replicate k false) true
        have hd : tsDeltaSt M c d (.act (.setup ⟨1, by decide⟩ 0 0)) (readInput x inH)
            (vec5 0 0 0 (tsBitsTape (List.replicate k false) (k + 1)) 0) =
            (.act (.setup ⟨2, by decide⟩ 0 0), .stay,
              vec5 (0, .stay) (0, .stay) (0, .stay) (⟨2, by decide⟩, .left) (0, .stay), none) := by
          dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hend]; rfl
        have hstep := ts_step_vec5 maxH 0 0 0 (k + 1) 0 0 0 0 k 0
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate k false)) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate k false ++ [true])) (fun _ => 0)
          hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl rfl rfl
          (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) hsnoc (setCell_self _ _)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hrew := ts_setup2_rew (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          inH (List.replicate k false ++ [true]) k (by simp) (by simp; omega)
        have hs := ts_seq_emit hstep hrew
        refine ⟨1 + (k + 1), hs.1, ?_⟩; simpa [tsEmit] using hs.2
    | cons b tl ih =>
        intro k hk
        have hlen : k < (List.replicate k false ++ b :: tl).length := by simp
        have hat : tsBitsTape (List.replicate k false ++ b :: tl) (k + 1) = tsBitSym b := by
          rw [tsBitsTape_at hlen]; simp
        cases b
        · simp only [tsBinInc, List.length_cons] at hk ⊢
          have hset : tsBitsTape ((List.replicate k false ++ false :: tl).set k true) =
              tsBitsTape (List.replicate k false ++ true :: tl) := by
            congr 1; simp [List.set_append_right]
          have hwr : (fun j => if j = k + 1 then (⟨2, by decide⟩ : Fin 8)
                else tsBitsTape (List.replicate k false ++ false :: tl) j) =
              tsBitsTape (List.replicate k false ++ true :: tl) := by
            rw [show (⟨2, by decide⟩ : Fin 8) = tsBitSym true from rfl,
              ts_bitsTape_set _ k hlen true, hset]
          have hd : tsDeltaSt M c d (.act (.setup ⟨1, by decide⟩ 0 0)) (readInput x inH)
              (vec5 0 0 0 (tsBitsTape (List.replicate k false ++ false :: tl) (k + 1)) 0) =
              (.act (.setup ⟨2, by decide⟩ 0 0), .stay,
                vec5 (0, .stay) (0, .stay) (0, .stay) (⟨2, by decide⟩, .left) (0, .stay), none) := by
            dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hat, tsBitSym]; rfl
          have hstep := ts_step_vec5 maxH 0 0 0 (k + 1) 0 0 0 0 k 0
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate k false ++ false :: tl)) (fun _ => 0)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate k false ++ true :: tl)) (fun _ => 0)
            hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl rfl rfl
            (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) hwr (setCell_self _ _)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have hrew := ts_setup2_rew (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
            inH (List.replicate k false ++ true :: tl) k (by simp) (by simp; omega)
          have hs := ts_seq_emit hstep hrew
          refine ⟨1 + (k + 1), hs.1, ?_⟩; simpa [tsEmit] using hs.2
        · have hpos : 1 ≤ (tsBinInc tl).length := List.length_pos_of_ne_nil (tsBinInc_ne_nil _)
          simp only [tsBinInc, List.length_cons] at hk ⊢
          have hset : tsBitsTape ((List.replicate k false ++ true :: tl).set k false) =
              tsBitsTape (List.replicate (k + 1) false ++ tl) := by
            congr 1; simp [List.set_append_right, List.replicate_succ']
          have hwr : (fun j => if j = k + 1 then (⟨1, by decide⟩ : Fin 8)
                else tsBitsTape (List.replicate k false ++ true :: tl) j) =
              tsBitsTape (List.replicate (k + 1) false ++ tl) := by
            rw [show (⟨1, by decide⟩ : Fin 8) = tsBitSym false from rfl,
              ts_bitsTape_set _ k hlen false, hset]
          have hd : tsDeltaSt M c d (.act (.setup ⟨1, by decide⟩ 0 0)) (readInput x inH)
              (vec5 0 0 0 (tsBitsTape (List.replicate k false ++ true :: tl) (k + 1)) 0) =
              (.act (.setup ⟨1, by decide⟩ 0 0), .stay,
                vec5 (0, .stay) (0, .stay) (0, .stay) (⟨1, by decide⟩, .right) (0, .stay), none) := by
            dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hat, tsBitSym]; rfl
          have hstep := ts_step_vec5 maxH 0 0 0 (k + 1) 0 0 0 0 (k + 2) 0
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate k false ++ true :: tl)) (fun _ => 0)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (List.replicate (k + 1) false ++ tl)) (fun _ => 0)
            hd (tsToNat_act_ne12 _) (applyMove_stay_eq x inH) rfl rfl rfl rfl rfl
            (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) hwr (setCell_self _ _)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          obtain ⟨t2, h2⟩ := ih (k + 1) (by omega)
          have hs := ts_seq_emit hstep h2
          refine ⟨1 + t2, hs.1, ?_⟩
          have hrep : List.replicate (k + 1) false ++ tsBinInc tl =
              List.replicate k false ++ false :: tsBinInc tl := by
            rw [List.replicate_succ', List.append_assoc]; rfl
          have hhs := hs.2; simp only [tsEmit, List.nil_append, hrep] at hhs; exact hhs
  simpa using hgen bs 0 (by omega)

private theorem ts_setup_measure_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) :
    let maxH := tsMaxH M c d x.length
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s (tsMT M c d).initCfg).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t (tsMT M c d).initCfg =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.setup ⟨4, by decide⟩ 0 ⟨c + d + 5, by dsimp only [tsSetupCntCap]; omega⟩)),
            0, vec5 2 2 2 1 2,
            vec5 (tsBitsTape (List.replicate 1 false)) (tsBitsTape (List.replicate 1 false))
              (tsBitsTape (List.replicate 1 false)) (tsBitsTape (tsBinSucc x.length))
              (tsMapPrefix M c d x.length 1)⟩, []) := by
  intro maxH
  have hbm := ts_maxH_bounds M c d x.length
  have h1m : 1 ≤ maxH := by omega
  have h2m : 2 ≤ maxH := by have : 1 ≤ tsLogLen x.length := Nat.succ_pos _; dsimp only [maxH]; omega
  have hinit_wh : (fun _ : Fin 5 => (0 : Nat)) = vec5 0 0 0 0 0 := by apply vec5_ext <;> rfl
  have hinit_wt : (fun (_ : Fin 5) (_ : Nat) => (⟨0, by decide⟩ : Fin 8)) =
      vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    apply vec5_ext <;> rfl
  have hinit : (tsMT M c d).initCfg = ⟨tsToNat (M := M) (c := c) (d := d) .init, 0,
      vec5 0 0 0 0 0, vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)⟩ := by
    dsimp only [MultiTapeMachine.initCfg]; rw [← hinit_wh, ← hinit_wt]; rfl
  have hd_init : tsDeltaSt M c d .init (readInput x 0) (vec5 0 0 0 0 0) =
      (.act (.setup ⟨11, by decide⟩ 0 0), .right,
        vec5 (0, .stay) (0, .stay) (0, .stay) (0, .right) (0, .stay), none) := rfl
  have h0_s := ts_step_vec5 maxH 0 0 0 0 0 0 0 0 1 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hd_init (by dsimp only [tsToNat]; omega) (applyMove_zero_right x.length)
    rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have h11_wr : (fun j => if j = 1 then (⟨2, by decide⟩ : Fin 8) else 0) = tsBitsTape [true] := by
    funext j; cases j with | zero => rfl | succ k => cases k <;> rfl
  have hd_11 : tsDeltaSt M c d (.act (.setup ⟨11, by decide⟩ 0 0)) (readInput x 1) (vec5 0 0 0 0 0) =
      (.act (.setup ⟨0, by decide⟩ 0 0), .stay,
        vec5 (0, .stay) (0, .stay) (0, .stay) (⟨2, by decide⟩, .stay) (0, .stay), none) := rfl
  have h11_s := ts_step_vec5 maxH 0 0 0 1 0 0 0 0 1 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape [true]) (fun _ => 0)
    hd_11 (tsToNat_act_ne12 _) (applyMove_stay_eq x 1) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) h11_wr (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hbase : ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s (tsMT M c d).initCfg).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t (tsMT M c d).initCfg =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨0, by decide⟩ 0 0)), 1, vec5 0 0 0 1 0,
            vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc 0)) (fun _ => 0)⟩, []) := by
    have hs := ts_seq_emit (by simpa only [tsEmit] using h0_s) (by simpa only [tsEmit] using h11_s)
    rw [← hinit] at hs
    refine ⟨1 + 1, hs.1, ?_⟩; simpa [tsBinSucc] using hs.2
  have hloop : ∀ k ≤ x.length, ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s (tsMT M c d).initCfg).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t (tsMT M c d).initCfg =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨0, by decide⟩ 0 0)), k + 1, vec5 0 0 0 1 0,
            vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc k)) (fun _ => 0)⟩, []) := by
    intro k hk; induction k with
    | zero => exact hbase
    | succ k ih =>
        obtain ⟨t1, ht1⟩ := ih (by omega)
        have hread : readInput x (k + 1) = .bit x[k] := readInput_succ_bit (by omega)
        have hne : (readInput x (k + 1) == .rightEnd) = false := by rw [hread]; cases x[k] <;> decide
        have hd0 : tsDeltaSt M c d (.act (.setup ⟨0, by decide⟩ 0 0)) (readInput x (k + 1))
            (vec5 0 0 0 (tsBitsTape (tsBinSucc k) 1) 0) =
            (.act (.setup ⟨1, by decide⟩ 0 0), .right,
              vec5 (0, .stay) (0, .stay) (0, .stay) (tsBitsTape (tsBinSucc k) 1, .stay) (0, .stay), none) := by
          dsimp only [tsDeltaSt, tsDeltaAct]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
        have hst0 := ts_step_vec5 maxH 0 0 0 1 0 0 0 0 1 0
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc k)) (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc k)) (fun _ => 0)
          hd0 (tsToNat_act_ne12 _) (applyMove_right_lt (by omega)) rfl rfl rfl rfl rfl
          (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have hlen_succ : (tsBinSucc (k + 1)).length ≤ maxH := by
          have hs := (tsBinSucc_spec (k + 1)).2.1
          have hl_mono : tsLogLen (k + 1) ≤ tsLogLen x.length :=
            Nat.succ_le_succ (Nat.log_mono_right (by omega))
          omega
        have hlen_inc : (tsBinInc (tsBinSucc k)).length ≤ maxH := by
          simpa only [tsBinSucc, Function.iterate_succ_apply'] using hlen_succ
        obtain ⟨t_inc, ht_inc⟩ := ts_setup_bin_inc_sim (M := M) (c := c) (d := d) (x := x)
          (maxH := maxH) (k + 2) (tsBinSucc k) (max_le h1m hlen_inc)
        have h12 := ts_seq_emit ht1 (by simpa only [tsEmit] using hst0)
        have h123 := ts_seq_emit h12 ht_inc
        refine ⟨t1 + 1 + t_inc, h123.1, ?_⟩
        simpa [tsBinSucc, Function.iterate_succ_apply'] using h123.2
  obtain ⟨tL, htL⟩ := hloop x.length le_rfl
  have hreadE : readInput x (x.length + 1) = .rightEnd := readInput_succ_rightEnd le_rfl
  have hd_end : tsDeltaSt M c d (.act (.setup ⟨0, by decide⟩ 0 0)) (readInput x (x.length + 1))
      (vec5 0 0 0 (tsBitsTape (tsBinSucc x.length) 1) 0) =
      (.act (.setup ⟨3, by decide⟩ 0 0), .left,
        vec5 (0, .stay) (0, .stay) (0, .stay) (tsBitsTape (tsBinSucc x.length) 1, .stay) (0, .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]
    simp only [hreadE, beq_self_eq_true, ↓reduceIte, Nat.zero_min]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
  have hstE := ts_step_vec5 maxH 0 0 0 1 0 0 0 0 1 0
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc x.length)) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc x.length)) (fun _ => 0)
    hd_end (tsToNat_act_ne12 _) rfl rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrewI := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨3, by decide⟩ 0 0)),
      x.length - j, vec5 0 0 0 1 0,
      vec5 (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc x.length)) (fun _ => 0)⟩)
    x.length (vec5_le_of (by omega) (by omega) (by omega) h1m (by omega)) (fun j hj => by
      have hne : readInput x (x.length - j) ≠ .leftEnd := readInput_left_ne (by omega)
      have hbf : (readInput x (x.length - j) == .leftEnd) = false := by
        cases hr : readInput x (x.length - j) <;> simp_all
      have hd3 : tsDeltaSt M c d (.act (.setup ⟨3, by decide⟩ 0 0)) (readInput x (x.length - j))
          (vec5 0 0 0 (tsBitsTape (tsBinSucc x.length) 1) 0) =
          (.act (.setup ⟨3, by decide⟩ 0 0), .left,
            vec5 (0, .stay) (0, .stay) (0, .stay) (tsBitsTape (tsBinSucc x.length) 1, .stay) (0, .stay),
            none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_min]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
      exact ts_step_vec5 maxH 0 0 0 1 0 0 0 0 1 0
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc x.length)) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc x.length)) (fun _ => 0)
        hd3 (tsToNat_act_ne12 _)
        (by rw [show x.length - j = (x.length - (j + 1)) + 1 by omega]; exact applyMove_left_pos (by omega) (by omega))
        rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (max_le h1m h1m) (by omega))
  simp only [Nat.sub_zero, Nat.sub_self] at hrewI
  have hd30 : tsDeltaSt M c d (.act (.setup ⟨3, by decide⟩ 0 0)) (readInput x 0)
      (vec5 0 0 0 (tsBitsTape (tsBinSucc x.length) 1) 0) =
      (.act (.setup ⟨12, by decide⟩ 0 0), .stay,
        vec5 (0, .right) (0, .right) (0, .right) (tsBitsTape (tsBinSucc x.length) 1, .stay) (0, .right), none) := rfl
  have hst30 := ts_step_vec5 maxH 0 0 0 1 0 1 1 1 1 1
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (tsBitsTape (tsBinSucc x.length)) (fun _ => 0)
    (tsBitsTape (List.replicate 0 false)) (tsBitsTape (List.replicate 0 false))
    (tsBitsTape (List.replicate 0 false)) (tsBitsTape (tsBinSucc x.length)) (tsMapPrefix M c d x.length 0)
    hd30 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (by funext j; split_ifs with hj; subst hj; rfl; cases j <;> rfl)
    (by funext j; split_ifs with hj; subst hj; rfl; cases j <;> rfl)
    (by funext j; split_ifs with hj; subst hj; rfl; cases j <;> rfl)
    (setCell_self _ _)
    (by funext j; rw [← ts_mapPrefix_zero]; split_ifs with hj; subst hj; rfl; rfl)
    (max_le (by omega) h1m) (max_le (by omega) h1m) (max_le (by omega) h1m) (max_le h1m h1m)
    (max_le (by omega) h1m)
  have hs12 : (⟨1, by decide⟩ : Fin 8) = tsMapTape M c d x.length 1 := rfl
  have hd12 : tsDeltaSt M c d (.act (.setup ⟨12, by decide⟩ 0 0)) (readInput x 0)
      (vec5 (tsBitsTape (List.replicate 0 false) 1) (tsBitsTape (List.replicate 0 false) 1)
        (tsBitsTape (List.replicate 0 false) 1) (tsBitsTape (tsBinSucc x.length) 1)
        (tsMapPrefix M c d x.length 0 1)) =
      (.act (.setup ⟨4, by decide⟩ 0 ⟨c + d + 5, by dsimp only [tsSetupCntCap]; omega⟩), .stay,
        vec5 (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right)
          (tsBitsTape (tsBinSucc x.length) 1, .stay) (⟨1, by decide⟩, .right), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]
    simp only [Nat.min_eq_left (by dsimp only [tsSetupCntCap]; omega : c + d + 5 ≤ tsSetupCntCap M c d - 1)]
    rfl
  have hst12 := ts_wr04_step maxH 0 0 1 1 .stay (tsBitsTape (tsBinSucc x.length)) ⟨1, by decide⟩ hs12 rfl hd12
    (tsToNat_act_ne12 _) h1m h2m (max_le h1m h1m)
  rw [show tsEmit none = [] from rfl] at hstE hst30
  have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit (ts_seq_emit htL hstE) hrewI) hst30) hst12
  exact ⟨_, hall.1, by simpa using hall.2⟩

/-- Marker values on `tsMapTape` across field blocks `0..2` (`f0`, `f1`, `f2`). -/
theorem tsMapTape_blk (M : ClockedSpaceTimeTM) (c d n : Nat) (blk : Fin 3) {j : Nat}
    (hj1 : 1 + blk.val * tsWidth c d n < j) (hj2 : j ≤ 1 + (blk.val + 1) * tsWidth c d n) :
    tsMapTape M c d n j = ⟨blk.val + 2, by omega⟩ := by
  have hbW := (ts_width_bounds c d n).1
  dsimp only [tsMapTape]
  rcases blk with ⟨b, hb⟩; dsimp only at hj1 hj2 ⊢
  match b, hb with
  | 0, _ =>
      have h1 : j ≠ 0 := by omega
      have h2 : j ≠ 1 := by omega
      have h3 : j ≤ 1 + tsWidth c d n := by simpa using hj2
      simp [h1, h2, h3]
  | 1, _ =>
      have h1 : j ≠ 0 := by omega
      have h2 : j ≠ 1 := by omega
      have h3 : ¬ (j ≤ 1 + tsWidth c d n) := by omega
      have h4 : j ≤ 1 + 2 * tsWidth c d n := by simpa using hj2
      simp [h1, h2, h3, h4]
  | 2, _ =>
      have h1 : j ≠ 0 := by omega
      have h2 : j ≠ 1 := by omega
      have h3 : ¬ (j ≤ 1 + tsWidth c d n) := by omega
      have h4 : ¬ (j ≤ 1 + 2 * tsWidth c d n) := by omega
      have h5 : j ≤ 1 + 3 * tsWidth c d n := by simpa using hj2
      simp [h1, h2, h3, h4, h5]

private theorem ts_setup4_loop {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (blk : Fin 3) (hW_bd : 1 + (blk.val + 1) * tsWidth c d x.length + 1 ≤ maxH)
    (h1m : 1 ≤ maxH) :
    let len0 := 1 + blk.val * tsWidth c d x.length
    (∀ s ≤ c + d + 5 + 1, ∀ i, ((tsMT M c d).runSteps x s
        ⟨tsToNat (M := M) (c := c) (d := d)
            (.act (.setup ⟨4, by decide⟩ blk ⟨c + d + 5, by dsimp only [tsSetupCntCap]; omega⟩)),
          0, vec5 (len0 + 1) (len0 + 1) (len0 + 1) 1 (len0 + 1),
          vec5 (tsBitsTape (List.replicate len0 false)) (tsBitsTape (List.replicate len0 false))
            (tsBitsTape (List.replicate len0 false)) (tsBitsTape (tsBinSucc x.length))
            (tsMapPrefix M c d x.length len0)⟩).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x (c + d + 5 + 1)
        ⟨tsToNat (M := M) (c := c) (d := d)
            (.act (.setup ⟨4, by decide⟩ blk ⟨c + d + 5, by dsimp only [tsSetupCntCap]; omega⟩)),
          0, vec5 (len0 + 1) (len0 + 1) (len0 + 1) 1 (len0 + 1),
          vec5 (tsBitsTape (List.replicate len0 false)) (tsBitsTape (List.replicate len0 false))
            (tsBitsTape (List.replicate len0 false)) (tsBitsTape (tsBinSucc x.length))
            (tsMapPrefix M c d x.length len0)⟩ =
        (⟨tsToNat (M := M) (c := c) (d := d)
            (.act (.setup ⟨5, by decide⟩ blk ⟨d, by dsimp only [tsSetupCntCap]; omega⟩)),
          0, vec5 (len0 + (c + d + 5) + 1) (len0 + (c + d + 5) + 1)
            (len0 + (c + d + 5) + 1) 1 (len0 + (c + d + 5) + 1),
          vec5 (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
            (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
            (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
            (tsBitsTape (tsBinSucc x.length)) (tsMapPrefix M c d x.length (len0 + (c + d + 5)))⟩, []) := by
  intro len0
  have hbW := (ts_width_bounds c d x.length).1
  have hW_cdf : c + d + 5 ≤ tsWidth c d x.length := by dsimp only [tsWidth, tsLogLen]; nlinarith
  have hbw : 1 + blk.val * tsWidth c d x.length + (c + d + 5) + 1 ≤ maxH := by
    rw [Nat.succ_mul] at hW_bd; omega
  have hl := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d)
        (.act (.setup ⟨4, by decide⟩ blk ⟨c + d + 5 - j, by dsimp only [tsSetupCntCap]; omega⟩)),
      0, vec5 (len0 + j + 1) (len0 + j + 1) (len0 + j + 1) 1 (len0 + j + 1),
      vec5 (tsBitsTape (List.replicate (len0 + j) false))
        (tsBitsTape (List.replicate (len0 + j) false))
        (tsBitsTape (List.replicate (len0 + j) false))
        (tsBitsTape (tsBinSucc x.length)) (tsMapPrefix M c d x.length (len0 + j))⟩) (c + d + 5)
    (vec5_le_of (by dsimp only [len0]; omega) (by dsimp only [len0]; omega)
      (by dsimp only [len0]; omega) h1m (by dsimp only [len0]; omega))
    (fun j hj => by
      have hcnt : c + d + 5 - j = (c + d + 5 - (j + 1)) + 1 := by omega
      have hmin : min (c + d + 5 - (j + 1)) (tsSetupCntCap M c d - 1) = c + d + 5 - (j + 1) := by
        dsimp only [tsSetupCntCap]; omega
      have htag : (⟨blk.val + 2, by omega⟩ : Fin 8) = tsMapTape M c d x.length (len0 + j + 1) :=
        (tsMapTape_blk M c d x.length blk (by dsimp only [len0]; omega)
          (by dsimp only [len0]; rw [Nat.succ_mul]; omega)).symm
      have hd : tsDeltaSt M c d
          (.act (.setup ⟨4, by decide⟩ blk ⟨c + d + 5 - j, by dsimp only [tsSetupCntCap]; omega⟩))
          (readInput x 0)
          (vec5 (tsBitsTape (List.replicate (len0 + j) false) (len0 + j + 1))
            (tsBitsTape (List.replicate (len0 + j) false) (len0 + j + 1))
            (tsBitsTape (List.replicate (len0 + j) false) (len0 + j + 1))
            (tsBitsTape (tsBinSucc x.length) 1)
            (tsMapPrefix M c d x.length (len0 + j) (len0 + j + 1))) =
          (.act (.setup ⟨4, by decide⟩ blk ⟨c + d + 5 - (j + 1), by dsimp only [tsSetupCntCap]; omega⟩),
            .stay, vec5 (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right)
              (tsBitsTape (tsBinSucc x.length) 1, .stay) (⟨blk.val + 2, by omega⟩, .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; rw [hcnt]; dsimp only; simp only [hmin]; rfl
      have hwr := ts_wr04_step maxH 0 (len0 + j) 1 1 .stay (tsBitsTape (tsBinSucc x.length))
        ⟨blk.val + 2, by omega⟩ htag rfl hd (tsToNat_act_ne12 _)
        (by dsimp only [len0]; omega) (by dsimp only [len0]; omega) (max_le h1m h1m)
      simpa only [Nat.add_assoc] using hwr)
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero] at hl
  have hd0 : tsDeltaSt M c d
      (.act (.setup ⟨4, by decide⟩ blk ⟨0, by dsimp only [tsSetupCntCap]; omega⟩)) (readInput x 0)
      (vec5 (tsBitsTape (List.replicate (len0 + (c + d + 5)) false) (len0 + (c + d + 5) + 1))
        (tsBitsTape (List.replicate (len0 + (c + d + 5)) false) (len0 + (c + d + 5) + 1))
        (tsBitsTape (List.replicate (len0 + (c + d + 5)) false) (len0 + (c + d + 5) + 1))
        (tsBitsTape (tsBinSucc x.length) 1)
        (tsMapPrefix M c d x.length (len0 + (c + d + 5)) (len0 + (c + d + 5) + 1))) =
      (.act (.setup ⟨5, by decide⟩ blk ⟨d, by dsimp only [tsSetupCntCap]; omega⟩), .stay,
        vec5 (tsBitsTape (List.replicate (len0 + (c + d + 5)) false) (len0 + (c + d + 5) + 1), .stay)
          (tsBitsTape (List.replicate (len0 + (c + d + 5)) false) (len0 + (c + d + 5) + 1), .stay)
          (tsBitsTape (List.replicate (len0 + (c + d + 5)) false) (len0 + (c + d + 5) + 1), .stay)
          (tsBitsTape (tsBinSucc x.length) 1, .stay)
          (tsMapPrefix M c d x.length (len0 + (c + d + 5)) (len0 + (c + d + 5) + 1), .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]
    simp only [Nat.min_eq_left (by dsimp only [tsSetupCntCap]; omega : d ≤ tsSetupCntCap M c d - 1)]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
  have hfin := ts_step_vec5 maxH
    (len0 + (c + d + 5) + 1) (len0 + (c + d + 5) + 1) (len0 + (c + d + 5) + 1) 1 (len0 + (c + d + 5) + 1)
    (len0 + (c + d + 5) + 1) (len0 + (c + d + 5) + 1) (len0 + (c + d + 5) + 1) 1 (len0 + (c + d + 5) + 1)
    (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
    (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
    (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
    (tsBitsTape (tsBinSucc x.length)) (tsMapPrefix M c d x.length (len0 + (c + d + 5)))
    (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
    (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
    (tsBitsTape (List.replicate (len0 + (c + d + 5)) false))
    (tsBitsTape (tsBinSucc x.length)) (tsMapPrefix M c d x.length (len0 + (c + d + 5)))
    hd0 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (max_le h1m h1m) (by omega)
  simpa only [List.nil_append, tsEmit] using ts_seq_emit hl hfin

private theorem ts_setup56_round {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (blk : Fin 3) (cnt : Fin (tsSetupCntCap M c d)) (len : Nat)
    (hlen_lo : 1 + blk.val * tsWidth c d x.length + (c + d + 5) ≤ len)
    (hlen_hi : len + tsLogLen x.length ≤ 1 + (blk.val + 1) * tsWidth c d x.length)
    (hm : max (len + tsLogLen x.length + 1) (tsLogLen x.length + 1) ≤ maxH) :
    let bs3 := tsBinSucc x.length
    let nxt : TsSt M c d := match cnt.val with
      | k + 1 => .act (.setup ⟨5, by decide⟩ blk ⟨min k (tsSetupCntCap M c d - 1),
          by dsimp only [tsSetupCntCap]; omega⟩)
      | 0 => if h : blk.val < 2 then
          .act (.setup ⟨4, by decide⟩ ⟨blk.val + 1, by omega⟩
            ⟨min (c + d + 5) (tsSetupCntCap M c d - 1), by dsimp only [tsSetupCntCap]; omega⟩)
        else .act (.setup ⟨7, by decide⟩ 0
          ⟨min (tsQBits M) (tsSetupCntCap M c d - 1), by dsimp only [tsSetupCntCap]; omega⟩)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨5, by decide⟩ blk cnt)), 0,
            vec5 (len + 1) (len + 1) (len + 1) 1 (len + 1),
            vec5 (tsBitsTape (List.replicate len false)) (tsBitsTape (List.replicate len false))
              (tsBitsTape (List.replicate len false)) (tsBitsTape bs3)
              (tsMapPrefix M c d x.length len)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨5, by decide⟩ blk cnt)), 0,
            vec5 (len + 1) (len + 1) (len + 1) 1 (len + 1),
            vec5 (tsBitsTape (List.replicate len false)) (tsBitsTape (List.replicate len false))
              (tsBitsTape (List.replicate len false)) (tsBitsTape bs3)
              (tsMapPrefix M c d x.length len)⟩ =
          (⟨tsToNat nxt, 0,
            vec5 (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1) 1
              (len + bs3.length + 1),
            vec5 (tsBitsTape (List.replicate (len + bs3.length) false))
              (tsBitsTape (List.replicate (len + bs3.length) false))
              (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
              (tsMapPrefix M c d x.length (len + bs3.length))⟩, []) := by
  intro bs3 nxt
  have hbsL : bs3.length = tsLogLen x.length := (tsBinSucc_spec x.length).2.1
  have hbsPos : 1 ≤ bs3.length := (tsBinSucc_spec x.length).2.2
  have h1m : 1 ≤ maxH := by omega
  have hcnt_eq : (⟨min cnt.val (tsSetupCntCap M c d - 1), by dsimp only [tsSetupCntCap]; omega⟩ :
      Fin (tsSetupCntCap M c d)) = cnt := Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp cnt.isLt))
  have hw := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨5, by decide⟩ blk cnt)), 0,
      vec5 (len + j + 1) (len + j + 1) (len + j + 1) (j + 1) (len + j + 1),
      vec5 (tsBitsTape (List.replicate (len + j) false))
        (tsBitsTape (List.replicate (len + j) false))
        (tsBitsTape (List.replicate (len + j) false)) (tsBitsTape bs3)
        (tsMapPrefix M c d x.length (len + j))⟩) bs3.length
    (vec5_le_of (by omega) (by omega) (by omega) h1m (by omega))
    (fun j hj => by
      have hnz : tsBitsTape bs3 (j + 1) ≠ ⟨0, by decide⟩ := tsBitsTape_ne_zero (by omega) (by omega)
      have htag : (⟨blk.val + 2, by omega⟩ : Fin 8) = tsMapTape M c d x.length (len + j + 1) :=
        (tsMapTape_blk M c d x.length blk (by omega) (by rw [← hbsL] at hlen_hi; omega)).symm
      have hd5 : tsDeltaSt M c d (.act (.setup ⟨5, by decide⟩ blk cnt)) (readInput x 0)
          (vec5 (tsBitsTape (List.replicate (len + j) false) (len + j + 1))
            (tsBitsTape (List.replicate (len + j) false) (len + j + 1))
            (tsBitsTape (List.replicate (len + j) false) (len + j + 1))
            (tsBitsTape bs3 (j + 1)) (tsMapPrefix M c d x.length (len + j) (len + j + 1))) =
          (.act (.setup ⟨5, by decide⟩ blk cnt), .stay,
            vec5 (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right)
              (tsBitsTape bs3 (j + 1), .right) (⟨blk.val + 2, by omega⟩, .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_iff_eq, hnz, ↓reduceIte]
        rw [hcnt_eq]
      have hwr := ts_wr04_step maxH 0 (len + j) (j + 1) (j + 2) .right (tsBitsTape bs3)
        ⟨blk.val + 2, by omega⟩ htag rfl hd5 (tsToNat_act_ne12 _)
        (by omega) (by omega) (by omega)
      simpa only [Nat.add_assoc] using hwr)
  simp only [Nat.add_zero] at hw
  have hend : tsBitsTape bs3 (bs3.length + 1) = ⟨0, by decide⟩ := tsBitsTape_end bs3
  have hdt : tsDeltaSt M c d (.act (.setup ⟨5, by decide⟩ blk cnt)) (readInput x 0)
      (vec5 (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
        (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
        (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
        (tsBitsTape bs3 (bs3.length + 1))
        (tsMapPrefix M c d x.length (len + bs3.length) (len + bs3.length + 1))) =
      (.act (.setup ⟨6, by decide⟩ blk cnt), .stay,
        vec5 (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
          (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
          (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
          (tsBitsTape bs3 (bs3.length + 1), .left)
          (tsMapPrefix M c d x.length (len + bs3.length) (len + bs3.length + 1), .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hend]; rw [hcnt_eq]; rfl
  have hturn := ts_step_vec5 maxH
    (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1) (bs3.length + 1) (len + bs3.length + 1)
    (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1) bs3.length (len + bs3.length + 1)
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
    (tsMapPrefix M c d x.length (len + bs3.length))
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
    (tsMapPrefix M c d x.length (len + bs3.length))
    hdt (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrew := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨6, by decide⟩ blk cnt)), 0,
      vec5 (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1)
        (bs3.length - j) (len + bs3.length + 1),
      vec5 (tsBitsTape (List.replicate (len + bs3.length) false))
        (tsBitsTape (List.replicate (len + bs3.length) false))
        (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
        (tsMapPrefix M c d x.length (len + bs3.length))⟩) bs3.length
    (vec5_le_of (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun j hj => by
      have hnz : tsBitsTape bs3 (bs3.length - j) ≠ ⟨0, by decide⟩ := tsBitsTape_ne_zero (by omega) (by omega)
      have hd6 : tsDeltaSt M c d (.act (.setup ⟨6, by decide⟩ blk cnt)) (readInput x 0)
          (vec5 (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
            (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
            (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
            (tsBitsTape bs3 (bs3.length - j)) (tsMapPrefix M c d x.length (len + bs3.length) (len + bs3.length + 1))) =
          (.act (.setup ⟨6, by decide⟩ blk cnt), .stay,
            vec5 (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
              (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
              (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
              (tsBitsTape bs3 (bs3.length - j), .left)
              (tsMapPrefix M c d x.length (len + bs3.length) (len + bs3.length + 1), .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_iff_eq, hnz, ↓reduceIte]
        rw [hcnt_eq]; rfl
      exact ts_step_vec5 maxH
        (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1)
        (bs3.length - j) (len + bs3.length + 1)
        (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1)
        (bs3.length - (j + 1)) (len + bs3.length + 1)
        (tsBitsTape (List.replicate (len + bs3.length) false))
        (tsBitsTape (List.replicate (len + bs3.length) false))
        (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
        (tsMapPrefix M c d x.length (len + bs3.length))
        (tsBitsTape (List.replicate (len + bs3.length) false))
        (tsBitsTape (List.replicate (len + bs3.length) false))
        (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
        (tsMapPrefix M c d x.length (len + bs3.length))
        hd6 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl
        (by dsimp only [vec5_3, applyWorkMove]; rw [show bs3.length - j = (bs3.length - (j + 1)) + 1 by omega]; rfl)
        rfl (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  simp only [Nat.sub_zero, Nat.sub_self] at hrew
  have hd0 : tsDeltaSt M c d (.act (.setup ⟨6, by decide⟩ blk cnt)) (readInput x 0)
      (vec5 (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
        (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
        (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1))
        (tsBitsTape bs3 0) (tsMapPrefix M c d x.length (len + bs3.length) (len + bs3.length + 1))) =
      (nxt, .stay,
        vec5 (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
          (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
          (tsBitsTape (List.replicate (len + bs3.length) false) (len + bs3.length + 1), .stay)
          (tsBitsTape bs3 0, .right)
          (tsMapPrefix M c d x.length (len + bs3.length) (len + bs3.length + 1), .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct, nxt]
    simp only [vec5_3, tsBitsTape, beq_self_eq_true, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
  have hfin := ts_step_vec5 maxH
    (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1) 0 (len + bs3.length + 1)
    (len + bs3.length + 1) (len + bs3.length + 1) (len + bs3.length + 1) 1 (len + bs3.length + 1)
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
    (tsMapPrefix M c d x.length (len + bs3.length))
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false))
    (tsBitsTape (List.replicate (len + bs3.length) false)) (tsBitsTape bs3)
    (tsMapPrefix M c d x.length (len + bs3.length))
    hd0 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit hw (by simpa only [tsEmit] using hturn)) hrew)
    (by simpa only [tsEmit] using hfin)
  exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩

private theorem ts_setup_blk_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (blk : Fin 3) (hm : max (1 + (blk.val + 1) * tsWidth c d x.length + 1) (tsLogLen x.length + 1) ≤ maxH) :
    let len0 := 1 + blk.val * tsWidth c d x.length
    let len1 := 1 + (blk.val + 1) * tsWidth c d x.length
    let nxt : TsSt M c d := if h : blk.val < 2 then
        .act (.setup ⟨4, by decide⟩ ⟨blk.val + 1, by omega⟩
          ⟨c + d + 5, by dsimp only [tsSetupCntCap]; omega⟩)
      else .act (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M, by dsimp only [tsSetupCntCap]; omega⟩)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.setup ⟨4, by decide⟩ blk ⟨c + d + 5, by dsimp only [tsSetupCntCap]; omega⟩)),
            0, vec5 (len0 + 1) (len0 + 1) (len0 + 1) 1 (len0 + 1),
            vec5 (tsBitsTape (List.replicate len0 false)) (tsBitsTape (List.replicate len0 false))
              (tsBitsTape (List.replicate len0 false)) (tsBitsTape (tsBinSucc x.length))
              (tsMapPrefix M c d x.length len0)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.setup ⟨4, by decide⟩ blk ⟨c + d + 5, by dsimp only [tsSetupCntCap]; omega⟩)),
            0, vec5 (len0 + 1) (len0 + 1) (len0 + 1) 1 (len0 + 1),
            vec5 (tsBitsTape (List.replicate len0 false)) (tsBitsTape (List.replicate len0 false))
              (tsBitsTape (List.replicate len0 false)) (tsBitsTape (tsBinSucc x.length))
              (tsMapPrefix M c d x.length len0)⟩ =
          (⟨tsToNat nxt, 0, vec5 (len1 + 1) (len1 + 1) (len1 + 1) 1 (len1 + 1),
            vec5 (tsBitsTape (List.replicate len1 false)) (tsBitsTape (List.replicate len1 false))
              (tsBitsTape (List.replicate len1 false)) (tsBitsTape (tsBinSucc x.length))
              (tsMapPrefix M c d x.length len1)⟩, []) := by
  intro len0 len1 nxt
  have h1m : 1 ≤ maxH := by omega
  have hs4 := ts_setup4_loop (M := M) (c := c) (d := d) (x := x) maxH blk (by omega) h1m
  have hL : (tsBinSucc x.length).length = tsLogLen x.length := (tsBinSucc_spec x.length).2.1
  have hloop : ∀ (k : Nat) (hk : k ≤ d) (j : Nat),
      j = len0 + (c + d + 5) + (d - k) * tsLogLen x.length →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d)
                (.act (.setup ⟨5, by decide⟩ blk ⟨k, by dsimp only [tsSetupCntCap]; omega⟩)),
              0, vec5 (j + 1) (j + 1) (j + 1) 1 (j + 1),
              vec5 (tsBitsTape (List.replicate j false)) (tsBitsTape (List.replicate j false))
                (tsBitsTape (List.replicate j false)) (tsBitsTape (tsBinSucc x.length))
                (tsMapPrefix M c d x.length j)⟩).1.workHeads i ≤ maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d)
                (.act (.setup ⟨5, by decide⟩ blk ⟨k, by dsimp only [tsSetupCntCap]; omega⟩)),
              0, vec5 (j + 1) (j + 1) (j + 1) 1 (j + 1),
              vec5 (tsBitsTape (List.replicate j false)) (tsBitsTape (List.replicate j false))
                (tsBitsTape (List.replicate j false)) (tsBitsTape (tsBinSucc x.length))
                (tsMapPrefix M c d x.length j)⟩ =
            (⟨tsToNat nxt, 0, vec5 (len1 + 1) (len1 + 1) (len1 + 1) 1 (len1 + 1),
              vec5 (tsBitsTape (List.replicate len1 false)) (tsBitsTape (List.replicate len1 false))
                (tsBitsTape (List.replicate len1 false)) (tsBitsTape (tsBinSucc x.length))
                (tsMapPrefix M c d x.length len1)⟩, []) := by
    intro k hk; induction k with
    | zero =>
        intro j hj
        have hj_eq : j + tsLogLen x.length = len1 := by
          dsimp only [len0, len1, tsWidth] at hj ⊢; rw [Nat.sub_zero, Nat.succ_mul] at *; nlinarith
        have hr := ts_setup56_round (M := M) (c := c) (d := d) (x := x) maxH blk
          ⟨0, by dsimp only [tsSetupCntCap]; omega⟩ j (by omega) (by omega) (by omega)
        have hnx : (if h : blk.val < 2 then
            TsSt.act (.setup ⟨4, by decide⟩ ⟨blk.val + 1, by omega⟩
              ⟨min (c + d + 5) (tsSetupCntCap M c d - 1), by dsimp only [tsSetupCntCap]; omega⟩)
          else TsSt.act (.setup ⟨7, by decide⟩ 0
            ⟨min (tsQBits M) (tsSetupCntCap M c d - 1), by dsimp only [tsSetupCntCap]; omega⟩)) = nxt := by
          dsimp only [nxt]; split_ifs with hb2
          · congr 1; congr 1; exact Fin.ext (Nat.min_eq_left (by dsimp only [tsSetupCntCap]; omega))
          · congr 1; congr 1; exact Fin.ext (Nat.min_eq_left (by dsimp only [tsSetupCntCap]; omega))
        rcases hr with ⟨t, ht1, ht2⟩
        refine ⟨t, ht1, ?_⟩
        rw [hL, hj_eq] at ht2
        dsimp only at ht2
        rwa [hnx] at ht2
    | succ k ih =>
        intro j hj
        have hj_hi : j + tsLogLen x.length ≤ len1 := by
          have hk1 : (d - (k + 1)) + 1 ≤ d + 1 := by omega
          have := Nat.mul_le_mul_right (tsLogLen x.length) hk1
          dsimp only [len0, len1, tsWidth] at hj ⊢; rw [Nat.succ_mul] at *; nlinarith
        have hr := ts_setup56_round (M := M) (c := c) (d := d) (x := x) maxH blk
          ⟨k + 1, by dsimp only [tsSetupCntCap]; omega⟩ j (by omega) (by omega) (by omega)
        have hmin : (⟨min k (tsSetupCntCap M c d - 1), by dsimp only [tsSetupCntCap]; omega⟩ :
            Fin (tsSetupCntCap M c d)) = ⟨k, by dsimp only [tsSetupCntCap]; omega⟩ :=
          Fin.ext (Nat.min_eq_left (by dsimp only [tsSetupCntCap]; omega))
        rcases hr with ⟨t1, ht1a, ht1b⟩
        rw [hL] at ht1b; dsimp only at ht1b; rw [hmin] at ht1b
        have hj' : j + tsLogLen x.length = len0 + (c + d + 5) + (d - k) * tsLogLen x.length := by
          have : d - k = (d - (k + 1)) + 1 := by omega
          rw [hj, this, Nat.succ_mul]; omega
        obtain ⟨t2, ht2a, ht2b⟩ := ih (by omega) (j + tsLogLen x.length) hj'
        have hs := ts_seq_emit ⟨ht1a, ht1b⟩ ⟨ht2a, ht2b⟩
        exact ⟨t1 + t2, hs.1, by simpa only [List.nil_append] using hs.2⟩
  obtain ⟨t2, ht2⟩ := hloop d le_rfl (len0 + (c + d + 5)) (by simp)
  have hs := ts_seq_emit hs4 ht2
  exact ⟨_, hs.1, by simpa only [List.nil_append] using hs.2⟩

/-- Marker value `5` on `tsMapTape` across the `[q]` field. -/
theorem tsMapTape_q (M : ClockedSpaceTimeTM) (c d n j : Nat)
    (hj1 : 1 + 3 * tsWidth c d n < j) (hj2 : j ≤ 1 + 3 * tsWidth c d n + tsQBits M) :
    tsMapTape M c d n j = ⟨5, by decide⟩ := by
  have hbW := (ts_width_bounds c d n).1
  dsimp only [tsMapTape]
  simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬ (j ≤ 1 + tsWidth c d n) by omega,
    show ¬ (j ≤ 1 + 2 * tsWidth c d n) by omega, show ¬ (j ≤ 1 + 3 * tsWidth c d n) by omega, hj2]

/-- Marker value `6` on `tsMapTape` across the `[a]` field. -/
theorem tsMapTape_a (M : ClockedSpaceTimeTM) (c d n j : Nat)
    (hj1 : 1 + 3 * tsWidth c d n + tsQBits M < j) (hj2 : j ≤ tsNodeBits M c d n) :
    tsMapTape M c d n j = ⟨6, by decide⟩ := by
  have hbW := (ts_width_bounds c d n).1
  dsimp only [tsNodeBits] at hj2
  dsimp only [tsMapTape]
  simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show ¬ (j ≤ 1 + tsWidth c d n) by omega,
    show ¬ (j ≤ 1 + 2 * tsWidth c d n) by omega, show ¬ (j ≤ 1 + 3 * tsWidth c d n) by omega,
    show ¬ (j ≤ 1 + 3 * tsWidth c d n + tsQBits M) by omega, hj2]

private theorem ts_setup78_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (maxH : Nat)
    (hm : max (tsNodeBits M c d x.length + 1) (tsLogLen x.length + 1) ≤ maxH) :
    let len0 := 1 + 3 * tsWidth c d x.length
    let B := tsNodeBits M c d x.length
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M, by dsimp only [tsSetupCntCap]; omega⟩)),
            0, vec5 (len0 + 1) (len0 + 1) (len0 + 1) 1 (len0 + 1),
            vec5 (tsBitsTape (List.replicate len0 false)) (tsBitsTape (List.replicate len0 false))
              (tsBitsTape (List.replicate len0 false)) (tsBitsTape (tsBinSucc x.length))
              (tsMapPrefix M c d x.length len0)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M, by dsimp only [tsSetupCntCap]; omega⟩)),
            0, vec5 (len0 + 1) (len0 + 1) (len0 + 1) 1 (len0 + 1),
            vec5 (tsBitsTape (List.replicate len0 false)) (tsBitsTape (List.replicate len0 false))
              (tsBitsTape (List.replicate len0 false)) (tsBitsTape (tsBinSucc x.length))
              (tsMapPrefix M c d x.length len0)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨9, by decide⟩ 0 0)),
            0, vec5 (B + 1) (B + 1) (B + 1) 1 (B + 1),
            vec5 (tsBitsTape (tsBitsOfNat B 0)) (tsBitsTape (tsBitsOfNat B 0))
              (tsBitsTape (tsBitsOfNat B 0)) (tsBitsTape (tsBinSucc x.length))
              (tsMapTape M c d x.length)⟩, []) := by
  intro len0 B
  have h1m : 1 ≤ maxH := by have : 1 ≤ tsLogLen x.length := Nat.succ_pos _; omega
  have hB_eq : len0 + tsQBits M + tsABits M = B := rfl
  have hl7 := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d)
        (.act (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M - j, by dsimp only [tsSetupCntCap]; omega⟩)),
      0, vec5 (len0 + j + 1) (len0 + j + 1) (len0 + j + 1) 1 (len0 + j + 1),
      vec5 (tsBitsTape (List.replicate (len0 + j) false))
        (tsBitsTape (List.replicate (len0 + j) false))
        (tsBitsTape (List.replicate (len0 + j) false)) (tsBitsTape (tsBinSucc x.length))
        (tsMapPrefix M c d x.length (len0 + j))⟩) (tsQBits M)
    (vec5_le_of (by omega) (by omega) (by omega) h1m (by omega))
    (fun j hj => by
      have hcnt : tsQBits M - j = (tsQBits M - (j + 1)) + 1 := by omega
      have hmin : min (tsQBits M - (j + 1)) (tsSetupCntCap M c d - 1) = tsQBits M - (j + 1) := by
        dsimp only [tsSetupCntCap]; omega
      have htag : (⟨5, by decide⟩ : Fin 8) = tsMapTape M c d x.length (len0 + j + 1) :=
        (tsMapTape_q M c d x.length _ (by dsimp only [len0]; omega) (by dsimp only [len0]; omega)).symm
      have hd : tsDeltaSt M c d
          (.act (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M - j, by dsimp only [tsSetupCntCap]; omega⟩))
          (readInput x 0)
          (vec5 (tsBitsTape (List.replicate (len0 + j) false) (len0 + j + 1))
            (tsBitsTape (List.replicate (len0 + j) false) (len0 + j + 1))
            (tsBitsTape (List.replicate (len0 + j) false) (len0 + j + 1))
            (tsBitsTape (tsBinSucc x.length) 1)
            (tsMapPrefix M c d x.length (len0 + j) (len0 + j + 1))) =
          (.act (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M - (j + 1), by dsimp only [tsSetupCntCap]; omega⟩),
            .stay, vec5 (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right)
              (tsBitsTape (tsBinSucc x.length) 1, .stay) (⟨5, by decide⟩, .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; rw [hcnt]; dsimp only; simp only [hmin]; rfl
      have hwr := ts_wr04_step maxH 0 (len0 + j) 1 1 .stay (tsBitsTape (tsBinSucc x.length))
        ⟨5, by decide⟩ htag rfl hd (tsToNat_act_ne12 _) (by omega) (by omega) (max_le h1m h1m)
      simpa only [Nat.add_assoc] using hwr)
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero] at hl7
  have hd70 : tsDeltaSt M c d
      (.act (.setup ⟨7, by decide⟩ 0 ⟨0, by dsimp only [tsSetupCntCap]; omega⟩)) (readInput x 0)
      (vec5 (tsBitsTape (List.replicate (len0 + tsQBits M) false) (len0 + tsQBits M + 1))
        (tsBitsTape (List.replicate (len0 + tsQBits M) false) (len0 + tsQBits M + 1))
        (tsBitsTape (List.replicate (len0 + tsQBits M) false) (len0 + tsQBits M + 1))
        (tsBitsTape (tsBinSucc x.length) 1)
        (tsMapPrefix M c d x.length (len0 + tsQBits M) (len0 + tsQBits M + 1))) =
      (.act (.setup ⟨8, by decide⟩ 0 ⟨tsABits M, by dsimp only [tsSetupCntCap]; omega⟩), .stay,
        tsStayW (vec5 (tsBitsTape (List.replicate (len0 + tsQBits M) false) (len0 + tsQBits M + 1))
          (tsBitsTape (List.replicate (len0 + tsQBits M) false) (len0 + tsQBits M + 1))
          (tsBitsTape (List.replicate (len0 + tsQBits M) false) (len0 + tsQBits M + 1))
          (tsBitsTape (tsBinSucc x.length) 1)
          (tsMapPrefix M c d x.length (len0 + tsQBits M) (len0 + tsQBits M + 1))), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]
    simp only [Nat.min_eq_left (by dsimp only [tsSetupCntCap]; omega : tsABits M ≤ tsSetupCntCap M c d - 1)]
  have hs70 := ts_step_vec5 maxH
    (len0 + tsQBits M + 1) (len0 + tsQBits M + 1) (len0 + tsQBits M + 1) 1 (len0 + tsQBits M + 1)
    (len0 + tsQBits M + 1) (len0 + tsQBits M + 1) (len0 + tsQBits M + 1) 1 (len0 + tsQBits M + 1)
    (tsBitsTape (List.replicate (len0 + tsQBits M) false))
    (tsBitsTape (List.replicate (len0 + tsQBits M) false))
    (tsBitsTape (List.replicate (len0 + tsQBits M) false)) (tsBitsTape (tsBinSucc x.length))
    (tsMapPrefix M c d x.length (len0 + tsQBits M))
    (tsBitsTape (List.replicate (len0 + tsQBits M) false))
    (tsBitsTape (List.replicate (len0 + tsQBits M) false))
    (tsBitsTape (List.replicate (len0 + tsQBits M) false)) (tsBitsTape (tsBinSucc x.length))
    (tsMapPrefix M c d x.length (len0 + tsQBits M))
    hd70 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (max_le h1m h1m) (by omega)
  let len1 := len0 + tsQBits M
  have hl8 := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d)
        (.act (.setup ⟨8, by decide⟩ 0 ⟨tsABits M - j, by dsimp only [tsSetupCntCap]; omega⟩)),
      0, vec5 (len1 + j + 1) (len1 + j + 1) (len1 + j + 1) 1 (len1 + j + 1),
      vec5 (tsBitsTape (List.replicate (len1 + j) false))
        (tsBitsTape (List.replicate (len1 + j) false))
        (tsBitsTape (List.replicate (len1 + j) false)) (tsBitsTape (tsBinSucc x.length))
        (tsMapPrefix M c d x.length (len1 + j))⟩) (tsABits M)
    (vec5_le_of (by omega) (by omega) (by omega) h1m (by omega))
    (fun j hj => by
      have hcnt : tsABits M - j = (tsABits M - (j + 1)) + 1 := by omega
      have hmin : min (tsABits M - (j + 1)) (tsSetupCntCap M c d - 1) = tsABits M - (j + 1) := by
        dsimp only [tsSetupCntCap]; omega
      have htag : (⟨6, by decide⟩ : Fin 8) = tsMapTape M c d x.length (len1 + j + 1) :=
        (tsMapTape_a M c d x.length _ (by dsimp only [len1, len0]; omega)
          (by dsimp only [len1, len0, tsNodeBits]; omega)).symm
      have hd : tsDeltaSt M c d
          (.act (.setup ⟨8, by decide⟩ 0 ⟨tsABits M - j, by dsimp only [tsSetupCntCap]; omega⟩))
          (readInput x 0)
          (vec5 (tsBitsTape (List.replicate (len1 + j) false) (len1 + j + 1))
            (tsBitsTape (List.replicate (len1 + j) false) (len1 + j + 1))
            (tsBitsTape (List.replicate (len1 + j) false) (len1 + j + 1))
            (tsBitsTape (tsBinSucc x.length) 1)
            (tsMapPrefix M c d x.length (len1 + j) (len1 + j + 1))) =
          (.act (.setup ⟨8, by decide⟩ 0 ⟨tsABits M - (j + 1), by dsimp only [tsSetupCntCap]; omega⟩),
            .stay, vec5 (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right) (⟨1, by decide⟩, .right)
              (tsBitsTape (tsBinSucc x.length) 1, .stay) (⟨6, by decide⟩, .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; rw [hcnt]; dsimp only; simp only [hmin]; rfl
      have hwr := ts_wr04_step maxH 0 (len1 + j) 1 1 .stay (tsBitsTape (tsBinSucc x.length))
        ⟨6, by decide⟩ htag rfl hd (tsToNat_act_ne12 _) (by omega) (by omega) (max_le h1m h1m)
      simpa only [Nat.add_assoc] using hwr)
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero] at hl8
  have hd80 : tsDeltaSt M c d
      (.act (.setup ⟨8, by decide⟩ 0 ⟨0, by dsimp only [tsSetupCntCap]; omega⟩)) (readInput x 0)
      (vec5 (tsBitsTape (List.replicate (len1 + tsABits M) false) (len1 + tsABits M + 1))
        (tsBitsTape (List.replicate (len1 + tsABits M) false) (len1 + tsABits M + 1))
        (tsBitsTape (List.replicate (len1 + tsABits M) false) (len1 + tsABits M + 1))
        (tsBitsTape (tsBinSucc x.length) 1)
        (tsMapPrefix M c d x.length (len1 + tsABits M) (len1 + tsABits M + 1))) =
      (.act (.setup ⟨9, by decide⟩ 0 0), .stay,
        tsStayW (vec5 (tsBitsTape (List.replicate (len1 + tsABits M) false) (len1 + tsABits M + 1))
          (tsBitsTape (List.replicate (len1 + tsABits M) false) (len1 + tsABits M + 1))
          (tsBitsTape (List.replicate (len1 + tsABits M) false) (len1 + tsABits M + 1))
          (tsBitsTape (tsBinSucc x.length) 1)
          (tsMapPrefix M c d x.length (len1 + tsABits M) (len1 + tsABits M + 1))), none) := rfl
  have hs80 := ts_step_vec5 maxH
    (len1 + tsABits M + 1) (len1 + tsABits M + 1) (len1 + tsABits M + 1) 1 (len1 + tsABits M + 1)
    (len1 + tsABits M + 1) (len1 + tsABits M + 1) (len1 + tsABits M + 1) 1 (len1 + tsABits M + 1)
    (tsBitsTape (List.replicate (len1 + tsABits M) false))
    (tsBitsTape (List.replicate (len1 + tsABits M) false))
    (tsBitsTape (List.replicate (len1 + tsABits M) false)) (tsBitsTape (tsBinSucc x.length))
    (tsMapPrefix M c d x.length (len1 + tsABits M))
    (tsBitsTape (List.replicate (len1 + tsABits M) false))
    (tsBitsTape (List.replicate (len1 + tsABits M) false))
    (tsBitsTape (List.replicate (len1 + tsABits M) false)) (tsBitsTape (tsBinSucc x.length))
    (tsMapPrefix M c d x.length (len1 + tsABits M))
    hd80 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (max_le h1m h1m) (by omega)
  have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit hl7 (by simpa only [tsEmit] using hs70)) hl8)
    (by simpa only [tsEmit] using hs80)
  rw [show len1 + tsABits M = B from hB_eq, ts_rep_bitsOfNat_zero B |>.symm, ts_mapPrefix_full] at hall
  exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩

private theorem ts_setup910_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (maxH : Nat)
    (hm : max (tsNodeBits M c d x.length + 1) (tsLogLen x.length + 1) ≤ maxH) :
    let B := tsNodeBits M c d x.length
    let z := tsBitsTape (tsBitsOfNat B 0)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨9, by decide⟩ 0 0)),
            0, vec5 (B + 1) (B + 1) (B + 1) 1 (B + 1),
            vec5 z z z (tsBitsTape (tsBinSucc x.length)) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨9, by decide⟩ 0 0)),
            0, vec5 (B + 1) (B + 1) (B + 1) 1 (B + 1),
            vec5 z z z (tsBitsTape (tsBinSucc x.length)) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act .emitOnes),
            0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩, []) := by
  intro B z
  set bs3 := tsBinSucc x.length
  have hL : bs3.length = tsLogLen x.length := (tsBinSucc_spec x.length).2.1
  have hbsPos : 1 ≤ bs3.length := (tsBinSucc_spec x.length).2.2
  have hBPos : 1 ≤ B := by dsimp only [B, tsNodeBits]; omega
  have h1m : 1 ≤ maxH := by omega
  have hBm : B + 1 ≤ maxH := by omega
  have hz_nz : ∀ j, 1 ≤ j → j ≤ B → z j ≠ ⟨0, by decide⟩ := fun j hj1 hj2 => by
    dsimp only [z]; rw [ts_rep_bitsOfNat_zero]; exact tsBitsTape_ne_zero hj1 (by simp [hj2])
  have hw9 := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨9, by decide⟩ 0 0)), 0,
      vec5 (B + 1) (B + 1) (B + 1) (j + 1) (B + 1),
      vec5 z z z (tsBitsTape bs3) (tsMapTape M c d x.length)⟩) bs3.length
    (vec5_le_of hBm hBm hBm h1m hBm)
    (fun j hj => by
      have hnz : tsBitsTape bs3 (j + 1) ≠ ⟨0, by decide⟩ := tsBitsTape_ne_zero (by omega) (by omega)
      have hd9 : tsDeltaSt M c d (.act (.setup ⟨9, by decide⟩ 0 0)) (readInput x 0)
          (vec5 (z (B + 1)) (z (B + 1)) (z (B + 1)) (tsBitsTape bs3 (j + 1))
            (tsMapTape M c d x.length (B + 1))) =
          (.act (.setup ⟨9, by decide⟩ 0 0), .stay,
            vec5 (z (B + 1), .stay) (z (B + 1), .stay) (z (B + 1), .stay)
              (tsBitsTape bs3 (j + 1), .right) (tsMapTape M c d x.length (B + 1), .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_iff_eq, hnz, ↓reduceIte]; rfl
      exact ts_step_vec5 maxH (B + 1) (B + 1) (B + 1) (j + 1) (B + 1)
        (B + 1) (B + 1) (B + 1) (j + 2) (B + 1)
        z z z (tsBitsTape bs3) (tsMapTape M c d x.length)
        z z z (tsBitsTape bs3) (tsMapTape M c d x.length)
        hd9 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (max_le hBm hBm) (max_le hBm hBm) (max_le hBm hBm) (by omega) (max_le hBm hBm))
  have hend : tsBitsTape bs3 (bs3.length + 1) = ⟨0, by decide⟩ := tsBitsTape_end bs3
  have hd90 : tsDeltaSt M c d (.act (.setup ⟨9, by decide⟩ 0 0)) (readInput x 0)
      (vec5 (z (B + 1)) (z (B + 1)) (z (B + 1)) (tsBitsTape bs3 (bs3.length + 1))
        (tsMapTape M c d x.length (B + 1))) =
      (.act (.setup ⟨10, by decide⟩ 0 0), .stay,
        vec5 (z (B + 1), .stay) (z (B + 1), .stay) (z (B + 1), .stay)
          (tsBitsTape bs3 (bs3.length + 1), .left) (tsMapTape M c d x.length (B + 1), .stay), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, hend]; rfl
  have hs90 := ts_step_vec5 maxH
    (B + 1) (B + 1) (B + 1) (bs3.length + 1) (B + 1) (B + 1) (B + 1) (B + 1) bs3.length (B + 1)
    z z z (tsBitsTape bs3) (tsMapTape M c d x.length)
    z z z (tsBitsTape bs3) (tsMapTape M c d x.length)
    hd90 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (max_le hBm hBm) (max_le hBm hBm) (max_le hBm hBm) (by omega) (max_le hBm hBm)
  let t3k (k j : Nat) : Fin 8 := if j ≤ k then tsBitsTape bs3 j else ⟨0, by decide⟩
  have ht3_top : t3k bs3.length = tsBitsTape bs3 := by
    funext j; dsimp only [t3k]; split_ifs with hj
    · rfl
    · cases j with | zero => omega | succ m => simp [tsBitsTape, show bs3.length ≤ m by omega]
  have ht3_zero : t3k 0 = fun _ => 0 := by
    funext j; dsimp only [t3k]; split_ifs with hj
    · have : j = 0 := Nat.eq_zero_of_le_zero hj; subst this; rfl
    · rfl
  have hw10 := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.setup ⟨10, by decide⟩ 0 0)), 0,
      vec5 (B + 1) (B + 1) (B + 1) (bs3.length - j) (B + 1),
      vec5 z z z (t3k (bs3.length - j)) (tsMapTape M c d x.length)⟩) bs3.length
    (vec5_le_of hBm hBm hBm (by omega) hBm)
    (fun j hj => by
      have hnz : t3k (bs3.length - j) (bs3.length - j) ≠ ⟨0, by decide⟩ := by
        simp only [t3k, le_refl, ↓reduceIte]; exact tsBitsTape_ne_zero (by omega) (by omega)
      have hcl : (fun m => if m = bs3.length - j then (⟨0, by decide⟩ : Fin 8)
            else t3k (bs3.length - j) m) = t3k (bs3.length - (j + 1)) := by
        funext m; dsimp only [t3k]; split_ifs <;> first | rfl | omega
      have hd10 : tsDeltaSt M c d (.act (.setup ⟨10, by decide⟩ 0 0)) (readInput x 0)
          (vec5 (z (B + 1)) (z (B + 1)) (z (B + 1)) (t3k (bs3.length - j) (bs3.length - j))
            (tsMapTape M c d x.length (B + 1))) =
          (.act (.setup ⟨10, by decide⟩ 0 0), .stay,
            vec5 (z (B + 1), .stay) (z (B + 1), .stay) (z (B + 1), .stay)
              (⟨0, by decide⟩, .left) (tsMapTape M c d x.length (B + 1), .stay), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_3, beq_iff_eq, hnz, ↓reduceIte]; rfl
      exact ts_step_vec5 maxH
        (B + 1) (B + 1) (B + 1) (bs3.length - j) (B + 1)
        (B + 1) (B + 1) (B + 1) (bs3.length - (j + 1)) (B + 1)
        z z z (t3k (bs3.length - j)) (tsMapTape M c d x.length)
        z z z (t3k (bs3.length - (j + 1))) (tsMapTape M c d x.length)
        hd10 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl
        (by dsimp only [vec5_3, applyWorkMove]; rw [show bs3.length - j = (bs3.length - (j + 1)) + 1 by omega]; rfl)
        rfl (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) hcl (setCell_self _ _)
        (max_le hBm hBm) (max_le hBm hBm) (max_le hBm hBm) (by omega) (max_le hBm hBm))
  simp only [Nat.sub_zero, Nat.sub_self] at hw10
  rw [ht3_top, ht3_zero] at hw10
  have hd100 : tsDeltaSt M c d (.act (.setup ⟨10, by decide⟩ 0 0)) (readInput x 0)
      (vec5 (z (B + 1)) (z (B + 1)) (z (B + 1)) 0 (tsMapTape M c d x.length (B + 1))) =
      (.act .setupRew4, .stay,
        vec5 (z (B + 1), .left) (z (B + 1), .left) (z (B + 1), .left)
          ((⟨0, by decide⟩ : Fin 8), .right) (tsMapTape M c d x.length (B + 1), .left), none) := rfl
  have hs100 := ts_step_vec5 maxH (B + 1) (B + 1) (B + 1) 0 (B + 1) B B B 1 B
    z z z (fun _ => 0) (tsMapTape M c d x.length)
    z z z (fun _ => 0) (tsMapTape M c d x.length)
    hd100 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0)
    (by simp [applyWorkMove]) (by simp [applyWorkMove]) (by simp [applyWorkMove]) rfl
    (by simp [applyWorkMove])
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hrew4 := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act .setupRew4), 0,
      vec5 (B - j) (B - j) (B - j) 1 (B - j), vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩)
    B (vec5_le_of (by omega) (by omega) (by omega) h1m (by omega))
    (fun j hj => by
      have hz0 : z (B - j) ≠ ⟨0, by decide⟩ := hz_nz (B - j) (by omega) (by omega)
      have hm0 : tsMapTape M c d x.length (B - j) ≠ ⟨0, by decide⟩ :=
        tsMapTape_ne_zero M c d x.length (B - j) (by omega) (by omega)
      have hdr : tsDeltaSt M c d (.act .setupRew4) (readInput x 0)
          (vec5 (z (B - j)) (z (B - j)) (z (B - j)) 0 (tsMapTape M c d x.length (B - j))) =
          (.act .setupRew4, .stay,
            vec5 (z (B - j), .left) (z (B - j), .left) (z (B - j), .left)
              ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (B - j), .left), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [vec5_0, vec5_1, vec5_2, vec5_4, beq_eq_false_iff_ne.mpr hz0,
          beq_eq_false_iff_ne.mpr hm0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
      have hmv : applyWorkMove (B - j) .left = B - (j + 1) := by
        rw [show B - j = (B - (j + 1)) + 1 by omega]; rfl
      exact ts_step_vec5 maxH (B - j) (B - j) (B - j) 1 (B - j)
        (B - (j + 1)) (B - (j + 1)) (B - (j + 1)) 1 (B - (j + 1))
        z z z (fun _ => 0) (tsMapTape M c d x.length)
        z z z (fun _ => 0) (tsMapTape M c d x.length)
        hdr (tsToNat_act_ne12 _) (applyMove_stay_eq x 0)
        hmv hmv hmv rfl hmv
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (by omega) (by omega) h1m (by omega))
  simp only [Nat.sub_zero, Nat.sub_self] at hrew4
  have hz0_eq : z 0 = ⟨0, by decide⟩ := by dsimp only [z]; rfl
  have hm0_eq : tsMapTape M c d x.length 0 = ⟨0, by decide⟩ := rfl
  have hd_end : tsDeltaSt M c d (.act .setupRew4) (readInput x 0)
      (vec5 (z 0) (z 0) (z 0) 0 (tsMapTape M c d x.length 0)) =
      (.act .emitOnes, .stay,
        vec5 (z 0, .right) (z 0, .right) (z 0, .right) ((⟨0, by decide⟩ : Fin 8), .stay)
          (tsMapTape M c d x.length 0, .right), none) := by
    rw [hz0_eq, hm0_eq]; rfl
  have hs_end := ts_step_vec5 maxH 0 0 0 1 0 1 1 1 1 1
    z z z (fun _ => 0) (tsMapTape M c d x.length)
    z z z (fun _ => 0) (tsMapTape M c d x.length)
    hd_end (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) (by omega) (by omega) h1m (by omega)
  rw [show tsEmit none = [] from rfl] at hs90 hs100 hs_end
  have hall := ts_seq_emit (ts_seq_emit (ts_seq_emit (ts_seq_emit
    (ts_seq_emit hw9 hs90) hw10) hs100) hrew4) hs_end
  exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩

private theorem tsCnt_cdf (M : ClockedSpaceTimeTM) (c d : Nat) :
    c + d + 5 < tsSetupCntCap M c d := by
  dsimp only [tsSetupCntCap]; omega

private theorem tsCnt_q (M : ClockedSpaceTimeTM) (c d : Nat) :
    tsQBits M < tsSetupCntCap M c d := by
  dsimp only [tsSetupCntCap]; omega

/-- Phase 1 trace: `tsMT` initializes all work tapes and emits `1^N ++ [false]`. -/
theorem ts_setup_phase1_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) :
    let B := tsNodeBits M c d x.length
    let z := tsBitsTape (tsBitsOfNat B 0)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s (tsMT M c d).initCfg).1.workHeads i ≤
          tsMaxH M c d x.length) ∧
        (tsMT M c d).runSteps x t (tsMT M c d).initCfg =
          (⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST false true false true true true true 0 0 0 0)),
            0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩,
            List.replicate (2 ^ B) true ++ [false]) := by
  intro B z
  set maxH := tsMaxH M c d x.length
  have hbm := ts_maxH_bounds M c d x.length
  obtain ⟨tm, hm⟩ := ts_setup_measure_sim M c d x
  obtain ⟨tb0, hb0⟩ := ts_setup_blk_sim (M := M) (c := c) (d := d) (x := x) maxH 0
    (by dsimp only [B, tsNodeBits] at hbm ⊢; exact max_le (by omega) hbm.2)
  obtain ⟨tb1, hb1⟩ := ts_setup_blk_sim (M := M) (c := c) (d := d) (x := x) maxH 1
    (by dsimp only [B, tsNodeBits] at hbm ⊢; exact max_le (by omega) hbm.2)
  obtain ⟨tb2, hb2⟩ := ts_setup_blk_sim (M := M) (c := c) (d := d) (x := x) maxH 2
    (by dsimp only [B, tsNodeBits] at hbm ⊢; exact max_le (by omega) hbm.2)
  obtain ⟨t78, h78⟩ := ts_setup78_sim M c d x maxH (max_le hbm.1 hbm.2)
  obtain ⟨t910, h910⟩ := ts_setup910_sim M c d x maxH (max_le hbm.1 hbm.2)
  have hhb0 : (if h : (0 : Fin 3).val < 2 then
        TsSt.act (M := M) (c := c) (d := d) (.setup ⟨4, by decide⟩ ⟨(0 : Fin 3).val + 1, by omega⟩
          ⟨c + d + 5, tsCnt_cdf M c d⟩)
      else TsSt.act (M := M) (c := c) (d := d) (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M, tsCnt_q M c d⟩)) =
      .act (.setup ⟨4, by decide⟩ 1 ⟨c + d + 5, tsCnt_cdf M c d⟩) := rfl
  have hhb1 : (if h : (1 : Fin 3).val < 2 then
        TsSt.act (M := M) (c := c) (d := d) (.setup ⟨4, by decide⟩ ⟨(1 : Fin 3).val + 1, by omega⟩
          ⟨c + d + 5, tsCnt_cdf M c d⟩)
      else TsSt.act (M := M) (c := c) (d := d) (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M, tsCnt_q M c d⟩)) =
      .act (.setup ⟨4, by decide⟩ 2 ⟨c + d + 5, tsCnt_cdf M c d⟩) := rfl
  have hhb2 : (if h : (2 : Fin 3).val < 2 then
        TsSt.act (M := M) (c := c) (d := d) (.setup ⟨4, by decide⟩ ⟨(2 : Fin 3).val + 1, by omega⟩
          ⟨c + d + 5, tsCnt_cdf M c d⟩)
      else TsSt.act (M := M) (c := c) (d := d) (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M, tsCnt_q M c d⟩)) =
      .act (.setup ⟨7, by decide⟩ 0 ⟨tsQBits M, tsCnt_q M c d⟩) := rfl
  rw [hhb0] at hb0; rw [hhb1] at hb1; rw [hhb2] at hb2
  have hf0 : (0 : Fin 3).val = 0 := rfl
  have hf1 : (1 : Fin 3).val = 1 := rfl
  have hf2 : (2 : Fin 3).val = 2 := rfl
  simp only [hf0, hf1, hf2, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero, Nat.add_assoc,
    show (1 : Nat) + 1 = 2 from rfl, show (2 : Nat) + 1 = 3 from rfl] at hb0 hb1 hb2 h78 h910
  have h01 := ts_seq_emit hm hb0
  have h02 := ts_seq_emit h01 hb1
  have h03 := ts_seq_emit h02 hb2
  have h04 := ts_seq_emit h03 h78
  have h05 := ts_seq_emit h04 h910
  have hsetup : (∀ s ≤ _, ∀ i, ((tsMT M c d).runSteps x s (tsMT M c d).initCfg).1.workHeads i ≤ maxH) ∧
      (tsMT M c d).runSteps x (tm + tb0 + tb1 + tb2 + t78 + t910) (tsMT M c d).initCfg =
        (⟨tsToNat (M := M) (c := c) (d := d) (.act .emitOnes),
          0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩, []) :=
    ⟨h05.1, by simpa only [List.nil_append] using h05.2⟩
  have h1m : 1 ≤ maxH := by have : 1 ≤ tsLogLen x.length := Nat.succ_pos _; dsimp only [maxH]; omega
  have hBm : B + 1 ≤ maxH := hbm.1
  have hupd0 : ∀ (t : Nat → Fin 8),
      tsUpdT 0 t (vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)) =
        vec5 t z z (fun _ => 0) (tsMapTape M c d x.length) := fun t =>
    vec5_ext (by simp [tsUpdT]) (by simp [tsUpdT]) (by simp [tsUpdT]) (by simp [tsUpdT]) (by simp [tsUpdT])
  have hupdh0 : tsUpdH 0 1 (vec5 1 1 1 1 1) = vec5 1 1 1 1 1 :=
    vec5_ext (by simp [tsUpdH]) (by simp [tsUpdH]) (by simp [tsUpdH]) (by simp [tsUpdH]) (by simp [tsUpdH])
  have hloop : ∀ k u : Nat, k + u = 2 ^ B → u < 2 ^ B →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat (M := M) (c := c) (d := d) (.act .emitOnes),
              0, vec5 1 1 1 1 1,
              vec5 (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat (M := M) (c := c) (d := d) (.act .emitOnes),
              0, vec5 1 1 1 1 1,
              vec5 (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)⟩ =
            (⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST false true false true true true true 0 0 0 0)),
              0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩,
              List.replicate k true ++ [false]) := by
    intro k; induction k with
    | zero => intro u hk hu; omega
    | succ k ih =>
        intro u hk hu
        have he1 := ts_step_vec5 maxH 1 1 1 1 1 1 1 1 1 1
          (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)
          (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)
          (rfl : tsDeltaSt M c d (.act .emitOnes) (readInput x 0) _ = _)
          (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
          (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
          h1m h1m h1m h1m h1m
        rw [show tsEmit (some true) = [true] from rfl] at he1
        have hinc := ts_inc_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
          0 0 1 0 (vec5 1 1 1 1 1) (vec5 z z z (fun _ => 0) (tsMapTape M c d x.length))
          B u hu (by rw [hupdh0]; exact vec5_le_of h1m h1m h1m h1m h1m) hBm
        obtain ⟨tinc, htinc⟩ := hinc
        rw [tsIncBits_spec B u hu, hupdh0, hupd0, hupd0] at htinc
        by_cases hlt : u + 1 < 2 ^ B
        · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at htinc
          obtain ⟨t2, h2⟩ := ih (u + 1) (by omega) hlt
          have h12 := ts_seq_emit (ts_seq_emit he1 htinc) h2
          exact ⟨_, h12.1, by simpa [List.replicate_succ] using h12.2⟩
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [hlt, ↓reduceIte] at htinc
          have hd_del : tsDeltaSt M c d (.act .emitDelim) (readInput x 0)
              (vec5 (z 1) (z 1) (z 1) 0 (tsMapTape M c d x.length 1)) =
              (.act (.evalST false true false true true true true 0 0 0 0), .stay,
                tsStayW (vec5 (z 1) (z 1) (z 1) 0 (tsMapTape M c d x.length 1)), some false) := rfl
          have hdel := ts_step_vec5 maxH 1 1 1 1 1 1 1 1 1 1
            z z z (fun _ => 0) (tsMapTape M c d x.length)
            z z z (fun _ => 0) (tsMapTape M c d x.length)
            hd_del (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
            (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
            h1m h1m h1m h1m h1m
          have h123 := ts_seq_emit (ts_seq_emit he1 htinc) hdel
          exact ⟨_, h123.1, by simpa [tsEmit, List.replicate_succ] using h123.2⟩
  obtain ⟨tp1, hp1⟩ := hloop (2 ^ B) 0 (by omega) (Nat.pow_pos (by decide))
  have hall := ts_seq_emit hsetup hp1
  exact ⟨_, hall.1, by simpa only [List.nil_append] using hall.2⟩

/-- Mid-list cell lookup identity `tsBitsTape (pre ++ b :: suf) (pre.length + 1) = tsBitSym b`. -/
theorem tsBitsTape_mid (pre : List Bool) (b : Bool) (suf : List Bool) :
    tsBitsTape (pre ++ b :: suf) (pre.length + 1) = tsBitSym b := by
  rw [tsBitsTape_at (by simp)]; simp

/-- Bit-accumulation step bound preserving `acc < 2 ^ K`. -/
theorem ts_acc_step_lt {acc k bl K : Nat} (b : Bool)
    (hacc : acc < 2 ^ k) (hk : k + (bl + 1) ≤ K) :
    acc + (if b then 2 ^ k else 0) < 2 ^ K := by
  have h1 : acc + (if b then 2 ^ k else 0) < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; cases b <;> simp <;> omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))

/-- Upper bound `bitsVal bs < 2 ^ bs.length`. -/
theorem ts_bitsVal_lt_pow : ∀ (bs : List Bool), bitsVal bs < 2 ^ bs.length
  | [] => by decide
  | b :: tl => by
      have ih := ts_bitsVal_lt_pow tl
      rw [bitsVal, List.length_cons, Nat.pow_succ']; cases b <;> simp <;> omega

private theorem ts_evalST_blk2 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (isT kF : Bool) (t1 t2 : Nat → Fin 8) (u_bits : List Bool)
    (h1m : 1 ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blk pre suf : List Bool) (f0Z f0T : Bool),
      u_bits = pre ++ blk ++ suf →
      1 ≤ pre.length →
      pre.length + blk.length ≤ 1 + tsWidth c d x.length →
      let pos0 := pre.length + 1
      let pos1 := pre.length + blk.length + 1
      (∀ s ≤ blk.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T true true 0 0 0 0)),
            0, vec5 pos0 1 1 1 pos0,
            vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blk.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T true true 0 0 0 0)),
            0, vec5 pos0 1 1 1 pos0, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.evalST isT false kF (f0Z && tsAllFalse blk) (f0T && tsAllTrue blk) true true 0 0 0 0)),
            0, vec5 pos1 1 1 1 pos1, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩, []) := by
  intro blk
  induction blk with
  | nil =>
      intro pre suf f0Z f0T heq hpre hhi
      have hpl : pre.length ≤ u_bits.length := by have := congrArg List.length heq; simp at this; omega
      simp only [List.length_nil, Nat.add_zero, tsAllFalse, tsAllTrue, Bool.and_true]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) h1m h1m h1m (by omega), rfl⟩
  | cons b tl ih =>
      intro pre suf f0Z f0T heq hpre hhi
      have hu_at : tsBitsTape u_bits (pre.length + 1) = tsBitSym b := by
        rw [heq, List.append_assoc]; exact tsBitsTape_mid pre b (tl ++ suf)
      have hm_at : tsMapTape M c d x.length (pre.length + 1) = ⟨2, by decide⟩ :=
        tsMapTape_blk M c d x.length 0 (by simp; omega) (by simp at hhi ⊢; omega)
      have hb_eq : (tsBitSym b == ⟨2, by decide⟩) = b := by cases b <;> decide
      have hd : tsDeltaSt M c d (.act (.evalST isT false kF f0Z f0T true true 0 0 0 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (pre.length + 1)) (t1 1) (t2 1) 0 (tsMapTape M c d x.length (pre.length + 1))) =
          (.act (.evalST isT false kF (f0Z && !b) (f0T && b) true true 0 0 0 0), .stay,
            vec5 (tsBitsTape u_bits (pre.length + 1), .right) (t1 1, .stay) (t2 1, .stay)
              ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (pre.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, vec5_4, hu_at, hm_at, hb_eq]; rfl
      have hlen_le : pre.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heq; simp at this; omega
      have hstep := ts_step_vec5 maxH (pre.length + 1) 1 1 1 (pre.length + 1)
        (pre.length + 2) 1 1 1 (pre.length + 2)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (max_le h1m h1m) (max_le h1m h1m) (max_le h1m h1m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hsub := ih (pre ++ [b]) suf (f0Z && !b) (f0T && b)
        (by rw [heq]; simp [List.append_assoc]) (by simp) (by simp at hhi ⊢; omega)
      simp only [List.length_append, List.length_singleton] at hsub
      have hs := ts_seq_emit hstep hsub
      rw [show 1 + tl.length = (b :: tl).length from Nat.add_comm 1 _,
        show pre.length + 1 + tl.length + 1 = pre.length + (b :: tl).length + 1 by simp; omega] at hs
      simpa only [tsAllFalse, tsAllTrue, Bool.and_assoc, List.nil_append] using hs

private theorem ts_evalST_blk3 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (isT kF f0Z f0T : Bool) (t1 t2 : Nat → Fin 8) (u_bits : List Bool)
    (h1m : 1 ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blk pre suf : List Bool) (f1Z : Bool),
      u_bits = pre ++ blk ++ suf →
      1 + tsWidth c d x.length ≤ pre.length →
      pre.length + blk.length ≤ 1 + 2 * tsWidth c d x.length →
      let pos0 := pre.length + 1
      let pos1 := pre.length + blk.length + 1
      (∀ s ≤ blk.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T f1Z true 0 0 0 0)),
            0, vec5 pos0 1 1 1 pos0,
            vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blk.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T f1Z true 0 0 0 0)),
            0, vec5 pos0 1 1 1 pos0, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.evalST isT false kF f0Z f0T (f1Z && tsAllFalse blk) true 0 0 0 0)),
            0, vec5 pos1 1 1 1 pos1, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩, []) := by
  intro blk
  induction blk with
  | nil =>
      intro pre suf f1Z heq hpre hhi
      have hpl : pre.length ≤ u_bits.length := by have := congrArg List.length heq; simp at this; omega
      simp only [List.length_nil, Nat.add_zero, tsAllFalse, Bool.and_true]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) h1m h1m h1m (by omega), rfl⟩
  | cons b tl ih =>
      intro pre suf f1Z heq hpre hhi
      have hu_at : tsBitsTape u_bits (pre.length + 1) = tsBitSym b := by
        rw [heq, List.append_assoc]; exact tsBitsTape_mid pre b (tl ++ suf)
      have hm_at : tsMapTape M c d x.length (pre.length + 1) = ⟨3, by decide⟩ :=
        tsMapTape_blk M c d x.length 1 (by simp; omega) (by simp at hhi ⊢; omega)
      have hb_eq : (tsBitSym b == ⟨2, by decide⟩) = b := by cases b <;> decide
      have hd : tsDeltaSt M c d (.act (.evalST isT false kF f0Z f0T f1Z true 0 0 0 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (pre.length + 1)) (t1 1) (t2 1) 0 (tsMapTape M c d x.length (pre.length + 1))) =
          (.act (.evalST isT false kF f0Z f0T (f1Z && !b) true 0 0 0 0), .stay,
            vec5 (tsBitsTape u_bits (pre.length + 1), .right) (t1 1, .stay) (t2 1, .stay)
              ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (pre.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, vec5_4, hu_at, hm_at, hb_eq]; rfl
      have hlen_le : pre.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heq; simp at this; omega
      have hstep := ts_step_vec5 maxH (pre.length + 1) 1 1 1 (pre.length + 1)
        (pre.length + 2) 1 1 1 (pre.length + 2)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (max_le h1m h1m) (max_le h1m h1m) (max_le h1m h1m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hsub := ih (pre ++ [b]) suf (f1Z && !b)
        (by rw [heq]; simp [List.append_assoc]) (by simp; omega) (by simp at hhi ⊢; omega)
      simp only [List.length_append, List.length_singleton] at hsub
      have hs := ts_seq_emit hstep hsub
      rw [show 1 + tl.length = (b :: tl).length from Nat.add_comm 1 _,
        show pre.length + 1 + tl.length + 1 = pre.length + (b :: tl).length + 1 by simp; omega] at hs
      simpa only [tsAllFalse, Bool.and_assoc, List.nil_append] using hs

private theorem ts_evalST_blk4 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (isT kF f0Z f0T f1Z : Bool) (t1 t2 : Nat → Fin 8) (u_bits : List Bool)
    (h1m : 1 ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blk pre suf : List Bool) (f2Z : Bool),
      u_bits = pre ++ blk ++ suf →
      1 + 2 * tsWidth c d x.length ≤ pre.length →
      pre.length + blk.length ≤ 1 + 3 * tsWidth c d x.length →
      let pos0 := pre.length + 1
      let pos1 := pre.length + blk.length + 1
      (∀ s ≤ blk.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T f1Z f2Z 0 0 0 0)),
            0, vec5 pos0 1 1 1 pos0,
            vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blk.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T f1Z f2Z 0 0 0 0)),
            0, vec5 pos0 1 1 1 pos0, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.evalST isT false kF f0Z f0T f1Z (f2Z && tsAllFalse blk) 0 0 0 0)),
            0, vec5 pos1 1 1 1 pos1, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩, []) := by
  intro blk
  induction blk with
  | nil =>
      intro pre suf f2Z heq hpre hhi
      have hpl : pre.length ≤ u_bits.length := by have := congrArg List.length heq; simp at this; omega
      simp only [List.length_nil, Nat.add_zero, tsAllFalse, Bool.and_true]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) h1m h1m h1m (by omega), rfl⟩
  | cons b tl ih =>
      intro pre suf f2Z heq hpre hhi
      have hu_at : tsBitsTape u_bits (pre.length + 1) = tsBitSym b := by
        rw [heq, List.append_assoc]; exact tsBitsTape_mid pre b (tl ++ suf)
      have hm_at : tsMapTape M c d x.length (pre.length + 1) = ⟨4, by decide⟩ :=
        tsMapTape_blk M c d x.length 2 (by simp; omega) (by simp at hhi ⊢; omega)
      have hb_eq : (tsBitSym b == ⟨2, by decide⟩) = b := by cases b <;> decide
      have hd : tsDeltaSt M c d (.act (.evalST isT false kF f0Z f0T f1Z f2Z 0 0 0 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (pre.length + 1)) (t1 1) (t2 1) 0 (tsMapTape M c d x.length (pre.length + 1))) =
          (.act (.evalST isT false kF f0Z f0T f1Z (f2Z && !b) 0 0 0 0), .stay,
            vec5 (tsBitsTape u_bits (pre.length + 1), .right) (t1 1, .stay) (t2 1, .stay)
              ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (pre.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, vec5_4, hu_at, hm_at, hb_eq]; rfl
      have hlen_le : pre.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heq; simp at this; omega
      have hstep := ts_step_vec5 maxH (pre.length + 1) 1 1 1 (pre.length + 1)
        (pre.length + 2) 1 1 1 (pre.length + 2)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (max_le h1m h1m) (max_le h1m h1m) (max_le h1m h1m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hsub := ih (pre ++ [b]) suf (f2Z && !b)
        (by rw [heq]; simp [List.append_assoc]) (by simp; omega) (by simp at hhi ⊢; omega)
      simp only [List.length_append, List.length_singleton] at hsub
      have hs := ts_seq_emit hstep hsub
      rw [show 1 + tl.length = (b :: tl).length from Nat.add_comm 1 _,
        show pre.length + 1 + tl.length + 1 = pre.length + (b :: tl).length + 1 by simp; omega] at hs
      simpa only [tsAllFalse, Bool.and_assoc, List.nil_append] using hs

private theorem ts_evalST_blk5 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (isT kF f0Z f0T f1Z f2Z : Bool) (t1 t2 : Nat → Fin 8) (u_bits : List Bool)
    (h1m : 1 ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blk pre suf : List Bool) (qP : Fin (tsQBits M + 1)) (qV : Fin (2 ^ tsQBits M))
      (heq : u_bits = pre ++ blk ++ suf) (hpre : 1 + 3 * tsWidth c d x.length ≤ pre.length)
      (hhi : pre.length + blk.length ≤ 1 + 3 * tsWidth c d x.length + tsQBits M)
      (hqlen : qP.val + blk.length = tsQBits M) (hqv : qV.val < 2 ^ qP.val),
      let pos0 := pre.length + 1
      let pos1 := pre.length + blk.length + 1
      let qV_end : Fin (2 ^ tsQBits M) :=
        ⟨qV.val + 2 ^ qP.val * bitsVal blk,
          by have hp : 2 ^ (qP.val + blk.length) ≤ 2 ^ tsQBits M :=
               Nat.pow_le_pow_right (by decide : 1 ≤ 2) hqlen.le
             have hbv := ts_bitsVal_lt_pow blk
             rw [Nat.pow_add] at hp
             have h1 : qV.val + 2 ^ qP.val * bitsVal blk < 2 ^ qP.val * (1 + bitsVal blk) := by
               rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_right hqv _
             exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hp)⟩
      (∀ s ≤ blk.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T f1Z f2Z qP 0 qV 0)),
            0, vec5 pos0 1 1 1 pos0,
            vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blk.length
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT false kF f0Z f0T f1Z f2Z qP 0 qV 0)),
            0, vec5 pos0 1 1 1 pos0, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.evalST isT false kF f0Z f0T f1Z f2Z ⟨tsQBits M, Nat.lt_succ_self _⟩ 0 qV_end 0)),
            0, vec5 pos1 1 1 1 pos1, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩, []) := by
  intro blk
  induction blk with
  | nil =>
      intro pre suf qP qV heq hpre hhi hqlen hqv
      have hpl : pre.length ≤ u_bits.length := by have := congrArg List.length heq; simp at this; omega
      have hqP_eq : qP = ⟨tsQBits M, Nat.lt_succ_self _⟩ := Fin.ext (by simp at hqlen; omega)
      subst hqP_eq
      simp only [List.length_nil, Nat.add_zero, bitsVal, Nat.mul_zero]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) h1m h1m h1m (by omega), rfl⟩
  | cons b tl ih =>
      intro pre suf qP qV heq hpre hhi hqlen hqv
      have hqp_lt : qP.val < tsQBits M := by simp at hqlen; omega
      have hstep_lt := ts_acc_step_lt b hqv (by simp at hqlen; omega : qP.val + (tl.length + 1) ≤ tsQBits M)
      have hu_at : tsBitsTape u_bits (pre.length + 1) = tsBitSym b := by
        rw [heq, List.append_assoc]; exact tsBitsTape_mid pre b (tl ++ suf)
      have hm_at : tsMapTape M c d x.length (pre.length + 1) = ⟨5, by decide⟩ :=
        tsMapTape_q M c d x.length _ (by omega) (by simp at hhi ⊢; omega)
      have hb_eq : (tsBitSym b == ⟨2, by decide⟩) = b := by cases b <;> decide
      let qP' : Fin (tsQBits M + 1) := ⟨qP.val + 1, by omega⟩
      let qV' : Fin (2 ^ tsQBits M) := ⟨qV.val + (if b then 2 ^ qP.val else 0), hstep_lt⟩
      have hd : tsDeltaSt M c d (.act (.evalST isT false kF f0Z f0T f1Z f2Z qP 0 qV 0)) (readInput x 0)
          (vec5 (tsBitsTape u_bits (pre.length + 1)) (t1 1) (t2 1) 0 (tsMapTape M c d x.length (pre.length + 1))) =
          (.act (.evalST isT false kF f0Z f0T f1Z f2Z qP' 0 qV' 0), .stay,
            vec5 (tsBitsTape u_bits (pre.length + 1), .right) (t1 1, .stay) (t2 1, .stay)
              ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (pre.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [vec5_0, vec5_4, hu_at, hm_at, hb_eq, hqp_lt, hstep_lt, ↓reduceDIte]; rfl
      have hlen_le : pre.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heq; simp at this; omega
      have hstep := ts_step_vec5 maxH (pre.length + 1) 1 1 1 (pre.length + 1)
        (pre.length + 2) 1 1 1 (pre.length + 2)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (max_le h1m h1m) (max_le h1m h1m) (max_le h1m h1m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hqv' : qV'.val < 2 ^ qP'.val := by
        dsimp only [qV', qP']; rw [Nat.pow_succ]; cases b <;> simp <;> omega
      have hsub := ih (pre ++ [b]) suf qP' qV' (by rw [heq]; simp [List.append_assoc])
        (by simp; omega) (by simp at hhi ⊢; omega) (by dsimp only [qP']; simp at hqlen ⊢; omega) hqv'
      simp only [List.length_append, List.length_singleton] at hsub
      have hveq : (qV'.val + 2 ^ qP'.val * bitsVal tl) =
          qV.val + 2 ^ qP.val * bitsVal (b :: tl) := by
        dsimp only [qV', qP', bitsVal]; rw [Nat.pow_succ]; cases b <;> simp <;> ring
      have hs := ts_seq_emit hstep hsub
      rw [show 1 + tl.length = (b :: tl).length from Nat.add_comm 1 _,
        show pre.length + 1 + tl.length + 1 = pre.length + (b :: tl).length + 1 by simp; omega] at hs
      simpa only [hveq, List.nil_append] using hs

private theorem ts_evalST_blk6 {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (isT kF f0Z f0T f1Z f2Z : Bool) (t1 t2 : Nat → Fin 8) (u_bits : List Bool)
    (h1m : 1 ≤ maxH) (hBm : u_bits.length + 1 ≤ maxH) :
    ∀ (blk pre suf : List Bool) (qV : Fin (2 ^ tsQBits M)) (aP : Fin (tsABits M + 1)) (aV : Fin (2 ^ tsABits M))
      (heq : u_bits = pre ++ blk ++ suf) (hpre : 1 + 3 * tsWidth c d x.length + tsQBits M ≤ pre.length)
      (hhi : pre.length + blk.length ≤ tsNodeBits M c d x.length)
      (halen : aP.val + blk.length = tsABits M) (hav : aV.val < 2 ^ aP.val),
      let pos0 := pre.length + 1
      let pos1 := pre.length + blk.length + 1
      let aV_end : Fin (2 ^ tsABits M) :=
        ⟨aV.val + 2 ^ aP.val * bitsVal blk,
          by have hp : 2 ^ (aP.val + blk.length) ≤ 2 ^ tsABits M :=
               Nat.pow_le_pow_right (by decide : 1 ≤ 2) halen.le
             have hbv := ts_bitsVal_lt_pow blk
             rw [Nat.pow_add] at hp
             have h1 : aV.val + 2 ^ aP.val * bitsVal blk < 2 ^ aP.val * (1 + bitsVal blk) := by
               rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_right hav _
             exact lt_of_lt_of_le h1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hp)⟩
      (∀ s ≤ blk.length, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.evalST isT false kF f0Z f0T f1Z f2Z ⟨tsQBits M, Nat.lt_succ_self _⟩ aP qV aV)),
            0, vec5 pos0 1 1 1 pos0,
            vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x blk.length
          ⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.evalST isT false kF f0Z f0T f1Z f2Z ⟨tsQBits M, Nat.lt_succ_self _⟩ aP qV aV)),
            0, vec5 pos0 1 1 1 pos0, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat (M := M) (c := c) (d := d)
              (.act (.evalST isT false kF f0Z f0T f1Z f2Z
                ⟨tsQBits M, Nat.lt_succ_self _⟩ ⟨tsABits M, Nat.lt_succ_self _⟩ qV aV_end)),
            0, vec5 pos1 1 1 1 pos1, vec5 (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩, []) := by
  intro blk
  induction blk with
  | nil =>
      intro pre suf qV aP aV heq hpre hhi halen hav
      have hpl : pre.length ≤ u_bits.length := by have := congrArg List.length heq; simp at this; omega
      have haP_eq : aP = ⟨tsABits M, Nat.lt_succ_self _⟩ := Fin.ext (by simp at halen; omega)
      subst haP_eq
      simp only [List.length_nil, Nat.add_zero, bitsVal, Nat.mul_zero]
      exact ⟨fun s hs => by rw [Nat.le_zero.mp hs]; exact vec5_le_of (by omega) h1m h1m h1m (by omega), rfl⟩
  | cons b tl ih =>
      intro pre suf qV aP aV heq hpre hhi halen hav
      have hap_lt : aP.val < tsABits M := by simp at halen; omega
      have hstep_lt := ts_acc_step_lt b hav (by simp at halen; omega : aP.val + (tl.length + 1) ≤ tsABits M)
      have hu_at : tsBitsTape u_bits (pre.length + 1) = tsBitSym b := by
        rw [heq, List.append_assoc]; exact tsBitsTape_mid pre b (tl ++ suf)
      have hm_at : tsMapTape M c d x.length (pre.length + 1) = ⟨6, by decide⟩ :=
        tsMapTape_a M c d x.length _ (by omega) (by simp at hhi ⊢; omega)
      have hb_eq : (tsBitSym b == ⟨2, by decide⟩) = b := by cases b <;> decide
      let aP' : Fin (tsABits M + 1) := ⟨aP.val + 1, by omega⟩
      let aV' : Fin (2 ^ tsABits M) := ⟨aV.val + (if b then 2 ^ aP.val else 0), hstep_lt⟩
      have hd : tsDeltaSt M c d
          (.act (.evalST isT false kF f0Z f0T f1Z f2Z ⟨tsQBits M, Nat.lt_succ_self _⟩ aP qV aV))
          (readInput x 0)
          (vec5 (tsBitsTape u_bits (pre.length + 1)) (t1 1) (t2 1) 0 (tsMapTape M c d x.length (pre.length + 1))) =
          (.act (.evalST isT false kF f0Z f0T f1Z f2Z ⟨tsQBits M, Nat.lt_succ_self _⟩ aP' qV aV'), .stay,
            vec5 (tsBitsTape u_bits (pre.length + 1), .right) (t1 1, .stay) (t2 1, .stay)
              ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (pre.length + 1), .right), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [vec5_0, vec5_4, hu_at, hm_at, hb_eq, hap_lt, hstep_lt, ↓reduceDIte]; rfl
      have hlen_le : pre.length + 2 ≤ u_bits.length + 1 := by
        have := congrArg List.length heq; simp at this; omega
      have hstep := ts_step_vec5 maxH (pre.length + 1) 1 1 1 (pre.length + 1)
        (pre.length + 2) 1 1 1 (pre.length + 2)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        (tsBitsTape u_bits) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        hd (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) (max_le h1m h1m) (max_le h1m h1m) (max_le h1m h1m) (by omega)
      rw [show tsEmit none = [] from rfl] at hstep
      have hav' : aV'.val < 2 ^ aP'.val := by
        dsimp only [aV', aP']; rw [Nat.pow_succ]; cases b <;> simp <;> omega
      have hsub := ih (pre ++ [b]) suf qV aP' aV' (by rw [heq]; simp [List.append_assoc])
        (by simp; omega) (by simp at hhi ⊢; omega) (by dsimp only [aP']; simp at halen ⊢; omega) hav'
      simp only [List.length_append, List.length_singleton] at hsub
      have hveq : (aV'.val + 2 ^ aP'.val * bitsVal tl) =
          aV.val + 2 ^ aP.val * bitsVal (b :: tl) := by
        dsimp only [aV', aP', bitsVal]; rw [Nat.pow_succ]; cases b <;> simp <;> ring
      have hs := ts_seq_emit hstep hsub
      rw [show 1 + tl.length = (b :: tl).length from Nat.add_comm 1 _,
        show pre.length + 1 + tl.length + 1 = pre.length + (b :: tl).length + 1 by simp; omega] at hs
      simpa only [hveq, List.nil_append] using hs

private theorem ts_evalST_node_sim {M : ClockedSpaceTimeTM} {c d : Nat} {x : List Bool} (maxH : Nat)
    (isT : Bool) (t1 t2 : Nat → Fin 8) (u : Nat) (hu : u < 2 ^ tsNodeBits M c d x.length)
    (hm : tsNodeBits M c d x.length + 1 ≤ maxH) (h1m : 1 ≤ maxH) :
    let B := tsNodeBits M c d x.length
    let W := tsWidth c d x.length
    let ret0 : Fin 8 := if isT then 3 else 2
    let retC : Fin 8 := if isT then 4 else 3
    let out := if isT then tsTargetPred M W u else tsSourcePred M W u
    let bu := tsBitsOfNat B u
    let bu' := (tsIncBits bu).1
    let nxtSt := tsJumpRet M c d (if (tsIncBits bu).2 then retC else ret0)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT true false true true true true 0 0 0 0)),
            0, vec5 1 1 1 1 1,
            vec5 (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalST isT true false true true true true 0 0 0 0)),
            0, vec5 1 1 1 1 1, vec5 (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat nxtSt, 0, vec5 1 1 1 1 1, vec5 (tsBitsTape bu') t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩,
            [out]) := by
  intro B W ret0 retC out bu bu' nxtSt
  have h2m : 2 ≤ maxH := by have h1B : 1 ≤ B := by dsimp only [B, tsNodeBits]; omega
                            dsimp only [B] at h1B; omega
  have hBm : bu.length + 1 ≤ maxH := by simp [bu, tsBitsOfNat_length, B, hm]
  have hnode := tsBitsOfNat_node M c d x.length u hu
  set kB := tsKind u
  set bf0 := tsBitsOfNat W (tsF0 W u)
  set bf1 := tsBitsOfNat W (tsF1 W u)
  set bf2 := tsBitsOfNat W (tsF2 W u)
  set bq := tsBitsOfNat (tsQBits M) (tsQ M W u)
  set ba := tsBitsOfNat (tsABits M) (tsA M W u)
  have hbu_eq : bu = [kB] ++ bf0 ++ bf1 ++ bf2 ++ bq ++ ba := hnode
  have hl0 : bf0.length = W := tsBitsOfNat_length _ _
  have hl1 : bf1.length = W := tsBitsOfNat_length _ _
  have hl2 : bf2.length = W := tsBitsOfNat_length _ _
  have hlq : bq.length = tsQBits M := tsBitsOfNat_length _ _
  have hla : ba.length = tsABits M := tsBitsOfNat_length _ _
  have hu1 : tsBitsTape bu 1 = tsBitSym kB := by
    change tsBitsTape (tsBitsOfNat B u) (0 + 1) = _; rw [hnode, List.cons_append]; simp [tsBitsTape]
  have hm1 : tsMapTape M c d x.length 1 = ⟨1, by decide⟩ := rfl
  have hk_eq : (tsBitSym kB == ⟨2, by decide⟩) = kB := by cases kB <;> decide
  have hd_hdr : tsDeltaSt M c d (.act (.evalST isT true false true true true true 0 0 0 0)) (readInput x 0)
      (vec5 (tsBitsTape bu 1) (t1 1) (t2 1) 0 (tsMapTape M c d x.length 1)) =
      (.act (.evalST isT false kB true true true true 0 0 0 0), .stay,
        vec5 (tsBitsTape bu 1, .right) (t1 1, .stay) (t2 1, .stay)
          ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length 1, .right), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_0, hu1, hk_eq, ↓reduceIte]; rfl
  have hs_hdr := ts_step_vec5 maxH 1 1 1 1 1 2 1 1 1 2
    (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
    (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
    hd_hdr (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (max_le h1m h2m) h1m h1m h1m (max_le h1m h2m)
  rw [show tsEmit none = [] from rfl] at hs_hdr
  have hb2 := ts_evalST_blk2 (M := M) (c := c) (d := d) (x := x) maxH isT kB t1 t2 bu h1m hBm
    bf0 [kB] (bf1 ++ bf2 ++ bq ++ ba) true true
    (by rw [hbu_eq]; simp only [List.append_assoc]) (by simp) (by simp [hl0, W])
  have hb3 := ts_evalST_blk3 (M := M) (c := c) (d := d) (x := x) maxH isT kB
    (true && tsAllFalse bf0) (true && tsAllTrue bf0) t1 t2 bu h1m hBm
    bf1 ([kB] ++ bf0) (bf2 ++ bq ++ ba) true
    (by rw [hbu_eq]; simp only [List.append_assoc]) (by simp [hl0, W]; omega) (by simp [hl0, hl1, W]; omega)
  have hb4 := ts_evalST_blk4 (M := M) (c := c) (d := d) (x := x) maxH isT kB
    (true && tsAllFalse bf0) (true && tsAllTrue bf0) (true && tsAllFalse bf1) t1 t2 bu h1m hBm
    bf2 ([kB] ++ bf0 ++ bf1) (bq ++ ba) true
    (by rw [hbu_eq]; simp only [List.append_assoc]) (by simp [hl0, hl1, W]; omega)
    (by simp [hl0, hl1, hl2, W]; omega)
  have hb5 := ts_evalST_blk5 (M := M) (c := c) (d := d) (x := x) maxH isT kB
    (true && tsAllFalse bf0) (true && tsAllTrue bf0) (true && tsAllFalse bf1) (true && tsAllFalse bf2)
    t1 t2 bu h1m hBm bq ([kB] ++ bf0 ++ bf1 ++ bf2) ba 0 0
    (by rw [hbu_eq]) (by simp [hl0, hl1, hl2, W]; omega)
    (by simp [hl0, hl1, hl2, hlq, W]; omega) (by simp [hlq]) (by simp)
  have hb6 := ts_evalST_blk6 (M := M) (c := c) (d := d) (x := x) maxH isT kB
    (true && tsAllFalse bf0) (true && tsAllTrue bf0) (true && tsAllFalse bf1) (true && tsAllFalse bf2)
    t1 t2 bu h1m hBm ba ([kB] ++ bf0 ++ bf1 ++ bf2 ++ bq) []
    ⟨0 + 2 ^ (0 : Fin (tsQBits M + 1)).val * bitsVal bq, by simpa [hlq] using ts_bitsVal_lt_pow bq⟩ 0 0
    (by rw [hbu_eq]; simp only [List.append_assoc, List.append_nil])
    (by simp [hl0, hl1, hl2, hlq, W]; omega)
    (by simp [tsNodeBits, hl0, hl1, hl2, hlq, hla, W]; omega) (by simp [hla]) (by simp)
  have hp_len' : 1 + (bf0.length + (bf1.length + (bf2.length + (bq.length + (ba.length + 1))))) = B + 1 := by
    simp only [hl0, hl1, hl2, hlq, hla]; dsimp only [B, tsNodeBits]; omega
  have hBu : bu.length = B := tsBitsOfNat_length _ _
  have hub_end : tsBitsTape bu (B + 1) = ⟨0, by decide⟩ := by rw [← hBu]; exact tsBitsTape_end bu
  have hm_end : tsMapTape M c d x.length (B + 1) = ⟨0, by decide⟩ := by
    dsimp only [tsMapTape, B, tsNodeBits]
    have hbW := (ts_width_bounds c d x.length).1
    split_ifs <;> first | rfl | omega
  have hf0_lt : tsF0 W u < 2 ^ W := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hf1_lt : tsF1 W u < 2 ^ W := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hf2_lt : tsF2 W u < 2 ^ W := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hq_lt : tsQ M W u < 2 ^ tsQBits M := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have ha_lt : tsA M W u < 2 ^ tsABits M := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hqv_eq : (0 + 2 ^ 0 * bitsVal bq) = tsQ M W u := by
    simp [bq, tsBitsVal_bitsOfNat hq_lt]
  have hav_eq : (0 + 2 ^ 0 * bitsVal ba) = tsA M W u := by
    simp [ba, tsBitsVal_bitsOfNat ha_lt]
  have hdec_beq : ∀ a b : Nat, decide (a = b) = (a == b) :=
    fun a b => Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
  have hout_eq : (if isT then
        kB && (true && tsAllTrue bf0) && ((tsQ M W u == M.accState.val) && (tsA M W u == 0))
      else
        ((!kB) && (true && tsAllFalse bf0) && (true && tsAllFalse bf1) &&
          (tsQ M W u == 0) && (tsA M W u == M.blankSym.val)) ||
        (kB && (true && tsAllFalse bf0) && (true && tsAllFalse bf1) && (true && tsAllFalse bf2) &&
          (tsQ M W u == M.initState.val) && (tsA M W u == 0))) = out := by
    simp only [Bool.true_and, bf0, bf1, bf2, tsAllFalse_spec hf0_lt, tsAllFalse_spec hf1_lt,
      tsAllFalse_spec hf2_lt, tsAllTrue_spec hf0_lt, hdec_beq]
    cases isT <;> simp [out, tsSourcePred, tsTargetPred, kB, Bool.and_assoc]
  have hd_end : tsDeltaSt M c d
      (.act (.evalST isT false kB (true && tsAllFalse bf0) (true && tsAllTrue bf0)
        (true && tsAllFalse bf1) (true && tsAllFalse bf2)
        ⟨tsQBits M, Nat.lt_succ_self _⟩ ⟨tsABits M, Nat.lt_succ_self _⟩
        ⟨0 + 2 ^ (0 : Fin (tsQBits M + 1)).val * bitsVal bq, by simpa [hlq] using ts_bitsVal_lt_pow bq⟩
        ⟨0 + 2 ^ (0 : Fin (tsABits M + 1)).val * bitsVal ba, by simpa [hla] using ts_bitsVal_lt_pow ba⟩))
      (readInput x 0)
      (vec5 (tsBitsTape bu (B + 1)) (t1 1) (t2 1) 0 (tsMapTape M c d x.length (B + 1))) =
      (.act (.evalSTRew isT out), .stay,
        vec5 (tsBitsTape bu (B + 1), .left) (t1 1, .stay) (t2 1, .stay)
          ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (B + 1), .left), none) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; simp only [vec5_4, hm_end, Fin.val_zero]
    rw [← hout_eq, hqv_eq, hav_eq]
    simp only [Bool.and_assoc]; rfl
  have hs_end := ts_step_vec5 maxH (B + 1) 1 1 1 (B + 1) B 1 1 1 B
    (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
    (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
    hd_end (tsToNat_act_ne12 _) (applyMove_stay_eq x 0)
    (by simp [applyWorkMove]) rfl rfl rfl (by simp [applyWorkMove])
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) h1m h1m h1m (by omega)
  rw [show tsEmit none = [] from rfl] at hs_end
  have hrew := ts_loop_silent (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    (fun j => ⟨tsToNat (M := M) (c := c) (d := d) (.act (.evalSTRew isT out)), 0,
      vec5 (B - j) 1 1 1 (B - j), vec5 (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)⟩)
    B (vec5_le_of (by omega) h1m h1m h1m (by omega))
    (fun j hj => by
      have hz0 : tsBitsTape bu (B - j) ≠ ⟨0, by decide⟩ := tsBitsTape_ne_zero (by omega) (by rw [hBu]; omega)
      have hm0 : tsMapTape M c d x.length (B - j) ≠ ⟨0, by decide⟩ :=
        tsMapTape_ne_zero M c d x.length (B - j) (by omega) (by omega)
      have hdr : tsDeltaSt M c d (.act (.evalSTRew isT out)) (readInput x 0)
          (vec5 (tsBitsTape bu (B - j)) (t1 1) (t2 1) 0 (tsMapTape M c d x.length (B - j))) =
          (.act (.evalSTRew isT out), .stay,
            vec5 (tsBitsTape bu (B - j), .left) (t1 1, .stay) (t2 1, .stay)
              ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length (B - j), .left), none) := by
        dsimp only [tsDeltaSt, tsDeltaAct]
        simp only [vec5_0, vec5_4, beq_eq_false_iff_ne.mpr hz0, beq_eq_false_iff_ne.mpr hm0,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (vec5_ext rfl rfl rfl rfl rfl) rfl))
      have hmv : applyWorkMove (B - j) .left = B - (j + 1) := by
        rw [show B - j = (B - (j + 1)) + 1 by omega]; rfl
      exact ts_step_vec5 maxH (B - j) 1 1 1 (B - j) (B - (j + 1)) 1 1 1 (B - (j + 1))
        (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
        hdr (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) hmv rfl rfl rfl hmv
        (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
        (by omega) h1m h1m h1m (by omega))
  simp only [Nat.sub_zero, Nat.sub_self] at hrew
  have hb0_eq : tsBitsTape bu 0 = ⟨0, by decide⟩ := rfl
  have hm0_eq : tsMapTape M c d x.length 0 = ⟨0, by decide⟩ := rfl
  have hd_rew0 : tsDeltaSt M c d (.act (.evalSTRew isT out)) (readInput x 0)
      (vec5 (tsBitsTape bu 0) (t1 1) (t2 1) 0 (tsMapTape M c d x.length 0)) =
      (.act (.incTape 0 ret0 retC), .stay,
        vec5 (tsBitsTape bu 0, .right) (t1 1, .stay) (t2 1, .stay)
          ((⟨0, by decide⟩ : Fin 8), .stay) (tsMapTape M c d x.length 0, .right), some out) := by
    dsimp only [tsDeltaSt, tsDeltaAct]; rw [vec5_0, vec5_4, hb0_eq, hm0_eq]
    cases isT <;> rfl
  have hs_rew0 := ts_step_vec5 maxH 0 1 1 1 0 1 1 1 1 1
    (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
    (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)
    hd_rew0 (tsToNat_act_ne12 _) (applyMove_stay_eq x 0) rfl rfl rfl rfl rfl
    (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _) (setCell_self _ _)
    (by omega) h1m h1m h1m (by omega)
  rw [show tsEmit (some out) = [out] from rfl] at hs_rew0
  have hupdh0 : tsUpdH 0 1 (vec5 1 1 1 1 1) = vec5 1 1 1 1 1 :=
    vec5_ext (by simp [tsUpdH]) (by simp [tsUpdH]) (by simp [tsUpdH]) (by simp [tsUpdH]) (by simp [tsUpdH])
  have hupdt0 : ∀ t, tsUpdT 0 t (vec5 (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length)) =
      vec5 t t1 t2 (fun _ => 0) (tsMapTape M c d x.length) := fun t =>
    vec5_ext (by simp [tsUpdT]) (by simp [tsUpdT]) (by simp [tsUpdT]) (by simp [tsUpdT]) (by simp [tsUpdT])
  have hinc := ts_inc_sim (M := M) (c := c) (d := d) (x := x) (maxH := maxH)
    0 ret0 retC 0 (vec5 1 1 1 1 1) (vec5 (tsBitsTape bu) t1 t2 (fun _ => 0) (tsMapTape M c d x.length))
    B u hu (by rw [hupdh0]; exact vec5_le_of h1m h1m h1m h1m h1m) hm
  obtain ⟨tinc, htinc⟩ := hinc
  rw [hupdh0, hupdt0, hupdt0] at htinc
  simp only [List.length_append, List.length_singleton, Nat.add_assoc,
    show (1 : Nat) + 1 = 2 from rfl] at hb2 hb3 hb4 hb5 hb6
  rw [hp_len'] at hb6
  have s0 := ts_seq_emit hs_hdr hb2
  have s1 := ts_seq_emit s0 hb3
  have s2 := ts_seq_emit s1 hb4
  have s3 := ts_seq_emit s2 hb5
  have s4 := ts_seq_emit s3 hb6
  have s5 := ts_seq_emit s4 hs_end
  have s6 := ts_seq_emit s5 hrew
  have hall := ts_seq_emit s6 hs_rew0
  have hfin := ts_seq_emit hall htinc
  exact ⟨_, hfin.1, by simpa only [List.nil_append, List.append_nil] using hfin.2⟩

/-- Phases 2 and 3 traces: `tsMT` emits the source set `S` and target set `T` bitvectors. -/
theorem ts_phase23_sim (M : ClockedSpaceTimeTM) (c d : Nat) (x : List Bool) (isT : Bool) :
    let B := tsNodeBits M c d x.length
    let z := tsBitsTape (tsBitsOfNat B 0)
    let startSt : TsSt M c d := .act (.evalST isT true false true true true true 0 0 0 0)
    let endSt : TsSt M c d :=
      if isT then .act (.relSweep true {} 0 0 0 0 0 0)
      else .act (.evalST true true false true true true true 0 0 0 0)
    let f : Fin (tsNumNodes M c d x.length) → Bool := fun i =>
      if isT then decide (i ∈ (stToPathSystem M c d x).T)
      else decide (i ∈ (stToPathSystem M c d x).S)
    ∃ t : Nat,
      (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
          ⟨tsToNat startSt, 0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤
          tsMaxH M c d x.length) ∧
        (tsMT M c d).runSteps x t
          ⟨tsToNat startSt, 0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩ =
          (⟨tsToNat endSt, 0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩,
            List.ofFn f) := by
  intro B z startSt endSt f
  set maxH := tsMaxH M c d x.length
  have hbm := ts_maxH_bounds M c d x.length
  have h1m : 1 ≤ maxH := by have : 1 ≤ tsLogLen x.length := Nat.succ_pos _; dsimp only [maxH]; omega
  have hloop : ∀ k u : Nat, k + u = 2 ^ B → u < 2 ^ B →
      ∃ t : Nat,
        (∀ s ≤ t, ∀ i, ((tsMT M c d).runSteps x s
            ⟨tsToNat startSt, 0, vec5 1 1 1 1 1,
              vec5 (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)⟩).1.workHeads i ≤ maxH) ∧
          (tsMT M c d).runSteps x t
            ⟨tsToNat startSt, 0, vec5 1 1 1 1 1,
              vec5 (tsBitsTape (tsBitsOfNat B u)) z z (fun _ => 0) (tsMapTape M c d x.length)⟩ =
            (⟨tsToNat endSt, 0, vec5 1 1 1 1 1, vec5 z z z (fun _ => 0) (tsMapTape M c d x.length)⟩,
              (List.ofFn f).drop u) := by
    intro k; induction k with
    | zero => intro u hk hu; omega
    | succ k ih =>
        intro u hk hu
        have hnode := ts_evalST_node_sim (M := M) (c := c) (d := d) (x := x) maxH isT z z u hu
          hbm.1 h1m
        obtain ⟨t1, ht1⟩ := hnode
        rw [tsIncBits_spec B u hu] at ht1
        have huN : u < tsNumNodes M c d x.length := by simpa [B, tsNumNodes] using hu
        have hout_f : (if isT then tsTargetPred M (tsWidth c d x.length) u
            else tsSourcePred M (tsWidth c d x.length) u) = f ⟨u, huN⟩ := by
          cases isT <;> simp [f, stToPathSystem]
        have hlen_f : (List.ofFn f).length = 2 ^ B := by rw [List.length_ofFn]; rfl
        rw [hout_f] at ht1
        by_cases hlt : u + 1 < 2 ^ B
        · simp only [hlt, ↓reduceIte, Bool.false_eq_true] at ht1
          have hjmp : tsJumpRet M c d (if isT then 3 else 2) = startSt := by cases isT <;> rfl
          rw [hjmp] at ht1
          obtain ⟨t2, ht2⟩ := ih (u + 1) (by dsimp only [B] at hk ⊢; omega) hlt
          have h12 := ts_seq_emit ht1 ht2
          have hdrop_u := List.getElem_cons_drop (as := List.ofFn f) (i := u) (by rw [hlen_f]; exact hu)
          simp only [List.getElem_ofFn] at hdrop_u
          rw [← hdrop_u]
          simpa using ⟨t1 + t2, h12.1, h12.2⟩
        · have hk0 : k = 0 := by omega
          subst hk0
          simp only [hlt, ↓reduceIte] at ht1
          have hjmp : tsJumpRet M c d (if isT then 4 else 3) = endSt := by cases isT <;> rfl
          rw [hjmp] at ht1
          have hdrop : (List.ofFn f).drop u = [f ⟨u, huN⟩] := by
            have hnil : (List.ofFn f).drop (u + 1) = [] :=
              List.drop_of_length_le (by rw [hlen_f]; omega)
            have hdrop_u := List.getElem_cons_drop (as := List.ofFn f) (i := u) (by rw [hlen_f]; exact hu)
            simp only [List.getElem_ofFn, hnil] at hdrop_u
            exact hdrop_u.symm
          rw [hdrop]
          exact ⟨t1, ht1.1, ht1.2⟩
  simpa using hloop (2 ^ B) 0 (by omega) (Nat.pow_pos (by decide))

end Cook74StToPathSystemEvalPhases

end PNP.ClockedCook74ReductionEvalPhases
