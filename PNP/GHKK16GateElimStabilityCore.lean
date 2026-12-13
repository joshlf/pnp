/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NearMaxCircuitAndLinearBounds
import PNP.CK14GateElimSubstCore
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Gate Elimination Stability, Subadditive Measures & Gadget Composition (GHKK16 Core)
Module 1 of the 0-BB formalization of Golovnev–Hirsch–Knop–Kulikov (*MFCS '16*, `10.4230/LIPIcs.MFCS.2016.46`;
*JCSS '18*, `10.1016/j.jcss.2018.04.005`; ECCC TR16-119): `B2Circuit` `minB2Gates` & `fnMuAlpha`, `Subst`,
`gadgetComp`, `WeaklyMStable`, `MStable`, `[GHKK16-E1]` refutation & repaired `Theorem 1`, cross-block `Theorem 2`.
-/

set_option autoImplicit false
namespace PNP.GHKK16
open PNP.NearMaxCircuitAndLinearBounds
/-! ## Section 1: Boolean Functions, `B_2` Circuit Composition, `minB2Gates`, & `μ_α` -/
/-- An `n`-variable Boolean function `{0,1}^n → {0,1}`. -/
abbrev BoolFn (n : Nat) : Type := (Fin n → Bool) → Bool
/-- Convert a Boolean vector `x : Fin n → Bool` into a `Word` of length `n`. -/
def wordOfVec {n : Nat} (x : Fin n → Bool) : Word := List.ofFn x
/-- Convert a `Word` into a Boolean vector `Fin n → Bool` using default `false` padding. -/
def vecOfWord {n : Nat} (w : Word) : Fin n → Bool := fun i => OracleCircuit.lookup w i.val
/-- Length of `wordOfVec x` is `n`. -/
@[simp] theorem wordOfVec_length {n : Nat} (x : Fin n → Bool) : (wordOfVec x).length = n := by simp [wordOfVec]
/-- Lookup at `i : Fin n` in `wordOfVec x` recovers `x i`. -/
@[simp] theorem lookup_wordOfVec {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    OracleCircuit.lookup (wordOfVec x) i.val = x i := by
  rw [lookup_eq_getElem (by rw [wordOfVec_length]; exact i.isLt)]; simp [wordOfVec]
/-- Round-trip law `vecOfWord (wordOfVec x) = x`. -/
@[simp] theorem vecOfWord_wordOfVec {n : Nat} (x : Fin n → Bool) : vecOfWord (wordOfVec x) = x := by
  funext i; exact lookup_wordOfVec x i
/-- Round-trip law `wordOfVec (vecOfWord w) = w` whenever `w.length = n`. -/
theorem wordOfVec_vecOfWord {n : Nat} {w : Word} (hw : w.length = n) :
    wordOfVec (vecOfWord w : Fin n → Bool) = w := by
  refine List.ext_getElem (by rw [wordOfVec_length, hw]) fun i _ h2 => ?_
  rw [← lookup_eq_getElem h2]; simp only [wordOfVec, vecOfWord, List.getElem_ofFn]
/-- `B2Circuit` `C` is well-formed with `C.varCount = n` and computes `f : BoolFn n`. -/
def ComputesB2Vec (C : B2Circuit) {n : Nat} (f : BoolFn n) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ ∀ x : Fin n → Bool, C.eval (wordOfVec x) = f x
/-- Equivalence between `ComputesB2Vec C f` and `NearMaxCircuitAndLinearBounds.ComputesB2Slice`. -/
theorem computesB2Vec_iff_slice (C : B2Circuit) {n : Nat} (f : BoolFn n) :
    ComputesB2Vec C f ↔ ComputesB2Slice C (fun w => f (vecOfWord w)) n :=
  ⟨fun ⟨hwf, hvc, hev⟩ => ⟨hwf, hvc, fun z hz => by conv_lhs => rw [← wordOfVec_vecOfWord hz]; exact hev _⟩,
   fun ⟨hwf, hvc, hev⟩ => ⟨hwf, hvc, fun x => by
     have h := hev (wordOfVec x) (wordOfVec_length x); dsimp only at h; rwa [vecOfWord_wordOfVec] at h⟩⟩
/-- Monotonicity of `B2Out.valid` under upper wire bound relaxation. -/
theorem b2Out_valid_mono {o : B2Out} {b₁ b₂ : Nat} (h : b₁ ≤ b₂) (ho : o.valid b₁ = true) : o.valid b₂ = true := by
  cases o with | const _ => rfl | wire _ _ => simp only [B2Out.valid, decide_eq_true_eq] at ho ⊢; omega
/-- Applying negation polarity preserves `B2Out.valid`. -/
theorem b2Out_applyNeg_valid {o : B2Out} {bound : Nat} (neg : Bool) (ho : o.valid bound = true) :
    (o.applyNeg neg).valid bound = true := by cases o with | const _ => rfl | wire _ _ => exact ho
/-- Evaluation law for `B2Out.applyNeg`. -/
theorem b2Out_eval_applyNeg (o : B2Out) (neg : Bool) (vals : Word) :
    (o.applyNeg neg).eval vals = xor (o.eval vals) neg := by cases o <;> simp [B2Out.applyNeg, B2Out.eval]
/-- Evaluating trailing gates never alters an already-valid `B2Out`. -/
theorem b2Out_eval_prefix {o : B2Out} {bound : Nat} (ho : o.valid bound = true)
    (gs : List B2Gate) (vals : Word) (hlen : bound ≤ vals.length) : o.eval (evalB2Gates gs vals) = o.eval vals := by
  cases o with
  | const _ => rfl
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      exact congrArg (xor · neg) (evalB2Gates_prefix gs vals (Nat.lt_of_lt_of_le ho hlen))
/-- Topological validity invariant for a gate list starting above `base` wires. -/
def GatesValid (base : Nat) (gs : List B2Gate) : Prop :=
  ∀ i : Nat, ∀ hi : i < gs.length, gs[i].lhs < base + i ∧ gs[i].rhs < base + i
/-- Concatenating two topologically valid gate lists preserves topological validity. -/
theorem gatesValid_append {base : Nat} {gs₁ gs₂ : List B2Gate}
    (h₁ : GatesValid base gs₁) (h₂ : GatesValid (base + gs₁.length) gs₂) : GatesValid base (gs₁ ++ gs₂) := by
  intro i hi; rw [List.length_append] at hi; by_cases hlt : i < gs₁.length
  · rw [List.getElem_append_left hlt]; exact h₁ i hlt
  · rw [List.getElem_append_right (by omega)]; have h := h₂ (i - gs₁.length) (by omega); exact ⟨by omega, by omega⟩
private def foldConstOut (r0 r1 : Bool) (idx : Nat) : B2Out :=
  match r0, r1 with | false, false => .const false | true, true => .const true | _, _ => .wire idx r0
private theorem foldConstOut_valid {r0 r1 : Bool} {idx bound : Nat}
    (h : B2Out.valid bound (.wire idx false) = true) : (foldConstOut r0 r1 idx).valid bound = true := by
  cases r0 <;> cases r1 <;> first | exact h | rfl
/-- Build `≤ 1` `B_2` gate computing `op` on two `B2Out` inputs, folding constants & polarities at zero gate cost. -/
def mkGateFromOut (op : B2Op) (a b : B2Out) (nextWire : Nat) : List B2Gate × B2Out :=
  match a, b with
  | .const ca, .const cb => ([], .const (op.eval ca cb))
  | .const ca, .wire ib sb => ([], foldConstOut (op.eval ca sb) (op.eval ca (!sb)) ib)
  | .wire ia sa, .const cb => ([], foldConstOut (op.eval sa cb) (op.eval (!sa) cb) ia)
  | .wire ia sa, .wire ib sb =>
      let op1 := if sa then op.flipLeft else op; ([⟨if sb then op1.flipRight else op1, ia, ib⟩], .wire nextWire false)
/-- `mkGateFromOut` emits at most `1` gate. -/
theorem mkGateFromOut_length_le (op : B2Op) (a b : B2Out) (nextWire : Nat) :
    (mkGateFromOut op a b nextWire).1.length ≤ 1 := by cases a <;> cases b <;> simp [mkGateFromOut]
/-- Any gate emitted by `mkGateFromOut` only references wires valid under `nextWire`. -/
theorem mkGateFromOut_gates_valid {op : B2Op} {a b : B2Out} {nextWire : Nat}
    (ha : a.valid nextWire = true) (hb : b.valid nextWire = true) :
    GatesValid nextWire (mkGateFromOut op a b nextWire).1 := by
  cases a with
  | const _ => cases b <;> intro i hi <;> simp [mkGateFromOut] at hi
  | wire _ _ => cases b with
    | const _ => intro i hi; simp [mkGateFromOut] at hi
    | wire _ _ => intro i hi; simp only [mkGateFromOut, List.length_singleton] at hi; obtain rfl : i = 0 := by omega
                  simp only [B2Out.valid, decide_eq_true_eq] at ha hb; exact ⟨ha, hb⟩
/-- Output wire of `mkGateFromOut` is valid under `nextWire + gates.length`. -/
theorem mkGateFromOut_out_valid (op : B2Op) {a b : B2Out} {nextWire : Nat}
    (ha : a.valid nextWire = true) (hb : b.valid nextWire = true) :
    (mkGateFromOut op a b nextWire).2.valid (nextWire + (mkGateFromOut op a b nextWire).1.length) = true := by
  cases a with
  | const _ => cases b with | const _ => rfl | wire _ _ => exact foldConstOut_valid hb
  | wire _ _ => cases b with | const _ => exact foldConstOut_valid ha | wire _ _ =>
      dsimp only [mkGateFromOut, B2Out.valid]; rw [List.length_singleton]; exact decide_eq_true (Nat.lt_succ_self _)
/-- Exact evaluation semantics of `mkGateFromOut`. -/
theorem mkGateFromOut_eval (op : B2Op) (a b : B2Out) (vals : Word) :
    let r := mkGateFromOut op a b vals.length
    r.2.eval (evalB2Gates r.1 vals) = op.eval (a.eval vals) (b.eval vals) := by
  cases a with
  | const ca => cases b with
    | const _ => rfl
    | wire ib sb => dsimp only [mkGateFromOut, evalB2Gates, B2Out.eval, foldConstOut]
                    cases sb <;> cases h0 : op.eval ca false <;> cases h1 : op.eval ca true <;>
                      cases hl : OracleCircuit.lookup vals ib <;> simp_all
  | wire ia sa => cases b with
    | const cb => dsimp only [mkGateFromOut, evalB2Gates, B2Out.eval, foldConstOut]
                  cases sa <;> cases h0 : op.eval false cb <;> cases h1 : op.eval true cb <;>
                    cases hl : OracleCircuit.lookup vals ia <;> simp_all
    | wire ib sb => rcases op with ⟨f00, f01, f10, f11⟩; dsimp only [mkGateFromOut, evalB2Gates, B2Out.eval]
                    rw [lookup_append_singleton_eq rfl, Bool.xor_false]
                    cases sa <;> cases sb <;> cases OracleCircuit.lookup vals ia <;>
                      cases OracleCircuit.lookup vals ib <;> rfl
/-- Recursive gate-list inlining onto existing wire prefix of length `base`. -/
def inlineGates (base : Nat) : List B2Gate → List B2Out → List B2Gate × List B2Out
  | [], wm => ([], wm)
  | g :: rest, wm =>
      let r := mkGateFromOut g.op (wm[g.lhs]?.getD (.const false)) (wm[g.rhs]?.getD (.const false)) base
      let tail := inlineGates (base + r.1.length) rest (wm ++ [r.2]); (r.1 ++ tail.1, tail.2)
/-- Inline a `B2Circuit` `C` with input wiring `inOuts` on top of `base` existing wires. -/
def inlineB2Circuit (base : Nat) (C : B2Circuit) (inOuts : List B2Out) : List B2Gate × B2Out :=
  let (gs, wm) := inlineGates base C.gates (inOuts.take C.varCount)
  (gs, match C.out with | .const b => .const b | .wire idx neg => (wm[idx]?.getD (.const false)).applyNeg neg)
private theorem inlineGates_size_valid (base : Nat) (gs : List B2Gate) (wm : List B2Out)
    (hwm : ∀ o ∈ wm, o.valid base = true)
    (hgs : ∀ i : Nat, ∀ hi : i < gs.length, gs[i].lhs < wm.length + i ∧ gs[i].rhs < wm.length + i) :
    let res := inlineGates base gs wm; res.1.length ≤ gs.length ∧ res.2.length = wm.length + gs.length ∧
    GatesValid base res.1 ∧ ∀ o ∈ res.2, o.valid (base + res.1.length) = true := by
  induction gs generalizing base wm with
  | nil => exact ⟨Nat.le_refl _, rfl, (fun _ hi => False.elim (Nat.not_lt_zero _ hi)), hwm⟩
  | cons g rest ih =>
      dsimp only [inlineGates]; have hg0 := hgs 0 (Nat.succ_pos _)
      have ha_m : wm[g.lhs]?.getD (.const false) ∈ wm := List.getElem?_eq_getElem hg0.1 ▸ List.getElem_mem _
      have hb_m : wm[g.rhs]?.getD (.const false) ∈ wm := List.getElem?_eq_getElem hg0.2 ▸ List.getElem_mem _
      set r := mkGateFromOut g.op (wm[g.lhs]?.getD (.const false)) (wm[g.rhs]?.getD (.const false)) base
      have h1 : r.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
      have hwm' : ∀ o ∈ wm ++ [r.2], o.valid (base + r.1.length) = true := fun o ho => by
        rcases List.mem_append.mp ho with h1 | h2
        · exact b2Out_valid_mono (Nat.le_add_right _ _) (hwm o h1)
        · rcases List.mem_singleton.mp h2 with rfl; exact mkGateFromOut_out_valid g.op (hwm _ ha_m) (hwm _ hb_m)
      have hrest : ∀ i : Nat, ∀ hi : i < rest.length,
          rest[i].lhs < (wm ++ [r.2]).length + i ∧ rest[i].rhs < (wm ++ [r.2]).length + i := fun i hi => by
        have h := hgs (i + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at h ⊢; omega
      have ⟨hs, hl, hgv, hwmv⟩ := ih (base + r.1.length) (wm ++ [r.2]) hwm' hrest
      rw [List.length_append, List.length_singleton] at hl
      refine ⟨by rw [List.length_append]; simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
        gatesValid_append (mkGateFromOut_gates_valid (hwm _ ha_m) (hwm _ hb_m)) hgv,
        fun o ho => by rw [List.length_append, ← Nat.add_assoc]; exact hwmv o ho⟩
private theorem inlineGates_size (base : Nat) (gs : List B2Gate) (wm : List B2Out) :
    (inlineGates base gs wm).1.length ≤ gs.length ∧ (inlineGates base gs wm).2.length = wm.length + gs.length := by
  induction gs generalizing base wm with
  | nil => simp [inlineGates]
  | cons g rest ih =>
      dsimp only [inlineGates]
      set r := mkGateFromOut g.op (wm[g.lhs]?.getD (.const false)) (wm[g.rhs]?.getD (.const false)) base
      have h1 : r.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _; have ⟨hs, hl⟩ := ih (base + r.1.length) (wm ++ [r.2])
      rw [List.length_append, List.length_singleton] at hl; rw [List.length_append]
      simp only [List.length_cons]; exact ⟨by omega, by omega⟩
/-- Inlining `C` appends at most `C.size` gates. -/
theorem inlineB2Circuit_size_le (base : Nat) (C : B2Circuit) (inOuts : List B2Out) :
    (inlineB2Circuit base C inOuts).1.length ≤ C.size := (inlineGates_size base C.gates (inOuts.take C.varCount)).1
/-- Structural well-formedness of `inlineB2Circuit`. -/
theorem inlineB2Circuit_valid {base : Nat} {C : B2Circuit} {inOuts : List B2Out}
    (hwf : C.WellFormed) (hin_len : C.varCount ≤ inOuts.length) (hin_val : ∀ o ∈ inOuts, o.valid base = true) :
    let res := inlineB2Circuit base C inOuts; GatesValid base res.1 ∧ res.2.valid (base + res.1.length) = true := by
  dsimp only [inlineB2Circuit]
  have hgs0 : ∀ i : Nat, ∀ hi : i < C.gates.length, C.gates[i].lhs < (inOuts.take C.varCount).length + i ∧
      C.gates[i].rhs < (inOuts.take C.varCount).length + i := fun i hi => by
    rw [List.length_take_of_le hin_len]; exact hwf.2 ⟨i, hi⟩
  have ⟨_, hwmlen, hgv, hwmv⟩ := inlineGates_size_valid base C.gates (inOuts.take C.varCount)
    (fun o ho => hin_val o (List.mem_of_mem_take ho)) hgs0
  rw [List.length_take_of_le hin_len] at hwmlen; refine ⟨hgv, ?_⟩; cases ho : C.out with
  | const _ => rfl
  | wire idx neg => have hco := hwf.1; rw [ho] at hco; simp only [B2Out.valid, decide_eq_true_eq] at hco
                    exact b2Out_applyNeg_valid neg (hwmv _ (List.getElem?_eq_getElem (hwmlen ▸ hco) ▸
                      List.getElem_mem _))
private theorem inlineGates_eval (gs : List B2Gate) (wm : List B2Out) (vals : Word)
    (hwm_val : ∀ o ∈ wm, o.valid vals.length = true)
    (hgs : ∀ i : Nat, ∀ hi : i < gs.length, gs[i].lhs < wm.length + i ∧ gs[i].rhs < wm.length + i)
    (initVals : Word) (hinit : initVals.length = wm.length)
    (hmatch : ∀ j < wm.length, (wm[j]?.getD (.const false)).eval vals = OracleCircuit.lookup initVals j) :
    let res := inlineGates vals.length gs wm
    (evalB2Gates gs initVals).length = res.2.length ∧ ∀ j < res.2.length,
      (res.2[j]?.getD (.const false)).eval (evalB2Gates res.1 vals) =
        OracleCircuit.lookup (evalB2Gates gs initVals) j := by
  induction gs generalizing wm vals initVals with
  | nil => exact ⟨hinit, hmatch⟩
  | cons g rest ih =>
      dsimp only [inlineGates]; have hg0 := hgs 0 (Nat.succ_pos _)
      have ha_m : wm[g.lhs]?.getD (.const false) ∈ wm := List.getElem?_eq_getElem hg0.1 ▸ List.getElem_mem _
      have hb_m : wm[g.rhs]?.getD (.const false) ∈ wm := List.getElem?_eq_getElem hg0.2 ▸ List.getElem_mem _
      set a := wm[g.lhs]?.getD (.const false); set b := wm[g.rhs]?.getD (.const false)
      set r := mkGateFromOut g.op a b vals.length; have hbit : r.2.eval (evalB2Gates r.1 vals) =
          g.op.eval (OracleCircuit.lookup initVals g.lhs) (OracleCircuit.lookup initVals g.rhs) := by
        rw [mkGateFromOut_eval g.op a b vals, hmatch g.lhs hg0.1, hmatch g.rhs hg0.2]
      set vals' := evalB2Gates r.1 vals; set wm' := wm ++ [r.2]
      have hlen' : vals'.length = vals.length + r.1.length := evalB2Gates_length r.1 vals
      have hwm'_val : ∀ o ∈ wm', o.valid vals'.length = true := fun o ho => by
        rcases List.mem_append.mp ho with h1 | h2
        · exact b2Out_valid_mono (by omega) (hwm_val o h1)
        · rcases List.mem_singleton.mp h2 with rfl
          rw [hlen']; exact mkGateFromOut_out_valid g.op (hwm_val a ha_m) (hwm_val b hb_m)
      have hrest : ∀ i : Nat, ∀ hi : i < rest.length,
          rest[i].lhs < wm'.length + i ∧ rest[i].rhs < wm'.length + i := fun i hi => by
        have h := hgs (i + 1) (by simp only [List.length_cons]; omega)
        simp only [wm', List.getElem_cons_succ, List.length_append, List.length_singleton] at h ⊢; omega
      set v := g.op.eval (OracleCircuit.lookup initVals g.lhs) (OracleCircuit.lookup initVals g.rhs)
      have hinit' : (initVals ++ [v]).length = wm'.length := by simp [wm', hinit]
      have hmatch' : ∀ j < wm'.length,
          (wm'[j]?.getD (.const false)).eval vals' = OracleCircuit.lookup (initVals ++ [v]) j := fun j hj => by
        dsimp only [wm'] at hj ⊢; rw [List.length_append, List.length_singleton] at hj; by_cases hjlt : j < wm.length
        · rw [List.getElem?_append_left hjlt, b2Out_eval_prefix (hwm_val _ (List.getElem?_eq_getElem hjlt ▸
            List.getElem_mem _)) r.1 vals (le_refl _), hmatch j hjlt, lookup_append_left_lt (hinit ▸ hjlt)]
        · have hjeq : j = wm.length := by omega
          subst hjeq; rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some, hbit, lookup_append_singleton_eq hinit]
      have hrec := ih wm' vals' hwm'_val hrest (initVals ++ [v]) hinit' hmatch'
      rw [hlen'] at hrec; dsimp only [evalB2Gates]; rw [evalB2Gates_append]; exact hrec
/-- Exact evaluation law for `inlineB2Circuit` against an explicit Boolean vector `x`. -/
theorem inlineB2Circuit_eval_vec {C : B2Circuit} {n : Nat} {f : BoolFn n}
    (hC : ComputesB2Vec C f) {vals : Word} {wires : List B2Out}
    (hw_len : wires.length = n) (hw_val : ∀ o ∈ wires, o.valid vals.length = true)
    {x : Fin n → Bool} (hx : ∀ i : Fin n, (wires[i.val]?.getD (.const false)).eval vals = x i) :
    let res := inlineB2Circuit vals.length C wires; res.2.eval (evalB2Gates res.1 vals) = f x := by
  dsimp only [inlineB2Circuit]; set taken := wires.take C.varCount
  have hin_len : C.varCount ≤ wires.length := by rw [hC.2.1, hw_len]
  have htake_len : taken.length = n := by dsimp only [taken]; rw [List.length_take_of_le hin_len, hC.2.1]
  have hgs0 : ∀ i : Nat, ∀ hi : i < C.gates.length,
      C.gates[i].lhs < taken.length + i ∧ C.gates[i].rhs < taken.length + i := fun i hi => by
    rw [htake_len, ← hC.2.1]; exact hC.1.2 ⟨i, hi⟩
  let initVals := taken.map (·.eval vals); have hinit : initVals.length = taken.length := by simp [initVals]
  have hmatch : ∀ j < taken.length, (taken[j]?.getD (.const false)).eval vals = OracleCircuit.lookup initVals j :=
    fun j hj => by rw [List.getElem?_eq_getElem hj, Option.getD_some, lookup_eq_getElem (hinit ▸ hj)]; simp [initVals]
  have hloop := inlineGates_eval C.gates taken vals
    (fun o ho => hw_val o (List.mem_of_mem_take ho)) hgs0 initVals hinit hmatch
  have hinit_eq : initVals = wordOfVec x := by
    refine List.ext_getElem (by rw [hinit, htake_len, wordOfVec_length]) fun j hj _ => ?_
    have hjn : j < n := by rw [hinit, htake_len] at hj; exact hj
    simp only [initVals, taken, List.getElem_map, List.getElem_take, wordOfVec, List.getElem_ofFn]
    have hx' := hx ⟨j, hjn⟩; rwa [List.getElem?_eq_getElem (hw_len ▸ hjn), Option.getD_some] at hx'
  rw [← show C.eval initVals = f x from hinit_eq ▸ hC.2.2 x]; dsimp only [B2Circuit.eval]
  rw [padInput_eq_self (by rw [hinit, htake_len, hC.2.1])]; cases ho : C.out with
  | const _ => rfl
  | wire idx neg =>
      have hco := hC.1.1; rw [ho] at hco; simp only [B2Out.valid, decide_eq_true_eq] at hco
      have hidx : idx < (inlineGates vals.length C.gates taken).2.length := by
        rw [(inlineGates_size vals.length C.gates taken).2, List.length_take_of_le hin_len]; exact hco
      rw [b2Out_eval_applyNeg, hloop.2 idx hidx]; rfl
/-- Constructive 3-gate `B_2` multiplexer `MUX(sel, a, b) = a ⊕ (sel ∧ (a ⊕ b))`. -/
def muxB2 (sel a b : B2Out) (base : Nat) : List B2Gate × B2Out :=
  let r1 := mkGateFromOut .xorOp a b base; let r2 := mkGateFromOut .andOp sel r1.2 (base + r1.1.length)
  let r3 := mkGateFromOut .xorOp a r2.2 (base + r1.1.length + r2.1.length); (r1.1 ++ r2.1 ++ r3.1, r3.2)
/-- Correctness, validity, and size (`≤ 3`) of `muxB2`. -/
theorem muxB2_spec {sel a b : B2Out} {vals : Word}
    (hs : sel.valid vals.length = true) (ha : a.valid vals.length = true) (hb : b.valid vals.length = true) :
    let m := muxB2 sel a b vals.length; m.1.length ≤ 3 ∧ GatesValid vals.length m.1 ∧
    m.2.valid (vals.length + m.1.length) = true ∧
    m.2.eval (evalB2Gates m.1 vals) = if sel.eval vals then b.eval vals else a.eval vals := by
  dsimp only [muxB2]; set r1 := mkGateFromOut .xorOp a b vals.length
  set r2 := mkGateFromOut .andOp sel r1.2 (vals.length + r1.1.length)
  set r3 := mkGateFromOut .xorOp a r2.2 (vals.length + r1.1.length + r2.1.length)
  have h1l : r1.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h2l : r2.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h3l : r3.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _; have h1ov := mkGateFromOut_out_valid .xorOp ha hb
  have hs1 := b2Out_valid_mono (Nat.le_add_right vals.length r1.1.length) hs
  have ha2 := b2Out_valid_mono (by omega : vals.length ≤ vals.length + r1.1.length + r2.1.length) ha
  have h2ov : r2.2.valid (vals.length + r1.1.length + r2.1.length) = true :=
    Nat.add_assoc vals.length r1.1.length r2.1.length ▸ mkGateFromOut_out_valid .andOp hs1 h1ov
  have hgv12 := gatesValid_append (mkGateFromOut_gates_valid (op := .xorOp) ha hb)
    (mkGateFromOut_gates_valid (op := .andOp) hs1 h1ov)
  have hgv3 : GatesValid (vals.length + (r1.1 ++ r2.1).length) r3.1 := by
    rw [List.length_append, ← Nat.add_assoc]; exact mkGateFromOut_gates_valid (op := .xorOp) ha2 h2ov
  have hov : r3.2.valid (vals.length + (r1.1 ++ r2.1 ++ r3.1).length) = true := by
    rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
    exact mkGateFromOut_out_valid .xorOp ha2 h2ov
  refine ⟨by simp only [List.length_append]; omega, gatesValid_append hgv12 hgv3, hov, ?_⟩
  rw [evalB2Gates_append, evalB2Gates_append]; set v1 := evalB2Gates r1.1 vals
  have hv1 : v1.length = vals.length + r1.1.length := evalB2Gates_length r1.1 vals
  have hs_v1 := b2Out_eval_prefix hs r1.1 vals (le_refl _); set v2 := evalB2Gates r2.1 v1
  have hv2 : v2.length = vals.length + r1.1.length + r2.1.length := by
    dsimp only [v2]; rw [evalB2Gates_length, hv1, Nat.add_assoc]
  have hr2 : r2.2.eval v2 = B2Op.andOp.eval (sel.eval vals) (B2Op.xorOp.eval (a.eval vals) (b.eval vals)) := by
    have h := mkGateFromOut_eval .andOp sel r1.2 v1; rw [hv1] at h
    change r2.2.eval v2 = B2Op.andOp.eval (sel.eval v1) (r1.2.eval v1) at h
    rw [h, hs_v1, mkGateFromOut_eval .xorOp a b vals]
  have ha_v2 : a.eval v2 = a.eval vals := by
    dsimp only [v2]; rw [← evalB2Gates_append]; exact b2Out_eval_prefix ha _ vals (le_refl _)
  have hr3 := mkGateFromOut_eval .xorOp a r2.2 v2; rw [hv2] at hr3; change r3.2.eval _ = _ at hr3
  rw [hr3, ha_v2, hr2]; cases sel.eval vals <;> cases a.eval vals <;> cases b.eval vals <;> rfl
/-- Constructive Shannon-expansion `B_2` circuit computing an arbitrary `f : BoolFn n`. -/
def shannonB2Circuit : {n : Nat} → BoolFn n → B2Circuit
  | 0, f => ⟨0, [], .const (f Fin.elim0)⟩
  | n + 1, f =>
      let wires := List.ofFn fun i : Fin n => B2Out.wire (i.val + 1) false
      let r0 := inlineB2Circuit (n + 1) (shannonB2Circuit fun x => f (Fin.cons false x)) wires
      let r1 := inlineB2Circuit (n + 1 + r0.1.length) (shannonB2Circuit fun x => f (Fin.cons true x)) wires
      let m := muxB2 (.wire 0 false) r0.2 r1.2 (n + 1 + r0.1.length + r1.1.length); ⟨n + 1, r0.1 ++ r1.1 ++ m.1, m.2⟩
private theorem shannonStep_computes {n : Nat} (f : BoolFn (n + 1)) (c0 c1 : B2Circuit)
    (ih0 : ComputesB2Vec c0 fun x => f (Fin.cons false x)) (ih1 : ComputesB2Vec c1 fun x => f (Fin.cons true x)) :
    let wires := List.ofFn fun i : Fin n => B2Out.wire (i.val + 1) false
    let r0 := inlineB2Circuit (n + 1) c0 wires; let r1 := inlineB2Circuit (n + 1 + r0.1.length) c1 wires
    let m := muxB2 (.wire 0 false) r0.2 r1.2 (n + 1 + r0.1.length + r1.1.length)
    ComputesB2Vec ⟨n + 1, r0.1 ++ r1.1 ++ m.1, m.2⟩ f := by
  set wires := List.ofFn fun i : Fin n => B2Out.wire (i.val + 1) false
  have hwlen : wires.length = n := List.length_ofFn
  have hw_val : ∀ {b : Nat}, n + 1 ≤ b → ∀ o ∈ wires, o.valid b = true := fun hb o ho => by
    rcases List.mem_ofFn.mp ho with ⟨i, rfl⟩; simp only [B2Out.valid, decide_eq_true_eq]; omega
  set r0 := inlineB2Circuit (n + 1) c0 wires; set r1 := inlineB2Circuit (n + 1 + r0.1.length) c1 wires
  set m := muxB2 (.wire 0 false) r0.2 r1.2 (n + 1 + r0.1.length + r1.1.length)
  have hr0 := inlineB2Circuit_valid ih0.1 (by rw [ih0.2.1, hwlen]) (hw_val (b := n + 1) (le_refl _))
  have hr1 := inlineB2Circuit_valid ih1.1 (by rw [ih1.2.1, hwlen])
    (hw_val (b := n + 1 + r0.1.length) (Nat.le_add_right _ _))
  have hr1_v2 : r1.2.valid (n + 1 + r0.1.length + r1.1.length) = true := Nat.add_assoc _ _ _ ▸ hr1.2
  have hs0 : (B2Out.wire 0 false).valid (n + 1 + r0.1.length + r1.1.length) = true := decide_eq_true (by omega)
  refine ⟨?_, rfl, fun x => ?_⟩
  · have hrep : (List.replicate (n + 1 + r0.1.length + r1.1.length) false).length =
        n + 1 + r0.1.length + r1.1.length := List.length_replicate
    have hm := muxB2_spec (hrep ▸ hs0) (hrep ▸ b2Out_valid_mono (Nat.le_add_right _ _) hr0.2) (hrep ▸ hr1_v2)
    rw [hrep] at hm; exact B2Circuit.wellFormed_of_forall
      (by rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]; exact hm.2.2.1)
      (gatesValid_append (gatesValid_append hr0.1 hr1.1) (by rw [List.length_append, ← Nat.add_assoc]; exact hm.2.1))
  · dsimp only [B2Circuit.eval]; set v0 := padInput (n + 1) (wordOfVec x)
    have hv0 : v0.length = n + 1 := padInput_length _ _; set v1 := evalB2Gates r0.1 v0
    have hv1 : v1.length = n + 1 + r0.1.length := by dsimp [v1]; rw [evalB2Gates_length, hv0]
    set v2 := evalB2Gates r1.1 v1; have hv2 : v2.length = n + 1 + r0.1.length + r1.1.length := by
      dsimp [v2]; rw [evalB2Gates_length, hv1, Nat.add_assoc]
    have hm := muxB2_spec (vals := v2) (hv2 ▸ hs0)
      (hv2 ▸ b2Out_valid_mono (Nat.le_add_right _ _) hr0.2) (hv2 ▸ hr1_v2)
    have hmeq : m = muxB2 (.wire 0 false) r0.2 r1.2 v2.length := by dsimp [m]; rw [hv2]
    rw [evalB2Gates_append, evalB2Gates_append]; change m.2.eval (evalB2Gates m.1 v2) = f x; rw [hmeq, hm.2.2.2]
    have hr0_ev : r0.2.eval v2 = f (Fin.cons false (Fin.tail x)) := by
      dsimp only [v2]; rw [b2Out_eval_prefix hr0.2 r1.1 v1 (le_of_eq hv1.symm)]
      have hev := inlineB2Circuit_eval_vec ih0 hwlen (hw_val (b := v0.length) (by rw [hv0])) (vals := v0)
        (x := Fin.tail x) fun i => by
          rw [List.getElem?_eq_getElem (by rw [hwlen]; exact i.isLt), Option.getD_some]
          simp only [wires, List.getElem_ofFn, B2Out.eval, v0, lookup_padInput _ (by omega : i.val + 1 < n + 1)]
          exact (congrArg (· ^^ false) (lookup_wordOfVec x i.succ)).trans (Bool.xor_false _)
      rwa [hv0] at hev
    have hr1_ev : r1.2.eval v2 = f (Fin.cons true (Fin.tail x)) := by
      have hev := inlineB2Circuit_eval_vec ih1 hwlen (hw_val (b := v1.length) (by rw [hv1]; omega)) (vals := v1)
        (x := Fin.tail x) fun i => by
          rw [List.getElem?_eq_getElem (by rw [hwlen]; exact i.isLt), Option.getD_some]
          simp only [wires, List.getElem_ofFn, B2Out.eval, v1]; rw [evalB2Gates_prefix r0.1 v0 (by rw [hv0]; omega)]
          simp only [v0, lookup_padInput _ (by omega : i.val + 1 < n + 1)]
          exact (congrArg (· ^^ false) (lookup_wordOfVec x i.succ)).trans (Bool.xor_false _)
      rwa [hv1] at hev
    have hsel : (B2Out.wire 0 false).eval v2 = x 0 := by
      dsimp only [B2Out.eval, v2, v1]
      rw [evalB2Gates_prefix r1.1 _ (by rw [hv1]; omega), evalB2Gates_prefix r0.1 v0 (by rw [hv0]; omega),
        lookup_padInput _ (Nat.succ_pos n)]
      exact (congrArg (· ^^ false) (lookup_wordOfVec x 0)).trans (Bool.xor_false _)
    rw [hsel, hr0_ev, hr1_ev]
    have hcons : f (Fin.cons (x 0) (Fin.tail x)) = f x := congrArg f (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    cases hx0 : x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hx0 ▸ hcons
/-- Every `shannonB2Circuit f` is well-formed and computes `f`. -/
theorem shannonB2Circuit_computes : ∀ {n : Nat} (f : BoolFn n), ComputesB2Vec (shannonB2Circuit f) f
  | 0, f => ⟨B2Circuit.wellFormed_of_forall rfl (fun _ hi => by cases hi), rfl, fun x => by
      have : x = Fin.elim0 := funext fun i => Fin.elim0 i; subst this; rfl⟩
  | n + 1, f => shannonStep_computes f _ _ (shannonB2Circuit_computes _) (shannonB2Circuit_computes _)
/-- Existence of a well-formed `B_2` circuit computing any `f : BoolFn n`. -/
theorem exists_b2Circuit_for_boolFn {n : Nat} (f : BoolFn n) :
    ∃ G : Nat, ∃ C : B2Circuit, ComputesB2Vec C f ∧ C.size = G :=
  ⟨(shannonB2Circuit f).size, shannonB2Circuit f, shannonB2Circuit_computes f, rfl⟩
/-- Minimum `B_2` gate complexity `gates(f)` of a Boolean function `f : BoolFn n`. -/
noncomputable def minB2Gates {n : Nat} (f : BoolFn n) : Nat :=
  @Nat.find (fun G => ∃ C : B2Circuit, ComputesB2Vec C f ∧ C.size = G)
    (Classical.decPred _) (exists_b2Circuit_for_boolFn f)
/-- Witness theorem for `minB2Gates f`: there exists a circuit of exact size `minB2Gates f`. -/
theorem minB2Gates_spec {n : Nat} (f : BoolFn n) : ∃ C : B2Circuit, ComputesB2Vec C f ∧ C.size = minB2Gates f :=
  @Nat.find_spec (fun G => ∃ C : B2Circuit, ComputesB2Vec C f ∧ C.size = G)
    (Classical.decPred _) (exists_b2Circuit_for_boolFn f)
/-- Every `B2Circuit` computing `f` has at least `minB2Gates f` gates. -/
theorem minB2Gates_le_size {n : Nat} {f : BoolFn n} {C : B2Circuit} (hC : ComputesB2Vec C f) : minB2Gates f ≤ C.size :=
  @Nat.find_min' (fun G => ∃ C' : B2Circuit, ComputesB2Vec C' f ∧ C'.size = G)
    (Classical.decPred _) (exists_b2Circuit_for_boolFn f) C.size ⟨C, hC, rfl⟩
/-- Single-circuit re-wiring upper bound helper for `minB2Gates`. -/
theorem minB2Gates_le_of_rewire {C : B2Circuit} {m p : Nat} {g : BoolFn m} (f : BoolFn p)
    (hC : ComputesB2Vec C g) (mapIn : (Fin p → Bool) → (Fin m → Bool)) (hf : ∀ x, f x = g (mapIn x))
    (wires : List B2Out) (hw_len : wires.length = m) (hw_val : ∀ o ∈ wires, o.valid p = true)
    (heval : ∀ x : Fin p → Bool, ∀ i : Fin m, (wires[i.val]?.getD (.const false)).eval (wordOfVec x) = mapIn x i) :
    minB2Gates f ≤ C.size := by
  have hv := inlineB2Circuit_valid hC.1 (by rw [hC.2.1, hw_len]) hw_val; set res := inlineB2Circuit p C wires
  have hcomp : ComputesB2Vec ⟨p, res.1, res.2⟩ f := by
    refine ⟨B2Circuit.wellFormed_of_forall hv.2 hv.1, rfl, fun x => ?_⟩
    dsimp only [B2Circuit.eval]; rw [padInput_eq_self (wordOfVec_length x), hf x]
    have hev := inlineB2Circuit_eval_vec hC hw_len
      (fun o ho => by rw [wordOfVec_length]; exact hw_val o ho) (heval x)
    rwa [wordOfVec_length] at hev
  exact le_trans (minB2Gates_le_size hcomp) (inlineB2Circuit_size_le p C wires)
/-- Semantic variable dependence: `f` depends on coordinate `i : Fin n`. -/
def DependsOn {n : Nat} (f : BoolFn n) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f (Function.update x i false) ≠ f (Function.update x i true)
/-- Computable Boolean check for semantic variable dependence `DependsOn f i`. -/
def dependsOnBool {n : Nat} (f : BoolFn n) (i : Fin n) : Bool :=
  (ConstructiveKarpLipton.wordsOfLen n).any fun w =>
    f (Function.update (vecOfWord w) i false) != f (Function.update (vecOfWord w) i true)
/-- Exact equivalence between `dependsOnBool f i = true` and `DependsOn f i`. -/
theorem dependsOnBool_eq_true_iff {n : Nat} (f : BoolFn n) (i : Fin n) : dependsOnBool f i = true ↔ DependsOn f i := by
  dsimp only [dependsOnBool, DependsOn]; rw [List.any_eq_true]; constructor
  · rintro ⟨w, _, hne⟩; exact ⟨vecOfWord w, by simpa using hne⟩
  · rintro ⟨x, hne⟩; exact ⟨wordOfVec x, (ConstructiveKarpLipton.mem_wordsOfLen_iff n (wordOfVec x)).mpr
      (wordOfVec_length x), by simpa [vecOfWord_wordOfVec] using hne⟩
/-- Finset of essential variables on which `f` semantically depends. -/
def essentialVars {n : Nat} (f : BoolFn n) : Finset (Fin n) := Finset.univ.filter fun i => dependsOnBool f i
/-- Number of essential variables `inputs(f)` of a Boolean function `f`. -/
def essentialCount {n : Nat} (f : BoolFn n) : Nat := (essentialVars f).card
/-- Characterization of membership in `essentialVars f`. -/
theorem mem_essentialVars_iff {n : Nat} {f : BoolFn n} {i : Fin n} : i ∈ essentialVars f ↔ DependsOn f i := by
  simp only [essentialVars, Finset.mem_filter, Finset.mem_univ, true_and, dependsOnBool_eq_true_iff]
/-- Active input wires `inputs(C)` of `B2Circuit` `C`, reusing `CK14GateElimSubstCore.activeVarCount`. -/
abbrev activeInputCount (C : B2Circuit) : Nat := PNP.CK14GateElimSubstCore.activeVarCount C
private theorem op_eval_eq_of_not_reads (op : B2Op) (a₁ a₂ b₁ b₂ : Bool)
    (hl : PNP.CK14GateElimSubstCore.opReadsLeft op = true → a₁ = a₂)
    (hr : PNP.CK14GateElimSubstCore.opReadsRight op = true → b₁ = b₂) : op.eval a₁ b₁ = op.eval a₂ b₂ := by
  rcases op with ⟨f00, f01, f10, f11⟩; revert hl hr
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide
private theorem evalB2Gates_eq_except_wire (gs : List B2Gate) (w : Nat)
    (huse : ∀ g ∈ gs, (PNP.CK14GateElimSubstCore.opReadsLeft g.op && g.lhs == w) = false ∧
      (PNP.CK14GateElimSubstCore.opReadsRight g.op && g.rhs == w) = false) :
    ∀ (v₁ v₂ : Word), v₁.length = v₂.length → w < v₁.length →
      (∀ k, k < v₁.length → k ≠ w → OracleCircuit.lookup v₁ k = OracleCircuit.lookup v₂ k) →
      (∀ k, k < (evalB2Gates gs v₁).length → k ≠ w →
        OracleCircuit.lookup (evalB2Gates gs v₁) k = OracleCircuit.lookup (evalB2Gates gs v₂) k) := by
  induction gs with
  | nil => intro _ _ _ _ hagree; exact hagree
  | cons g rest ih =>
      intro v₁ v₂ hlen hw hagree; have hg := huse g List.mem_cons_self
      have lkEq : ∀ {l : Nat}, l ≠ w → OracleCircuit.lookup v₁ l = OracleCircuit.lookup v₂ l := fun {l} hlw =>
        if hll : l < v₁.length then hagree l hll hlw
        else by simp [OracleCircuit.lookup, List.getElem?_eq_none (show v₁.length ≤ l by omega),
          List.getElem?_eq_none (show v₂.length ≤ l by omega)]
      have hop := op_eval_eq_of_not_reads g.op (OracleCircuit.lookup v₁ g.lhs) (OracleCircuit.lookup v₂ g.lhs)
        (OracleCircuit.lookup v₁ g.rhs) (OracleCircuit.lookup v₂ g.rhs)
        (fun h => lkEq fun hlw => by simp [h, hlw] at hg) (fun h => lkEq fun hrw => by simp [h, hrw] at hg)
      dsimp only [evalB2Gates]; rw [← hop]
      set bit := g.op.eval (OracleCircuit.lookup v₁ g.lhs) (OracleCircuit.lookup v₁ g.rhs)
      apply ih (fun g' hg' => huse g' (List.mem_cons_of_mem _ hg')) (v₁ ++ [bit]) (v₂ ++ [bit])
        (by simp [hlen]) (by simp; omega)
      intro k hk hkw; rw [List.length_append, List.length_singleton] at hk; by_cases hkl : k < v₁.length
      · rw [lookup_append_left_lt hkl, lookup_append_left_lt (hlen ▸ hkl)]; exact hagree k hkl hkw
      · have hkeq : k = v₁.length := by omega
        subst hkeq; rw [lookup_append_singleton_eq rfl, lookup_append_singleton_eq hlen.symm]
/-- Any circuit computing `f` has at least `essentialCount f` active inputs. -/
theorem essentialCount_le_activeInputCount {C : B2Circuit} {n : Nat} {f : BoolFn n}
    (hC : ComputesB2Vec C f) : essentialCount f ≤ activeInputCount C := by
  have hsub : ∀ i ∈ essentialVars f, i.val ∈ PNP.CK14GateElimSubstCore.activeVars C := fun i hi => by
    rw [mem_essentialVars_iff] at hi; rw [PNP.CK14GateElimSubstCore.mem_activeVars_iff]
    refine ⟨hC.2.1.symm ▸ i.isLt, ?_⟩
    by_contra hzero; have hz : PNP.CK14GateElimSubstCore.trueWireUses C i.val = 0 := by omega
    dsimp only [PNP.CK14GateElimSubstCore.trueWireUses] at hz; obtain ⟨hsum0, hout0⟩ := Nat.add_eq_zero_iff.mp hz
    have huse : ∀ g ∈ C.gates, (PNP.CK14GateElimSubstCore.opReadsLeft g.op && g.lhs == i.val) = false ∧
        (PNP.CK14GateElimSubstCore.opReadsRight g.op && g.rhs == i.val) = false := fun g hg => by
      have hmem : (if PNP.CK14GateElimSubstCore.opReadsLeft g.op && g.lhs == i.val then 1 else 0) +
          (if PNP.CK14GateElimSubstCore.opReadsRight g.op && g.rhs == i.val then 1 else 0) ∈
          C.gates.map (fun g => (if PNP.CK14GateElimSubstCore.opReadsLeft g.op && g.lhs == i.val then 1 else 0) +
            (if PNP.CK14GateElimSubstCore.opReadsRight g.op && g.rhs == i.val then 1 else 0)) :=
        List.mem_map.mpr ⟨g, hg, rfl⟩
      have hle := List.le_sum_of_mem hmem; rw [hsum0] at hle
      cases h1 : (PNP.CK14GateElimSubstCore.opReadsLeft g.op && g.lhs == i.val) <;>
        cases h2 : (PNP.CK14GateElimSubstCore.opReadsRight g.op && g.rhs == i.val) <;> simp [h1, h2] at hle ⊢
    obtain ⟨x, hx⟩ := hi
    have hev_eq : C.eval (wordOfVec (Function.update x i false)) = C.eval (wordOfVec (Function.update x i true)) := by
      dsimp only [B2Circuit.eval]; set p₁ := padInput C.varCount (wordOfVec (Function.update x i false))
      set p₂ := padInput C.varCount (wordOfVec (Function.update x i true))
      have hp1 := padInput_length C.varCount (wordOfVec (Function.update x i false))
      have hp2 := padInput_length C.varCount (wordOfVec (Function.update x i true))
      have hagree := evalB2Gates_eq_except_wire C.gates i.val huse p₁ p₂ (by rw [hp1, hp2])
        (by rw [hp1, hC.2.1]; exact i.isLt) fun k hk hkw => by
          rw [hp1] at hk; have hk' : k < n := hC.2.1 ▸ hk
          rw [lookup_padInput _ hk, lookup_padInput _ hk, lookup_wordOfVec _ ⟨k, hk'⟩, lookup_wordOfVec _ ⟨k, hk'⟩]
          simp [Function.update, show (⟨k, hk'⟩ : Fin n) ≠ i from fun h => hkw (congrArg Fin.val h)]
      cases ho : C.out with
      | const _ => rfl
      | wire idx _ =>
          rw [ho] at hout0; dsimp only at hout0; have hne : idx ≠ i.val := fun heq => by subst heq; simp at hout0
          have hidx : idx < C.varCount + C.gates.length := by
            have hco := hC.1.1; rw [ho] at hco; simpa [B2Out.valid, decide_eq_true_eq] using hco
          exact congrArg (xor · _) (hagree idx (by rw [evalB2Gates_length, hp1]; exact hidx) hne)
    rw [hC.2.2, hC.2.2] at hev_eq; exact hx hev_eq
  dsimp only [activeInputCount, PNP.CK14GateElimSubstCore.activeVarCount, PNP.CK14GateElimSubstCore.activeVars]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  exact Finset.card_le_card_of_injOn Fin.val (fun i hi => by
    rw [Finset.mem_coe, List.mem_toFinset]; exact hsub i (Finset.mem_coe.mp hi)) (fun _ _ _ _ h => Fin.ext h)
/-- Gate-plus-input circuit complexity measure `μ_α(C) = gates(C) + α · inputs(C)`. -/
noncomputable def circuitMuAlpha (α : ℝ) (C : B2Circuit) : ℝ := (C.size : ℝ) + α * (activeInputCount C : ℝ)
/-- Function-level gate-plus-input measure `μ_α(f) = gates(f) + α · inputs(f)`. -/
noncomputable def fnMuAlpha (α : ℝ) {n : Nat} (f : BoolFn n) : ℝ := (minB2Gates f : ℝ) + α * (essentialCount f : ℝ)
/-- For every `α ≥ 0` and every `C` computing `f`, `fnMuAlpha α f ≤ circuitMuAlpha α C`. -/
theorem fnMuAlpha_le_circuitMuAlpha {α : ℝ} (hα : 0 ≤ α) {C : B2Circuit} {n : Nat} {f : BoolFn n}
    (hC : ComputesB2Vec C f) : fnMuAlpha α f ≤ circuitMuAlpha α C := by
  dsimp only [fnMuAlpha, circuitMuAlpha]
  have h1 : (minB2Gates f : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast minB2Gates_le_size hC
  have h2 : (essentialCount f : ℝ) ≤ (activeInputCount C : ℝ) := by exact_mod_cast essentialCount_le_activeInputCount hC
  nlinarith
/-! ## Section 2: Arbitrary `m`-Substitutions, Gadget Composition & Stability -/
/-- Arbitrary substitution `ρ` on `R ⊆ Fin n` replacing `r ∈ R` by arbitrary Boolean functions of `Fin n \ R`. -/
structure Subst (n : Nat) where
  R : Finset (Fin n)
  repl : Fin n → ({i : Fin n // i ∉ R} → Bool) → Bool
/-- Evaluate a substitution `ρ` on surviving-variable assignment `s` to `Fin n → Bool`. -/
def evalSubst {n : Nat} (ρ : Subst n) (s : {i : Fin n // i ∉ ρ.R} → Bool) (i : Fin n) : Bool :=
  if hi : i ∈ ρ.R then ρ.repl i s else s ⟨i, hi⟩
/-- Canonical equivalence `{i : Fin n // i ∉ R} ≃ Fin (n - R.card)` for surviving variables. -/
noncomputable def survEquiv {n : Nat} (R : Finset (Fin n)) : {i : Fin n // i ∉ R} ≃ Fin (n - R.card) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
/-- Restricted Boolean function `f|_ρ : BoolFn (n - ρ.R.card)` obtained by applying `ρ` to `f`. -/
noncomputable def restrictFn {n : Nat} (f : BoolFn n) (ρ : Subst n) : BoolFn (n - ρ.R.card) :=
  fun y => f (evalSubst ρ fun j => y (survEquiv ρ.R j))
/-- Block gadget composition `f ⋄ g : BoolFn (n * k)` substituting `g` on `k` fresh variables per input of `f`. -/
def gadgetComp {n k : Nat} (f : BoolFn n) (g : BoolFn k) : BoolFn (n * k) :=
  fun x => f fun i => g fun j => x (finProdFinEquiv (i, j))
/-- Extend partial assignments on `Fin k \ Y` and `Y` to `Fin k → Bool`. -/
def patchSubset {k : Nat} (Y : Finset (Fin k))
    (τ : {j : Fin k // j ∉ Y} → Bool) (y : {j : Fin k // j ∈ Y} → Bool) : Fin k → Bool :=
  fun j => if hj : j ∈ Y then y ⟨j, hj⟩ else τ ⟨j, hj⟩
/-- **Def 1 (Weakly `m`-stable):** ∀ `Y` (`|Y| ≤ m`), `∃ τ₀, τ₁` on `X \ Y` forcing `g|τ₀ ≡ 0`, `g|τ₁ ≡ 1`. -/
def WeaklyMStable (m : Nat) {k : Nat} (g : BoolFn k) : Prop :=
  ∀ Y : Finset (Fin k), Y.card ≤ m → ∃ τ₀ τ₁ : {j : Fin k // j ∉ Y} → Bool,
    (∀ y : {j : Fin k // j ∈ Y} → Bool, g (patchSubset Y τ₀ y) = false) ∧
    (∀ y : {j : Fin k // j ∈ Y} → Bool, g (patchSubset Y τ₁ y) = true)
/-- **Def 2 (`m`-stable):** ∀ `Y` (`|Y| ≤ m+1`) & `y₀ ∈ Y`, `∃ τ` on `X \ Y` forcing `g|τ = y₀` or `¬y₀`. -/
def MStable (m : Nat) {k : Nat} (g : BoolFn k) : Prop :=
  ∀ (Y : Finset (Fin k)) (y₀ : Fin k), Y.card ≤ m + 1 → (hy₀ : y₀ ∈ Y) → ∃ (τ : {j : Fin k // j ∉ Y} → Bool)
    (neg : Bool), ∀ y : {j : Fin k // j ∈ Y} → Bool, g (patchSubset Y τ y) = xor (y ⟨y₀, hy₀⟩) neg
/-- Every `m`-stable function on `k ≥ m + 1` variables is weakly `m`-stable. -/
theorem mStable_implies_weaklyMStable {m k : Nat} {g : BoolFn k} (hmk : m + 1 ≤ k)
    (hstab : MStable m g) : WeaklyMStable m g := by
  intro Y hY; have hne : (Finset.univ \ Y).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  obtain ⟨y₀, hy₀_mem⟩ := hne; have hy₀_not : y₀ ∉ Y := (Finset.mem_sdiff.mp hy₀_mem).2; set Y' := insert y₀ Y
  obtain ⟨τ', neg, hτ'⟩ := hstab Y' y₀
    (by rw [Finset.card_insert_of_notMem hy₀_not]; omega) (Finset.mem_insert_self y₀ Y)
  let mkTau : Bool → {j : Fin k // j ∉ Y} → Bool := fun b j => if h : j.val = y₀ then b
    else τ' ⟨j.val, fun hj => by rcases Finset.mem_insert.mp hj with rfl | hjY; exacts [h rfl, j.property hjY]⟩
  have hpatch : ∀ (b : Bool) (y : {j : Fin k // j ∈ Y} → Bool),
      patchSubset Y (mkTau b) y = patchSubset Y' τ' (fun j => if h : j.val ∈ Y then y ⟨j.val, h⟩ else b) := by
    intro b y; funext j; dsimp only [patchSubset]; by_cases hjY : j ∈ Y
    · have hjY' : j ∈ Y' := Finset.mem_insert_of_mem hjY; simp only [hjY, hjY', ↓reduceDIte]
    · by_cases hj0 : j = y₀
      · subst hj0; have hjY' : j ∈ Y' := Finset.mem_insert_self _ _; simp only [hjY, hjY', ↓reduceDIte, mkTau]
      · have hjY' : j ∉ Y' := fun hm => by rcases Finset.mem_insert.mp hm with rfl | hY'; exacts [hj0 rfl, hjY hY']
        simp only [hjY, hjY', ↓reduceDIte, mkTau, hj0]
  refine ⟨mkTau neg, mkTau (!neg), fun y => ?_, fun y => ?_⟩
  · rw [hpatch neg y, hτ']; simp [hy₀_not]
  · rw [hpatch (!neg) y, hτ']; simp only [hy₀_not, ↓reduceDIte]; cases neg <;> rfl
/-- Any weakly `m`-stable function takes both values `false` and `true`. -/
theorem weaklyMStable_surj {m k : Nat} {g : BoolFn k} (hg : WeaklyMStable m g) :
    ∃ a₀ a₁ : Fin k → Bool, g a₀ = false ∧ g a₁ = true := by
  obtain ⟨τ₀, τ₁, h0, h1⟩ := hg ∅ (Nat.zero_le m)
  exact ⟨patchSubset ∅ τ₀ (fun j => False.elim (Finset.notMem_empty _ j.property)),
    patchSubset ∅ τ₁ (fun j => False.elim (Finset.notMem_empty _ j.property)), h0 _, h1 _⟩
/-- Every `m`-stable function on `k ≥ m + 1` variables takes both values `false` and `true`. -/
theorem mStable_surj {m k : Nat} {g : BoolFn k} (hmk : m + 1 ≤ k) (hg : MStable m g) :
    ∃ a₀ a₁ : Fin k → Bool, g a₀ = false ∧ g a₁ = true := weaklyMStable_surj (mStable_implies_weaklyMStable hmk hg)
/-- Sequential builder emitting `m` disjoint block copies of `C_g` over `n * k` input wires. -/
def gadgetCopiesPrefix (C_g : B2Circuit) (n k : Nat) : Nat → List B2Gate × List B2Out
  | 0 => ([], [])
  | m + 1 =>
      let prev := gadgetCopiesPrefix C_g n k m
      let wires := if hm : m < n then List.ofFn fun j : Fin k => B2Out.wire (finProdFinEquiv (⟨m, hm⟩, j)).val false
        else List.replicate k (.const false)
      let res := inlineB2Circuit (n * k + prev.1.length) C_g wires; (prev.1 ++ res.1, prev.2 ++ [res.2])
private theorem gadgetCopiesPrefix_spec {C_g : B2Circuit} {n k : Nat} {g : BoolFn k} (hCg : ComputesB2Vec C_g g) :
    ∀ (m : Nat) (hmn : m ≤ n), let p := gadgetCopiesPrefix C_g n k m
      p.1.length ≤ C_g.size * m ∧ p.2.length = m ∧ GatesValid (n * k) p.1 ∧
      (∀ o ∈ p.2, o.valid (n * k + p.1.length) = true) ∧ ∀ (x : Fin (n * k) → Bool) (i : Nat) (hi : i < m),
        (p.2[i]?.getD (.const false)).eval (evalB2Gates p.1 (wordOfVec x)) =
          g (fun j => x (finProdFinEquiv (⟨i, Nat.lt_of_lt_of_le hi hmn⟩, j)))
  | 0, _ => ⟨by simp [gadgetCopiesPrefix], rfl, (fun _ hi => by cases hi), (fun _ ho => by cases ho),
      (fun _ _ hi => by cases hi)⟩
  | m + 1, hmn => by
      have ih := gadgetCopiesPrefix_spec (n := n) hCg m (by omega)
      dsimp only [gadgetCopiesPrefix]; have hm : m < n := hmn; simp only [hm, ↓reduceDIte]
      set prev := gadgetCopiesPrefix C_g n k m
      set wires := List.ofFn fun j : Fin k => B2Out.wire (finProdFinEquiv (⟨m, hm⟩, j)).val false
      have hw_len : wires.length = k := List.length_ofFn
      have hw_val : ∀ o ∈ wires, o.valid (n * k + prev.1.length) = true := fun o ho => by
        rcases List.mem_ofFn.mp ho with ⟨j, rfl⟩; simp only [B2Out.valid, decide_eq_true_eq]
        exact Nat.lt_of_lt_of_le (finProdFinEquiv (⟨m, hm⟩, j)).isLt (Nat.le_add_right _ _)
      set r := inlineB2Circuit (n * k + prev.1.length) C_g wires
      have hr_v := inlineB2Circuit_valid hCg.1 (by rw [hCg.2.1, hw_len]) hw_val
      have hr_sz : r.1.length ≤ C_g.size := inlineB2Circuit_size_le (n * k + prev.1.length) C_g wires
      have hov : ∀ o ∈ prev.2 ++ [r.2], o.valid (n * k + (prev.1 ++ r.1).length) = true := fun o ho => by
        rw [List.length_append]; rcases List.mem_append.mp ho with ho1 | ho2
        · exact b2Out_valid_mono (by omega) (ih.2.2.2.1 o ho1)
        · rcases List.mem_singleton.mp ho2 with rfl; rw [← Nat.add_assoc]; exact hr_v.2
      refine ⟨by rw [List.length_append, Nat.mul_add, Nat.mul_one]; omega,
        by rw [List.length_append, List.length_singleton, ih.2.1], gatesValid_append ih.2.2.1 hr_v.1, hov, ?_⟩
      intro x i hi; rw [evalB2Gates_append]; set v0 := evalB2Gates prev.1 (wordOfVec x)
      have hv0 : v0.length = n * k + prev.1.length := by dsimp only [v0]; rw [evalB2Gates_length, wordOfVec_length]
      by_cases him : i < m
      · have hmem : prev.2[i]?.getD (.const false) ∈ prev.2 :=
          List.getElem?_eq_getElem (ih.2.1.symm ▸ him) ▸ List.getElem_mem _
        rw [List.getElem?_append_left (ih.2.1.symm ▸ him),
          b2Out_eval_prefix (ih.2.2.2.1 _ hmem) r.1 v0 (le_of_eq hv0.symm)]
        exact ih.2.2.2.2 x i him
      · have hieq : i = m := by omega
        let resList := prev.2 ++ [r.2]; have hget : resList[i]?.getD (.const false) = r.2 := by
          dsimp only [resList]; rw [List.getElem?_append_right (by omega), ih.2.1, hieq, Nat.sub_self]; rfl
        have hev := inlineB2Circuit_eval_vec hCg hw_len (fun o ho => hv0.symm ▸ hw_val o ho)
          (vals := v0) (x := fun j => x (finProdFinEquiv (⟨m, hm⟩, j))) fun j => by
            have hjlt : (finProdFinEquiv (⟨m, hm⟩, j)).val < (wordOfVec x).length := by
              rw [wordOfVec_length]; exact (finProdFinEquiv (⟨m, hm⟩, j)).isLt
            rw [List.getElem?_eq_getElem (by rw [hw_len]; exact j.isLt), Option.getD_some]
            simp only [wires, List.getElem_ofFn, Fin.eta, B2Out.eval, v0]
            rw [evalB2Gates_prefix prev.1 (wordOfVec x) hjlt, lookup_wordOfVec, Bool.xor_false]
        rw [hv0] at hev; change B2Out.eval (evalB2Gates r.1 v0) (resList[i]?.getD (.const false)) = _
        rw [hget]; rw [show (⟨m, hm⟩ : Fin n) = ⟨i, Nat.lt_of_lt_of_le hi hmn⟩ from Fin.ext hieq.symm] at hev; exact hev
/-- Gate-complexity sandwich for gadget composition `h ⋄ g`:
`gates(h) ≤ gates(h ⋄ g) ≤ gates(h) + gates(g) * n` whenever `g` is surjective onto `Bool`. -/
theorem gates_gadgetComp_sandwich {n k : Nat} (h : BoolFn n) {g : BoolFn k}
    (hg : ∃ a₀ a₁ : Fin k → Bool, g a₀ = false ∧ g a₁ = true) :
    minB2Gates h ≤ minB2Gates (gadgetComp h g) ∧ minB2Gates (gadgetComp h g) ≤ minB2Gates h + minB2Gates g * n := by
  obtain ⟨a₀, a₁, ha₀, ha₁⟩ := hg; constructor
  · obtain ⟨C, hC, hCsz⟩ := minB2Gates_spec (gadgetComp h g)
    let wireOf : Fin n × Fin k → B2Out := fun ⟨i, j⟩ => if a₀ j = a₁ j then .const (a₀ j) else .wire i.val (a₀ j)
    let inOuts : List B2Out := List.ofFn fun idx : Fin (n * k) => wireOf (finProdFinEquiv.symm idx)
    rw [← hCsz]; refine minB2Gates_le_of_rewire h hC
      (fun x idx => let p := finProdFinEquiv.symm idx; if x p.1 then a₁ p.2 else a₀ p.2)
      (fun x => by
        dsimp only [gadgetComp]; congr 1; funext i
        have hrow : (fun j => let p := finProdFinEquiv.symm (finProdFinEquiv (i, j))
            if x p.1 then a₁ p.2 else a₀ p.2) = if x i then a₁ else a₀ := by
          funext j; simp only [Equiv.symm_apply_apply]; cases x i <;> rfl
        rw [hrow]; cases hx : x i <;> simp [ha₀, ha₁])
      inOuts List.length_ofFn (fun o ho => by
        rcases List.mem_ofFn.mp ho with ⟨idx, rfl⟩; dsimp only [wireOf]
        split_ifs; exact rfl; exact decide_eq_true (finProdFinEquiv.symm idx).1.isLt)
      fun x idx => by
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact idx.isLt), Option.getD_some]
        simp only [inOuts, List.getElem_ofFn, wireOf, Fin.eta]; set p := finProdFinEquiv.symm idx
        by_cases heq : a₀ p.2 = a₁ p.2
        · simp only [heq, ↓reduceIte, B2Out.eval]; cases x p.1 <;> simp
        · simp only [heq, ↓reduceIte, B2Out.eval, lookup_wordOfVec]
          cases x p.1 <;> cases h0 : a₀ p.2 <;> cases h1 : a₁ p.2 <;> simp_all
  · obtain ⟨Ch, hCh, hChsz⟩ := minB2Gates_spec h; obtain ⟨Cg, hCg, hCgsz⟩ := minB2Gates_spec g
    have hcop := gadgetCopiesPrefix_spec hCg n (le_refl n); set copies := gadgetCopiesPrefix Cg n k n
    have hin_len : Ch.varCount ≤ copies.2.length := by rw [hCh.2.1, hcop.2.1]
    set outer := inlineB2Circuit (n * k + copies.1.length) Ch copies.2
    have houter_v := inlineB2Circuit_valid hCh.1 hin_len hcop.2.2.2.1
    have houter_sz : outer.1.length ≤ minB2Gates h := hChsz ▸ inlineB2Circuit_size_le _ Ch copies.2
    let Ccomp : B2Circuit := ⟨n * k, copies.1 ++ outer.1, outer.2⟩
    have hCcomp_ev : ComputesB2Vec Ccomp (gadgetComp h g) := by
      refine ⟨B2Circuit.wellFormed_of_forall
        (by dsimp only [Ccomp]; rw [List.length_append, ← Nat.add_assoc]; exact houter_v.2)
        (gatesValid_append hcop.2.2.1 houter_v.1), rfl, fun x => ?_⟩
      dsimp only [Ccomp, B2Circuit.eval, gadgetComp]; rw [padInput_eq_self (wordOfVec_length x), evalB2Gates_append]
      set v1 := evalB2Gates copies.1 (wordOfVec x)
      have hv1 : v1.length = n * k + copies.1.length := by dsimp only [v1]; rw [evalB2Gates_length, wordOfVec_length]
      have hev := inlineB2Circuit_eval_vec hCh hcop.2.1 (fun o ho => hv1.symm ▸ hcop.2.2.2.1 o ho)
        (vals := v1) (x := fun i => g fun j => x (finProdFinEquiv (i, j))) (fun i => hcop.2.2.2.2 x i.val i.isLt)
      rwa [hv1] at hev
    have hmul : copies.1.length ≤ minB2Gates g * n := by rw [← hCgsz]; exact hcop.1
    exact le_trans (minB2Gates_le_size hCcomp_ev) (by
      dsimp only [Ccomp, B2Circuit.size]; rw [List.length_append]; omega)

/-! ## Section 3: Subadditivity Repair (`Theorem 1`), `[GHKK16-E1]`, & Cross-Block `Theorem 2` -/
/-- Four unary Boolean wirings `{0, 1, x, ¬x}` required to repair substituted gadgets. -/
inductive UnaryBoolOp where | const (b : Bool) | var (neg : Bool) deriving DecidableEq, Repr
/-- Evaluate a `UnaryBoolOp` on input bit `b`. -/
def UnaryBoolOp.eval : UnaryBoolOp → Bool → Bool | .const c, _ => c | .var neg, b => xor b neg
/-- Map a `UnaryBoolOp` applied to `B2Out` wire `o` into a `B2Out`. -/
def UnaryBoolOp.toB2Out (o : B2Out) : UnaryBoolOp → B2Out | .const c => .const c | .var neg => o.applyNeg neg
/-- Evaluation and validity laws for `UnaryBoolOp.toB2Out`. -/
theorem UnaryBoolOp.toB2Out_spec (o : B2Out) (op : UnaryBoolOp) (vals : Word) :
    (op.toB2Out o).eval vals = op.eval (o.eval vals) ∧
    ∀ bound, o.valid bound = true → (op.toB2Out o).valid bound = true := by
  cases op with
  | const _ => exact ⟨rfl, fun _ _ => rfl⟩
  | var neg => exact ⟨b2Out_eval_applyNeg o neg vals, fun _ ho => b2Out_applyNeg_valid neg ho⟩
/-- Compose `F : BoolFn (p + t)` with `G : BoolFn k` wired via `ops` into `F`'s first `p` slots. -/
def insertGadgetFn (p k t : Nat) (F : BoolFn (p + t)) (G : BoolFn k) (ops : Fin p → UnaryBoolOp) : BoolFn (k + t) :=
  fun xy => F fun i => if hi : i.val < p then (ops ⟨i.val, hi⟩).eval (G fun j => xy ⟨j.val, by omega⟩)
    else xy ⟨k + (i.val - p), by omega⟩
/-- Literal printed subadditivity (§3.3 GHKK16): only positive copies `g(x̄)` (no `¬g`, `0`, `1`). -/
structure PlainSubadditive (μ : {n : Nat} → BoolFn n → ℝ) : Prop where
  nonneg : ∀ {n : Nat} (f : BoolFn n), 0 ≤ μ f
  equiv_le : ∀ {p q : Nat} (e : Fin q ≃ Fin p) (F : BoolFn q), μ (fun x => F (x ∘ e)) ≤ μ F
  insert_pos : ∀ {p k t : Nat} (F : BoolFn (p + t)) (G : BoolFn k),
    μ (insertGadgetFn p k t F G fun _ => .var false) ≤ μ F + μ G
/-- Repaired literal-and-constant-closed subadditivity (`[GHKK16-E1]`): closed under `g`, `¬g`, `0`, `1`. -/
structure LiteralConstSubadditive (μ : {n : Nat} → BoolFn n → ℝ) : Prop where
  nonneg : ∀ {n : Nat} (f : BoolFn n), 0 ≤ μ f
  equiv_le : ∀ {p q : Nat} (e : Fin q ≃ Fin p) (F : BoolFn q), μ (fun x => F (x ∘ e)) ≤ μ F
  insert_unary : ∀ {p k t : Nat} (F : BoolFn (p + t)) (G : BoolFn k) (ops : Fin p → UnaryBoolOp),
    μ (insertGadgetFn p k t F G ops) ≤ μ F + μ G
/-- **`[GHKK16-E1]` Counterexample Measure (`μ_e1`):** equals `0` if `f(0̄) = 0`, else `1`. -/
noncomputable def muE1 {n : Nat} (f : BoolFn n) : ℝ := if f (fun _ => false) = false then 0 else 1
/-- `muE1` satisfies literal printed subadditivity (`PlainSubadditive`). -/
theorem muE1_plainSubadditive : PlainSubadditive muE1 where
  nonneg := fun f => by dsimp only [muE1]; split_ifs <;> norm_num
  equiv_le := fun e F => by dsimp only [muE1]; rfl
  insert_pos := fun {p k t} F G => by
    dsimp only [muE1, insertGadgetFn, UnaryBoolOp.eval]; by_cases hG : G (fun _ => false) = false
    · have harg : (fun i : Fin (p + t) =>
          if hi : i.val < p then (G (fun _ => false)) ^^ false else false) = fun _ => false := by
        funext i; split_ifs <;> simp [hG]
      have hval := congrArg F harg; simp only [hval]; split_ifs <;> norm_num
    · simp only [Bool.not_eq_false] at hG; simp only [hG, Bool.true_eq_false, ↓reduceIte]; split_ifs <;> norm_num
/-- Weakly `1`-stable 3-bit gadget `g(x₀, x₁, x₂) = MAJ_3(¬x₀, x₁, x₂)` for `[GHKK16-E1]`. -/
def gE1 : BoolFn 3 := fun x => let a := !(x 0); let b := x 1; let c := x 2; (a && b) || (a && c) || (b && c)
/-- `gE1` is weakly `1`-stable. -/
theorem gE1_weakly1Stable : WeaklyMStable 1 gE1 := by
  intro Y hY; have hk : ∀ b : Bool, ∃ τ : {j : Fin 3 // j ∉ Y} → Bool,
      ∀ y : {j : Fin 3 // j ∈ Y} → Bool, gE1 (patchSubset Y τ y) = b := fun b => by
    by_cases h0 : (0 : Fin 3) ∈ Y
    · have h1 : (1 : Fin 3) ∉ Y := fun h => by cases Finset.card_le_one.mp hY _ h0 _ h
      have h2 : (2 : Fin 3) ∉ Y := fun h => by cases Finset.card_le_one.mp hY _ h0 _ h
      refine ⟨fun _ => b, fun y => ?_⟩
      dsimp only [gE1, patchSubset]; simp only [h0, h1, h2, ↓reduceDIte]; cases y ⟨0, h0⟩ <;> cases b <;> rfl
    · refine ⟨fun j => if j.val = 0 then !b else b, fun y => ?_⟩
      dsimp only [gE1, patchSubset]; simp only [h0, ↓reduceDIte]; by_cases h1 : (1 : Fin 3) ∈ Y
      · have h2 : (2 : Fin 3) ∉ Y := fun h => by cases Finset.card_le_one.mp hY _ h1 _ h
        simp only [h1, h2, ↓reduceDIte]; cases y ⟨1, h1⟩ <;> cases b <;> rfl
      · by_cases h2 : (2 : Fin 3) ∈ Y
        · simp only [h1, h2, ↓reduceDIte]; cases y ⟨2, h2⟩ <;> cases b <;> rfl
        · simp only [h1, h2, ↓reduceDIte]; cases b <;> rfl
  obtain ⟨τ₀, hτ₀⟩ := hk false; obtain ⟨τ₁, hτ₁⟩ := hk true; exact ⟨τ₀, τ₁, hτ₀, hτ₁⟩
/-- **`[GHKK16-E1]` Refutation of Printed `Theorem 1` under `PlainSubadditive`:**
`muE1` is `PlainSubadditive` & `gE1` is weakly `1`-stable (`muE1 gE1 = 0`), yet `(¬id)⋄gE1` drops by `1 > 0`. -/
theorem ghkk16_e1_counterexample :
    PlainSubadditive muE1 ∧ WeaklyMStable 1 gE1 ∧ ∃ (f : BoolFn 1) (ρ : Subst 3), ρ.R.card = 1 ∧
      let h := gadgetComp f gE1; (1 : ℝ) * muE1 gE1 < muE1 h - muE1 (restrictFn h ρ) := by
  let R₀ : Finset (Fin (1 * 3)) := {1}
  refine ⟨muE1_plainSubadditive, gE1_weakly1Stable, fun z => !(z 0), ⟨R₀, fun _ _ => true⟩,
    Finset.card_singleton _, ?_⟩
  have hg0 : gE1 (fun _ => false) = false := by decide
  have hh0 : gadgetComp (fun z : Fin 1 → Bool => !(z 0)) gE1 (fun _ => false) = true := by
    dsimp only [gadgetComp]
    rw [show (fun j : Fin 3 => (fun _ : Fin (1 * 3) => false) (finProdFinEquiv (0, j))) =
      fun _ => false from rfl, hg0]; rfl
  have hm0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 3)) ∉ R₀ := by decide
  have hm1 : finProdFinEquiv ((0 : Fin 1), (1 : Fin 3)) ∈ R₀ := by decide
  have hm2 : finProdFinEquiv ((0 : Fin 1), (2 : Fin 3)) ∉ R₀ := by decide
  have hk : (fun j : Fin 3 => evalSubst ⟨R₀, fun _ _ => true⟩
      (fun u => (fun _ : Fin (1 * 3 - R₀.card) => false) (survEquiv R₀ u))
      (finProdFinEquiv ((0 : Fin 1), j))) = fun j : Fin 3 => decide (j = 1) := by
    funext j; rcases j with ⟨j, hj⟩; dsimp only [evalSubst]
    match j with
    | 0 => split_ifs with h <;> [exact absurd h hm0; rfl]
    | 1 => split_ifs with h <;> [rfl; exact absurd hm1 h]
    | 2 => split_ifs with h <;> [exact absurd h hm2; rfl]
  have hres0 : restrictFn (gadgetComp (fun z : Fin 1 → Bool => !(z 0)) gE1)
      ⟨R₀, fun _ _ => true⟩ (fun _ => false) = false := by dsimp [restrictFn, gadgetComp]; rw [hk]; decide
  simp only [muE1, hg0, hh0, hres0, ↓reduceIte, Bool.true_eq_false]; norm_num
/-- Real-valued gate complexity `gates(f) : ℝ`. -/
noncomputable def minB2GatesReal {n : Nat} (f : BoolFn n) : ℝ := (minB2Gates f : ℝ)
private theorem minB2Gates_equiv_le {p q : Nat} (e : Fin q ≃ Fin p) (F : BoolFn q) :
    minB2Gates (fun x => F (x ∘ e)) ≤ minB2Gates F := by
  obtain ⟨C, hC, hCsz⟩ := minB2Gates_spec F; rw [← hCsz]
  exact minB2Gates_le_of_rewire _ hC (fun x => x ∘ e) (fun _ => rfl)
    (List.ofFn fun i : Fin q => .wire (e i).val false) List.length_ofFn (fun o ho => by
      rcases List.mem_ofFn.mp ho with ⟨i, rfl⟩; simp only [B2Out.valid, decide_eq_true_eq]; exact (e i).isLt)
    fun x i => by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt), Option.getD_some]; simp [B2Out.eval]
private theorem minB2Gates_insert_le {p k t : Nat} (F : BoolFn (p + t)) (G : BoolFn k)
    (ops : Fin p → UnaryBoolOp) : minB2Gates (insertGadgetFn p k t F G ops) ≤ minB2Gates F + minB2Gates G := by
  obtain ⟨CF, hCF, hCFsz⟩ := minB2Gates_spec F; obtain ⟨CG, hCG, hCGsz⟩ := minB2Gates_spec G
  let wiresG : List B2Out := List.ofFn fun j : Fin k => .wire j.val false
  have hwg_len : wiresG.length = k := List.length_ofFn
  have hwg_val : ∀ o ∈ wiresG, o.valid (k + t) = true := fun o ho => by
    rcases List.mem_ofFn.mp ho with ⟨j, rfl⟩; simp only [B2Out.valid, decide_eq_true_eq]; omega
  set rG := inlineB2Circuit (k + t) CG wiresG
  have hrG_v := inlineB2Circuit_valid hCG.1 (by rw [hCG.2.1, hwg_len]) hwg_val
  let wiresF : List B2Out := List.ofFn fun i : Fin (p + t) =>
    if hi : i.val < p then (ops ⟨i.val, hi⟩).toB2Out rG.2 else .wire (k + (i.val - p)) false
  have hwf_len : wiresF.length = p + t := List.length_ofFn
  have hwf_val : ∀ o ∈ wiresF, o.valid (k + t + rG.1.length) = true := fun o ho => by
    rcases List.mem_ofFn.mp ho with ⟨i, rfl⟩
    split_ifs; exact (UnaryBoolOp.toB2Out_spec _ _ []).2 _ hrG_v.2; simp only [B2Out.valid, decide_eq_true_eq]; omega
  set rF := inlineB2Circuit (k + t + rG.1.length) CF wiresF
  have hrF_v := inlineB2Circuit_valid hCF.1 (by rw [hCF.2.1, hwf_len]) hwf_val
  let C' : B2Circuit := ⟨k + t, rG.1 ++ rF.1, rF.2⟩; have hC'ev : ComputesB2Vec C' (insertGadgetFn p k t F G ops) := by
    refine ⟨B2Circuit.wellFormed_of_forall (by dsimp [C']; rw [List.length_append, ← Nat.add_assoc]; exact hrF_v.2)
      (gatesValid_append hrG_v.1 hrF_v.1), rfl, fun xy => ?_⟩
    dsimp only [C', B2Circuit.eval, insertGadgetFn]; rw [padInput_eq_self (wordOfVec_length xy), evalB2Gates_append]
    set vG := evalB2Gates rG.1 (wordOfVec xy)
    have hvG : vG.length = k + t + rG.1.length := by dsimp [vG]; rw [evalB2Gates_length, wordOfVec_length]
    have hrG_ev : rG.2.eval vG = G fun j => xy ⟨j.val, by omega⟩ := by
      have hev := inlineB2Circuit_eval_vec hCG hwg_len (fun o ho => by rw [wordOfVec_length]; exact hwg_val o ho)
        (vals := wordOfVec xy) (x := fun j => xy ⟨j.val, by omega⟩) fun j => by
          rw [List.getElem?_eq_getElem (by rw [hwg_len]; exact j.isLt), Option.getD_some, List.getElem_ofFn]
          exact (congrArg (· ^^ false) (lookup_wordOfVec xy ⟨j.val, by omega⟩)).trans (Bool.xor_false _)
      rwa [wordOfVec_length] at hev
    have hevF := inlineB2Circuit_eval_vec hCF hwf_len (fun o ho => hvG.symm ▸ hwf_val o ho) (vals := vG)
      (x := fun i : Fin (p + t) => if hi : i.val < p then (ops ⟨i.val, hi⟩).eval (G fun j => xy ⟨j.val, by omega⟩)
        else xy ⟨k + (i.val - p), by omega⟩) fun i => by
          rw [List.getElem?_eq_getElem (by rw [hwf_len]; exact i.isLt), Option.getD_some, List.getElem_ofFn]
          dsimp only; split_ifs with hip
          · rw [(UnaryBoolOp.toB2Out_spec _ _ _).1, hrG_ev]
          · rw [B2Out.eval, show vG = evalB2Gates rG.1 (wordOfVec xy) from rfl,
              evalB2Gates_prefix rG.1 (wordOfVec xy) (by rw [wordOfVec_length]; omega)]
            exact (congrArg (· ^^ false) (lookup_wordOfVec xy ⟨k + (i.val - p), by omega⟩)).trans (Bool.xor_false _)
    rwa [hvG] at hevF
  have h1 : rG.1.length ≤ minB2Gates G := by rw [← hCGsz]; exact inlineB2Circuit_size_le (k + t) CG wiresG
  have h2 : rF.1.length ≤ minB2Gates F := by rw [← hCFsz]; exact inlineB2Circuit_size_le _ CF wiresF
  exact le_trans (minB2Gates_le_size hC'ev) (by dsimp [C', B2Circuit.size]; rw [List.length_append]; omega)
/-- `minB2GatesReal` satisfies `LiteralConstSubadditive`. -/
theorem minB2GatesReal_literalConstSubadditive : LiteralConstSubadditive minB2GatesReal where
  nonneg := fun f => by dsimp [minB2GatesReal]; positivity
  equiv_le := fun e F => by dsimp [minB2GatesReal]; exact_mod_cast minB2Gates_equiv_le e F
  insert_unary := fun F G ops => by dsimp [minB2GatesReal]; exact_mod_cast minB2Gates_insert_le F G ops
private theorem essentialCount_equiv_le {p q : Nat} (e : Fin q ≃ Fin p) (F : BoolFn q) :
    essentialCount (fun x => F (x ∘ e)) ≤ essentialCount F := by
  refine Finset.card_le_card_of_injOn e.symm (fun i hi => ?_) (fun _ _ _ _ h => e.symm.injective h)
  rw [Finset.mem_coe, mem_essentialVars_iff] at hi ⊢; obtain ⟨x, hx⟩ := hi; refine ⟨x ∘ e, fun h => hx ?_⟩
  have hup : ∀ b : Bool, Function.update x i b ∘ e = Function.update (x ∘ e) (e.symm i) b := fun b => by
    funext j; by_cases hj : e j = i
    · have hj' : j = e.symm i := (Equiv.eq_symm_apply e).mpr hj; subst hj'; simp [Function.update]
    · have hne : j ≠ e.symm i := fun h1 => hj (by rw [h1, Equiv.apply_symm_apply]); simp [Function.update, hj, hne]
  change F (Function.update x i false ∘ e) = F (Function.update x i true ∘ e); rw [hup false, hup true]; exact h
private theorem card_le_filter_split {α : Type} [DecidableEq α] (S : Finset α) (p : α → Bool) :
    S.card ≤ (S.filter (fun x => p x = true)).card + (S.filter (fun x => p x = false)).card := by
  calc S.card = (S.filter (fun x => p x = true) ∪ S.filter (fun x => p x = false)).card := by
        congr 1; ext x; cases hx : p x <;> simp [hx]
    _ ≤ _ := Finset.card_union_le _ _
private theorem essentialCount_insert_le {p k t : Nat} (F : BoolFn (p + t)) (G : BoolFn k)
    (ops : Fin p → UnaryBoolOp) :
    essentialCount (insertGadgetFn p k t F G ops) ≤ essentialCount F + essentialCount G := by
  let H := insertGadgetFn p k t F G ops
  let leftS := (essentialVars H).filter fun idx : Fin (k + t) => decide (idx.val < k) = true
  let rightS := (essentialVars H).filter fun idx : Fin (k + t) => decide (idx.val < k) = false
  have hleft : leftS.card ≤ essentialCount G := by
    by_cases hne : leftS.Nonempty
    · obtain ⟨idx₀, hidx₀⟩ := hne; have hk0 : idx₀.val < k := of_decide_eq_true (Finset.mem_filter.mp hidx₀).2
      let mapL : Fin (k + t) → Fin k := fun idx => if h : idx.val < k then ⟨idx.val, h⟩ else ⟨idx₀.val, hk0⟩
      refine Finset.card_le_card_of_injOn mapL (fun idx hidx => ?_) fun a ha b hb hab => ?_
      · simp only [leftS, Finset.mem_coe, Finset.mem_filter, mem_essentialVars_iff, decide_eq_true_eq] at hidx ⊢
        rcases hidx with ⟨⟨xy, hne_x⟩, hlt⟩; simp only [mapL, hlt, ↓reduceDIte]
        refine ⟨fun j => xy ⟨j.val, by omega⟩, fun heq => hne_x ?_⟩; dsimp only [H, insertGadgetFn]
        have harg : ∀ b : Bool, (fun j : Fin k => Function.update xy idx b ⟨j.val, by omega⟩) =
            Function.update (fun j : Fin k => xy ⟨j.val, by omega⟩) ⟨idx.val, hlt⟩ b := fun b => by
          funext j; by_cases hj : j.val = idx.val
          · rw [show (⟨j.val, by omega⟩ : Fin (k + t)) = idx from Fin.ext hj,
              show j = ⟨idx.val, hlt⟩ from Fin.ext hj, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne (Fin.ne_of_val_ne hj), Function.update_of_ne (Fin.ne_of_val_ne hj)]
        congr 1; funext i; split_ifs with hip
        · rw [harg false, harg true, heq]
        · have hn : (⟨k + (i.val - p), by omega⟩ : Fin (k + t)) ≠ idx := Fin.ne_of_val_ne (by dsimp; omega)
          rw [Function.update_of_ne hn, Function.update_of_ne hn]
      · have h1 : a.val < k := of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have h2 : b.val < k := of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp [mapL] at hab; simp only [h1, h2, ↓reduceDIte] at hab; exact Fin.ext (Fin.mk.inj hab)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hright : rightS.card ≤ essentialCount F := by
    by_cases hne : rightS.Nonempty
    · obtain ⟨idx₀, hidx₀⟩ := hne
      have ht0 : k ≤ idx₀.val := by have := (Finset.mem_filter.mp hidx₀).2; simp at this; omega
      have htpos : p + (idx₀.val - k) < p + t := by have := idx₀.isLt; omega
      let mapR : Fin (k + t) → Fin (p + t) := fun idx =>
        if h : k ≤ idx.val then ⟨p + (idx.val - k), by have := idx.isLt; omega⟩ else ⟨p + (idx₀.val - k), htpos⟩
      refine Finset.card_le_card_of_injOn mapR (fun idx hidx => ?_) fun a ha b hb hab => ?_
      · simp only [rightS, Finset.mem_coe, Finset.mem_filter, mem_essentialVars_iff, decide_eq_false_iff_not] at hidx ⊢
        rcases hidx with ⟨⟨xy, hne_x⟩, hnlt⟩; have hge : k ≤ idx.val := Nat.le_of_not_lt hnlt; have hilt := idx.isLt
        simp only [mapR, hge, ↓reduceDIte]; let baseF : Fin (p + t) → Bool := fun i => if hi : i.val < p then
          (ops ⟨i.val, hi⟩).eval (G fun j => xy ⟨j.val, by omega⟩) else xy ⟨k + (i.val - p), by omega⟩
        refine ⟨baseF, fun heq => hne_x ?_⟩; dsimp only [H, insertGadgetFn]
        have hrew : ∀ b : Bool, (fun i : Fin (p + t) =>
              if hi : i.val < p then (ops ⟨i.val, hi⟩).eval (G fun j => Function.update xy idx b ⟨j.val, by omega⟩)
              else Function.update xy idx b ⟨k + (i.val - p), by omega⟩) =
            Function.update baseF ⟨p + (idx.val - k), by omega⟩ b := fun b => by
          funext i; have hii := i.isLt; by_cases hip : i.val < p
          · have hne_i : i ≠ ⟨p + (idx.val - k), by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
            simp only [hip, ↓reduceDIte, Function.update_of_ne hne_i, baseF]; congr 2; funext j
            have hjne : (⟨j.val, by omega⟩ : Fin (k + t)) ≠ idx :=
              Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le j.isLt hge))
            exact Function.update_of_ne hjne _ _
          · simp only [hip, ↓reduceDIte, baseF]; by_cases hi_eq : i.val = p + (idx.val - k)
            · rw [show (⟨k + (i.val - p), by omega⟩ : Fin (k + t)) = idx from Fin.ext (by dsimp only; omega),
                show i = ⟨p + (idx.val - k), by omega⟩ from Fin.ext hi_eq, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only; omega)),
                Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))]; simp only [hip, ↓reduceDIte]
        rw [hrew false, hrew true, heq]
      · have h1 : k ≤ a.val := Nat.le_of_not_lt (by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2)
        have h2 : k ≤ b.val := Nat.le_of_not_lt (by simpa using (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2)
        dsimp [mapR] at hab; simp only [h1, h2, ↓reduceDIte] at hab
        have hv : p + (a.val - k) = p + (b.val - k) := Fin.mk.inj hab; exact Fin.ext (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hsplit : essentialCount H ≤ leftS.card + rightS.card := card_le_filter_split _ _
  exact le_trans hsplit (by omega)
/-- `fnMuAlpha α` satisfies `LiteralConstSubadditive` for every `α ≥ 0`. -/
theorem fnMuAlpha_literalConstSubadditive {α : ℝ} (hα : 0 ≤ α) : LiteralConstSubadditive (fnMuAlpha α) where
  nonneg := fun f => by dsimp [fnMuAlpha]; positivity
  equiv_le := fun e F => by
    dsimp [fnMuAlpha]
    have h1 : (minB2Gates (fun x => F (x ∘ e)) : ℝ) ≤ minB2Gates F := by exact_mod_cast minB2Gates_equiv_le e F
    have h2 : (essentialCount (fun x => F (x ∘ e)) : ℝ) ≤ essentialCount F := by
      exact_mod_cast essentialCount_equiv_le e F
    nlinarith
  insert_unary := fun F G ops => by
    dsimp [fnMuAlpha]
    have h1 : (minB2Gates (insertGadgetFn _ _ _ F G ops) : ℝ) ≤ (minB2Gates F : ℝ) + minB2Gates G := by
      exact_mod_cast minB2Gates_insert_le F G ops
    have h2 : (essentialCount (insertGadgetFn _ _ _ F G ops) : ℝ) ≤ (essentialCount F : ℝ) + essentialCount G := by
      exact_mod_cast essentialCount_insert_le F G ops
    nlinarith
section Theorem1Helpers
open Classical
private noncomputable def muOn (μ : {d : Nat} → BoolFn d → ℝ) {α : Type} [Fintype α] (F : (α → Bool) → Bool) : ℝ :=
  μ (fun y : Fin (Fintype.card α) → Bool => F (fun u => y (Fintype.equivFin α u)))
private noncomputable abbrev expSub {n k : Nat} (ρ : Subst (n * k)) (done : Finset (Fin n)) :=
  { idx : Fin (n * k) // idx ∉ ρ.R ∨ (finProdFinEquiv.symm idx).1 ∈ done }
private def blockR {n k : Nat} (ρ : Subst (n * k)) (i : Fin n) : Finset (Fin k) :=
  Finset.univ.filter fun j : Fin k => finProdFinEquiv (i, j) ∈ ρ.R
private theorem blockR_card_le {n k m : Nat} (ρ : Subst (n * k)) (hR : ρ.R.card ≤ m) (i : Fin n) :
    (blockR ρ i).card ≤ m :=
  le_trans (Finset.card_le_card_of_injOn (fun j => finProdFinEquiv (i, j))
    (fun _ hj => (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h))) hR
private noncomputable def expWireVal {n k : Nat} (g : BoolFn k) (ρ : Subst (n * k))
    (τPair : ∀ i : Fin n, ({j : Fin k // j ∉ blockR ρ i} → Bool) × ({j : Fin k // j ∉ blockR ρ i} → Bool))
    (done : Finset (Fin n)) (s : expSub ρ done → Bool) (u : {idx : Fin (n * k) // idx ∉ ρ.R}) : Bool :=
  if hi : (finProdFinEquiv.symm u.val).1 ∈ done then
    let gi := g fun j => s ⟨finProdFinEquiv ((finProdFinEquiv.symm u.val).1, j),
      Or.inr (by rw [Equiv.symm_apply_apply]; exact hi)⟩
    let hnot : (finProdFinEquiv.symm u.val).2 ∉ blockR ρ (finProdFinEquiv.symm u.val).1 := fun hm =>
      u.property ((Equiv.apply_symm_apply finProdFinEquiv u.val) ▸ (Finset.mem_filter.mp hm).2)
    (if gi then (τPair (finProdFinEquiv.symm u.val).1).2 else (τPair (finProdFinEquiv.symm u.val).1).1)
      ⟨(finProdFinEquiv.symm u.val).2, hnot⟩
  else s ⟨u.val, Or.inl u.property⟩
private noncomputable def expHEval {n k : Nat} (f : BoolFn n) (g : BoolFn k) (ρ : Subst (n * k))
    (τPair : ∀ i : Fin n, ({j : Fin k // j ∉ blockR ρ i} → Bool) × ({j : Fin k // j ∉ blockR ρ i} → Bool))
    (done : Finset (Fin n)) (s : expSub ρ done → Bool) : Bool :=
  f fun i =>
    if hi : i ∈ done then g fun j => s ⟨finProdFinEquiv (i, j), Or.inr (by rw [Equiv.symm_apply_apply]; exact hi)⟩
    else g fun j => evalSubst ρ (expWireVal g ρ τPair done s) (finProdFinEquiv (i, j))
private def liftExpSub {n k : Nat} {ρ : Subst (n * k)} {done : Finset (Fin n)} (i₀ : Fin n)
    (u : expSub ρ done) : expSub ρ (insert i₀ done) :=
  ⟨u.val, u.property.elim Or.inl fun h => Or.inr (Finset.mem_insert_of_mem h)⟩
private theorem theorem1_insert_step {μ : {d : Nat} → BoolFn d → ℝ}
    (hμ : LiteralConstSubadditive μ) {n k : Nat} (f : BoolFn n) (g : BoolFn k) (ρ : Subst (n * k))
    (τPair : ∀ i : Fin n, ({j : Fin k // j ∉ blockR ρ i} → Bool) × ({j : Fin k // j ∉ blockR ρ i} → Bool))
    (hτ : ∀ i b y, g (patchSubset (blockR ρ i) (if b then (τPair i).2 else (τPair i).1) y) = b)
    (done : Finset (Fin n)) (i₀ : Fin n) (hi₀_not : i₀ ∉ done) :
    muOn μ (expHEval f g ρ τPair (insert i₀ done)) ≤ muOn μ (expHEval f g ρ τPair done) + μ g := by
  set done' := insert i₀ done; let Tail := { u : expSub ρ done // (finProdFinEquiv.symm u.val).1 ≠ i₀ }
  let t := Fintype.card Tail; let p := k - (blockR ρ i₀).card; let ops : Fin p → UnaryBoolOp := fun u =>
    let j := (survEquiv (blockR ρ i₀)).symm u; let b0 := (τPair i₀).1 j; let b1 := (τPair i₀).2 j
    if b0 = b1 then .const b0 else if b0 = false then .var false else .var true
  have hops_ev : ∀ (u : Fin p) (b : Bool), (ops u).eval b =
      (if b then (τPair i₀).2 else (τPair i₀).1) ((survEquiv (blockR ρ i₀)).symm u) := fun u b => by
    dsimp only [ops]; cases b <;> cases h0 : (τPair i₀).1 ((survEquiv (blockR ρ i₀)).symm u) <;>
      cases h1 : (τPair i₀).2 ((survEquiv (blockR ρ i₀)).symm u) <;> simp [UnaryBoolOp.eval, h0, h1]
  let eSub : expSub ρ done ≃ {j : Fin k // j ∉ blockR ρ i₀} ⊕ Tail :=
    { toFun := fun u => if hb : (finProdFinEquiv.symm u.val).1 = i₀ then Sum.inl ⟨(finProdFinEquiv.symm u.val).2,
        fun hj => by
          have hm := (Finset.mem_filter.mp hj).2
          rw [show finProdFinEquiv (i₀, (finProdFinEquiv.symm u.val).2) = u.val from by
            rw [← hb]; exact Equiv.apply_symm_apply _ _] at hm
          exact u.property.elim (fun hn => hn hm) fun hd => hi₀_not (hb ▸ hd)⟩ else Sum.inr ⟨u, hb⟩
      invFun := fun
        | Sum.inl j => ⟨finProdFinEquiv (i₀, j.val), Or.inl fun hm =>
            j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
        | Sum.inr u => u.val
      left_inv := fun u => by
        dsimp only; split_ifs with hb
        · exact Subtype.ext (by dsimp only; rw [← hb]; exact Equiv.apply_symm_apply _ _)
        · rfl
      right_inv := fun
        | Sum.inl j => by
            have hb : (finProdFinEquiv.symm (finProdFinEquiv (i₀, j.val))).1 = i₀ := by simp
            dsimp only; simp only [hb, ↓reduceDIte, Sum.inl.injEq]; exact Subtype.ext (by simp)
        | Sum.inr u => by dsimp only; split_ifs with h; exact False.elim (u.property h); rfl }
  let eDone : expSub ρ done ≃ Fin (p + t) :=
    eSub.trans ((Equiv.sumCongr (survEquiv (blockR ρ i₀)) (Fintype.equivFin Tail)).trans finSumFinEquiv)
  let eSub' : expSub ρ done' ≃ Fin k ⊕ Tail :=
    { toFun := fun u => if hb : (finProdFinEquiv.symm u.val).1 = i₀ then Sum.inl (finProdFinEquiv.symm u.val).2
        else Sum.inr ⟨⟨u.val, u.property.elim Or.inl fun h2 =>
          (Finset.mem_insert.mp h2).elim (fun h => False.elim (hb h)) Or.inr⟩, hb⟩
      invFun := fun
        | Sum.inl j => ⟨finProdFinEquiv (i₀, j), Or.inr
            (by rw [Equiv.symm_apply_apply]; exact Finset.mem_insert_self _ _)⟩
        | Sum.inr u => liftExpSub i₀ u.val
      left_inv := fun u => by
        dsimp only; split_ifs with hb
        · exact Subtype.ext (by dsimp only; rw [← hb]; exact Equiv.apply_symm_apply _ _)
        · rfl
      right_inv := fun
        | Sum.inl j => by
            have hb : (finProdFinEquiv.symm (finProdFinEquiv (i₀, j))).1 = i₀ := by simp
            dsimp only; simp only [hb, ↓reduceDIte, Sum.inl.injEq]; simp
        | Sum.inr u => by
            dsimp only [liftExpSub]; simp only [u.property, ↓reduceDIte, Sum.inr.injEq]
            exact Subtype.ext (Subtype.ext rfl) }
  let eDone' : Fin (k + t) ≃ expSub ρ done' :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin k)) (Fintype.equivFin Tail).symm).trans eSub'.symm)
  let Ffn : BoolFn (p + t) := fun z => expHEval f g ρ τPair done (fun u => z (eDone u))
  have hF : μ Ffn ≤ muOn μ (expHEval f g ρ τPair done) := by
    let eFin := (Fintype.equivFin (expSub ρ done)).symm.trans eDone
    let baseFn : BoolFn (Fintype.card (expSub ρ done)) :=
      fun z => expHEval f g ρ τPair done (fun u => z (Fintype.equivFin (expSub ρ done) u))
    have heq : Ffn = fun y => baseFn (y ∘ eFin) := by funext y; dsimp [Ffn, baseFn]; congr 1; funext u; simp [eFin]
    dsimp [muOn]; rw [heq]; exact hμ.equiv_le eFin baseFn
  have hIns := hμ.insert_unary Ffn g ops; have hEq : ∀ s' : expSub ρ done' → Bool,
      expHEval f g ρ τPair done' s' = insertGadgetFn p k t Ffn g ops (s' ∘ eDone') := fun s' => by
    set G_val : Bool := g fun j =>
      s' ⟨finProdFinEquiv (i₀, j), Or.inr (by rw [Equiv.symm_apply_apply]; exact Finset.mem_insert_self _ _)⟩
    have hxy_k : ∀ j : Fin k, (s' ∘ eDone') ⟨j.val, by omega⟩ =
        s' ⟨finProdFinEquiv (i₀, j), Or.inr
          (by rw [Equiv.symm_apply_apply]; exact Finset.mem_insert_self _ _)⟩ := fun j => by
      have hf : (⟨j.val, by omega⟩ : Fin (k + t)) = finSumFinEquiv (Sum.inl j) := Fin.ext (by simp [finSumFinEquiv])
      simp only [Function.comp_apply, eDone', hf, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]; rfl
    have hG : (g fun j => (s' ∘ eDone') ⟨j.val, by omega⟩) = G_val := by congr 1; funext j; exact hxy_k j
    let s : expSub ρ done → Bool := fun u => if hi : (eDone u).val < p then (ops ⟨(eDone u).val, hi⟩).eval G_val
      else (s' ∘ eDone') ⟨k + ((eDone u).val - p), by omega⟩
    have hs_i0 : ∀ (u : expSub ρ done) (hb : (finProdFinEquiv.symm u.val).1 = i₀)
        (hnot : (finProdFinEquiv.symm u.val).2 ∉ blockR ρ i₀), s u =
          (if G_val then (τPair i₀).2 else (τPair i₀).1) ⟨(finProdFinEquiv.symm u.val).2, hnot⟩ := fun u hb hnot => by
      have hsul : eDone u = finSumFinEquiv (Sum.inl (survEquiv (blockR ρ i₀)
          ⟨(finProdFinEquiv.symm u.val).2, hnot⟩)) := by
        simp only [eDone, Equiv.trans_apply, eSub, Equiv.coe_fn_mk, hb, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl]
      have hlt : (eDone u).val < p := by rw [hsul]; exact (survEquiv (blockR ρ i₀) _).isLt
      have hid : (⟨(eDone u).val, hlt⟩ : Fin p) = survEquiv (blockR ρ i₀) ⟨(finProdFinEquiv.symm u.val).2, hnot⟩ :=
        Fin.ext (by dsimp only; rw [hsul]; simp [finSumFinEquiv])
      dsimp only [s]; simp only [hlt, ↓reduceDIte, hid, hops_ev, Equiv.symm_apply_apply]
    have hs_other : ∀ (u : expSub ρ done) (hb : (finProdFinEquiv.symm u.val).1 ≠ i₀),
        s u = s' (liftExpSub i₀ u) := fun u hb => by
      have hsur : eDone u = finSumFinEquiv (Sum.inr (Fintype.equivFin Tail ⟨u, hb⟩)) := by
        simp only [eDone, Equiv.trans_apply, eSub, Equiv.coe_fn_mk, hb, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr]
      have hval : (eDone u).val = p + (Fintype.equivFin Tail ⟨u, hb⟩).val := by rw [hsur]; simp [finSumFinEquiv]
      have hnlt : ¬ (eDone u).val < p := by omega
      have hfin : (⟨k + ((eDone u).val - p), by omega⟩ : Fin (k + t)) =
          finSumFinEquiv (Sum.inr (Fintype.equivFin Tail ⟨u, hb⟩)) := Fin.ext (by simp [finSumFinEquiv, hval])
      dsimp only [s]; simp only [hnlt, ↓reduceDIte, Function.comp_apply, eDone', hfin,
        Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]; rfl
    have hgi0_congr : ∀ {i : Fin n}, i = i₀ → ∀ (h2 : i ∈ done'), (g fun j => s' ⟨finProdFinEquiv (i, j),
        Or.inr (by rw [Equiv.symm_apply_apply]; exact h2)⟩) = G_val := by
      rintro _ rfl _; rfl
    have hc_congr : ∀ {i : Fin n}, i = i₀ → ∀ (b1 : {j : Fin k // j ∉ blockR ρ i})
        (b2 : {j : Fin k // j ∉ blockR ρ i₀}), b1.val = b2.val →
        (if G_val then (τPair i).2 else (τPair i).1) b1 = (if G_val then (τPair i₀).2 else (τPair i₀).1) b2 := by
      rintro _ rfl b1 b2 hbv; exact congrArg _ (Subtype.ext hbv)
    have hwire : expWireVal g ρ τPair done' s' = expWireVal g ρ τPair done s := by
      funext u; dsimp only [expWireVal]; by_cases hi : (finProdFinEquiv.symm u.val).1 ∈ done
      · have hi' : (finProdFinEquiv.symm u.val).1 ∈ done' := Finset.mem_insert_of_mem hi
        have hne : (finProdFinEquiv.symm u.val).1 ≠ i₀ := fun h => hi₀_not (h ▸ hi); simp only [hi', hi, ↓reduceDIte]
        have hgi : (g fun j => s' ⟨finProdFinEquiv ((finProdFinEquiv.symm u.val).1, j), Or.inr (by
              rw [Equiv.symm_apply_apply]; exact hi')⟩) = (g fun j => s ⟨finProdFinEquiv
              ((finProdFinEquiv.symm u.val).1, j), Or.inr (by rw [Equiv.symm_apply_apply]; exact hi)⟩) := by
          congr 1; funext j; exact (hs_other ⟨finProdFinEquiv (_, j), Or.inr (by rw [Equiv.symm_apply_apply]; exact hi)⟩
            (by rw [Equiv.symm_apply_apply]; exact hne)).symm
        rw [hgi]
      · by_cases heqi : (finProdFinEquiv.symm u.val).1 = i₀
        · have hi' : (finProdFinEquiv.symm u.val).1 ∈ done' := heqi ▸ Finset.mem_insert_self _ _
          simp only [hi', hi, ↓reduceDIte]
          have hnot : (finProdFinEquiv.symm u.val).2 ∉ blockR ρ i₀ := fun hm => u.property
            (Equiv.apply_symm_apply finProdFinEquiv u.val ▸ (by rw [← heqi] at hm; exact (Finset.mem_filter.mp hm).2))
          rw [hgi0_congr heqi hi', hs_i0 ⟨u.val, Or.inl u.property⟩ heqi hnot]; exact hc_congr heqi _ _ rfl
        · have hi' : (finProdFinEquiv.symm u.val).1 ∉ done' := fun hm => (Finset.mem_insert.mp hm).elim heqi hi
          simp only [hi', hi, ↓reduceDIte]; exact (hs_other ⟨u.val, Or.inl u.property⟩ heqi).symm
    dsimp only [insertGadgetFn, Ffn]; simp only [hG]; change expHEval f g ρ τPair done' s' = expHEval f g ρ τPair done s
    dsimp only [expHEval]; congr 1; funext i; by_cases hi : i ∈ done
    · have hi' : i ∈ done' := Finset.mem_insert_of_mem hi; have hne : i ≠ i₀ := fun h => hi₀_not (h ▸ hi)
      simp only [hi', hi, ↓reduceDIte]; congr 1; funext j
      exact (hs_other ⟨finProdFinEquiv (i, j), Or.inr (by rw [Equiv.symm_apply_apply]; exact hi)⟩
        (by rw [Equiv.symm_apply_apply]; exact hne)).symm
    · by_cases heqi : i = i₀
      · subst heqi; have hi' : i ∈ done' := Finset.mem_insert_self i done; simp only [hi', hi, ↓reduceDIte]
        have harg : (fun j : Fin k => evalSubst ρ (expWireVal g ρ τPair done s) (finProdFinEquiv (i, j))) =
            patchSubset (blockR ρ i) (if G_val then (τPair i).2 else (τPair i).1)
              (fun j => ρ.repl (finProdFinEquiv (i, j.val)) (expWireVal g ρ τPair done s)) := by
          funext j; dsimp only [evalSubst, patchSubset]; by_cases hmemR : finProdFinEquiv (i, j) ∈ ρ.R
          · have hbR : j ∈ blockR ρ i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemR⟩
            simp only [hmemR, hbR, ↓reduceDIte]
          · have hbR : j ∉ blockR ρ i := fun hm => hmemR (Finset.mem_filter.mp hm).2
            have hbi : (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i := by rw [Equiv.symm_apply_apply]
            have hnot : (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 ∉ blockR ρ i := by
              rw [Equiv.symm_apply_apply]; exact hbR
            simp only [hmemR, hbR, ↓reduceDIte, expWireVal, hbi, hi]
            rw [hs_i0 ⟨finProdFinEquiv (i, j), Or.inl hmemR⟩ hbi hnot]
            exact congrArg (if G_val then (τPair i).2 else (τPair i).1)
              (Subtype.ext (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv (i, j))))
        rw [harg, hτ]
      · have hi' : i ∉ done' := fun hm => (Finset.mem_insert.mp hm).elim heqi hi
        simp only [hi', hi, ↓reduceDIte, hwire]
  have hRHS : muOn μ (expHEval f g ρ τPair done') ≤ μ (insertGadgetFn p k t Ffn g ops) := by
    let eFin' := eDone'.trans (Fintype.equivFin (expSub ρ done'))
    have heq' : (fun y => expHEval f g ρ τPair done' (fun u => y (Fintype.equivFin (expSub ρ done') u))) =
        fun y => insertGadgetFn p k t Ffn g ops (y ∘ eFin') := by funext y; rw [hEq]; rfl
    dsimp only [muOn]; rw [heq']; exact hμ.equiv_le eFin' (insertGadgetFn p k t Ffn g ops)
  linarith
end Theorem1Helpers
/-- **Theorem 1 (GHKK16, Repaired via `LiteralConstSubadditive` `[GHKK16-E1]`/`[GHKK16-E2]`):**
∀ `LiteralConstSubadditive μ`, `f`, weakly `m`-stable `g`, & cross-block `ρ` (`|R| ≤ m`),
`μ(f ⋄ g) - μ((f ⋄ g)|_ρ) ≤ m · μ g`. -/
theorem ghkk16_theorem1_repaired {μ : {d : Nat} → BoolFn d → ℝ}
    (hμ : LiteralConstSubadditive μ) {n k m : Nat} (f : BoolFn n) {g : BoolFn k} (hg : WeaklyMStable m g)
    (ρ : Subst (n * k)) (hR : ρ.R.card ≤ m) :
    μ (gadgetComp f g) - μ (restrictFn (gadgetComp f g) ρ) ≤ (m : ℝ) * μ g := by
  classical
  let affected : Finset (Fin n) := Finset.univ.filter fun i => ∃ j : Fin k, finProdFinEquiv (i, j) ∈ ρ.R
  have haff_card : affected.card ≤ ρ.R.card := by
    by_cases hne : affected.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne; obtain ⟨j₀, _⟩ := (Finset.mem_filter.mp ha₀).2
      refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ affected then
        finProdFinEquiv (i, Classical.choose (Finset.mem_filter.mp h).2) else finProdFinEquiv (a₀, j₀))
        (fun i hi => by
          simp only [Finset.mem_coe] at hi ⊢; simp only [hi, ↓reduceDIte]
          exact Classical.choose_spec (Finset.mem_filter.mp hi).2)
        (fun a ha b hb hab => by
          simp only [Finset.mem_coe] at ha hb; simp only [ha, hb, ↓reduceDIte] at hab
          exact congrArg Prod.fst (finProdFinEquiv.injective hab))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  let τPair : ∀ i : Fin n, ({j : Fin k // j ∉ blockR ρ i} → Bool) × ({j : Fin k // j ∉ blockR ρ i} → Bool) := fun i =>
    let h := hg (blockR ρ i) (blockR_card_le ρ hR i); (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hτ : ∀ i b y, g (patchSubset (blockR ρ i) (if b then (τPair i).2 else (τPair i).1) y) = b := fun i b y => by
    have hsp := Classical.choose_spec (Classical.choose_spec (hg (blockR ρ i) (blockR_card_le ρ hR i)))
    cases b <;> [exact hsp.1 y; exact hsp.2 y]
  have hbase : muOn μ (expHEval f g ρ τPair ∅) ≤ μ (restrictFn (gadgetComp f g) ρ) := by
    let e0 := (survEquiv ρ.R).symm.trans <| (Equiv.subtypeEquivRight
      (fun idx => by simp only [Finset.notMem_empty, or_false])).trans (Fintype.equivFin (expSub ρ ∅))
    have he0 : ∀ u : {idx : Fin (n * k) // idx ∉ ρ.R},
        e0 (survEquiv ρ.R u) = Fintype.equivFin (expSub ρ ∅) ⟨u.val, Or.inl u.property⟩ := fun u => by
      dsimp [e0]; rw [Equiv.symm_apply_apply]; rfl
    have heq : (fun y => expHEval f g ρ τPair ∅ (fun u => y (Fintype.equivFin (expSub ρ ∅) u))) =
        fun x => restrictFn (gadgetComp f g) ρ (x ∘ e0) := by
      funext y; dsimp only [expHEval, restrictFn, gadgetComp, evalSubst]; congr 1; funext i
      simp only [Finset.notMem_empty, ↓reduceDIte]; congr 1; funext j; by_cases hmem : finProdFinEquiv (i, j) ∈ ρ.R
      · simp only [hmem, ↓reduceDIte]; congr 1; funext u; simp [expWireVal, he0]
      · simp only [hmem, ↓reduceDIte, expWireVal, Finset.notMem_empty, Function.comp_apply, he0]
    dsimp [muOn]; rw [heq]; exact hμ.equiv_le e0 (restrictFn (gadgetComp f g) ρ)
  have htop : μ (gadgetComp f g) ≤ muOn μ (expHEval f g ρ τPair affected) := by
    let eAll : Fin (Fintype.card (expSub ρ affected)) ≃ Fin (n * k) :=
      (Fintype.equivFin (expSub ρ affected)).symm.trans ⟨fun u => u.val, fun idx => ⟨idx, by
        by_cases hmem : idx ∈ ρ.R
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(finProdFinEquiv.symm idx).2, by rw [Equiv.apply_symm_apply]; exact hmem⟩⟩)
        · exact Or.inl hmem⟩, fun _ => rfl, fun _ => rfl⟩
    have heAll : ∀ u : expSub ρ affected, eAll (Fintype.equivFin (expSub ρ affected) u) = u.val := fun u => by
      dsimp only [eAll, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]; rfl
    let Faff : BoolFn (Fintype.card (expSub ρ affected)) :=
      fun y => expHEval f g ρ τPair affected (fun u => y (Fintype.equivFin (expSub ρ affected) u))
    have heq : gadgetComp f g = fun x => Faff (x ∘ eAll) := by
      funext x; dsimp only [gadgetComp, expHEval, Faff, Function.comp_apply]; congr 1; funext i
      by_cases hia : i ∈ affected
      · simp only [hia, ↓reduceDIte]; congr 1; funext j
        exact (congrArg x (heAll ⟨finProdFinEquiv (i, j), Or.inr (by rw [Equiv.symm_apply_apply]; exact hia)⟩)).symm
      · simp only [hia, ↓reduceDIte]; congr 1; funext j
        have hnot : finProdFinEquiv (i, j) ∉ ρ.R := fun hm => hia (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hm⟩⟩)
        simp only [evalSubst, hnot, ↓reduceDIte, expWireVal, Equiv.symm_apply_apply, hia]
        exact (congrArg x (heAll ⟨finProdFinEquiv (i, j), Or.inl hnot⟩)).symm
    dsimp only [muOn]; rw [heq]; exact hμ.equiv_le eAll Faff
  have hind : ∀ rem : Finset (Fin n), rem ⊆ affected → muOn μ (expHEval f g ρ τPair affected) ≤
      muOn μ (expHEval f g ρ τPair (affected \ rem)) + (rem.card : ℝ) * μ g := by
    intro rem hsub; induction rem using Finset.induction_on with
    | empty => rw [Finset.sdiff_empty]; simp
    | @insert a s ha ih =>
        have ha_aff := hsub (Finset.mem_insert_self a s)
        have ih' := ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
        have hst := theorem1_insert_step hμ f g ρ τPair hτ (affected \ insert a s) a (by simp [Finset.mem_sdiff])
        have hset : insert a (affected \ insert a s) = affected \ s := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]; constructor
          · rintro (rfl | ⟨hx1, hx2⟩); exact ⟨ha_aff, ha⟩; exact ⟨hx1, fun h => hx2 (Or.inr h)⟩
          · rintro ⟨hx1, hx2⟩; by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hx1, fun h => by rcases h with rfl | hxs; exact hxa rfl; exact hx2 hxs⟩
        rw [hset] at hst; rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]; linarith
  have hfull := hind affected (Finset.Subset.refl _); rw [Finset.sdiff_self] at hfull
  have hm_ge : (affected.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans haff_card hR
  have hgnn : 0 ≤ μ g := hμ.nonneg g; nlinarith
/-- Essential-variable conservation part of **Theorem 2 (`[GHKK16-E2]`)**: ∀ `m`-stable `g` (`k ≥ m+1`) &
cross-block `m`-substitution `ρ`, `inputs(f ⋄ g) ≤ inputs((f ⋄ g)|_ρ) + m`. -/
theorem ghkk16_inputs_theorem2_repaired {n k m : Nat} (hmk : m + 1 ≤ k)
    (f : BoolFn n) {g : BoolFn k} (hg : MStable m g) (ρ : Subst (n * k)) (hR : ρ.R.card ≤ m) :
    essentialCount (gadgetComp f g) ≤ essentialCount (restrictFn (gadgetComp f g) ρ) + m := by
  classical
  set h := gadgetComp f g; let inR := (essentialVars h).filter fun i => decide (i ∈ ρ.R) = true
  let outR := (essentialVars h).filter fun i => decide (i ∈ ρ.R) = false
  have hsplit : essentialCount h ≤ inR.card + outR.card := card_le_filter_split _ _; have hinR : inR.card ≤ m :=
    le_trans (Finset.card_le_card (fun i hi => of_decide_eq_true (Finset.mem_filter.mp hi).2)) hR
  suffices houtR : outR.card ≤ essentialCount (restrictFn h ρ) by omega
  by_cases hne : outR.Nonempty
  · obtain ⟨idx₀, hidx₀⟩ := hne; have hn0 : idx₀ ∉ ρ.R := of_decide_eq_false (Finset.mem_filter.mp hidx₀).2
    let d₀ : Fin (n * k - ρ.R.card) := survEquiv ρ.R ⟨idx₀, hn0⟩
    let phi : Fin (n * k) → Fin (n * k - ρ.R.card) := fun idx =>
      if hnot : idx ∉ ρ.R then survEquiv ρ.R ⟨idx, hnot⟩ else d₀
    dsimp only [essentialCount]; refine Finset.card_le_card_of_injOn phi (fun idx hidx => ?_) fun a ha b hb hab => ?_
    · simp only [outR, Finset.mem_coe, Finset.mem_filter, mem_essentialVars_iff, decide_eq_false_iff_not] at hidx ⊢
      obtain ⟨⟨x, hx⟩, hnot⟩ := hidx; set i₀ := (finProdFinEquiv.symm idx).1; set j₀ := (finProdFinEquiv.symm idx).2
      have hidx_eq : finProdFinEquiv (i₀, j₀) = idx := Equiv.apply_symm_apply _ _
      have hj₀_not : j₀ ∉ blockR ρ i₀ := fun hm => hnot (hidx_eq ▸ (Finset.mem_filter.mp hm).2)
      let z : Fin n → Bool := fun i => g fun j => x (finProdFinEquiv (i, j))
      have hfz : f (Function.update z i₀ false) ≠ f (Function.update z i₀ true) := by
        let gb (b : Bool) : Bool := g fun j => Function.update x idx b (finProdFinEquiv (i₀, j))
        have hcomp : ∀ b : Bool, gadgetComp f g (Function.update x idx b) = f (Function.update z i₀ (gb b)) :=
          fun b => by
            dsimp [gadgetComp]; congr 1; funext i; by_cases hi : i = i₀
            · subst hi; simp [Function.update, gb]
            · simp [Function.update, hi, z, show ∀ j : Fin k, finProdFinEquiv (i, j) ≠ idx from fun j hm =>
                hi (congrArg Prod.fst (finProdFinEquiv.injective (hm.trans hidx_eq.symm)))]
        change gadgetComp f g (Function.update x idx false) ≠ gadgetComp f g (Function.update x idx true) at hx
        rw [hcomp false, hcomp true] at hx; cases h0 : gb false <;> cases h1 : gb true <;> simp_all [ne_comm]
      set Y₀ := insert j₀ (blockR ρ i₀)
      obtain ⟨τ₀, neg, hτ₀⟩ := hg Y₀ j₀ (by rw [Finset.card_insert_of_notMem hj₀_not]
                                            have := blockR_card_le ρ hR i₀; omega) (Finset.mem_insert_self j₀ _)
      have hwk := mStable_implies_weaklyMStable hmk hg
      let τOther : ∀ i : Fin n, {j : Fin k // j ∉ blockR ρ i} → Bool := fun i =>
        let hw := hwk (blockR ρ i) (blockR_card_le ρ hR i)
        if z i then Classical.choose (Classical.choose_spec hw) else Classical.choose hw
      have hτOther : ∀ (i : Fin n) (y : {j : Fin k // j ∈ blockR ρ i} → Bool),
          g (patchSubset (blockR ρ i) (τOther i) y) = z i := fun i y => by
        have hsp := Classical.choose_spec (Classical.choose_spec (hwk (blockR ρ i) (blockR_card_le ρ hR i)))
        dsimp [τOther]; cases hz : z i <;> [exact hsp.1 y; exact hsp.2 y]
      have hτo_congr : ∀ {i₁ i₂ : Fin n}, i₁ = i₂ → ∀ {j₁ j₂ : Fin k}, j₁ = j₂ →
          ∀ (h1 : j₁ ∉ blockR ρ i₁) (h2 : j₂ ∉ blockR ρ i₂), τOther i₁ ⟨j₁, h1⟩ = τOther i₂ ⟨j₂, h2⟩ := by
        rintro i₁ _ rfl j₁ _ rfl h1 h2; rfl
      let s0 : {u : Fin (n * k) // u ∉ ρ.R} → Bool := fun u =>
        let p := finProdFinEquiv.symm u.val
        if hp : p.1 = i₀ then if h : p.2 = j₀ then false else τ₀ ⟨p.2, fun hm => by
          rcases Finset.mem_insert.mp hm with heq | hb; exact h heq; have hmemR := (Finset.mem_filter.mp hb).2
          rw [show finProdFinEquiv (i₀, p.2) = u.val from by
            calc finProdFinEquiv (i₀, p.2) = finProdFinEquiv (finProdFinEquiv.symm u.val) :=
                  congrArg finProdFinEquiv (Prod.ext hp.symm rfl)
              _ = u.val := Equiv.apply_symm_apply _ _] at hmemR; exact u.property hmemR⟩
        else τOther p.1 ⟨p.2, fun hm => u.property (Equiv.apply_symm_apply finProdFinEquiv u.val ▸
          (Finset.mem_filter.mp hm).2)⟩
      have hs0_other : ∀ (i : Fin n) (j : Fin k), i ≠ i₀ → (hnR : finProdFinEquiv (i, j) ∉ ρ.R) →
          s0 ⟨finProdFinEquiv (i, j), hnR⟩ = τOther i ⟨j, fun hm => hnR (Finset.mem_filter.mp hm).2⟩ := by
        intro i j hni hnR; dsimp only [s0]
        have hp : finProdFinEquiv.symm (finProdFinEquiv (i, j)) = (i, j) := Equiv.symm_apply_apply _ _
        have h1 : (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 ≠ i₀ := by rw [hp]; exact hni
        simp only [h1, ↓reduceDIte]; exact hτo_congr (congrArg Prod.fst hp) (congrArg Prod.snd hp) _ _
      let y0 : Fin (n * k - ρ.R.card) → Bool := fun a => s0 ((survEquiv ρ.R).symm a); refine ⟨y0, ?_⟩
      have hres_b : ∀ b : Bool,
          restrictFn h ρ (Function.update y0 (phi idx) b) = f (Function.update z i₀ (xor b neg)) := fun b => by
        dsimp only [restrictFn, h, gadgetComp]; congr 1; funext i
        let s' : {u : Fin (n * k) // u ∉ ρ.R} → Bool := fun u => Function.update y0 (phi idx) b (survEquiv ρ.R u)
        have hs'_val : ∀ (u : {u : Fin (n * k) // u ∉ ρ.R}), s' u = if u.val = idx then b else s0 u := fun u => by
          dsimp only [s', phi]; simp only [hnot]; by_cases hu : u.val = idx
          · rw [show u = ⟨idx, hnot⟩ from Subtype.ext hu]; simp [Function.update]
          · have hue : survEquiv ρ.R u ≠ survEquiv ρ.R ⟨idx, hnot⟩ := fun heq =>
              hu (congrArg Subtype.val ((survEquiv ρ.R).injective heq))
            simp [Function.update, hu, hue, y0]
        by_cases hi : i = i₀
        · subst hi
          have harg0 : (fun j : Fin k => evalSubst ρ s' (finProdFinEquiv (i₀, j))) =
              patchSubset Y₀ τ₀ (fun j => if j.val = j₀ then b else ρ.repl (finProdFinEquiv (i₀, j.val)) s') := by
            funext j; dsimp only [evalSubst, patchSubset]; by_cases hjY : j ∈ Y₀
            · simp only [hjY, ↓reduceDIte]; rcases Finset.mem_insert.mp hjY with rfl | hbR
              · simp only [hidx_eq, hnot, ↓reduceDIte, hs'_val ⟨idx, hnot⟩, ↓reduceIte]
              · simp [(Finset.mem_filter.mp hbR).2, show j ≠ j₀ from fun hm => hj₀_not (hm ▸ hbR)]
            · have hjR : finProdFinEquiv (i₀, j) ∉ ρ.R := fun hm =>
                hjY (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
              have hjne : j ≠ j₀ := fun hm => hjY (hm ▸ Finset.mem_insert_self _ _)
              have hne_idx : finProdFinEquiv (i₀, j) ≠ idx := fun hm =>
                hjne (congrArg Prod.snd (finProdFinEquiv.injective (hm.trans hidx_eq.symm)))
              simp only [hjR, hjY, ↓reduceDIte, hs'_val ⟨finProdFinEquiv (i₀, j), hjR⟩, hne_idx, ↓reduceIte, s0,
                Equiv.symm_apply_apply, hjne]
          rw [harg0, hτ₀]; simp [Function.update]
        · have harg_o : (fun j : Fin k => evalSubst ρ s' (finProdFinEquiv (i, j))) =
              patchSubset (blockR ρ i) (τOther i) (fun j => ρ.repl (finProdFinEquiv (i, j.val)) s') := by
            funext j; dsimp only [evalSubst, patchSubset]; by_cases hbR : j ∈ blockR ρ i
            · simp only [hbR, (Finset.mem_filter.mp hbR).2, ↓reduceDIte]
            · have hjR : finProdFinEquiv (i, j) ∉ ρ.R := fun hm => hbR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              have hne_idx : finProdFinEquiv (i, j) ≠ idx := fun hm =>
                hi (congrArg Prod.fst (finProdFinEquiv.injective (hm.trans hidx_eq.symm)))
              simp only [hjR, hbR, ↓reduceDIte, hs'_val ⟨finProdFinEquiv (i, j), hjR⟩, hne_idx, ↓reduceIte]
              exact hs0_other i j hi hjR
          rw [harg_o, hτOther]; simp [Function.update, hi]
      rw [hres_b false, hres_b true]; cases neg <;> [exact hfz; exact hfz.symm]
    · have ha_n : a ∉ ρ.R := of_decide_eq_false (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb_n : b ∉ ρ.R := of_decide_eq_false (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      dsimp only [phi] at hab; simp only [ha_n, hb_n] at hab; exact congrArg Subtype.val ((survEquiv ρ.R).injective hab)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
/-- **Theorem 2 (GHKK16, Repaired Cross-Block Bound `[GHKK16-E2]`):**
∀ `α ≥ 0`, `m+1 ≤ k`, `m`-stable `g`, & `|ρ.R| ≤ m`, `μ_α(f ⋄ g) - μ_α((f ⋄ g)|_ρ) ≤ m · (gates(g) + α)`. -/
theorem ghkk16_theorem2_repaired {n k m : Nat} (hmk : m + 1 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    (f : BoolFn n) {g : BoolFn k} (hg : MStable m g) (ρ : Subst (n * k)) (hR : ρ.R.card ≤ m) :
    fnMuAlpha α (gadgetComp f g) - fnMuAlpha α (restrictFn (gadgetComp f g) ρ) ≤
      (m : ℝ) * ((minB2Gates g : ℝ) + α) := by
  have hgates := ghkk16_theorem1_repaired minB2GatesReal_literalConstSubadditive f
    (mStable_implies_weaklyMStable hmk hg) ρ hR
  have hleR : (essentialCount (gadgetComp f g) : ℝ) ≤ (essentialCount (restrictFn (gadgetComp f g) ρ) : ℝ) + m := by
    exact_mod_cast ghkk16_inputs_theorem2_repaired hmk f hg ρ hR
  dsimp only [fnMuAlpha, minB2GatesReal] at hgates ⊢; nlinarith
end PNP.GHKK16
