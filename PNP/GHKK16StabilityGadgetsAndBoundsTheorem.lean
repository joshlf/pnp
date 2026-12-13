/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHKK16GateElimStabilityCore

/-!
# Explicit Stability Gadgets, Random `m`-Stability & Deterministic `O(m^2)` Walsh–Hadamard Circuits (GHKK16 Bounds)
Module 2 of the 0-BB formalization of Golovnev–Hirsch–Knop–Kulikov (*MFCS '16*, `10.4230/LIPIcs.MFCS.2016.46`;
*JCSS '18*, `10.1016/j.jcss.2018.04.005`; ECCC TR16-119): `4`-gate `MAJ_3` & explicit `B_2` FA-tree `MAJ_{2m+1}`
(`Lemma 1`), pure-`Nat` random `m`-stability (`Lemma 2` & `Cor 1`, `[GHKK16-E4]`), and deterministic `O(m^2)`
Walsh–Hadamard nearest-codeword `B_2` circuits (`Lemma 3` & `Cor 2`, `[GHKK16-E3]`, eliminating `[2, 10]`).
-/

set_option autoImplicit false
namespace PNP.GHKK16
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: 0-BB `4`-Gate `MAJ_3`, Adder-Tree Popcount, & `MAJ_{2m+1}` (`Lemma 1`) -/
/-- Three-input Boolean majority function `MAJ_3`. -/
def maj3Fn : BoolFn 3 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)
/-- Explicit `4`-gate `B_2` circuit for `MAJ_3`: `((x₀ ⊕ x₁) ∧ (x₁ ⊕ x₂)) ⊕ x₁`. -/
def maj3B2Circuit : B2Circuit :=
  ⟨3, [⟨.xorOp, 0, 1⟩, ⟨.xorOp, 1, 2⟩, ⟨.andOp, 3, 4⟩, ⟨.xorOp, 1, 5⟩], .wire 6 false⟩
/-- `maj3B2Circuit` uses strictly `4` `B_2` gates (sharpening the printed `5`-gate remark). -/
theorem maj3B2Circuit_size : maj3B2Circuit.size = 4 := rfl
/-- `maj3B2Circuit` is well-formed and computes `maj3Fn`. -/
theorem maj3B2Circuit_computes : ComputesB2Vec maj3B2Circuit maj3Fn := by
  refine ⟨B2Circuit.wellFormed_of_forall rfl (fun i hi => by
    match i with
    | 0 | 1 | 2 | 3 => simp [maj3B2Circuit]
    | _ + 4 => simp [maj3B2Circuit] at hi), rfl, fun x => ?_⟩
  rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0 <;> rcases Bool.eq_false_or_eq_true (x 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (x 2) with h2 | h2 <;>
    simp [maj3B2Circuit, B2Circuit.eval, maj3Fn, wordOfVec, padInput, evalB2Gates, B2Op.eval,
      B2Op.xorOp, B2Op.andOp, B2Out.eval, OracleCircuit.lookup, h0, h1, h2]
/-- Evaluate a binary LSB-first list of `B2Out` wires as an unsigned `Nat`. -/
def evalBitsNat (bits : List B2Out) (vals : Word) : Nat :=
  match bits with | [] => 0 | b :: rest => (b.eval vals).toNat + 2 * evalBitsNat rest vals
/-- Sum of `B2Out` Boolean evaluations over a wire list. -/
def sumB2Outs (xs : List B2Out) (vals : Word) : Nat :=
  match xs with | [] => 0 | x :: rest => (x.eval vals).toNat + sumB2Outs rest vals
private theorem evalBitsNat_prefix (bits : List B2Out) {bound : Nat} (hb : ∀ o ∈ bits, o.valid bound = true)
    (gs : List B2Gate) (vals : Word) (hlen : bound ≤ vals.length) :
    evalBitsNat bits (evalB2Gates gs vals) = evalBitsNat bits vals := by
  induction bits with | nil => rfl | cons b rest ih =>
    simp only [evalBitsNat, b2Out_eval_prefix (hb b List.mem_cons_self) gs vals hlen,
      ih (fun o ho => hb o (List.mem_cons_of_mem _ ho))]
private theorem sumB2Outs_prefix (xs : List B2Out) {bound : Nat} (hb : ∀ o ∈ xs, o.valid bound = true)
    (gs : List B2Gate) (vals : Word) (hlen : bound ≤ vals.length) :
    sumB2Outs xs (evalB2Gates gs vals) = sumB2Outs xs vals := by
  induction xs with | nil => rfl | cons x rest ih =>
    simp only [sumB2Outs, b2Out_eval_prefix (hb x List.mem_cons_self) gs vals hlen,
      ih (fun o ho => hb o (List.mem_cons_of_mem _ ho))]
/-- Constructive `≤ 2`-gate `B_2` half adder `(sum, carry)` for wires `a, b`. -/
def halfAdderB2 (a b : B2Out) (base : Nat) : List B2Gate × B2Out × B2Out :=
  let r1 := mkGateFromOut .xorOp a b base; let r2 := mkGateFromOut .andOp a b (base + r1.1.length)
  (r1.1 ++ r2.1, r1.2, r2.2)
/-- Correctness, validity, and `≤ 2`-gate bound for `halfAdderB2`. -/
theorem halfAdderB2_spec {a b : B2Out} {vals : Word}
    (ha : a.valid vals.length = true) (hb : b.valid vals.length = true) :
    let r := halfAdderB2 a b vals.length; r.1.length ≤ 2 ∧ GatesValid vals.length r.1 ∧
    r.2.1.valid (vals.length + r.1.length) = true ∧ r.2.2.valid (vals.length + r.1.length) = true ∧
    (r.2.1.eval (evalB2Gates r.1 vals)).toNat + 2 * (r.2.2.eval (evalB2Gates r.1 vals)).toNat =
      (a.eval vals).toNat + (b.eval vals).toNat := by
  dsimp only [halfAdderB2]; set r1 := mkGateFromOut .xorOp a b vals.length
  set r2 := mkGateFromOut .andOp a b (vals.length + r1.1.length)
  have h1l : r1.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h2l : r2.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have ha1 := b2Out_valid_mono (Nat.le_add_right vals.length r1.1.length) ha
  have hb1 := b2Out_valid_mono (Nat.le_add_right vals.length r1.1.length) hb
  have h1ov := mkGateFromOut_out_valid .xorOp ha hb; have h2ov := mkGateFromOut_out_valid .andOp ha1 hb1
  refine ⟨by rw [List.length_append]; omega, gatesValid_append (mkGateFromOut_gates_valid ha hb)
    (mkGateFromOut_gates_valid ha1 hb1),
    by rw [List.length_append, ← Nat.add_assoc]; exact b2Out_valid_mono (Nat.le_add_right _ _) h1ov,
    by rw [List.length_append, ← Nat.add_assoc]; exact h2ov, ?_⟩
  rw [evalB2Gates_append]; set v1 := evalB2Gates r1.1 vals
  have hv1 : v1.length = vals.length + r1.1.length := evalB2Gates_length r1.1 vals
  have hs_v : r1.2.eval (evalB2Gates r2.1 v1) = B2Op.xorOp.eval (a.eval vals) (b.eval vals) := by
    rw [b2Out_eval_prefix h1ov r2.1 v1 (le_of_eq hv1.symm)]; exact mkGateFromOut_eval .xorOp a b vals
  have hc_v : r2.2.eval (evalB2Gates r2.1 v1) = B2Op.andOp.eval (a.eval vals) (b.eval vals) := by
    have h := mkGateFromOut_eval .andOp a b v1; rw [hv1] at h
    rw [b2Out_eval_prefix ha r1.1 vals (le_refl _), b2Out_eval_prefix hb r1.1 vals (le_refl _)] at h; exact h
  rw [hs_v, hc_v]; cases a.eval vals <;> cases b.eval vals <;> rfl
/-- Constructive `≤ 5`-gate `B_2` full adder `(sum, carry)` for `a, b, c`. -/
def fullAdderB2 (a b c : B2Out) (base : Nat) : List B2Gate × B2Out × B2Out :=
  let r1 := mkGateFromOut .xorOp a b base; let r2 := mkGateFromOut .xorOp r1.2 c (base + r1.1.length)
  let r3 := mkGateFromOut .xorOp a c (base + r1.1.length + r2.1.length)
  let r4 := mkGateFromOut .andOp r1.2 r3.2 (base + r1.1.length + r2.1.length + r3.1.length)
  let r5 := mkGateFromOut .xorOp r4.2 a (base + r1.1.length + r2.1.length + r3.1.length + r4.1.length)
  (r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ r5.1, r2.2, r5.2)
/-- Correctness, validity, and `≤ 5`-gate bound for `fullAdderB2`. -/
theorem fullAdderB2_spec {a b c : B2Out} {vals : Word}
    (ha : a.valid vals.length = true) (hb : b.valid vals.length = true) (hc : c.valid vals.length = true) :
    let r := fullAdderB2 a b c vals.length; r.1.length ≤ 5 ∧ GatesValid vals.length r.1 ∧
    r.2.1.valid (vals.length + r.1.length) = true ∧ r.2.2.valid (vals.length + r.1.length) = true ∧
    (r.2.1.eval (evalB2Gates r.1 vals)).toNat + 2 * (r.2.2.eval (evalB2Gates r.1 vals)).toNat =
      (a.eval vals).toNat + (b.eval vals).toNat + (c.eval vals).toNat := by
  dsimp only [fullAdderB2]
  set r1 := mkGateFromOut .xorOp a b vals.length
  set r2 := mkGateFromOut .xorOp r1.2 c (vals.length + r1.1.length)
  set r3 := mkGateFromOut .xorOp a c (vals.length + r1.1.length + r2.1.length)
  set r4 := mkGateFromOut .andOp r1.2 r3.2 (vals.length + r1.1.length + r2.1.length + r3.1.length)
  set r5 := mkGateFromOut .xorOp r4.2 a (vals.length + r1.1.length + r2.1.length + r3.1.length + r4.1.length)
  have h1l : r1.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h2l : r2.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h3l : r3.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h4l : r4.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h5l : r5.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
  have h1ov := mkGateFromOut_out_valid .xorOp ha hb
  have hc1 := b2Out_valid_mono (Nat.le_add_right vals.length r1.1.length) hc
  have h2ov : r2.2.valid (vals.length + r1.1.length + r2.1.length) = true :=
    Nat.add_assoc _ _ _ ▸ mkGateFromOut_out_valid .xorOp h1ov hc1
  have ha2 := b2Out_valid_mono (by omega : vals.length ≤ vals.length + r1.1.length + r2.1.length) ha
  have hc2 := b2Out_valid_mono (by omega : vals.length ≤ vals.length + r1.1.length + r2.1.length) hc
  have h3ov : r3.2.valid (vals.length + r1.1.length + r2.1.length + r3.1.length) = true :=
    Nat.add_assoc _ _ _ ▸ mkGateFromOut_out_valid .xorOp ha2 hc2
  have hr1_3 := b2Out_valid_mono
    (by omega : vals.length + r1.1.length ≤ vals.length + r1.1.length + r2.1.length + r3.1.length) h1ov
  have h4ov : r4.2.valid (vals.length + r1.1.length + r2.1.length + r3.1.length + r4.1.length) = true :=
    Nat.add_assoc _ _ _ ▸ mkGateFromOut_out_valid .andOp hr1_3 h3ov
  have ha4 := b2Out_valid_mono
    (by omega : vals.length ≤ vals.length + r1.1.length + r2.1.length + r3.1.length + r4.1.length) ha
  have h5ov : r5.2.valid (vals.length + r1.1.length + r2.1.length + r3.1.length + r4.1.length + r5.1.length) = true :=
    Nat.add_assoc _ _ _ ▸ mkGateFromOut_out_valid .xorOp h4ov ha4
  have hg12 := gatesValid_append (mkGateFromOut_gates_valid (op := .xorOp) ha hb)
    (mkGateFromOut_gates_valid (op := .xorOp) h1ov hc1)
  have hg13 := gatesValid_append hg12
    (by rw [List.length_append, ← Nat.add_assoc]; exact mkGateFromOut_gates_valid (op := .xorOp) ha2 hc2)
  have hg14 := gatesValid_append hg13
    (by simp only [List.length_append, ← Nat.add_assoc]; exact mkGateFromOut_gates_valid (op := .andOp) hr1_3 h3ov)
  have hg15 := gatesValid_append hg14
    (by simp only [List.length_append, ← Nat.add_assoc]; exact mkGateFromOut_gates_valid (op := .xorOp) h4ov ha4)
  have hsum_v : r2.2.valid (vals.length + (r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ r5.1).length) = true :=
    b2Out_valid_mono (by simp only [List.length_append]; omega) h2ov
  have hcar_v : r5.2.valid (vals.length + (r1.1 ++ r2.1 ++ r3.1 ++ r4.1 ++ r5.1).length) = true := by
    simp only [List.length_append, ← Nat.add_assoc] at h5ov ⊢; exact h5ov
  refine ⟨by simp only [List.length_append]; omega, hg15, hsum_v, hcar_v, ?_⟩
  rw [evalB2Gates_append, evalB2Gates_append, evalB2Gates_append, evalB2Gates_append]
  set v1 := evalB2Gates r1.1 vals; have hv1 : v1.length = vals.length + r1.1.length := evalB2Gates_length _ _
  set v2 := evalB2Gates r2.1 v1; have hv2 : v2.length = vals.length + r1.1.length + r2.1.length := by
    dsimp [v2]; rw [evalB2Gates_length, hv1, Nat.add_assoc]
  set v3 := evalB2Gates r3.1 v2; have hv3 : v3.length = vals.length + r1.1.length + r2.1.length + r3.1.length := by
    dsimp [v3]; rw [evalB2Gates_length, hv2, Nat.add_assoc]
  set v4 := evalB2Gates r4.1 v3; have hv4 : v4.length = vals.length + r1.1.length + r2.1.length + r3.1.length +
      r4.1.length := by dsimp [v4]; rw [evalB2Gates_length, hv3, Nat.add_assoc]
  have hr1 : r1.2.eval v1 = B2Op.xorOp.eval (a.eval vals) (b.eval vals) := mkGateFromOut_eval .xorOp a b vals
  have hc_v1 : c.eval v1 = c.eval vals := b2Out_eval_prefix hc r1.1 vals le_rfl
  have hr2 : r2.2.eval v2 = B2Op.xorOp.eval (r1.2.eval v1) (c.eval vals) := by
    have h := mkGateFromOut_eval .xorOp r1.2 c v1; rw [hv1] at h; rw [hc_v1] at h; exact h
  have hr2_end : r2.2.eval (evalB2Gates r5.1 v4) = r2.2.eval v2 := by
    rw [b2Out_eval_prefix (b2Out_valid_mono (b₂ := v4.length) (by omega) h2ov) r5.1 v4 le_rfl,
      b2Out_eval_prefix (b2Out_valid_mono (b₂ := v3.length) (by omega) h2ov) r4.1 v3 le_rfl,
      b2Out_eval_prefix h2ov r3.1 v2 (le_of_eq hv2.symm)]
  have ha_v2 : a.eval v2 = a.eval vals := by
    dsimp [v2, v1]; rw [← evalB2Gates_append]; exact b2Out_eval_prefix ha _ vals le_rfl
  have hc_v2 : c.eval v2 = c.eval vals := by
    dsimp [v2, v1]; rw [← evalB2Gates_append]; exact b2Out_eval_prefix hc _ vals le_rfl
  have hr3 : r3.2.eval v3 = B2Op.xorOp.eval (a.eval vals) (c.eval vals) := by
    have h := mkGateFromOut_eval .xorOp a c v2; rw [hv2] at h; rw [ha_v2, hc_v2] at h; exact h
  have hr1_v3 : r1.2.eval v3 = r1.2.eval v1 := by
    dsimp [v3, v2]; rw [← evalB2Gates_append]; exact b2Out_eval_prefix h1ov _ v1 (le_of_eq hv1.symm)
  have hr4 : r4.2.eval v4 = B2Op.andOp.eval (r1.2.eval v1) (r3.2.eval v3) := by
    have h := mkGateFromOut_eval .andOp r1.2 r3.2 v3; rw [hv3] at h; rw [hr1_v3] at h; exact h
  have ha_v4 : a.eval v4 = a.eval vals := by
    dsimp [v4, v3, v2, v1]; simp only [← evalB2Gates_append]; exact b2Out_eval_prefix ha _ vals le_rfl
  have hr5 : r5.2.eval (evalB2Gates r5.1 v4) = B2Op.xorOp.eval (r4.2.eval v4) (a.eval vals) := by
    have h := mkGateFromOut_eval .xorOp r4.2 a v4; rw [hv4] at h; rw [ha_v4] at h; exact h
  rw [hr2_end, hr5, hr4, hr3, hr2, hr1]; cases a.eval vals <;> cases b.eval vals <;> cases c.eval vals <;> rfl
/-- Reduce a column of equal-weight wires `xs` using `5`-gate FAs and at most one `2`-gate HA. -/
def reduceColB2 : List B2Out → Nat → List B2Gate × B2Out × List B2Out
  | [], _ => ([], .const false, [])
  | [a], _ => ([], a, [])
  | [a, b], base => let ha := halfAdderB2 a b base; (ha.1, ha.2.1, [ha.2.2])
  | a :: b :: c :: rest, base =>
      let fa := fullAdderB2 a b c base
      let recRes := reduceColB2 (fa.2.1 :: rest) (base + fa.1.length)
      (fa.1 ++ recRes.1, recRes.2.1, fa.2.2 :: recRes.2.2)
termination_by xs _ => xs.length
private theorem reduceColB2_spec_aux (n : Nat) : ∀ (xs : List B2Out) (vals : Word),
    xs.length ≤ n → (∀ o ∈ xs, o.valid vals.length = true) →
    let r := reduceColB2 xs vals.length
    r.1.length + 5 * r.2.2.length ≤ 5 * xs.length ∧ r.2.2.length ≤ xs.length / 2 ∧
    GatesValid vals.length r.1 ∧ r.2.1.valid (vals.length + r.1.length) = true ∧
    (∀ o ∈ r.2.2, o.valid (vals.length + r.1.length) = true) ∧
    (r.2.1.eval (evalB2Gates r.1 vals)).toNat + 2 * sumB2Outs r.2.2 (evalB2Gates r.1 vals) = sumB2Outs xs vals := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro xs vals hn hxs
      rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp only [reduceColB2, List.length_nil, Nat.mul_zero, Nat.zero_div, sumB2Outs, B2Out.eval, evalB2Gates]
        exact ⟨Nat.le_refl _, Nat.le_refl _, (fun _ hi => by cases hi), rfl, (fun _ ho => by cases ho), rfl⟩
      · simp only [reduceColB2, List.length_nil, List.length_cons, Nat.mul_zero, Nat.add_zero,
          sumB2Outs, evalB2Gates]
        exact ⟨by omega, by omega, (fun _ hi => by cases hi), hxs a List.mem_cons_self,
          (fun _ ho => by cases ho), trivial⟩
      · simp only [reduceColB2]
        have hha := halfAdderB2_spec (hxs a List.mem_cons_self) (hxs b (by simp))
        refine ⟨by simp only [List.length_cons, List.length_nil]; omega, by simp, hha.2.1, hha.2.2.1,
          fun o ho => by rcases List.mem_singleton.mp ho with rfl; exact hha.2.2.2.1, ?_⟩
        simp only [sumB2Outs, Nat.add_zero] at *; exact hha.2.2.2.2
      · simp only [reduceColB2]
        have ha := hxs a List.mem_cons_self; have hb := hxs b (by simp); have hc := hxs c (by simp)
        have hfa := fullAdderB2_spec ha hb hc; set fa := fullAdderB2 a b c vals.length
        set v1 := evalB2Gates fa.1 vals; have hv1 : v1.length = vals.length + fa.1.length := evalB2Gates_length _ _
        have hrest_v : ∀ o ∈ fa.2.1 :: rest, o.valid v1.length = true := fun o ho => by
          rw [hv1]; rcases List.mem_cons.mp ho with rfl | hr
          · exact hfa.2.2.1
          · exact b2Out_valid_mono (Nat.le_add_right vals.length fa.1.length) (hxs o (by simp [hr]))
        have hlen_lt : (fa.2.1 :: rest).length < n := by simp only [List.length_cons] at hn ⊢; omega
        have hrec := ih _ hlen_lt (fa.2.1 :: rest) v1 (le_refl _) hrest_v
        rw [hv1] at hrec; set rr := reduceColB2 (fa.2.1 :: rest) (vals.length + fa.1.length)
        have hcv : ∀ o ∈ fa.2.2 :: rr.2.2, o.valid (vals.length + (fa.1 ++ rr.1).length) = true := fun o ho => by
          rw [List.length_append, ← Nat.add_assoc]; rcases List.mem_cons.mp ho with rfl | hmem
          · exact b2Out_valid_mono (Nat.le_add_right (vals.length + fa.1.length) rr.1.length) hfa.2.2.2.1
          · exact hrec.2.2.2.2.1 o hmem
        refine ⟨by simp only [List.length_append, List.length_cons] at hrec ⊢; omega,
          by simp only [List.length_cons] at hrec ⊢; omega, gatesValid_append hfa.2.1 hrec.2.2.1,
          by rw [List.length_append, ← Nat.add_assoc]; exact hrec.2.2.2.1, hcv, ?_⟩
        rw [evalB2Gates_append]; set v2 := evalB2Gates rr.1 v1
        have hfa_car : fa.2.2.eval v2 = fa.2.2.eval v1 := b2Out_eval_prefix (hv1 ▸ hfa.2.2.2.1) rr.1 v1 le_rfl
        have hsum_rec := hrec.2.2.2.2.2
        have hrest_pre : sumB2Outs rest v1 = sumB2Outs rest vals :=
          sumB2Outs_prefix rest (fun o ho => hxs o (by simp [ho])) fa.1 vals le_rfl
        simp only [sumB2Outs] at hsum_rec ⊢
        change (rr.2.1.eval v2).toNat + 2 * ((fa.2.2.eval v2).toNat + sumB2Outs rr.2.2 v2) = _
        have hrec_eq : (rr.2.1.eval v2).toNat + 2 * sumB2Outs rr.2.2 v2 =
            (fa.2.1.eval v1).toNat + sumB2Outs rest vals := by simpa [v2, rr, hrest_pre] using hsum_rec
        have hfa_s : (fa.2.1.eval v1).toNat + 2 * (fa.2.2.eval v1).toNat =
            (a.eval vals).toNat + (b.eval vals).toNat + (c.eval vals).toNat := hfa.2.2.2.2
        rw [hfa_car]; omega
/-- Correctness, validity, and linear `5 * xs.length` potential bound for `reduceColB2`. -/
theorem reduceColB2_spec {xs : List B2Out} {vals : Word} (hxs : ∀ o ∈ xs, o.valid vals.length = true) :
    let r := reduceColB2 xs vals.length
    r.1.length + 5 * r.2.2.length ≤ 5 * xs.length ∧ r.2.2.length ≤ xs.length / 2 ∧
    GatesValid vals.length r.1 ∧ r.2.1.valid (vals.length + r.1.length) = true ∧
    (∀ o ∈ r.2.2, o.valid (vals.length + r.1.length) = true) ∧
    (r.2.1.eval (evalB2Gates r.1 vals)).toNat + 2 * sumB2Outs r.2.2 (evalB2Gates r.1 vals) = sumB2Outs xs vals :=
  reduceColB2_spec_aux xs.length xs vals (le_refl _) hxs
/-- Build a `w`-bit unsigned binary popcount circuit over `xs` using column reduction. -/
def popcountColsB2 : Nat → List B2Out → Nat → List B2Gate × List B2Out
  | 0, _, _ => ([], [])
  | w + 1, col, base =>
      let c := reduceColB2 col base
      let rest := popcountColsB2 w c.2.2 (base + c.1.length)
      (c.1 ++ rest.1, c.2.1 :: rest.2)
/-- Correctness, validity, and `≤ 5 * col.length` gate bound for `popcountColsB2`. -/
theorem popcountColsB2_spec : ∀ (w : Nat) (col : List B2Out) (vals : Word),
    (∀ o ∈ col, o.valid vals.length = true) → col.length < 2 ^ w →
    let res := popcountColsB2 w col vals.length
    res.1.length ≤ 5 * col.length ∧ res.2.length = w ∧ GatesValid vals.length res.1 ∧
    (∀ o ∈ res.2, o.valid (vals.length + res.1.length) = true) ∧
    evalBitsNat res.2 (evalB2Gates res.1 vals) = sumB2Outs col vals
  | 0, col, vals, _, hlt => by
      have h0 : col = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp (by simpa using hlt))
      subst h0; exact ⟨by simp [popcountColsB2], rfl, (fun _ hi => by cases hi),
        (fun _ ho => by cases ho), by simp [popcountColsB2, evalBitsNat, sumB2Outs]⟩
  | w + 1, col, vals, hcol, hlt => by
      dsimp only [popcountColsB2]; have hc := reduceColB2_spec hcol; set c := reduceColB2 col vals.length
      set v1 := evalB2Gates c.1 vals; have hv1 : v1.length = vals.length + c.1.length := evalB2Gates_length _ _
      have hlt' : c.2.2.length < 2 ^ w := by rw [Nat.pow_succ] at hlt; have := hc.2.1; omega
      have hih := popcountColsB2_spec w c.2.2 v1 (fun o ho => hv1.symm ▸ hc.2.2.2.2.1 o ho) hlt'
      rw [hv1] at hih; set rr := popcountColsB2 w c.2.2 (vals.length + c.1.length)
      have hres_v : ∀ o ∈ c.2.1 :: rr.2, o.valid (vals.length + (c.1 ++ rr.1).length) = true := fun o ho => by
        rw [List.length_append, ← Nat.add_assoc]; rcases List.mem_cons.mp ho with rfl | hr
        · exact b2Out_valid_mono (Nat.le_add_right _ _) hc.2.2.2.1
        · exact hih.2.2.2.1 o hr
      refine ⟨by rw [List.length_append]; omega, by simp [hih.2.1],
        gatesValid_append hc.2.2.1 hih.2.2.1, hres_v, ?_⟩
      rw [evalB2Gates_append]; simp only [evalBitsNat]
      have hbit0 := b2Out_eval_prefix (hv1 ▸ hc.2.2.2.1) rr.1 v1 (le_refl _)
      change (c.2.1.eval (evalB2Gates rr.1 v1)).toNat + 2 * evalBitsNat rr.2 (evalB2Gates rr.1 v1) = _
      rw [hbit0, hih.2.2.2.2]; exact hc.2.2.2.2.2
/-- Bitwise `≥ T` comparator helper from LSB-first wire list `bits`, consuming `≤ bits.length` gates. -/
def cmpGeConstAux : List B2Out → Nat → B2Out → Nat → List B2Gate × B2Out
  | [], 0, acc, _ => ([], acc)
  | [], _ + 1, _, _ => ([], .const false)
  | b :: rest, T, acc, base =>
      let op := if T % 2 == 1 then .andOp else .orOp
      let r := mkGateFromOut op b acc base
      let tail := cmpGeConstAux rest (T / 2) r.2 (base + r.1.length)
      (r.1 ++ tail.1, tail.2)
/-- `≤ 1`-gate-per-bit constant threshold comparator `evalBitsNat bits ≥ T`. -/
def cmpGeConstB2 (bits : List B2Out) (T : Nat) (base : Nat) : List B2Gate × B2Out :=
  cmpGeConstAux bits T (.const true) base
private theorem cmpGe_step_iff (T E P : Nat) (bv av : Bool) :
    (T / 2 < P ∧ (T / 2 < E ∨ E = T / 2 ∧ (if T % 2 == 1 then bv && av else bv || av) = true)) ↔
      (T < P * 2 ∧ (T < bv.toNat + 2 * E ∨ bv.toNat + 2 * E = T ∧ av = true)) := by
  rcases (⟨T / 2, by omega⟩ : ∃ q, T = 2 * q ∨ T = 2 * q + 1) with ⟨q, rfl | rfl⟩
  · have hm : ((2 * q) % 2 == 1) = false := by simp [show (2 * q) % 2 = 0 by omega]
    rw [hm, show (2 * q) / 2 = q by omega]
    refine and_congr ⟨fun a => by omega, fun a => by omega⟩ ?_
    rcases lt_trichotomy q E with h | rfl | h
    · exact ⟨fun _ => Or.inl (by cases bv <;> simp <;> omega), fun _ => Or.inl h⟩
    · cases bv <;> simp
    · exact ⟨fun h1 => by rcases h1 with h1 | ⟨h1, _⟩ <;> omega,
        fun h1 => by rcases h1 with h1 | ⟨h1, _⟩ <;> cases bv <;> simp at h1 <;> omega⟩
  · have hm : ((2 * q + 1) % 2 == 1) = true := by simp [show (2 * q + 1) % 2 = 1 by omega]
    rw [hm, show (2 * q + 1) / 2 = q by omega]
    refine and_congr ⟨fun a => by omega, fun a => by omega⟩ ?_
    rcases lt_trichotomy q E with h | rfl | h
    · exact ⟨fun _ => Or.inl (by omega), fun _ => Or.inl h⟩
    · cases bv
      · simp
      · simp only [Bool.toNat_true, Nat.add_comm 1 (2 * q)]; simp
    · exact ⟨fun h1 => by rcases h1 with h1 | ⟨h1, _⟩ <;> omega,
        fun h1 => by rcases h1 with h1 | ⟨h1, _⟩ <;> cases bv <;> simp at h1 <;> omega⟩
private theorem cmpGeConstAux_spec : ∀ (bits : List B2Out) (T : Nat) (acc : B2Out) (vals : Word),
    (∀ o ∈ bits, o.valid vals.length = true) → acc.valid vals.length = true →
    let res := cmpGeConstAux bits T acc vals.length
    res.1.length ≤ bits.length ∧ GatesValid vals.length res.1 ∧ res.2.valid (vals.length + res.1.length) = true ∧
    (res.2.eval (evalB2Gates res.1 vals) = true ↔
      T < 2 ^ bits.length ∧ (T < evalBitsNat bits vals ∨ (evalBitsNat bits vals = T ∧ acc.eval vals = true)))
  | [], 0, acc, vals, _, ha => ⟨Nat.le_refl _, (fun _ hi => by cases hi), ha,
      by simp [cmpGeConstAux, evalBitsNat, evalB2Gates]⟩
  | [], T + 1, _, _, _, _ => ⟨Nat.le_refl _, (fun _ hi => by cases hi), rfl,
      by simp [cmpGeConstAux, evalBitsNat, B2Out.eval]⟩
  | b :: rest, T, acc, vals, hbits, ha => by
      dsimp only [cmpGeConstAux]; have hb := hbits b List.mem_cons_self
      set op := if T % 2 == 1 then B2Op.andOp else B2Op.orOp
      set r := mkGateFromOut op b acc vals.length; set v1 := evalB2Gates r.1 vals
      have hv1 : v1.length = vals.length + r.1.length := evalB2Gates_length _ _
      have hr_ov := mkGateFromOut_out_valid op hb ha
      have hih := cmpGeConstAux_spec rest (T / 2) r.2 v1
        (fun o ho => hv1 ▸ b2Out_valid_mono (Nat.le_add_right _ _) (hbits o (by simp [ho]))) (hv1 ▸ hr_ov)
      rw [hv1] at hih; set tl := cmpGeConstAux rest (T / 2) r.2 (vals.length + r.1.length)
      have h1l : r.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
      refine ⟨by rw [List.length_append, List.length_cons]; omega,
        gatesValid_append (mkGateFromOut_gates_valid hb ha) hih.2.1,
        by rw [List.length_append, ← Nat.add_assoc]; exact hih.2.2.1, ?_⟩
      rw [evalB2Gates_append]; change (tl.2.eval (evalB2Gates tl.1 v1) = true) ↔ _
      rw [hih.2.2.2]
      have hrest_ev : evalBitsNat rest v1 = evalBitsNat rest vals :=
        evalBitsNat_prefix rest (fun o ho => hbits o (by simp [ho])) r.1 vals (le_refl _)
      have hrev : r.2.eval v1 = op.eval (b.eval vals) (acc.eval vals) := mkGateFromOut_eval op b acc vals
      rw [hrest_ev, hrev]; simp only [evalBitsNat, List.length_cons, Nat.pow_succ]
      have hop_ev : op.eval (b.eval vals) (acc.eval vals) =
          if T % 2 == 1 then b.eval vals && acc.eval vals else b.eval vals || acc.eval vals := by
        dsimp only [op]; split <;> cases b.eval vals <;> cases acc.eval vals <;> rfl
      rw [hop_ev]; exact cmpGe_step_iff T (evalBitsNat rest vals) (2 ^ rest.length) (b.eval vals) (acc.eval vals)
/-- Correctness, validity, and `≤ bits.length`-gate bound for `cmpGeConstB2`. -/
theorem cmpGeConstB2_spec {bits : List B2Out} {T : Nat} {vals : Word}
    (hbits : ∀ o ∈ bits, o.valid vals.length = true) (hT : T < 2 ^ bits.length) :
    let res := cmpGeConstB2 bits T vals.length
    res.1.length ≤ bits.length ∧ GatesValid vals.length res.1 ∧ res.2.valid (vals.length + res.1.length) = true ∧
    (res.2.eval (evalB2Gates res.1 vals) = true ↔ T ≤ evalBitsNat bits vals) := by
  dsimp only [cmpGeConstB2]
  have h := cmpGeConstAux_spec bits T (.const true) vals hbits rfl
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rw [h.2.2.2]; simp only [B2Out.eval, hT, true_and]
  constructor
  · rintro (h1 | ⟨h1, _⟩) <;> omega
  · intro h1; exact (Nat.lt_or_eq_of_le h1).imp_right fun he => ⟨he.symm, trivial⟩
/-- Odd-input Boolean majority function `MAJ_{2m+1}`. -/
def majOddFn (m : Nat) : BoolFn (2 * m + 1) :=
  fun x => decide (m + 1 ≤ (Finset.univ.filter fun i : Fin (2 * m + 1) => x i = true).card)
/-- Explicit 0-BB `B_2` circuit computing `MAJ_{2m+1}` using column-popcount and constant comparison. -/
def majB2Circuit (m : Nat) : B2Circuit :=
  if m = 0 then ⟨1, [], .wire 0 false⟩
  else
    let w := Nat.clog 2 (2 * m + 1)
    let ins := List.ofFn fun i : Fin (2 * m + 1) => B2Out.wire i.val false
    let pop := popcountColsB2 w ins (2 * m + 1)
    let cmp := cmpGeConstB2 pop.2 (m + 1) (2 * m + 1 + pop.1.length)
    ⟨2 * m + 1, pop.1 ++ cmp.1, cmp.2⟩
private theorem sumB2Outs_ofFn_eq_card : ∀ (k : Nat) (p : Fin k → Bool) (f : Fin k → B2Out) (vals : Word),
    (∀ i : Fin k, (f i).eval vals = p i) →
    sumB2Outs (List.ofFn f) vals = (Finset.univ.filter fun i : Fin k => p i = true).card
  | 0, p, f, vals, _ => by simp [sumB2Outs]
  | k + 1, p, f, vals, hp => by
      rw [List.ofFn_succ, sumB2Outs]
      change (B2Out.eval vals (f 0)).toNat + sumB2Outs (List.ofFn (f ∘ Fin.succ)) vals = _
      rw [sumB2Outs_ofFn_eq_card k (p ∘ Fin.succ) (f ∘ Fin.succ) vals fun i => hp i.succ, hp 0]
      let S0 : Finset (Fin (k + 1)) :=
        (Finset.univ.filter fun i : Fin k => p i.succ = true).map ⟨Fin.succ, fun _ _ h => Fin.succ_injective _ h⟩
      by_cases h0 : p 0 = true
      · have hsub : Finset.univ.filter (fun i : Fin (k + 1) => p i = true) = insert 0 S0 := by
          ext i; refine Fin.cases (by simp [h0]) (fun j => ?_) i
          simp only [S0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, Finset.mem_map, true_and]
          constructor
          · intro hj; exact Or.inr ⟨j, hj, rfl⟩
          · rintro (h | ⟨a, ha, he⟩)
            · exact absurd h (Fin.succ_ne_zero _)
            · exact Fin.succ_injective _ he ▸ ha
        have hnot : (0 : Fin (k + 1)) ∉ S0 := by
          simp only [S0, Finset.mem_map]; rintro ⟨_, _, h⟩; exact Fin.succ_ne_zero _ h
        rw [hsub, Finset.card_insert_of_notMem hnot, Finset.card_map, h0]; simp; omega
      · have hsub : Finset.univ.filter (fun i : Fin (k + 1) => p i = true) = S0 := by
          ext i; refine Fin.cases (by simp [h0, S0]; intro _ _ h; exact Fin.succ_ne_zero _ h) (fun j => ?_) i
          simp only [S0, Finset.mem_filter, Finset.mem_univ, Finset.mem_map, true_and]
          exact ⟨fun hj => ⟨j, hj, rfl⟩, fun ⟨a, ha, he⟩ => Fin.succ_injective _ he ▸ ha⟩
        rw [hsub, Finset.card_map, Bool.eq_false_iff.mpr h0]; simp
private theorem two_m_add_one_lt_pow_clog {m : Nat} (hm : m ≠ 0) :
    2 * m + 1 < 2 ^ Nat.clog 2 (2 * m + 1) := by
  have hpow : 2 * m + 1 ≤ 2 ^ Nat.clog 2 (2 * m + 1) := Nat.le_pow_clog (by omega) _
  rcases Nat.lt_or_eq_of_le hpow with hlt | heq
  · exact hlt
  · have hpos : Nat.clog 2 (2 * m + 1) ≠ 0 := fun h0 => by rw [h0] at heq; simp at heq; omega
    obtain ⟨q, hq⟩ := dvd_pow_self 2 hpos; omega
/-- Exact gate upper bound for `majB2Circuit m`: `size ≤ 5*(2m+1) + 4*ceil(log_2(2m+1))`. -/
theorem majB2Circuit_size_le (m : Nat) :
    (majB2Circuit m).size ≤ 5 * (2 * m + 1) + 4 * Nat.clog 2 (2 * m + 1) := by
  by_cases hm : m = 0
  · subst hm; simp [majB2Circuit, B2Circuit.size]
  · dsimp only [majB2Circuit, B2Circuit.size]; simp only [hm, ↓reduceIte]
    set w := Nat.clog 2 (2 * m + 1); set ins := List.ofFn fun i : Fin (2 * m + 1) => B2Out.wire i.val false
    have hw_odd : 2 * m + 1 < 2 ^ w := two_m_add_one_lt_pow_clog hm
    have hpop := popcountColsB2_spec w ins (List.replicate (2 * m + 1) false)
      (fun o ho => by rcases List.mem_ofFn.mp ho with ⟨i, rfl⟩; simp [B2Out.valid, i.isLt])
      (by simpa [ins] using hw_odd)
    rw [List.length_replicate] at hpop
    set pop := popcountColsB2 w ins (2 * m + 1)
    have hcmp := cmpGeConstB2_spec (bits := pop.2) (T := m + 1)
      (vals := evalB2Gates pop.1 (List.replicate (2 * m + 1) false))
      (fun o ho => by rw [evalB2Gates_length, List.length_replicate]; exact hpop.2.2.2.1 o ho)
      (by rw [hpop.2.1]; omega)
    have h_ins_len : ins.length = 2 * m + 1 := List.length_ofFn
    rw [evalB2Gates_length, List.length_replicate] at hcmp
    rw [List.length_append]; have := hpop.1; have := hcmp.1; rw [hpop.2.1] at this; omega
/-- Every `majB2Circuit m` is well-formed and computes `majOddFn m`. -/
theorem majB2Circuit_computes (m : Nat) : ComputesB2Vec (majB2Circuit m) (majOddFn m) := by
  by_cases hm : m = 0
  · subst hm; refine ⟨B2Circuit.wellFormed_of_forall rfl (fun _ hi => by cases hi), rfl, fun x => ?_⟩
    dsimp only [majB2Circuit, B2Circuit.eval, majOddFn]
    simp only [↓reduceIte, evalB2Gates, B2Out.eval, Bool.xor_false]
    rw [padInput_eq_self (wordOfVec_length x)]; change OracleCircuit.lookup (wordOfVec x) (0 : Fin 1).val = _
    rw [lookup_wordOfVec x 0]
    have hsub : (Finset.univ.filter fun i : Fin 1 => x i = true) = if x 0 = true then {0} else ∅ := by
      ext i; obtain rfl := Fin.eq_zero i; cases hx0 : x 0 <;> simp [hx0]
    rw [hsub]; cases x 0 <;> simp
  · dsimp only [majB2Circuit]; simp only [hm, ↓reduceIte]
    set w := Nat.clog 2 (2 * m + 1); set ins := List.ofFn fun i : Fin (2 * m + 1) => B2Out.wire i.val false
    have hw_odd : 2 * m + 1 < 2 ^ w := two_m_add_one_lt_pow_clog hm
    set pop := popcountColsB2 w ins (2 * m + 1)
    set cmp := cmpGeConstB2 pop.2 (m + 1) (2 * m + 1 + pop.1.length)
    have hrep : (List.replicate (2 * m + 1) false).length = 2 * m + 1 := List.length_replicate
    have hpop0 := popcountColsB2_spec w ins (List.replicate (2 * m + 1) false)
      (fun o ho => by rcases List.mem_ofFn.mp ho with ⟨i, rfl⟩; simp [B2Out.valid, i.isLt])
      (by simpa [ins] using hw_odd)
    rw [hrep] at hpop0
    have hcmp0 := cmpGeConstB2_spec (bits := pop.2) (T := m + 1)
      (vals := evalB2Gates pop.1 (List.replicate (2 * m + 1) false))
      (fun o ho => by rw [evalB2Gates_length, hrep]; exact hpop0.2.2.2.1 o ho)
      (by rw [hpop0.2.1]; omega)
    rw [evalB2Gates_length, hrep] at hcmp0
    refine ⟨B2Circuit.wellFormed_of_forall
      (by rw [List.length_append, ← Nat.add_assoc]; exact hcmp0.2.2.1)
      (gatesValid_append hpop0.2.2.1 hcmp0.2.1), rfl, fun x => ?_⟩
    dsimp only [B2Circuit.eval, majOddFn]; rw [padInput_eq_self (wordOfVec_length x), evalB2Gates_append]
    set v1 := evalB2Gates pop.1 (wordOfVec x); have hv1 : v1.length = 2 * m + 1 + pop.1.length := by
      dsimp [v1]; rw [evalB2Gates_length, wordOfVec_length]
    have hpop_x := popcountColsB2_spec w ins (wordOfVec x)
      (fun o ho => by rcases List.mem_ofFn.mp ho with ⟨i, rfl⟩; rw [wordOfVec_length]; simp [B2Out.valid, i.isLt])
      (by simpa [ins] using hw_odd)
    rw [wordOfVec_length] at hpop_x
    have hcmp_x := cmpGeConstB2_spec (bits := pop.2) (T := m + 1) (vals := v1)
      (fun o ho => hv1 ▸ hpop_x.2.2.2.1 o ho) (by rw [hpop_x.2.1]; omega)
    rw [hv1] at hcmp_x
    have hsum : sumB2Outs ins (wordOfVec x) = (Finset.univ.filter fun i : Fin (2 * m + 1) => x i = true).card :=
      sumB2Outs_ofFn_eq_card (2 * m + 1) x _ (wordOfVec x) fun i => by simp [B2Out.eval]
    have heq_iff := hcmp_x.2.2.2; change (cmp.2.eval (evalB2Gates cmp.1 v1) = true) ↔ _ at heq_iff
    rw [show evalBitsNat pop.2 v1 = sumB2Outs ins (wordOfVec x) from hpop_x.2.2.2.2, hsum] at heq_iff
    cases hres : cmp.2.eval (evalB2Gates cmp.1 v1)
    · simp only [hres, Bool.false_eq_true] at heq_iff
      exact (decide_eq_false (by rw [← heq_iff]; simp)).symm
    · exact (decide_eq_true (heq_iff.mp hres)).symm
/-- `majOddFn m` is weakly `m`-stable for every `m`. -/
theorem majOddFn_weaklyMStable (m : Nat) : WeaklyMStable m (majOddFn m) := by
  intro Y hY; refine ⟨fun _ => false, fun _ => true, fun y => ?_, fun y => ?_⟩
  · dsimp only [majOddFn]; apply decide_eq_false; intro hle
    have hsub : (Finset.univ.filter fun i : Fin (2 * m + 1) => patchSubset Y (fun _ => false) y i = true) ⊆ Y := by
      intro i hi; by_contra hiY; simp only [Finset.mem_filter, patchSubset, hiY, ↓reduceDIte] at hi
      exact Bool.false_ne_true hi.2
    have hc := Finset.card_le_card hsub; omega
  · dsimp only [majOddFn]; apply decide_eq_true
    have hsub : Finset.univ \ Y ⊆ Finset.univ.filter fun i : Fin (2 * m + 1) =>
        patchSubset Y (fun _ => true) y i = true := by
      intro i hi; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, patchSubset] at hi ⊢
      simp [hi]
    have hc := Finset.card_le_card hsub
    have hds := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 * m + 1))) Y
    simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hds; omega
/-- **Lemma 1 (GHKK16, Explicit 0-BB FA-Tree `MAJ_{2m+1}` Barrier):**
For `m > 0` and `h : BoolFn n`, `f = h ⋄ MAJ_{2m+1}` has `gates(h) ≤ gates(f) ≤ gates(h) + B*n`
and `gates(f) - gates(f|_ρ) ≤ B*m` where `B = 5*(2m+1) + 4*ceil(log_2(2m+1))`. -/
theorem ghkk16_lemma1 {m n : Nat} (hm : 0 < m) (h : BoolFn n) :
    let g := majOddFn m; let bound := 5 * (2 * m + 1) + 4 * Nat.clog 2 (2 * m + 1)
    let f := gadgetComp h g
    minB2Gates g ≤ bound ∧ WeaklyMStable m g ∧
    (minB2Gates h ≤ minB2Gates f ∧ minB2Gates f ≤ minB2Gates h + bound * n) ∧
    ∀ ρ : Subst (n * (2 * m + 1)), ρ.R.card ≤ m →
      (minB2Gates f : ℝ) - (minB2Gates (restrictFn f ρ) : ℝ) ≤ (bound : ℝ) * (m : ℝ) := by
  have _ := hm
  have hg_le := le_trans (minB2Gates_le_size (majB2Circuit_computes m)) (majB2Circuit_size_le m)
  have hwk := majOddFn_weaklyMStable m; have hsand := gates_gadgetComp_sandwich h (weaklyMStable_surj hwk)
  refine ⟨hg_le, hwk, ⟨hsand.1, le_trans hsand.2 (Nat.add_le_add_left (Nat.mul_le_mul_right n hg_le) _)⟩,
    fun ρ hR => ?_⟩
  have ht1 := ghkk16_theorem1_repaired minB2GatesReal_literalConstSubadditive h hwk ρ hR
  dsimp only [minB2GatesReal] at ht1
  have hle_r : (minB2Gates (majOddFn m) : ℝ) ≤ (5 * (2 * m + 1) + 4 * Nat.clog 2 (2 * m + 1) : Nat) := by
    exact_mod_cast hg_le
  nlinarith

/-! ## Section 2: Pure-`Nat` Random `m`-Stability (`Lemma 2` & `Corollary 1`, `[GHKK16-E4]`) -/
private theorem muxB2_size_le (sel a b : B2Out) (base : Nat) : (muxB2 sel a b base).1.length ≤ 3 := by
  dsimp only [muxB2]; set r1 := mkGateFromOut .xorOp a b base
  set r2 := mkGateFromOut .andOp sel r1.2 (base + r1.1.length)
  have h1 : r1.1.length ≤ 1 := mkGateFromOut_length_le .xorOp a b base
  have h2 : r2.1.length ≤ 1 := mkGateFromOut_length_le .andOp sel r1.2 (base + r1.1.length)
  have h3 : (mkGateFromOut .xorOp a r2.2 (base + r1.1.length + r2.1.length)).1.length ≤ 1 :=
    mkGateFromOut_length_le _ _ _ _
  simp only [List.length_append]; omega
/-- Upper bound `(shannonB2Circuit f).size ≤ 3 * (2^n - 1)` for every `f : BoolFn n`. -/
theorem shannonB2Circuit_size_le : ∀ {n : Nat} (f : BoolFn n), (shannonB2Circuit f).size ≤ 3 * (2 ^ n - 1)
  | 0, f => by simp [shannonB2Circuit, B2Circuit.size]
  | n + 1, f => by
      dsimp only [shannonB2Circuit, B2Circuit.size]
      set wires := List.ofFn fun i : Fin n => B2Out.wire (i.val + 1) false
      set r0 := inlineB2Circuit (n + 1) (shannonB2Circuit fun x => f (Fin.cons false x)) wires
      set r1 := inlineB2Circuit (n + 1 + r0.1.length) (shannonB2Circuit fun x => f (Fin.cons true x)) wires
      have h0 : r0.1.length ≤ (shannonB2Circuit fun x => f (Fin.cons false x)).size :=
        inlineB2Circuit_size_le (n + 1) (shannonB2Circuit fun x => f (Fin.cons false x)) wires
      have h1 : r1.1.length ≤ (shannonB2Circuit fun x => f (Fin.cons true x)).size :=
        inlineB2Circuit_size_le (n + 1 + r0.1.length) (shannonB2Circuit fun x => f (Fin.cons true x)) wires
      have hm : (muxB2 (.wire 0 false) r0.2 r1.2 (n + 1 + r0.1.length + r1.1.length)).1.length ≤ 3 :=
        muxB2_size_le (.wire 0 false) r0.2 r1.2 (n + 1 + r0.1.length + r1.1.length)
      have ih0 := shannonB2Circuit_size_le fun x => f (Fin.cons false x)
      have ih1 := shannonB2Circuit_size_le fun x => f (Fin.cons true x)
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      rw [List.length_append, List.length_append, Nat.pow_succ]; omega
private theorem nat_add_pow_bern (a b : Nat) : ∀ n : Nat, a ^ n + n * b * a ^ (n - 1) ≤ (a + b) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := nat_add_pow_bern a b n; rcases n with _ | n'; simp
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hhmul : (a + b) * (a ^ (n' + 1) + (n' + 1) * b * a ^ n') ≤ (a + b) ^ (n' + 2) := by
        simpa [Nat.pow_succ'] using Nat.mul_le_mul_left (a + b) ih
      have ha1 : a * a ^ (n' + 1) = a ^ (n' + 2) := by rw [Nat.pow_succ a (n' + 1), Nat.mul_comm]
      have ha2 : a * ((n' + 1) * b * a ^ n') = (n' + 1) * b * a ^ (n' + 1) := by rw [Nat.pow_succ a n']; ring
      have hmain : a ^ (n' + 2) + (n' + 2) * b * a ^ (n' + 1) ≤ (a + b) * (a ^ (n' + 1) + (n' + 1) * b * a ^ n') := by
        calc a ^ (n' + 2) + (n' + 2) * b * a ^ (n' + 1)
            = a * a ^ (n' + 1) + a * ((n' + 1) * b * a ^ n') + b * a ^ (n' + 1) := by rw [ha1, ha2]; ring
          _ ≤ a * a ^ (n' + 1) + a * ((n' + 1) * b * a ^ n') + b * a ^ (n' + 1) + b * ((n' + 1) * b * a ^ n') :=
              Nat.le_add_right _ _
          _ = (a + b) * (a ^ (n' + 1) + (n' + 1) * b * a ^ n') := by ring
      exact le_trans hmain hhmul
private theorem three_mul_pow_le (C : Nat) (hC : 4 ≤ C) : 3 * (C - 2) ^ C ≤ C ^ C := by
  have hb := nat_add_pow_bern (C - 2) 2 C; rw [Nat.sub_add_cancel (by omega)] at hb
  have h1 : 2 * (C - 2) ^ C ≤ C * 2 * (C - 2) ^ (C - 1) := by
    have hp : (C - 2) ^ C = (C - 2) ^ (C - 1) * (C - 2) := by
      calc (C - 2) ^ C = (C - 2) ^ (C - 1 + 1) := congrArg ((C - 2) ^ ·) (by omega)
        _ = (C - 2) ^ (C - 1) * (C - 2) := Nat.pow_succ _ _
    calc 2 * (C - 2) ^ C = (C - 2) ^ (C - 1) * (2 * (C - 2)) := by rw [hp]; ac_rfl
      _ ≤ (C - 2) ^ (C - 1) * (C * 2) := Nat.mul_le_mul_left _ (by omega)
      _ = C * 2 * (C - 2) ^ (C - 1) := by ac_rfl
  omega
private theorem pow_sub_two_le (B : Nat) (hB : 2 ≤ B) : ∀ s : Nat, 1 ≤ s → (B - 2) ^ s ≤ B ^ s - 2
  | 0, h => by cases h | 1, _ => by simp
  | s + 2, _ => by
      have ih := pow_sub_two_le B hB (s + 1) (by omega)
      have hpow : 2 ≤ B ^ (s + 1) := le_trans hB (Nat.le_self_pow (by omega) B)
      have hmul : (B - 2) ^ (s + 1) * (B - 2) ≤ (B ^ (s + 1) - 2) * (B - 2) := Nat.mul_le_mul_right _ ih
      rw [Nat.pow_succ (B - 2) (s + 1), Nat.pow_succ B (s + 1)]; refine le_trans hmul (Nat.le_sub_of_add_le ?_)
      rcases Nat.exists_eq_add_of_le hpow with ⟨P', hP'⟩; rcases Nat.exists_eq_add_of_le hB with ⟨B', hB'⟩
      rw [hP', hB']; simp only [Nat.add_sub_cancel_left]; nlinarith
/-- Explicit `O(2^m)` block width `randK m = 2 * 2^(m+1) + m + 4` guaranteeing random `m`-stability. -/
def randK (m : Nat) : Nat := 2 * 2 ^ (m + 1) + m + 4
/-- `randK m ≤ 9 * 2 ^ m` (`O(2^m)`) and `m + 1 ≤ randK m`. -/
theorem randK_bounds (m : Nat) : m + 1 ≤ randK m ∧ randK m ≤ 9 * 2 ^ m := by
  have hm : m + 1 ≤ 2 ^ (m + 1) := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2))
  have hp : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hm2 : m + 4 ≤ 5 * 2 ^ m := by
    induction m with | zero => simp | succ k ih => rw [Nat.pow_succ]; omega
  dsimp only [randK]; rw [Nat.pow_succ]; omega
section RandomStability
open Classical
private theorem badPair_card_le {k m : Nat} (hmk : m + 1 ≤ k) (Y : Finset (Fin k))
    (hY : Y.card ≤ m + 1) (y₀ : Fin k) (hy₀ : y₀ ∈ Y) :
    (Finset.univ.filter fun g : BoolFn k => ¬ ∃ (τ : {j : Fin k // j ∉ Y} → Bool) (neg : Bool),
      ∀ y : {j : Fin k // j ∈ Y} → Bool, g (patchSubset Y τ y) = xor (y ⟨y₀, hy₀⟩) neg).card ≤
      (2 ^ (2 ^ (m + 1)) - 2) ^ (2 ^ (k - (m + 1))) := by
  let H := ({j : Fin k // j ∈ Y} → Bool) → Bool
  let h0 : H := fun y => y ⟨y₀, hy₀⟩; let h1 : H := fun y => !(y ⟨y₀, hy₀⟩)
  have h01 : h0 ≠ h1 := fun heq => by have hv := congrFun heq (fun _ => false); simp [h0, h1] at hv
  let S : Finset H := {h0, h1}; have hSc : S.card = 2 := Finset.card_pair h01
  let BadH := {h : H // h ∉ S}
  have hH_card : Fintype.card H = 2 ^ (2 ^ Y.card) := by simp [H]
  have hBadH : Fintype.card BadH = 2 ^ (2 ^ Y.card) - 2 := by
    change Fintype.card {h : H // h ∉ S} = _
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hSc, hH_card]
  let badG := Finset.univ.filter fun g : BoolFn k => ¬ ∃ (τ : {j : Fin k // j ∉ Y} → Bool) (neg : Bool),
    ∀ y : {j : Fin k // j ∈ Y} → Bool, g (patchSubset Y τ y) = xor (y ⟨y₀, hy₀⟩) neg
  let mapG : badG → ({j : Fin k // j ∉ Y} → Bool) → BadH := fun g τ =>
    ⟨fun y => g.val (patchSubset Y τ y), fun hm => by
      have hg := (Finset.mem_filter.mp g.property).2; apply hg; refine ⟨τ, ?_⟩
      rcases Finset.mem_insert.mp hm with heq | hm2
      · refine ⟨false, fun y => by simpa [Bool.xor_false, h0] using congrFun heq y⟩
      · rcases Finset.mem_singleton.mp hm2 with heq
        refine ⟨true, fun y => by simpa [Bool.xor_true, h1] using congrFun heq y⟩⟩
  have hinj : Function.Injective mapG := fun g₁ g₂ heq => by
    apply Subtype.ext; funext x
    let τ : {j : Fin k // j ∉ Y} → Bool := fun j => x j.val
    let y : {j : Fin k // j ∈ Y} → Bool := fun j => x j.val
    have hx : patchSubset Y τ y = x := by funext j; dsimp [patchSubset, τ, y]; split_ifs <;> rfl
    rw [← hx]; exact congrFun (congrArg Subtype.val (congrFun heq τ)) y
  have hcard_le : badG.card ≤ (2 ^ (2 ^ Y.card) - 2) ^ (2 ^ (k - Y.card)) := by
    rw [← Fintype.card_coe badG]
    calc Fintype.card badG ≤ Fintype.card (({j : Fin k // j ∉ Y} → Bool) → BadH) :=
          Fintype.card_le_of_injective mapG hinj
      _ = (Fintype.card BadH) ^ (Fintype.card ({j : Fin k // j ∉ Y} → Bool)) := Fintype.card_fun
      _ = (2 ^ (2 ^ Y.card) - 2) ^ (2 ^ (k - Y.card)) := by
          rw [hBadH, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
            Fintype.card_coe, Fintype.card_fin]
  have hrpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨y₀, hy₀⟩
  have hB : 2 ≤ 2 ^ (2 ^ Y.card) := by
    have : 1 ≤ 2 ^ Y.card := Nat.one_le_pow _ _ (by omega); exact Nat.le_self_pow (by omega) 2
  have hdiff : k - Y.card = (m + 1 - Y.card) + (k - (m + 1)) := by omega
  have hpow_split : 2 ^ (k - Y.card) = 2 ^ (m + 1 - Y.card) * 2 ^ (k - (m + 1)) := by rw [hdiff, Nat.pow_add]
  have hs := pow_sub_two_le (2 ^ (2 ^ Y.card)) hB (2 ^ (m + 1 - Y.card)) (Nat.one_le_pow _ _ (by omega))
  have hBpow : (2 ^ (2 ^ Y.card)) ^ (2 ^ (m + 1 - Y.card)) = 2 ^ (2 ^ (m + 1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]; congr 2; omega
  rw [hBpow] at hs; refine le_trans hcard_le ?_; rw [hpow_split, Nat.pow_mul]; exact Nat.pow_le_pow_left hs _
/-- **Lemma 2 (GHKK16, Pure-`Nat` Random `m`-Stability, `[GHKK16-E4]`):**
For every `m` and `k = randK m = O(2^m)`, an `m`-stable Boolean function `g : BoolFn k` exists
via pure-`Nat` union-bound counting without real logs. -/
theorem ghkk16_lemma2 (m : Nat) : ∃ g : BoolFn (randK m), MStable m g := by
  let k := randK m; have hkb := randK_bounds m
  let badPair : Finset (Fin k) × Fin k → Finset (BoolFn k) := fun p =>
    Finset.univ.filter fun g : BoolFn k =>
      if hp : p.2 ∈ p.1 then ¬ ∃ (τ : {j : Fin k // j ∉ p.1} → Bool) (neg : Bool),
        ∀ y : {j : Fin k // j ∈ p.1} → Bool, g (patchSubset p.1 τ y) = xor (y ⟨p.2, hp⟩) neg
      else False
  let pairs := Finset.univ.filter fun p : Finset (Fin k) × Fin k => p.1.card ≤ m + 1 ∧ p.2 ∈ p.1
  let badAll := pairs.biUnion badPair
  have hpair_le : ∀ p ∈ pairs, (badPair p).card ≤ (2 ^ (2 ^ (m + 1)) - 2) ^ (2 ^ (k - (m + 1))) := by
    intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simpa only [badPair, hp.2, ↓reduceDIte] using badPair_card_le hkb.1 p.1 hp.1 p.2 hp.2
  have hunion : badAll.card ≤ pairs.card * (2 ^ (2 ^ (m + 1)) - 2) ^ (2 ^ (k - (m + 1))) :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_card_nsmul pairs _ _ hpair_le)
  have hp_le : pairs.card ≤ 2 ^ k * k := by
    calc pairs.card ≤ Fintype.card (Finset (Fin k) × Fin k) := Finset.card_le_univ _
      _ = 2 ^ k * k := by simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
  set d := 2 ^ (m + 1); set C := 2 ^ d
  have hd2 : 2 ≤ d := by dsimp [d]; rw [Nat.pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega); omega
  have hC4 : 4 ≤ C := by dsimp [C]; exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hd2)
  have hthree := three_mul_pow_le C hC4
  have hk_eq : k - (m + 1) = d + (d + 3) := by dsimp [k, randK, d]; omega
  have hexp : 2 ^ (k - (m + 1)) = C * 2 ^ (d + 3) := by dsimp only [C]; rw [hk_eq, Nat.pow_add]
  have hpow3 : 3 ^ (2 ^ (d + 3)) * (C - 2) ^ (2 ^ (k - (m + 1))) ≤ 2 ^ (2 ^ k) := by
    rw [hexp, Nat.pow_mul, ← Nat.mul_pow]
    calc (3 * (C - 2) ^ C) ^ (2 ^ (d + 3)) ≤ (C ^ C) ^ (2 ^ (d + 3)) := Nat.pow_le_pow_left hthree _
      _ = (2 ^ d) ^ (C * 2 ^ (d + 3)) := by rw [← Nat.pow_mul]
      _ = 2 ^ (2 ^ k) := by rw [← Nat.pow_mul, ← hexp]; congr 1; rw [← Nat.pow_add]; congr 1; omega
  have hm_lt_d : m + 1 < d := Nat.lt_pow_self (by omega : 1 < 2)
  have hk_lt_2d : 2 * k < 2 ^ (d + 3) := by
    have aux : ∀ z : Nat, 2 ≤ z → 2 * z ≤ 2 ^ z := fun z hz => by
      induction z with | zero => omega | succ z ih =>
        rcases z with _ | _ | z'' <;> [omega; decide;
          (have hp : 1 ≤ 2 ^ (z'' + 2) := Nat.one_le_pow _ _ (by omega)
           have hstep : 2 ^ (z'' + 3) = 2 * 2 ^ (z'' + 2) := Nat.pow_succ'; have := ih (by omega); omega)]
    have h2d : 2 * d ≤ 2 ^ d := aux d hd2; have hk_le : k ≤ 3 * d + 2 := by dsimp [k, randK]; omega
    rw [Nat.pow_add]; omega
  have hk_strict : pairs.card < 3 ^ (2 ^ (d + 3)) := by
    have hk1 : k < 2 ^ k := Nat.lt_pow_self (by omega : 1 < 2)
    have hk2 : 2 ^ k * k < 2 ^ (2 * k) := by
      rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_left hk1 (Nat.pow_pos (by omega))
    have h23 : 2 ^ (2 ^ (d + 3)) ≤ 3 ^ (2 ^ (d + 3)) := Nat.pow_le_pow_left (by omega) _
    exact lt_of_le_of_lt hp_le (lt_of_lt_of_le (lt_trans hk2 (Nat.pow_lt_pow_right (by omega) hk_lt_2d)) h23)
  have hpos_C : 0 < (C - 2) ^ (2 ^ (k - (m + 1))) := Nat.pow_pos (by omega)
  have hlt_all : badAll.card < 2 ^ (2 ^ k) :=
    lt_of_le_of_lt hunion (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk_strict hpos_C) hpow3)
  have hcard_fn : Fintype.card (BoolFn k) = 2 ^ (2 ^ k) := by simp [BoolFn]
  have hne : (Finset.univ \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hc := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, hcard_fn] at hc; omega
  obtain ⟨g, hg⟩ := hne; refine ⟨g, fun Y y₀ hY hy₀ => ?_⟩; by_contra hnot; apply (Finset.mem_sdiff.mp hg).2
  refine Finset.mem_biUnion.mpr ⟨(Y, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY, hy₀⟩, ?_⟩
  simp only [badPair, Finset.mem_filter, Finset.mem_univ, hy₀, ↓reduceDIte, true_and]; exact hnot
end RandomStability
/-- **Corollary 1 (GHKK16, `O(n)` `μ_α` Barrier from Random `m`-Stability, `[GHKK16-E4]`):**
For every `m`, there exist `k ≤ 9 * 2^m` and an `m`-stable `g : BoolFn k` with `gates(g) ≤ 3 * 2^k`
such that `h ⋄ g` satisfies the gate sandwich and `μ_α(f) - μ_α(f|_ρ) ≤ m(gates(g) + α)`. -/
theorem ghkk16_corollary1 (m : Nat) :
    ∃ (k : Nat) (g : BoolFn k), m + 1 ≤ k ∧ k ≤ 9 * 2 ^ m ∧ MStable m g ∧ minB2Gates g ≤ 3 * 2 ^ k ∧
      ∀ {n : Nat} (h : BoolFn n),
        (minB2Gates h ≤ minB2Gates (gadgetComp h g) ∧
         minB2Gates (gadgetComp h g) ≤ minB2Gates h + minB2Gates g * n) ∧
        ∀ {α : ℝ}, 0 ≤ α → ∀ ρ : Subst (n * k), ρ.R.card ≤ m →
          fnMuAlpha α (gadgetComp h g) - fnMuAlpha α (restrictFn (gadgetComp h g) ρ) ≤
            (m : ℝ) * ((minB2Gates g : ℝ) + α) := by
  obtain ⟨g, hg⟩ := ghkk16_lemma2 m; have hkb := randK_bounds m
  have hg_sz : minB2Gates g ≤ 3 * 2 ^ (randK m) :=
    le_trans (minB2Gates_le_size (shannonB2Circuit_computes g))
      (le_trans (shannonB2Circuit_size_le g) (Nat.mul_le_mul_left 3 (Nat.sub_le _ 1)))
  exact ⟨randK m, g, hkb.1, hkb.2, hg, hg_sz,
    fun h => ⟨gates_gadgetComp_sandwich h (mStable_surj hkb.1 hg), fun hα ρ hR =>
      ghkk16_theorem2_repaired hkb.1 hα h hg ρ hR⟩⟩

/-! ## Section 3: Deterministic `O(m^2)` Walsh–Hadamard `B_2` Circuits (`Lemma 3` & `Cor 2`, `[GHKK16-E3]`) -/
/-- Explicit computable map `Fin (2^t) → (Fin t → Bool)` (LSB first). -/
def natToBVec : (t : Nat) → Fin (2 ^ t) → (Fin t → Bool)
  | 0, _ => Fin.elim0
  | t + 1, x => Fin.cons (x.val % 2 == 1) (natToBVec t ⟨x.val / 2, by rw [Nat.pow_succ'] at x; omega⟩)
/-- Explicit computable inverse `(Fin t → Bool) → Fin (2^t)`. -/
def bVecToFin : (t : Nat) → (Fin t → Bool) → Fin (2 ^ t)
  | 0, _ => ⟨0, by simp⟩
  | t + 1, v => ⟨(if v 0 then 1 else 0) + 2 * (bVecToFin t (Fin.tail v)).val, by
      have h := (bVecToFin t (Fin.tail v)).isLt; rw [Nat.pow_succ']; split_ifs <;> omega⟩
private theorem natToBVec_bVecToFin : ∀ (t : Nat) (v : Fin t → Bool), natToBVec t (bVecToFin t v) = v
  | 0, v => funext fun i => Fin.elim0 i
  | t + 1, v => by
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · rcases Bool.eq_false_or_eq_true (v 0) with h | h <;> simp [natToBVec, bVecToFin, h]
      · have hval : ((bVecToFin (t + 1) v).val / 2) = (bVecToFin t (Fin.tail v)).val := by
          dsimp only [bVecToFin]; by_cases hv : v 0 = true <;> simp [hv]; omega
        simp only [natToBVec, Fin.cons_succ]
        rw [show (⟨(bVecToFin (t + 1) v).val / 2, _⟩ : Fin (2 ^ t)) = bVecToFin t (Fin.tail v) from Fin.ext hval]
        exact congrFun (natToBVec_bVecToFin t (Fin.tail v)) j
private theorem bVecToFin_natToBVec : ∀ (t : Nat) (x : Fin (2 ^ t)), bVecToFin t (natToBVec t x) = x
  | 0, x => Fin.ext (by have := x.isLt; simp at this; omega)
  | t + 1, x => by
      apply Fin.ext; simp only [bVecToFin, natToBVec, Fin.cons_zero, Fin.tail_cons, bVecToFin_natToBVec]
      have hm : x.val % 2 = 0 ∨ x.val % 2 = 1 := Nat.mod_two_eq_zero_or_one x.val
      rcases hm with h | h <;> simp [h] <;> omega
/-- Computable equivalence `Fin (2^t) ≃ (Fin t → Bool)`. -/
def bVecEquiv (t : Nat) : Fin (2 ^ t) ≃ (Fin t → Bool) :=
  ⟨natToBVec t, bVecToFin t, bVecToFin_natToBVec t, natToBVec_bVecToFin t⟩
/-- Inner product bit `⟨u, v⟩ mod 2` over `GF(2)^t`. -/
def dotBit (t : Nat) (u v : Fin t → Bool) : Bool :=
  (List.finRange t).foldl (fun acc b => xor acc (u b && v b)) false
/-- Walsh–Hadamard codeword `C(i)_j` over `{0,1}^{2^t}`. -/
def whCodeword (t : Nat) (i j : Fin (2 ^ t)) : Bool := dotBit t (bVecEquiv t i) (bVecEquiv t j)
/-- Hamming distance between two Boolean vectors on `Fin n`. -/
def hammingDistB {n : Nat} (x y : Fin n → Bool) : Nat := (Finset.univ.filter fun j : Fin n => x j != y j).card
private theorem foldl_xor_init {α : Type} (acc : Bool) (l : List α) (f : α → Bool) :
    l.foldl (fun a b => xor a (f b)) acc = xor acc (l.foldl (fun a b => xor a (f b)) false) := by
  induction l generalizing acc with | nil => simp | cons x xs ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, ih (xor false (f x))]; cases acc <;> cases f x <;> simp
private theorem foldl_xor_pair {α : Type} (l : List α) (f g : α → Bool) (a b : Bool) :
    (l.foldl (fun acc x => xor acc (f x)) a != l.foldl (fun acc x => xor acc (g x)) b) =
      xor (a != b) (l.foldl (fun acc x => xor acc (f x != g x)) false) := by
  induction l generalizing a b with | nil => simp | cons y ys ih =>
    simp only [List.foldl_cons]; rw [ih, foldl_xor_init (xor false (f y != g y))]
    cases a <;> cases b <;> cases f y <;> cases g y <;> simp
private theorem foldl_xor_flip_at {α : Type} [DecidableEq α] (l : List α) (h : α → Bool) (b₀ : α)
    (hmem : b₀ ∈ l) (hnd : l.Nodup) :
    l.foldl (fun acc x => xor acc (if x = b₀ then !(h x) else h x)) false =
      !(l.foldl (fun acc x => xor acc (h x)) false) := by
  induction l with | nil => cases hmem | cons x xs ih =>
    rw [List.nodup_cons] at hnd; simp only [List.foldl_cons]
    rw [foldl_xor_init, foldl_xor_init (xor false (h x))]
    by_cases hx : x = b₀
    · subst hx
      have heq : xs.foldl (fun acc y => xor acc (if y = x then !(h y) else h y)) false =
          xs.foldl (fun acc y => xor acc (h y)) false := by
        apply List.foldl_ext; intro _ y hy; simp [show y ≠ x from fun h => hnd.1 (h ▸ hy)]
      rw [heq]; simp
    · have hmem' : b₀ ∈ xs := (List.mem_cons.mp hmem).elim (fun h => absurd h.symm hx) id
      rw [ih hmem' hnd.2]; simp [hx]
private theorem dotBit_flip (t : Nat) (u₁ u₂ v : Fin t → Bool) (b₀ : Fin t) (hne : u₁ b₀ ≠ u₂ b₀) :
    (dotBit t u₁ (Function.update v b₀ (!(v b₀))) != dotBit t u₂ (Function.update v b₀ (!(v b₀)))) =
      !(dotBit t u₁ v != dotBit t u₂ v) := by
  dsimp only [dotBit]; rw [foldl_xor_pair, foldl_xor_pair]; simp only [Bool.false_xor]
  have hfun : (fun acc (b : Fin t) =>
      xor acc ((u₁ b && Function.update v b₀ (!(v b₀)) b) != (u₂ b && Function.update v b₀ (!(v b₀)) b))) =
      fun acc b => xor acc (if b = b₀ then !((u₁ b && v b) != (u₂ b && v b))
        else ((u₁ b && v b) != (u₂ b && v b))) := by
    funext acc b; congr 1; by_cases hb : b = b₀
    · subst hb; simp only [Function.update_self, ↓reduceIte]
      rcases Bool.eq_false_or_eq_true (u₁ b) with hu1 | hu1 <;>
        rcases Bool.eq_false_or_eq_true (u₂ b) with hu2 | hu2 <;>
        rcases Bool.eq_false_or_eq_true (v b) with hv | hv <;> simp_all
    · simp only [Function.update_of_ne hb, hb, ↓reduceIte]
  rw [hfun]; exact foldl_xor_flip_at (List.finRange t) _ b₀ (List.mem_finRange b₀) (List.nodup_finRange t)
/-- Any two distinct Walsh–Hadamard codewords in `{0,1}^{2^t}` (`t ≥ 1`) have distance `2^(t - 1)`. -/
theorem hadamard_dist {t : Nat} (ht : 1 ≤ t) {i₁ i₂ : Fin (2 ^ t)} (hne : i₁ ≠ i₂) :
    hammingDistB (whCodeword t i₁) (whCodeword t i₂) = 2 ^ (t - 1) := by
  have hu : bVecEquiv t i₁ ≠ bVecEquiv t i₂ := fun heq => hne ((bVecEquiv t).injective heq)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin t, bVecEquiv t i₁ b₀ ≠ bVecEquiv t i₂ b₀ := by
    by_contra h; apply hu; funext b; exact not_not.mp fun hn => h ⟨b, hn⟩
  let flip : Fin (2 ^ t) → Fin (2 ^ t) := fun j =>
    (bVecEquiv t).symm (Function.update (bVecEquiv t j) b₀ (!(bVecEquiv t j b₀)))
  have hflip_inv : ∀ j, flip (flip j) = j := fun j => by
    dsimp only [flip]; rw [Equiv.apply_symm_apply]
    have : Function.update (Function.update (bVecEquiv t j) b₀ (!(bVecEquiv t j b₀))) b₀
        (!Function.update (bVecEquiv t j) b₀ (!(bVecEquiv t j b₀)) b₀) = bVecEquiv t j := by
      funext b; by_cases hb : b = b₀ <;> simp [hb]
    rw [this, Equiv.symm_apply_apply]
  let S := Finset.univ.filter fun j : Fin (2 ^ t) => whCodeword t i₁ j != whCodeword t i₂ j
  let Sc := Finset.univ.filter fun j : Fin (2 ^ t) => !(whCodeword t i₁ j != whCodeword t i₂ j)
  have hflip_mem : ∀ j, j ∈ S ↔ flip j ∈ Sc := fun j => by
    simp only [S, Sc, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [whCodeword, flip]; rw [Equiv.apply_symm_apply, dotBit_flip t _ _ _ b₀ hb₀]
    cases (dotBit t (bVecEquiv t i₁) (bVecEquiv t j) != dotBit t (bVecEquiv t i₂) (bVecEquiv t j)) <;> simp
  have hbij : S.card = Sc.card := Finset.card_nbij flip (fun j hj => (hflip_mem j).mp hj)
    (fun a _ b _ h => by have := congrArg flip h; rwa [hflip_inv, hflip_inv] at this)
    fun j hj => ⟨flip j, (hflip_mem (flip j)).mpr (by simpa [hflip_inv] using hj), hflip_inv j⟩
  have hsum : S.card + Sc.card = 2 ^ t := by
    have hdisj : Disjoint S Sc := Finset.disjoint_filter.mpr fun j _ h1 h2 => by simp_all
    have hun : S ∪ Sc = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S, Sc]
      cases (whCodeword t i₁ j != whCodeword t i₂ j) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
  have hp : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  dsimp only [hammingDistB]; change S.card = _; omega
private theorem hammingDistB_triangle {n : Nat} (x y z : Fin n → Bool) :
    hammingDistB x z ≤ hammingDistB x y + hammingDistB y z := by
  have hsub : (Finset.univ.filter fun j => x j != z j) ⊆
      (Finset.univ.filter fun j => x j != y j) ∪ (Finset.univ.filter fun j => y j != z j) := by
    intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases Bool.eq_false_or_eq_true (x j) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y j) with hy | hy <;>
      rcases Bool.eq_false_or_eq_true (z j) with hz | hz <;> simp_all
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
private theorem hammingDistB_symm {n : Nat} (x y : Fin n → Bool) : hammingDistB x y = hammingDistB y x := by
  dsimp only [hammingDistB]; congr 1; ext j; simp [bne_comm]
/-- Recursive argmin over candidate codeword indices `rem`, matching `whTournament` structurally. -/
def argminCodewords {t : Nat} (x : Fin (2 ^ t) → Bool) (best : Fin (2 ^ t)) :
    List (Fin (2 ^ t)) → Fin (2 ^ t)
  | [] => best
  | i :: rest =>
      let best' := if hammingDistB x (whCodeword t i) < hammingDistB x (whCodeword t best) then i else best
      argminCodewords x best' rest
private theorem argminCodewords_spec {t : Nat} (x : Fin (2 ^ t) → Bool) (best : Fin (2 ^ t))
    (rem : List (Fin (2 ^ t))) :
    hammingDistB x (whCodeword t (argminCodewords x best rem)) ≤ hammingDistB x (whCodeword t best) ∧
    ∀ i ∈ rem, hammingDistB x (whCodeword t (argminCodewords x best rem)) ≤ hammingDistB x (whCodeword t i) := by
  induction rem generalizing best with
  | nil => exact ⟨le_refl _, fun _ hi => by cases hi⟩
  | cons a rest ih =>
      dsimp only [argminCodewords]
      set best' := if hammingDistB x (whCodeword t a) < hammingDistB x (whCodeword t best) then a else best
      have hih := ih best'
      have hle_b : hammingDistB x (whCodeword t best') ≤ hammingDistB x (whCodeword t best) ∧
          hammingDistB x (whCodeword t best') ≤ hammingDistB x (whCodeword t a) := by
        dsimp only [best']; split_ifs <;> omega
      refine ⟨le_trans hih.1 hle_b.1, fun i hi => (List.mem_cons.mp hi).elim
        (fun e => e ▸ le_trans hih.1 hle_b.2) (hih.2 i)⟩
/-- Nearest-codeword Walsh–Hadamard selector function `whFn t : BoolFn (2^t)`: outputs `x_{i*}`. -/
def whFn (t : Nat) : BoolFn (2 ^ t) := fun x =>
  match List.finRange (2 ^ t) with | [] => false | i₀ :: rest => x (argminCodewords x i₀ rest)
/-- `whFn t` is `m`-stable whenever `4 * (m + 2) ≤ 2^t`. -/
theorem whFn_mStable {t m : Nat} (h4 : 4 * (m + 2) ≤ 2 ^ t) : MStable m (whFn t) := by
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp at h4; omega
    · exact ht_pos
  intro Y y₀ hY hy₀; refine ⟨fun j => whCodeword t y₀ j.val, false, fun y => ?_⟩
  set x := patchSubset Y (fun j => whCodeword t y₀ j.val) y
  have hdist0 : hammingDistB x (whCodeword t y₀) ≤ m + 1 := by
    have hsub : (Finset.univ.filter fun j => x j != whCodeword t y₀ j) ⊆ Y := by
      intro j hj; by_contra hjY; simp [x, patchSubset, hjY] at hj
    exact le_trans (Finset.card_le_card hsub) hY
  have hstrict : ∀ i : Fin (2 ^ t), i ≠ y₀ →
      hammingDistB x (whCodeword t y₀) < hammingDistB x (whCodeword t i) := fun i hne => by
    have hd := hadamard_dist ht1 hne.symm
    have htri := hammingDistB_triangle (whCodeword t y₀) x (whCodeword t i)
    rw [hd, hammingDistB_symm (whCodeword t y₀) x] at htri
    have hp : 2 * 2 ^ (t - 1) = 2 ^ t := by rw [← Nat.pow_succ']; congr 1; omega
    omega
  dsimp only [whFn]; have hne : (List.finRange (2 ^ t)).length = 2 ^ t := List.length_finRange
  match hfr : List.finRange (2 ^ t) with
  | [] => rw [hfr] at hne; simp at hne; omega
  | i₀ :: rest =>
      set iStar := argminCodewords x i₀ rest
      have hmin : hammingDistB x (whCodeword t iStar) ≤ hammingDistB x (whCodeword t y₀) := by
        have hy_mem : y₀ ∈ i₀ :: rest := hfr ▸ List.mem_finRange y₀
        have hs := argminCodewords_spec x i₀ rest
        rcases List.mem_cons.mp hy_mem with rfl | hr; exact hs.1; exact hs.2 y₀ hr
      have hi_eq : argminCodewords x i₀ rest = y₀ := by
        by_contra hne; exact absurd (hstrict iStar hne) (Nat.not_lt.mpr hmin)
      dsimp only; rw [hi_eq]; simp [x, patchSubset, hy₀]
private theorem cmpLt_step_iff (Ex Ey : Nat) (bx byy ax : Bool) :
    (Ex < Ey ∨ Ex = Ey ∧ (if (bx != byy) = true then byy else ax) = true) ↔
      (bx.toNat + 2 * Ex < byy.toNat + 2 * Ey ∨ bx.toNat + 2 * Ex = byy.toNat + 2 * Ey ∧ ax = true) := by
  rcases lt_trichotomy Ex Ey with h | rfl | h
  · refine ⟨fun _ => Or.inl ?_, fun _ => Or.inl h⟩; cases bx <;> cases byy <;> simp <;> omega
  · cases bx <;> cases byy <;> simp
  · constructor <;> intro h1 <;> exfalso
    · rcases h1 with h1 | ⟨h1, _⟩ <;> omega
    · rcases h1 with h1 | ⟨h1, _⟩ <;> cases bx <;> cases byy <;> simp at h1 <;> omega
/-- Bitwise unsigned `<` comparator helper (`evalBitsNat a < evalBitsNat b`), `≤ 4 * a.length` gates. -/
def cmpLtAux : List B2Out → List B2Out → B2Out → Nat → List B2Gate × B2Out
  | [], _, acc, _ => ([], acc)
  | _, [], acc, _ => ([], acc)
  | x :: xs, y :: ys, acc, base =>
      let neq := mkGateFromOut .xorOp x y base; let m := muxB2 neq.2 acc y (base + neq.1.length)
      let tail := cmpLtAux xs ys m.2 (base + neq.1.length + m.1.length); (neq.1 ++ m.1 ++ tail.1, tail.2)
/-- `≤ 4`-gate-per-bit unsigned `<` comparator on equal-width LSB-first `B2Out` lists. -/
def cmpLtB2 (a b : List B2Out) (base : Nat) : List B2Gate × B2Out := cmpLtAux a b (.const false) base
private theorem cmpLtAux_spec : ∀ (a b : List B2Out) (acc : B2Out) (vals : Word),
    a.length = b.length → (∀ o ∈ a, o.valid vals.length = true) →
    (∀ o ∈ b, o.valid vals.length = true) → acc.valid vals.length = true →
    let res := cmpLtAux a b acc vals.length
    res.1.length ≤ 4 * a.length ∧ GatesValid vals.length res.1 ∧
    res.2.valid (vals.length + res.1.length) = true ∧
    (res.2.eval (evalB2Gates res.1 vals) = true ↔
      evalBitsNat a vals < evalBitsNat b vals ∨ (evalBitsNat a vals = evalBitsNat b vals ∧ acc.eval vals = true))
  | [], [], acc, vals, _, _, _, hacc => ⟨by simp [cmpLtAux], (fun _ hi => by cases hi), hacc,
      by simp [cmpLtAux, evalBitsNat, evalB2Gates]⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, acc, vals, hlen, ha, hb, hacc => by
      dsimp only [cmpLtAux]; have hx := ha x List.mem_cons_self; have hy := hb y List.mem_cons_self
      set neq := mkGateFromOut .xorOp x y vals.length
      set v1 := evalB2Gates neq.1 vals; have hv1 : v1.length = vals.length + neq.1.length := evalB2Gates_length _ _
      have hy1 := b2Out_valid_mono (Nat.le_add_right vals.length neq.1.length) hy
      have hacc1 := b2Out_valid_mono (Nat.le_add_right vals.length neq.1.length) hacc
      have hneq_ov := mkGateFromOut_out_valid .xorOp hx hy
      have hm := muxB2_spec (vals := v1) (hv1 ▸ hneq_ov) (hv1 ▸ hacc1) (hv1 ▸ hy1); rw [hv1] at hm
      set m := muxB2 neq.2 acc y (vals.length + neq.1.length); set v2 := evalB2Gates m.1 v1
      have hv2 : v2.length = vals.length + neq.1.length + m.1.length := by
        dsimp [v2]; rw [evalB2Gates_length, hv1, Nat.add_assoc]
      have hlen' : xs.length = ys.length := by simp at hlen; exact hlen
      have hih := cmpLtAux_spec xs ys m.2 v2 hlen'
        (fun o ho => hv2 ▸ b2Out_valid_mono (b₂ := vals.length + neq.1.length + m.1.length) (by omega)
          (ha o (by simp [ho])))
        (fun o ho => hv2 ▸ b2Out_valid_mono (b₂ := vals.length + neq.1.length + m.1.length) (by omega)
          (hb o (by simp [ho]))) (hv2 ▸ hm.2.2.1)
      rw [hv2] at hih; set tl := cmpLtAux xs ys m.2 (vals.length + neq.1.length + m.1.length)
      have h1l : neq.1.length ≤ 1 := mkGateFromOut_length_le _ _ _ _
      have hg12 := gatesValid_append (mkGateFromOut_gates_valid (op := .xorOp) hx hy) hm.2.1
      refine ⟨by simp only [List.length_append, List.length_cons]; omega,
        gatesValid_append hg12 (by rw [List.length_append, ← Nat.add_assoc]; exact hih.2.1),
        by simp only [List.length_append, ← Nat.add_assoc]; exact hih.2.2.1, ?_⟩
      rw [evalB2Gates_append, evalB2Gates_append]; change (tl.2.eval (evalB2Gates tl.1 v2) = true) ↔ _
      rw [hih.2.2.2]
      have hxs_ev : evalBitsNat xs v2 = evalBitsNat xs vals := by
        dsimp [v2]; rw [← evalB2Gates_append]
        exact evalBitsNat_prefix xs (fun o ho => ha o (by simp [ho])) _ vals le_rfl
      have hys_ev : evalBitsNat ys v2 = evalBitsNat ys vals := by
        dsimp [v2]; rw [← evalB2Gates_append]
        exact evalBitsNat_prefix ys (fun o ho => hb o (by simp [ho])) _ vals le_rfl
      have hneq_ev : neq.2.eval v1 = B2Op.xorOp.eval (x.eval vals) (y.eval vals) := mkGateFromOut_eval .xorOp x y vals
      have hm_ev : m.2.eval v2 = if neq.2.eval v1 then y.eval v1 else acc.eval v1 := hm.2.2.2
      rw [hm_ev, hneq_ev, b2Out_eval_prefix hy neq.1 vals le_rfl, b2Out_eval_prefix hacc neq.1 vals le_rfl,
        hxs_ev, hys_ev]
      have hxor : B2Op.xorOp.eval (x.eval vals) (y.eval vals) = (x.eval vals != y.eval vals) := by
        cases x.eval vals <;> cases y.eval vals <;> rfl
      rw [hxor]; simp only [evalBitsNat]
      exact cmpLt_step_iff (evalBitsNat xs vals) (evalBitsNat ys vals) (x.eval vals) (y.eval vals) (acc.eval vals)
/-- Correctness, validity, and `≤ 4 * a.length` gate bound for `cmpLtB2`. -/
theorem cmpLtB2_spec {a b : List B2Out} {vals : Word} (hlen : a.length = b.length)
    (ha : ∀ o ∈ a, o.valid vals.length = true) (hb : ∀ o ∈ b, o.valid vals.length = true) :
    let res := cmpLtB2 a b vals.length
    res.1.length ≤ 4 * a.length ∧ GatesValid vals.length res.1 ∧
    res.2.valid (vals.length + res.1.length) = true ∧
    (res.2.eval (evalB2Gates res.1 vals) = true ↔ evalBitsNat a vals < evalBitsNat b vals) := by
  dsimp only [cmpLtB2]
  have h := cmpLtAux_spec a b (.const false) vals hlen ha hb rfl
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rw [h.2.2.2]; simp [B2Out.eval]
/-- Componentwise `3`-gate-per-bit multiplexer on equal-width `B2Out` vectors. -/
def muxVecB2 (sel : B2Out) : List B2Out → List B2Out → Nat → List B2Gate × List B2Out
  | [], _, _ => ([], [])
  | _, [], _ => ([], [])
  | a :: as, b :: bs, base =>
      let m := muxB2 sel a b base; let tail := muxVecB2 sel as bs (base + m.1.length); (m.1 ++ tail.1, m.2 :: tail.2)
/-- Correctness, validity, and `≤ 3 * a.length` gate bound for `muxVecB2`. -/
theorem muxVecB2_spec (sel : B2Out) : ∀ (a b : List B2Out) (vals : Word),
    a.length = b.length → sel.valid vals.length = true →
    (∀ o ∈ a, o.valid vals.length = true) → (∀ o ∈ b, o.valid vals.length = true) →
    let res := muxVecB2 sel a b vals.length
    res.1.length ≤ 3 * a.length ∧ res.2.length = a.length ∧ GatesValid vals.length res.1 ∧
    (∀ o ∈ res.2, o.valid (vals.length + res.1.length) = true) ∧
    evalBitsNat res.2 (evalB2Gates res.1 vals) =
      if sel.eval vals then evalBitsNat b vals else evalBitsNat a vals
  | [], [], _, _, _, _, _ => ⟨by simp [muxVecB2], rfl, (fun _ hi => by cases hi), (fun _ ho => by cases ho),
      by simp [muxVecB2, evalBitsNat]⟩
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | a :: as, b :: bs, vals, hlen, hs, ha, hb => by
      dsimp only [muxVecB2]; have ha0 := ha a List.mem_cons_self; have hb0 := hb b List.mem_cons_self
      have hm := muxB2_spec hs ha0 hb0; set m := muxB2 sel a b vals.length
      set v1 := evalB2Gates m.1 vals; have hv1 : v1.length = vals.length + m.1.length := evalB2Gates_length _ _
      have hlen' : as.length = bs.length := by simp at hlen; exact hlen
      have hih := muxVecB2_spec sel as bs v1 hlen' (hv1 ▸ b2Out_valid_mono (Nat.le_add_right vals.length m.1.length) hs)
        (fun o ho => hv1 ▸ b2Out_valid_mono (Nat.le_add_right vals.length m.1.length) (ha o (by simp [ho])))
        (fun o ho => hv1 ▸ b2Out_valid_mono (Nat.le_add_right vals.length m.1.length) (hb o (by simp [ho])))
      rw [hv1] at hih; set tl := muxVecB2 sel as bs (vals.length + m.1.length)
      have hv_out : ∀ o ∈ m.2 :: tl.2, o.valid (vals.length + (m.1 ++ tl.1).length) = true := fun o ho => by
        rw [List.length_append, ← Nat.add_assoc]; rcases List.mem_cons.mp ho with rfl | hr
        · exact b2Out_valid_mono (Nat.le_add_right (vals.length + m.1.length) tl.1.length) hm.2.2.1
        · exact hih.2.2.2.1 o hr
      refine ⟨by rw [List.length_append, List.length_cons]; omega, by simp [hih.2.1],
        gatesValid_append hm.2.1 hih.2.2.1, hv_out, ?_⟩
      rw [evalB2Gates_append]; simp only [evalBitsNat]
      have hm_end := b2Out_eval_prefix (hv1 ▸ hm.2.2.1) tl.1 v1 (le_refl _)
      have hs_v1 := b2Out_eval_prefix hs m.1 vals le_rfl
      have has_v1 := evalBitsNat_prefix as (fun o ho => ha o (by simp [ho])) m.1 vals le_rfl
      have hbs_v1 := evalBitsNat_prefix bs (fun o ho => hb o (by simp [ho])) m.1 vals le_rfl
      change (m.2.eval (evalB2Gates tl.1 v1)).toNat + 2 * evalBitsNat tl.2 (evalB2Gates tl.1 v1) = _
      rw [hm_end, hih.2.2.2.2, hm.2.2.2, hs_v1, has_v1, hbs_v1]; cases sel.eval vals <;> simp
/-- Bank computing `(t+1)`-bit Hamming distance vectors `d_i` for every candidate codeword `i`. -/
def whDistBank (t : Nat) : List (Fin (2 ^ t)) → Nat → List B2Gate × List (Fin (2 ^ t) × List B2Out)
  | [], _ => ([], [])
  | i :: rest, base =>
      let inWires := List.ofFn fun j : Fin (2 ^ t) => B2Out.wire j.val (whCodeword t i j)
      let pop := popcountColsB2 (t + 1) inWires base
      let tail := whDistBank t rest (base + pop.1.length); (pop.1 ++ tail.1, (i, pop.2) :: tail.2)
private theorem whDistBank_spec (t : Nat) : ∀ (idxs : List (Fin (2 ^ t))) (vals : Word),
    2 ^ t ≤ vals.length →
    let res := whDistBank t idxs vals.length
    res.1.length ≤ idxs.length * (5 * 2 ^ t) ∧ GatesValid vals.length res.1 ∧ res.2.map Prod.fst = idxs ∧
    (∀ p ∈ res.2, p.2.length = t + 1 ∧ ∀ o ∈ p.2, o.valid (vals.length + res.1.length) = true) ∧
    ∀ p ∈ res.2, ∀ x : Fin (2 ^ t) → Bool,
      (∀ j : Fin (2 ^ t), OracleCircuit.lookup vals j.val = x j) →
      evalBitsNat p.2 (evalB2Gates res.1 vals) = hammingDistB x (whCodeword t p.1)
  | [], vals, _ => ⟨by simp [whDistBank], (fun _ hi => by cases hi), rfl,
      (fun _ hp => by cases hp), (fun _ hp => by cases hp)⟩
  | i :: rest, vals, hlen => by
      dsimp only [whDistBank]; set inWires := List.ofFn fun j : Fin (2 ^ t) => B2Out.wire j.val (whCodeword t i j)
      have hlt : inWires.length < 2 ^ (t + 1) := by simp [inWires, Nat.pow_succ]
      have hpop := popcountColsB2_spec (t + 1) inWires vals (fun o ho => by
        rcases List.mem_ofFn.mp ho with ⟨j, rfl⟩; simp [B2Out.valid]; omega) hlt
      have hpop_len : (popcountColsB2 (t + 1) inWires vals.length).1.length ≤ 5 * 2 ^ t := by
        simpa [inWires] using hpop.1
      set pop := popcountColsB2 (t + 1) inWires vals.length
      set v1 := evalB2Gates pop.1 vals; have hv1 : v1.length = vals.length + pop.1.length := evalB2Gates_length _ _
      have hih := whDistBank_spec t rest v1 (by rw [hv1]; omega)
      rw [hv1] at hih; set tl := whDistBank t rest (vals.length + pop.1.length)
      have hlen_app : (pop.1 ++ tl.1).length ≤ (i :: rest).length * (5 * 2 ^ t) := by
        rw [List.length_append, List.length_cons, Nat.succ_mul]; have := hih.1; omega
      have hp_val : ∀ p ∈ (i, pop.2) :: tl.2,
          p.2.length = t + 1 ∧ ∀ o ∈ p.2, o.valid (vals.length + (pop.1 ++ tl.1).length) = true := fun p hp => by
        rw [List.length_append, ← Nat.add_assoc]; rcases List.mem_cons.mp hp with rfl | hr
        · exact ⟨hpop.2.1, fun o ho => b2Out_valid_mono (Nat.le_add_right _ _) (hpop.2.2.2.1 o ho)⟩
        · exact hih.2.2.2.1 p hr
      refine ⟨hlen_app, gatesValid_append hpop.2.2.1 hih.2.1, by simp [hih.2.2.1], hp_val, fun p hp x hx => ?_⟩
      rw [evalB2Gates_append]; rcases List.mem_cons.mp hp with rfl | hr
      · rw [evalBitsNat_prefix pop.2 (fun o ho => hv1 ▸ hpop.2.2.2.1 o ho) tl.1 v1 (le_refl _), hpop.2.2.2.2]
        dsimp only [inWires, hammingDistB]
        exact sumB2Outs_ofFn_eq_card (2 ^ t) (fun j => x j != whCodeword t i j) _ vals fun j => by
          simp [B2Out.eval, hx j]
      · exact hih.2.2.2.2 p hr x fun j => by
          rw [evalB2Gates_prefix pop.1 vals (Nat.lt_of_lt_of_le j.isLt hlen)]; exact hx j
/-- Iterative tournament argmin comparator over `whDistBank` outputs, returning best `(dist, x_{i*})`. -/
def whTournamentAux {t : Nat} : List B2Out → B2Out → List (Fin (2 ^ t) × List B2Out) → Nat → List B2Gate × B2Out
  | _, bestVal, [], _ => ([], bestVal)
  | bestDist, bestVal, (i, d_i) :: rest, base =>
      let cmp := cmpLtB2 d_i bestDist base; let mv := muxVecB2 cmp.2 bestDist d_i (base + cmp.1.length)
      let mb := muxB2 cmp.2 bestVal (.wire i.val false) (base + cmp.1.length + mv.1.length)
      let tail := whTournamentAux mv.2 mb.2 rest (base + cmp.1.length + mv.1.length + mb.1.length)
      (cmp.1 ++ mv.1 ++ mb.1 ++ tail.1, tail.2)
private theorem whTournamentAux_spec (t : Nat) :
    ∀ (cands : List (Fin (2 ^ t) × List B2Out)) (bestDist : List B2Out) (bestVal : B2Out)
      (bestIdx : Fin (2 ^ t)) (vals : Word) (x : Fin (2 ^ t) → Bool),
    2 ^ t ≤ vals.length → (∀ j : Fin (2 ^ t), OracleCircuit.lookup vals j.val = x j) →
    bestDist.length = t + 1 → (∀ o ∈ bestDist, o.valid vals.length = true) → bestVal.valid vals.length = true →
    evalBitsNat bestDist vals = hammingDistB x (whCodeword t bestIdx) → bestVal.eval vals = x bestIdx →
    (∀ p ∈ cands, p.2.length = t + 1 ∧ (∀ o ∈ p.2, o.valid vals.length = true) ∧
      evalBitsNat p.2 vals = hammingDistB x (whCodeword t p.1)) →
    let res := whTournamentAux bestDist bestVal cands vals.length
    res.1.length ≤ cands.length * (7 * (t + 1) + 3) ∧ GatesValid vals.length res.1 ∧
    res.2.valid (vals.length + res.1.length) = true ∧
    res.2.eval (evalB2Gates res.1 vals) = x (argminCodewords x bestIdx (cands.map Prod.fst))
  | [], bestDist, bestVal, bestIdx, vals, x, _, _, _, _, hbv, _, hev_val, _ =>
      ⟨by simp [whTournamentAux], (fun _ hi => by cases hi), hbv,
        by simp [whTournamentAux, argminCodewords, evalB2Gates, hev_val]⟩
  | (i, d_i) :: rest, bestDist, bestVal, bestIdx, vals, x, hlen, hx, hbd_l, hbd_v, hbv_v,
      hbd_ev, hbv_ev, hcands => by
      dsimp only [whTournamentAux, argminCodewords, List.map_cons]
      have hcur := hcands (i, d_i) List.mem_cons_self; dsimp only at hcur
      have hcmp := cmpLtB2_spec (hcur.1.trans hbd_l.symm) hcur.2.1 hbd_v
      set cmp := cmpLtB2 d_i bestDist vals.length; set v1 := evalB2Gates cmp.1 vals
      have hv1 : v1.length = vals.length + cmp.1.length := evalB2Gates_length _ _
      have hmv := muxVecB2_spec cmp.2 bestDist d_i v1 (hbd_l.trans hcur.1.symm) (hv1 ▸ hcmp.2.2.1)
        (fun o ho => hv1 ▸ b2Out_valid_mono (Nat.le_add_right vals.length cmp.1.length) (hbd_v o ho))
        (fun o ho => hv1 ▸ b2Out_valid_mono (Nat.le_add_right vals.length cmp.1.length) (hcur.2.1 o ho))
      rw [hv1] at hmv; set mv := muxVecB2 cmp.2 bestDist d_i (vals.length + cmp.1.length)
      set v2 := evalB2Gates mv.1 v1; have hv2 : v2.length = vals.length + cmp.1.length + mv.1.length := by
        dsimp [v2]; rw [evalB2Gates_length, hv1, Nat.add_assoc]
      have hmb := muxB2_spec (vals := v2)
        (hv2 ▸ b2Out_valid_mono (Nat.le_add_right (vals.length + cmp.1.length) mv.1.length) hcmp.2.2.1)
        (b2Out_valid_mono (b₂ := v2.length) (by omega) hbv_v)
        (hv2 ▸ show (B2Out.wire i.val false).valid (vals.length + cmp.1.length + mv.1.length) = true by
          simp only [B2Out.valid, decide_eq_true_eq]; omega)
      rw [hv2] at hmb; set mb := muxB2 cmp.2 bestVal (.wire i.val false) (vals.length + cmp.1.length + mv.1.length)
      set v3 := evalB2Gates mb.1 v2
      have hv3 : v3.length = vals.length + cmp.1.length + mv.1.length + mb.1.length := by
        dsimp [v3]; rw [evalB2Gates_length, hv2, Nat.add_assoc]
      set stepGs := cmp.1 ++ mv.1 ++ mb.1
      have hv3_eq : v3 = evalB2Gates stepGs vals := by dsimp [v3, v2, v1, stepGs]; simp only [evalB2Gates_append]
      have hstep_pre : ∀ j : Fin (2 ^ t), OracleCircuit.lookup v3 j.val = x j := fun j => by
        rw [hv3_eq, evalB2Gates_prefix stepGs vals (Nat.lt_of_lt_of_le j.isLt hlen)]; exact hx j
      have hcmp_ev : cmp.2.eval v1 =
          decide (hammingDistB x (whCodeword t i) < hammingDistB x (whCodeword t bestIdx)) := by
        have heq := hcmp.2.2.2; change cmp.2.eval v1 = true ↔ _ at heq
        rw [hcur.2.2, hbd_ev] at heq
        cases hres : cmp.2.eval v1
        · exact (decide_eq_false (by rw [← heq, hres]; simp)).symm
        · exact (decide_eq_true (heq.mp hres)).symm
      set best' := if hammingDistB x (whCodeword t i) < hammingDistB x (whCodeword t bestIdx) then i else bestIdx
      have hmv_ev : evalBitsNat mv.2 v3 = hammingDistB x (whCodeword t best') := by
        have hp := evalBitsNat_prefix mv.2 (fun o ho => hv2 ▸ hmv.2.2.2.1 o ho) mb.1 v2 (le_refl _)
        change evalBitsNat mv.2 (evalB2Gates mb.1 v2) = _ at hp
        rw [hp, hmv.2.2.2.2, evalBitsNat_prefix bestDist hbd_v cmp.1 vals le_rfl,
          evalBitsNat_prefix d_i hcur.2.1 cmp.1 vals le_rfl, hcmp_ev, hbd_ev, hcur.2.2]
        by_cases hlt : hammingDistB x (whCodeword t i) < hammingDistB x (whCodeword t bestIdx) <;>
          simp [best', hlt]
      have hmb_ev : mb.2.eval v3 = x best' := by
        rw [hmb.2.2.2]
        have hcmp_v2 : cmp.2.eval v2 = cmp.2.eval v1 := b2Out_eval_prefix (hv1 ▸ hcmp.2.2.1) mv.1 v1 (le_refl _)
        have hbv_v2 : bestVal.eval v2 = bestVal.eval vals := by
          dsimp [v2, v1]; rw [← evalB2Gates_append]; exact b2Out_eval_prefix hbv_v _ vals le_rfl
        have hi_v2 : (B2Out.wire i.val false).eval v2 = x i := by
          dsimp [B2Out.eval, v2, v1]; rw [← evalB2Gates_append]
          rw [evalB2Gates_prefix _ vals (Nat.lt_of_lt_of_le i.isLt hlen), hx i, Bool.xor_false]
        rw [hcmp_v2, hcmp_ev, hbv_v2, hbv_ev, hi_v2]
        by_cases hlt : hammingDistB x (whCodeword t i) < hammingDistB x (whCodeword t bestIdx) <;>
          simp [best', hlt]
      have hrest_c : ∀ p ∈ rest, p.2.length = t + 1 ∧ (∀ o ∈ p.2, o.valid v3.length = true) ∧
          evalBitsNat p.2 v3 = hammingDistB x (whCodeword t p.1) := fun p hp => by
        have hp0 := hcands p (by simp [hp])
        refine ⟨hp0.1, fun o ho => b2Out_valid_mono (b₂ := v3.length) (by omega) (hp0.2.1 o ho), ?_⟩
        rw [hv3_eq, evalBitsNat_prefix p.2 hp0.2.1 stepGs vals le_rfl]; exact hp0.2.2
      have hih := whTournamentAux_spec t rest mv.2 mb.2 best' v3 x (by rw [hv3]; omega) hstep_pre
        (hmv.2.1.trans hbd_l) (fun o ho => hv3 ▸ b2Out_valid_mono (Nat.le_add_right _ _) (hmv.2.2.2.1 o ho))
        (hv3 ▸ hmb.2.2.1) hmv_ev hmb_ev hrest_c
      rw [hv3] at hih
      have hstep_len : stepGs.length ≤ 7 * (t + 1) + 3 := by
        dsimp [stepGs]; rw [List.length_append, List.length_append]
        have hcl := hcmp.1; have hml := hmv.1; have hbl := hmb.1; rw [hcur.1] at hcl; rw [hbd_l] at hml; omega
      have hgv_step : GatesValid vals.length stepGs :=
        gatesValid_append (gatesValid_append hcmp.2.1 hmv.2.2.1)
          (by rw [List.length_append, ← Nat.add_assoc]; exact hmb.2.1)
      have hlen_step : stepGs.length = cmp.1.length + mv.1.length + mb.1.length := by
        dsimp [stepGs]; simp only [List.length_append]
      refine ⟨?_, gatesValid_append hgv_step (by rw [hlen_step, ← Nat.add_assoc, ← Nat.add_assoc]; exact hih.2.1),
        by have hvs : vals.length + stepGs.length = vals.length + cmp.1.length + mv.1.length + mb.1.length := by omega
           rw [List.length_append, ← Nat.add_assoc, hvs]; exact hih.2.2.1, ?_⟩
      · rw [List.length_append, List.length_append, List.length_append, List.length_cons, Nat.succ_mul]
        have := hih.1; dsimp [stepGs] at hstep_len; simp only [List.length_append] at hstep_len; omega
      · rw [evalB2Gates_append]; rw [← hv3_eq]; exact hih.2.2.2
/-- Explicit deterministic `O((2^t)^2)` Walsh–Hadamard nearest-codeword `B_2` circuit. -/
def whB2Circuit (t : Nat) : B2Circuit :=
  let n := 2 ^ t; let bank := whDistBank t (List.finRange n) n
  match bank.2 with
  | [] => ⟨n, bank.1, .const false⟩
  | (i₀, d₀) :: rest =>
      let tr := whTournamentAux d₀ (.wire i₀.val false) rest (n + bank.1.length); ⟨n, bank.1 ++ tr.1, tr.2⟩
private theorem seven_t_plus_10_le : ∀ t : Nat, 4 ≤ t → 7 * t + 17 ≤ 4 * 2 ^ t
  | 0, h => by omega | 1, h => by omega | 2, h => by omega | 3, h => by omega
  | 4, _ => by decide
  | t + 5, _ => by have ih := seven_t_plus_10_le (t + 4) (by omega); rw [Nat.pow_succ]; omega
/-- Explicit deterministic gate upper bound for `whB2Circuit t` (`t ≥ 4`): `≤ 9 * (2^t)^2`. -/
theorem whB2Circuit_size_le {t : Nat} (ht : 4 ≤ t) : (whB2Circuit t).size ≤ 9 * (2 ^ t) ^ 2 := by
  dsimp only [whB2Circuit]; set n := 2 ^ t; set bank := whDistBank t (List.finRange n) n
  have hbank := whDistBank_spec t (List.finRange n) (List.replicate n false) (by rw [List.length_replicate])
  rw [List.length_replicate, List.length_finRange] at hbank
  cases hb : bank.2 with
  | nil =>
      dsimp only [B2Circuit.size]
      have h0 : bank.1.length ≤ 5 * (2 ^ t) ^ 2 :=
        le_trans hbank.1 (by dsimp [n]; rw [Nat.pow_two]; exact le_of_eq (by ring))
      omega
  | cons p₀ rest =>
      rcases p₀ with ⟨i₀, d₀⟩; dsimp only [B2Circuit.size]; rw [List.length_append]
      set v1 := evalB2Gates bank.1 (List.replicate n false)
      have hv1 : v1.length = n + bank.1.length := by dsimp [v1]; rw [evalB2Gates_length, List.length_replicate]
      have hx_rep : ∀ j : Fin n, OracleCircuit.lookup (List.replicate n false) j.val = false := fun j => by
        rw [lookup_eq_getElem (by rw [List.length_replicate]; exact j.isLt)]; simp
      have hc0 := hbank.2.2.2.1 (i₀, d₀) (hb ▸ List.mem_cons_self)
      have hev0 := hbank.2.2.2.2 (i₀, d₀) (hb ▸ List.mem_cons_self) (fun _ => false) hx_rep
      have htr := whTournamentAux_spec t rest d₀ (.wire i₀.val false) i₀ v1 (fun _ => false) (by rw [hv1]; omega)
        (fun j => by
          dsimp [v1]; rw [evalB2Gates_prefix bank.1 _ (by rw [List.length_replicate]; exact j.isLt)]; exact hx_rep j)
        hc0.1 (fun o ho => hv1 ▸ hc0.2 o ho)
        (hv1 ▸ show (B2Out.wire i₀.val false).valid (n + bank.1.length) = true by
          simp only [B2Out.valid, decide_eq_true_eq]; omega)
        hev0
        (by
          dsimp [B2Out.eval, v1]; rw [evalB2Gates_prefix bank.1 _ (by rw [List.length_replicate]; exact i₀.isLt)]
          simp [hx_rep])
        (fun p hp => by
          have hp0 := hbank.2.2.2.1 p (hb ▸ List.mem_cons_of_mem _ hp)
          have hep := hbank.2.2.2.2 p (hb ▸ List.mem_cons_of_mem _ hp) (fun _ => false) hx_rep
          exact ⟨hp0.1, fun o ho => hv1 ▸ hp0.2 o ho, hep⟩)
      rw [hv1] at htr
      have hlen_r : rest.length + 1 = n := by
        have hmap := congrArg List.length hbank.2.2.1; rw [hb] at hmap; simpa [List.length_finRange] using hmap
      have h7 : 7 * (t + 1) + 3 ≤ 4 * n := by have := seven_t_plus_10_le t ht; dsimp [n]; omega
      have htr_le : (whTournamentAux d₀ (.wire i₀.val false) rest (n + bank.1.length)).1.length ≤ 4 * n * n := by
        calc _ ≤ rest.length * (7 * (t + 1) + 3) := htr.1
          _ ≤ n * (4 * n) := Nat.mul_le_mul (by omega) h7
          _ = 4 * n * n := by ac_rfl
      have hsz0 : bank.1.length ≤ n * (5 * 2 ^ t) := hbank.1
      calc bank.1.length + (whTournamentAux d₀ (.wire i₀.val false) rest (n + bank.1.length)).1.length
          ≤ n * (5 * 2 ^ t) + 4 * n * n := Nat.add_le_add hsz0 htr_le
        _ = 9 * (2 ^ t) ^ 2 := by dsimp [n]; rw [Nat.pow_two]; ring
/-- Every `whB2Circuit t` is well-formed and computes `whFn t`. -/
theorem whB2Circuit_computes (t : Nat) : ComputesB2Vec (whB2Circuit t) (whFn t) := by
  dsimp only [whB2Circuit]; set n := 2 ^ t; set bank := whDistBank t (List.finRange n) n
  have hbank_rep := whDistBank_spec t (List.finRange n) (List.replicate n false) (by rw [List.length_replicate])
  rw [List.length_replicate] at hbank_rep; have hmap := hbank_rep.2.2.1
  cases hb : bank.2 with
  | nil =>
      rw [hb, List.map_nil] at hmap; exfalso; have h := congrArg List.length hmap
      simp [List.length_finRange] at h; exact absurd h.symm (Nat.ne_of_gt (Nat.pow_pos (by omega)))
  | cons p₀ rest =>
      rcases p₀ with ⟨i₀, d₀⟩
      have hfr : List.finRange (2 ^ t) = i₀ :: rest.map Prod.fst := by rw [← hmap, hb]; rfl
      have hrep_v1 : (evalB2Gates bank.1 (List.replicate n false)).length = n + bank.1.length := by
        rw [evalB2Gates_length, List.length_replicate]
      have htr_rep := whTournamentAux_spec t rest d₀ (.wire i₀.val false) i₀
        (evalB2Gates bank.1 (List.replicate n false)) (fun _ => false) (by rw [hrep_v1]; omega)
        (fun j => by
          rw [evalB2Gates_prefix bank.1 _ (by rw [List.length_replicate]; exact j.isLt),
            lookup_eq_getElem (by rw [List.length_replicate]; exact j.isLt)]; simp)
        (hbank_rep.2.2.2.1 _ (hb ▸ List.mem_cons_self)).1
        (fun o ho => hrep_v1 ▸ (hbank_rep.2.2.2.1 _ (hb ▸ List.mem_cons_self)).2 o ho)
        (hrep_v1 ▸ show (B2Out.wire i₀.val false).valid (n + bank.1.length) = true by
          simp only [B2Out.valid, decide_eq_true_eq]; omega)
        (hbank_rep.2.2.2.2 _ (hb ▸ List.mem_cons_self) _ fun j => by
          rw [lookup_eq_getElem (by rw [List.length_replicate]; exact j.isLt)]; simp)
        (by dsimp [B2Out.eval]; rw [evalB2Gates_prefix bank.1 _ (by rw [List.length_replicate]; exact i₀.isLt),
          lookup_eq_getElem (by rw [List.length_replicate]; exact i₀.isLt)]; simp)
        (fun p hp => by
          have hp0 := hbank_rep.2.2.2.1 p (hb ▸ List.mem_cons_of_mem _ hp)
          have hep := hbank_rep.2.2.2.2 p (hb ▸ List.mem_cons_of_mem _ hp) (fun _ => false) fun j => by
            rw [lookup_eq_getElem (by rw [List.length_replicate]; exact j.isLt)]; simp
          exact ⟨hp0.1, fun o ho => hrep_v1 ▸ hp0.2 o ho, hep⟩)
      rw [hrep_v1] at htr_rep
      refine ⟨B2Circuit.wellFormed_of_forall
        (by rw [List.length_append, ← Nat.add_assoc]; exact htr_rep.2.2.1)
        (gatesValid_append hbank_rep.2.1 htr_rep.2.1), rfl, fun x => ?_⟩
      dsimp only [B2Circuit.eval, whFn]; rw [hfr, padInput_eq_self (wordOfVec_length x), evalB2Gates_append]
      have hbank_x := whDistBank_spec t (List.finRange n) (wordOfVec x) (by rw [wordOfVec_length])
      rw [wordOfVec_length] at hbank_x
      set v1 := evalB2Gates bank.1 (wordOfVec x)
      have hv1 : v1.length = n + bank.1.length := by dsimp [v1]; rw [evalB2Gates_length, wordOfVec_length]
      have htr_x := whTournamentAux_spec t rest d₀ (.wire i₀.val false) i₀ v1 x (by rw [hv1]; omega)
        (fun j => by
          dsimp [v1]; rw [evalB2Gates_prefix bank.1 _ (by rw [wordOfVec_length]; exact j.isLt), lookup_wordOfVec])
        (hbank_x.2.2.2.1 _ (hb ▸ List.mem_cons_self)).1
        (fun o ho => hv1 ▸ (hbank_x.2.2.2.1 _ (hb ▸ List.mem_cons_self)).2 o ho)
        (hv1 ▸ show (B2Out.wire i₀.val false).valid (n + bank.1.length) = true by
          simp only [B2Out.valid, decide_eq_true_eq]; omega)
        (hbank_x.2.2.2.2 _ (hb ▸ List.mem_cons_self) x fun j => lookup_wordOfVec x j)
        (by dsimp [B2Out.eval, v1]; rw [evalB2Gates_prefix bank.1 _ (by rw [wordOfVec_length]; exact i₀.isLt),
          lookup_wordOfVec, Bool.xor_false])
        (fun p hp => by
          have hp0 := hbank_x.2.2.2.1 p (hb ▸ List.mem_cons_of_mem _ hp)
          have hep := hbank_x.2.2.2.2 p (hb ▸ List.mem_cons_of_mem _ hp) x (fun j => lookup_wordOfVec x j)
          exact ⟨hp0.1, fun o ho => hv1 ▸ hp0.2 o ho, hep⟩)
      rw [hv1] at htr_x; exact htr_x.2.2.2
/-- **Lemma 3 (GHKK16, Deterministic 0-BB `O(m^2)` Walsh–Hadamard `m`-Stable Gadget, `[GHKK16-E3]`):**
For `t = max 4 (ceil(log_2(4*(m+2))))`, `whFn t` on `k = 2^t` variables (`4*(m+2) ≤ k ≤ 8*(m+2)+16`)
is `m`-stable with `gates(whFn t) ≤ 2304 * (m + 2)^2`, beating Adleman's `O(m^2 log m)` with zero black boxes. -/
theorem ghkk16_lemma3 (m : Nat) :
    let t := max 4 (Nat.clog 2 (4 * (m + 2))); let k := 2 ^ t
    4 * (m + 2) ≤ k ∧ k ≤ 8 * (m + 2) + 16 ∧ MStable m (whFn t) ∧ minB2Gates (whFn t) ≤ 2304 * (m + 2) ^ 2 := by
  set t := max 4 (Nat.clog 2 (4 * (m + 2))); set k := 2 ^ t
  have ht4 : 4 ≤ t := le_max_left _ _; have hc_le : Nat.clog 2 (4 * (m + 2)) ≤ t := le_max_right _ _
  have h4_le : 4 * (m + 2) ≤ k := le_trans (Nat.le_pow_clog (by omega) _) (Nat.pow_le_pow_right (by omega) hc_le)
  have hk_ub : k ≤ 8 * (m + 2) + 16 := by
    by_cases hle : Nat.clog 2 (4 * (m + 2)) ≤ 4
    · have hteq : t = 4 := Nat.max_eq_left hle; have h16 : k = 16 := by simp [k, hteq]
      omega
    · have hteq : t = Nat.clog 2 (4 * (m + 2)) := Nat.max_eq_right (Nat.le_of_not_ge hle); have hpos : 0 < t := by omega
      have hprev : 2 ^ (t - 1) < 4 * (m + 2) :=
        hteq ▸ Nat.pow_pred_clog_lt_self (b := 2) (by omega) (x := 4 * (m + 2)) (by omega)
      have h2t : k = 2 * 2 ^ (t - 1) := by
        rw [show k = 2 ^ ((t - 1) + 1) from congrArg (2 ^ ·) (by omega), Nat.pow_succ']
      omega
  have hstab := whFn_mStable h4_le
  have hsz : minB2Gates (whFn t) ≤ 9 * k ^ 2 :=
    le_trans (minB2Gates_le_size (whB2Circuit_computes t)) (whB2Circuit_size_le ht4)
  have hsq : 9 * k ^ 2 ≤ 2304 * (m + 2) ^ 2 := by
    have hk16 : k ≤ 16 * (m + 2) := by omega
    exact le_trans (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hk16 2)) (le_of_eq (by ring))
  exact ⟨h4_le, hk_ub, hstab, le_trans hsz hsq⟩
/-- **Corollary 2 (GHKK16, `O(m^2)` `gates` / `O(m^3)` `μ_α` Explicit Barrier, `[GHKK16-E3]`):**
For `m` and `h : BoolFn n`, `h ⋄ whFn t` satisfies `gates(f) ≤ gates(h) + O(m^2*n)` and
`μ_α(f) - μ_α(f|_ρ) ≤ O(m^3) + α*m`. -/
theorem ghkk16_corollary2 (m : Nat) :
    let t := max 4 (Nat.clog 2 (4 * (m + 2))); let k := 2 ^ t; let g := whFn t
    m + 1 ≤ k ∧ k ≤ 8 * (m + 2) + 16 ∧ minB2Gates g ≤ 2304 * (m + 2) ^ 2 ∧
      ∀ {n : Nat} (h : BoolFn n),
        (minB2Gates h ≤ minB2Gates (gadgetComp h g) ∧
         minB2Gates (gadgetComp h g) ≤ minB2Gates h + 2304 * (m + 2) ^ 2 * n) ∧
        ∀ {α : ℝ}, 0 ≤ α → ∀ ρ : Subst (n * k), ρ.R.card ≤ m →
          fnMuAlpha α (gadgetComp h g) - fnMuAlpha α (restrictFn (gadgetComp h g) ρ) ≤
            (m : ℝ) * ((2304 * (m + 2) ^ 2 : Nat) + α) := by
  have hl3 := ghkk16_lemma3 m; set t := max 4 (Nat.clog 2 (4 * (m + 2))); set k := 2 ^ t
  have hmk : m + 1 ≤ k := by have := hl3.1; omega
  refine ⟨hmk, hl3.2.1, hl3.2.2.2, fun h => ?_⟩
  have hsand := gates_gadgetComp_sandwich h (mStable_surj hmk hl3.2.2.1)
  refine ⟨⟨hsand.1, le_trans hsand.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl3.2.2.2) _)⟩, fun hα ρ hR => ?_⟩
  have ht2 := ghkk16_theorem2_repaired hmk hα h hl3.2.2.1 ρ hR
  have hle_r : (minB2Gates (whFn t) : ℝ) ≤ ((2304 * (m + 2) ^ 2 : Nat) : ℝ) := by exact_mod_cast hl3.2.2.2
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith

end PNP.GHKK16
