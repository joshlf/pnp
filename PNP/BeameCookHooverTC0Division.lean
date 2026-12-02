/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SmallPrimeCRTAndLogTableCore

/-!
# Beame–Cook–Hoover Uniform `TC⁰` Iterated Multiplication, Powering, and Exact Division

This module formalizes constructive constant-depth threshold circuits (`TC⁰`) for iterated
multiplication (`IMUL`), powering (`POW`), and exact binary integer division (`DIV`/`MOD`),
following Beame, Cook, & Hoover (*SIAM J. Comput.* 15(4):994–1003, 1986,
`doi:10.1137/0215070`), Hesse, Allender, & Barrington (*J. Comput. System Sci.*
65(4):695–716, 2002, `doi:10.1016/S0022-0000(02)00025-9`), and Jeřábek
(*Arch. Math. Logic* (2022), `doi:10.1007/s00153-021-00810-6`):

1. **Parallel Subcircuit Composition & Constructive CRT Circuit (`Section 1`):**
   - `appendParallelSubcircuits`: composes a list of independent `TC0MultiCircuit` modules onto
     a shared prefix without increasing depth across parallel siblings (`max D_layer (D_in + D_sub)`).
   - `crtReconTC0 ps inW outW`: constant-depth (`≤ 22`), unit-weight (`|w| ≤ 1`), polynomial-size
     Chinese Remainder Theorem reconstruction circuit combining residue reduction (`2^j % p_i`),
     `iaddTC0`, parallel quotient-rank threshold comparisons (`q * M ≤ crtRawSum`), and `subTC0`.
2. **Constant-Depth `TC⁰` Iterated Multiplication, Two-Factor Product, & Powering (`Section 2`):**
   - `imulTC0 m n`: `TC⁰` circuit (`depth ≤ 30`, `|w| ≤ 1`, polynomial size) multiplying `m`
     `n`-bit integers exactly via parallel small-prime discrete-log products `iterModMulPrimeTC0`
     modulo primes `p ∈ smallPrimes (m * n)` and `crtReconTC0`.
   - `mulTC0 n`, `powConstTC0 n k outW`, and bounded-exponent `powTC0 n maxE eW outW` (`depth ≤ 33`).
3. **Beame–Cook–Hoover Exact Binary Integer Division (`Section 3`):**
   - `divModTC0 n`: `TC⁰` circuit (`depth ≤ 123`, `|w| ≤ 1`, polynomial size) computing both
     exact quotient `X / D` and remainder `X % D` for all `n`-bit `X` and `0 < D < 2^n` via
     MSB normalization `D' = D * 2^k ∈ [2^{n-1}, 2^n)`, exact integer telescoping series
     `S = ∑_{j < 2n+1} (2^n - D')^j * 2^{n*(2n - j)}`, quotient estimate `⌊X * 2^k * S / 2^{n*(2n+1)}⌋`,
     and single-step adjustment.
-/

namespace PNP.BeameCookHooverTC0Division

open PNP.OracleCircuit (Word lookup)
open PNP.ThresholdAndNaturalProofsFrontier
  (TC0GateOp ltfWireSum tc0EvalGates tc0Depths tc0GateDepth
   intSum intSum_cons intSum_nonneg natSum natSum_cons natSum_congr)
open PNP.AllenderKouckyTC0Amplification
  (WireSrc evalWireSrcWord TC0MultiCircuit appendTC0Subcircuit appendTC0Subcircuit_eval
   appendTC0Subcircuit_valid appendTC0Subcircuit_depths appendTC0Subcircuit_bounds)
open PNP.BonetPitassiRazSmallPrimes
  (IsPrime prodList prodList_pos smallPrimesBound smallPrimes
   smallPrimesBound_le_quad smallPrimesBound_le_two_pow)
open PNP.BonetPitassiRazCRTRecon (invMod prodList_div_eq prodList_eraseIdx_mul)
open PNP.SmallPrimeCRTAndLogTableCore

/-! ## Section 1: Parallel Subcircuit Combinators & Constructive CRT Circuit -/

private theorem natSum_append_m2 {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    natSum (l₁ ++ l₂) f = natSum l₁ f + natSum l₂ f := by
  induction l₁ with
  | nil => simp [natSum]
  | cons a l ih =>
      simp only [List.cons_append, natSum, List.foldl_cons, Nat.zero_add] at ih ⊢
      have hacc : ∀ (xs : List α) (init : Nat),
          xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
        intro xs; induction xs with
        | nil => intro init; exact (Nat.add_zero init).symm
        | cons b bs ihb =>
            intro init; simp only [List.foldl_cons, Nat.zero_add]; rw [ihb (init + f b), ihb (f b), Nat.add_assoc]
      rw [hacc (l ++ l₂) (f a), hacc l (f a), ih, Nat.add_assoc]

private theorem natSum_cons_m2 {α : Type} (a : α) (l : List α) (f : α → Nat) :
    natSum (a :: l) f = f a + natSum l f := by
  have := natSum_append_m2 [a] l f; simp only [List.singleton_append] at this
  rw [this]; congr 1; simp [natSum]

private theorem natSum_map_m2 {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    natSum (l.map g) f = natSum l fun a => f (g a) := by
  induction l with | nil => rfl | cons a l ih => rw [List.map_cons, natSum_cons_m2, natSum_cons_m2, ih]

private theorem natSum_flatMap_m2 {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    natSum (l.flatMap g) f = natSum l fun a => natSum (g a) f := by
  induction l with | nil => rfl | cons a l ih => rw [List.flatMap_cons, natSum_append_m2, ih, natSum_cons_m2]

private theorem natSum_range_congr_m2 {m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i = g i) :
    natSum (List.range m) f = natSum (List.range m) g := by
  induction m with | zero => rfl | succ m ih =>
    rw [List.range_succ, natSum_append_m2, natSum_append_m2, ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
    simp [natSum, h m (Nat.lt_succ_self m)]

private theorem natSum_range_le_m2 {m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i ≤ g i) :
    natSum (List.range m) f ≤ natSum (List.range m) g := by
  induction m with | zero => exact Nat.le_refl 0 | succ m ih =>
    rw [List.range_succ, natSum_append_m2, natSum_append_m2]
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi); have h2 := h m (Nat.lt_succ_self m)
    rw [show natSum [m] f = f m from Nat.zero_add _, show natSum [m] g = g m from Nat.zero_add _]; omega

private theorem natSum_range_const_m2 (m c : Nat) : natSum (List.range m) (fun _ => c) = m * c := by
  induction m with | zero => simp [natSum] | succ m ih =>
    rw [List.range_succ, natSum_append_m2, ih, Nat.succ_mul]; exact congrArg (_ + ·) (Nat.zero_add _)

private theorem foldl_max_ge_init (l : List Nat) (init : Nat) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.le_trans (Nat.le_max_left init a) (ih (max init a))

private theorem foldl_max_mem_le (l : List Nat) (init : Nat) : ∀ p ∈ l, p ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => intro _ h; cases h
  | cons a l ih =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact Nat.le_trans (Nat.le_max_right init p) (foldl_max_ge_init l (max init p))
      · exact ih (max init a) p hp'

private theorem lookup_eq_getElem_m2 {l : Word} {i : Nat} (hi : i < l.length) :
    lookup l i = l[i] := List.getD_eq_getElem l false hi

private theorem getElem_natToBits_m2 (w x j : Nat) (hj : j < (natToBits w x).length) :
    let nt := natToBits w x
    nt[j] = x.testBit j := by
  intro nt; have hw : j < w := by rw [natToBits_length] at hj; exact hj
  rw [← lookup_eq_getElem_m2 hj, lookup_natToBits]; simp only [hw, ↓reduceIte]

private theorem eq_natToBits_of_lookup_m2 (ws : Word) (w x : Nat) (hlen : ws.length = w)
    (hbit : ∀ j < w, lookup ws j = x.testBit j) : ws = natToBits w x := by
  apply List.ext_getElem
  · rw [hlen, natToBits_length]
  · intro j hj1 hj2; rw [← lookup_eq_getElem_m2 hj1, getElem_natToBits_m2 w x j hj2, hbit j (by rw [← hlen]; exact hj1)]

private theorem getD_range_map_add_m2 (base len j : Nat) (hj : j < len) :
    ((List.range len).map (base + ·)).getD j 0 = base + j := by
  have hj' : j < ((List.range len).map (base + ·)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map, List.getElem_range]

private theorem eval_ltf2_m2 (x vals : Word) (a b : Nat) (wa wb th : Int) :
    (TC0GateOp.ltf [a, b] [wa, wb] th).eval x vals =
      decide (th ≤ (if lookup vals a then wa else 0) + (if lookup vals b then wb else 0)) := by
  simp [TC0GateOp.eval, ltfWireSum, intSum_cons]

private theorem ltfWireSum_replicate_one_m2 (vals : Word) (ws : List Nat) :
    ltfWireSum vals ws (List.replicate ws.length (1 : Int)) = intSum ws (fun w => if lookup vals w then 1 else 0) := by
  induction ws with | nil => simp [ltfWireSum, intSum] | cons a l ih =>
    dsimp only [ltfWireSum] at ih ⊢
    rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons, intSum_cons, ih]

private theorem intSum_ltf_any_ge_one_m2 (vals : Word) (ws : List Nat) :
    (1 ≤ intSum ws (fun w => if lookup vals w then (1 : Int) else 0)) ↔ (∃ w ∈ ws, lookup vals w = true) := by
  induction ws with | nil => simp [intSum] | cons a l ih =>
    have hl0 : 0 ≤ intSum l (fun w => if lookup vals w then (1 : Int) else 0) :=
      intSum_nonneg fun w _ => by cases lookup vals w <;> decide
    rw [intSum_cons]; constructor
    · intro hsum; cases ha : lookup vals a
      · simp [ha] at hsum; obtain ⟨w, hw, htw⟩ := ih.mp hsum; exact ⟨w, List.mem_cons_of_mem a hw, htw⟩
      · exact ⟨a, List.mem_cons_self, ha⟩
    · rintro ⟨w, hw, htw⟩; rcases List.mem_cons.mp hw with rfl | hw'
      · simp [htw]; omega
      · have hsub := ih.mpr ⟨w, hw', htw⟩; cases ha : lookup vals a <;> simp <;> omega

private theorem natToBits_take_prefix_m2 (k w x : Nat) (hk : k ≤ w) :
    (natToBits w x).take k = natToBits k x := by
  apply List.ext_getElem; simp [natToBits_length, hk]
  intro i hi1 hi2; rw [List.getElem_take, getElem_natToBits_m2 w x i (by simp [natToBits_length] at hi1 ⊢; omega),
    getElem_natToBits_m2 k x i (by simpa [natToBits_length] using hi2)]

private theorem appendLTFLayer_step_m2 (totalVars D W_pre W_new : Nat) (pre newGates : List TC0GateOp)
    (hpre_val : ∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true)
    (hpre_D : ∀ d ∈ tc0Depths pre, d ≤ D)
    (hpre_wt : (TC0MultiCircuit.mk totalVars pre []).maxAbsWeight ≤ W_pre)
    (hnew : ∀ g ∈ newGates, ∃ srcs ws th, g = .ltf srcs ws th ∧
      srcs.length = ws.length ∧ (∀ s ∈ srcs, s < pre.length) ∧ (∀ wt ∈ ws, wt.natAbs ≤ W_new)) :
    let res := appendLTFLayer pre newGates
    res.1.length = pre.length + newGates.length ∧ res.2.length = newGates.length ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
    (∀ d ∈ tc0Depths res.1, d ≤ D + 1) ∧
    (TC0MultiCircuit.mk totalVars res.1 []).maxAbsWeight ≤ max W_pre W_new ∧
    ∀ x : Word, let v0 := tc0EvalGates x pre []; let v1 := tc0EvalGates x res.1 []
      (∀ s < pre.length, lookup v1 s = lookup v0 s) ∧
      ∀ j (hj : j < newGates.length), lookup v1 (res.2.getD j 0) = (newGates[j]).eval x v0 := by
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8⟩ := appendLTFLayer_spec totalVars D D W_pre W_new pre newGates hpre_val hpre_D
    hpre_wt fun g hg => by
      obtain ⟨srcs, ws, th, heq, hlen, hsrcs, hwt⟩ := hnew g hg
      exact ⟨srcs, ws, th, heq, hlen, hsrcs, fun s _ => tc0Depths_getD_le_of_mem_le pre D hpre_D s, hwt⟩
  refine ⟨h1, h2, fun o ho => (h6 o ho).1, h3, fun d hd => by simpa using h4 d hd, ?_, h8⟩
  have hm : (TC0MultiCircuit.mk totalVars (appendLTFLayer pre newGates).1 []).maxAbsWeight =
      (TC0MultiCircuit.mk totalVars (appendLTFLayer pre newGates).1 (appendLTFLayer pre newGates).2).maxAbsWeight := by
    simp [TC0MultiCircuit.maxAbsWeight]
  rw [hm]; exact h7

/-- Appends a list of `(subcircuit, inputWireMap)` pairs in parallel onto a prefix gate list `pre`,
preserving the exact index order of the subcircuits' output wire lists. -/
def appendParallelSubcircuits :
    List (TC0MultiCircuit × (Nat → WireSrc)) → List TC0GateOp → List TC0GateOp × List (List Nat)
  | [], pre => (pre, [])
  | (C, inp) :: rest, pre =>
      let c := appendTC0Subcircuit pre C inp
      let r := appendParallelSubcircuits rest c.1
      (r.1, c.2 :: r.2)

/-- Structural validity, total depth (`≤ D_layer`), max weight (`≤ W`), gate count, wire-preservation,
and exact per-subcircuit semantic specification for `appendParallelSubcircuits`. -/
theorem appendParallelSubcircuits_spec (totalVars base0 D_in D_layer W : Nat) :
    ∀ (pairs : List (TC0MultiCircuit × (Nat → WireSrc))) (pre : List TC0GateOp),
      base0 ≤ pre.length →
      (∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true) →
      (∀ w < base0, (tc0Depths pre).getD w 0 ≤ D_in) →
      (∀ d ∈ tc0Depths pre, d ≤ D_layer) →
      (TC0MultiCircuit.mk 0 pre []).maxAbsWeight ≤ W →
      (∀ p ∈ pairs, p.1.WellFormed ∧ D_in + p.1.depth ≤ D_layer ∧ p.1.maxAbsWeight ≤ W ∧
        ∀ j < p.1.varCount, WireSrc.valid totalVars base0 (p.2 j) ∧
          (match p.2 j with | .wire u => u < base0 | _ => True)) →
      let res := appendParallelSubcircuits pairs pre
      base0 ≤ res.1.length ∧
      res.1.length = pre.length + natSum pairs (fun p => p.1.varCount + p.1.gates.length) ∧
      res.2.length = pairs.length ∧
      (∀ i (hi : i < pairs.length),
        (res.2.getD i []).length = (pairs[i]).1.outputs.length ∧
        ∀ o ∈ res.2.getD i [], o < res.1.length) ∧
      (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
      (∀ w < base0, (tc0Depths res.1).getD w 0 ≤ D_in) ∧
      (∀ d ∈ tc0Depths res.1, d ≤ D_layer) ∧
      (TC0MultiCircuit.mk 0 res.1 []).maxAbsWeight ≤ W ∧
      ∀ x : Word,
        (∀ w < pre.length, lookup (tc0EvalGates x res.1 []) w = lookup (tc0EvalGates x pre []) w) ∧
        ∀ i (hi : i < pairs.length),
          (res.2.getD i []).map (lookup (tc0EvalGates x res.1 [])) =
            (pairs[i]).1.eval (evalWireSrcWord x (tc0EvalGates x pre []) (pairs[i]).1.varCount (pairs[i]).2) := by
  intro pairs; induction pairs with
  | nil =>
      intro pre hb hval hdp hdl hwt _
      refine ⟨hb, by simp [appendParallelSubcircuits, natSum], rfl, fun i hi => (by cases hi),
        hval, hdp, hdl, hwt, fun _ => ⟨fun _ _ => rfl, fun i hi => (by cases hi)⟩⟩
  | cons hd rest ih =>
      rcases hd with ⟨C, inp⟩
      intro pre hb hval hdp hdl hwt hpairs
      obtain ⟨hC_wf, hC_dp, hC_wt, hinp⟩ := hpairs (C, inp) List.mem_cons_self
      have hinp_pre : ∀ j < C.varCount, WireSrc.valid totalVars pre.length (inp j) := fun j hj => by
        have hv := (hinp j hj).1; dsimp only at hv; cases hinp_j : inp j with
        | input _ => rw [hinp_j] at hv; exact hv
        | wire _ => rw [hinp_j] at hv; exact Nat.lt_of_lt_of_le hv hb
        | const _ => trivial
      have hinp_wire_base : ∀ j < C.varCount, match inp j with | .wire u => u < base0 | _ => True :=
        fun j hj => (hinp j hj).2
      have hinp_wire_pre : ∀ j < C.varCount, match inp j with | .wire u => u < pre.length | _ => True :=
        fun j hj => by
          have hw := (hinp j hj).2; dsimp only at hw; cases hinp_j : inp j with
          | wire _ => rw [hinp_j] at hw; exact Nat.lt_of_lt_of_le hw hb
          | _ => trivial
      let c := appendTC0Subcircuit pre C inp
      have hc_val := appendTC0Subcircuit_valid totalVars pre C inp hval hC_wf hinp_pre
      have hc_dp := appendTC0Subcircuit_depths base0 D_in D_layer pre C inp hb hdp hdl hC_dp hinp_wire_base
      have hc_bd := appendTC0Subcircuit_bounds pre C inp
      have hc_ev := appendTC0Subcircuit_eval pre C inp hC_wf hinp_wire_pre
      have hc_len : c.1.length = pre.length + C.varCount + C.gates.length := hc_val.2.2.1
      have hbc : base0 ≤ c.1.length := by rw [hc_len]; omega
      have hc_wt : (TC0MultiCircuit.mk 0 c.1 []).maxAbsWeight ≤ W := by
        have hm := hc_bd.1; have heq : (TC0MultiCircuit.mk 0 c.1 []).maxAbsWeight =
            (TC0MultiCircuit.mk 0 c.1 c.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
        rw [heq, hm]; exact max_le hwt hC_wt
      obtain ⟨ih_hb, ih_len, ih_olen, ih_outs, ih_val, ih_dp, ih_dl, ih_wt, ih_ev⟩ :=
        ih c.1 hbc hc_val.2.1 hc_dp.1 hc_dp.2 hc_wt fun p hp => hpairs p (List.mem_cons_of_mem _ hp)
      dsimp only [appendParallelSubcircuits]
      refine ⟨ih_hb, ?_, by rw [List.length_cons, List.length_cons, ih_olen],
        ?_, ih_val, ih_dp, ih_dl, ih_wt, fun x => ?_⟩
      · rw [ih_len, hc_len, natSum_cons_m2]; dsimp only; omega
      · intro i hi; cases i with
        | zero =>
            refine ⟨by simp [hc_val.2.2.2], fun o ho => ?_⟩
            have ho_c : o < c.1.length := hc_val.1 o ho
            rw [ih_len]; exact Nat.lt_of_lt_of_le ho_c (Nat.le_add_right _ _)
        | succ k =>
            have hk : k < rest.length := by simp only [List.length_cons] at hi; omega
            exact ih_outs k hk
      · obtain ⟨hc_pre_ev, hc_new_ev⟩ := hc_ev x
        obtain ⟨ih_pre_ev, ih_new_ev⟩ := ih_ev x
        have heval_base_eq : ∀ (C' : TC0MultiCircuit) (inp' : Nat → WireSrc),
            (∀ j < C'.varCount, match inp' j with | .wire u => u < base0 | _ => True) →
            evalWireSrcWord x (tc0EvalGates x c.1 []) C'.varCount inp' =
              evalWireSrcWord x (tc0EvalGates x pre []) C'.varCount inp' := fun C' inp' hw' => by
          apply List.ext_getElem <;> simp only [evalWireSrcWord, List.length_map, List.length_range]
          intro j hj _; rw [List.getElem_map, List.getElem_map, List.getElem_range]
          cases hin : inp' j with
          | input _ => rfl
          | const _ => rfl
          | wire u =>
              have hu := hw' j hj; rw [hin] at hu
              dsimp only [WireSrc.eval]; exact hc_pre_ev u (Nat.lt_of_lt_of_le hu hb)
        refine ⟨fun w hw => ?_, fun i hi => ?_⟩
        · have hwc : w < c.1.length := by rw [hc_len]; omega
          rw [ih_pre_ev w hwc, hc_pre_ev w hw]
        · cases i with
          | zero =>
              simp only [List.getD_cons_zero, List.getElem_cons_zero]
              rw [← hc_new_ev]; apply List.map_congr_left
              intro o ho; exact ih_pre_ev o (hc_val.1 o ho)
          | succ k =>
              have hk : k < rest.length := by simp only [List.length_cons] at hi; omega
              simp only [List.getD_cons_succ, List.getElem_cons_succ]
              rw [ih_new_ev k hk]
              have hk_w := (hpairs (rest[k]) (List.mem_cons_of_mem _ (List.getElem_mem hk))).2.2.2
              rw [heval_base_eq _ _ fun j hj => (hk_w j hj).2]

private def crtReconTC0Body (ps : List Nat) (inW outW : Nat) : TC0MultiCircuit :=
  let m := ps.length; let M := prodList ps; let rawW := max outW (bitWidth (m * M) + 1)
  let maxP := ps.foldl max 2; let st0 := inputTC0Layer (m * inW)
  let termLists := (List.range m).map fun i => (List.range inW).map fun j => (i * inW + j, 2 ^ j % ps.getD i 1)
  let preds := (List.range m).flatMap fun i =>
    let p := ps.getD i 1; let mi := M / p; let inv := invMod mi p
    (List.range rawW).map fun b (s : Nat) => ((((s % p) * inv) % p) * mi).testBit b
  let stU := appendUnaryTables st0 (inW * (maxP - 1)) preds termLists
  let stAdd := appendTC0Subcircuit stU.1 (iaddTC0 m rawW rawW) fun k =>
    .wire (stU.2.getD ((k / rawW) * (m * rawW) + ((k / rawW) * rawW + k % rawW)) 0)
  let cmpPairs := (List.range (m + 1)).map fun q =>
    (cmpGeTC0 rawW, fun j => if j < rawW then .wire (stAdd.2.getD j 0) else .const ((q * M).testBit (j - rawW)))
  let stCmp := appendParallelSubcircuits cmpPairs stAdd.1
  let geWires := stCmp.2.map fun out => out.getD 0 0
  let stEq := appendLTFLayer stCmp.1
    ((List.range m).map fun q => TC0GateOp.ltf [geWires.getD q 0, geWires.getD (q + 1) 0] [1, -1] 1)
  let stQM := appendLTFLayer stEq.1 ((List.range rawW).map fun b =>
    let srcs := ((List.range m).filter fun q => (q * M).testBit b).map fun q => stEq.2.getD q 0
    TC0GateOp.ltf srcs (List.replicate srcs.length 1) 1)
  let stSub := appendTC0Subcircuit stQM.1 (subTC0 rawW) fun j =>
    if j < rawW then .wire (stAdd.2.getD j 0) else .wire (stQM.2.getD (j - rawW) 0)
  { varCount := m * inW, gates := stSub.1, outputs := stSub.2.take outW }

/-- Constant-depth `TC^0` constructive Chinese Remainder Theorem reconstruction circuit
`crtReconTC0 ps inW outW`, recovering `outW` bits of `crtReconNat ps rs` in depth `≤ 22` and
unit weight (`≤ 1`). -/
def crtReconTC0 (ps : List Nat) (inW outW : Nat) : TC0MultiCircuit :=
  if ps = [] ∨ outW = 0 then constFalseMulti (ps.length * inW) outW else crtReconTC0Body ps inW outW

private theorem crtRecon_size_bound {m inW maxP outW bw rawW iaddG cmpG subG : Nat}
    (hbw : rawW = max outW (bw + 1))
    (hiadd : iaddG ≤ (2 * m + rawW + rawW + 8) ^ 4)
    (hcmp : cmpG ≤ (m + 1) * (2 * rawW + (5 * rawW + 2)))
    (hsub : subG ≤ (rawW + 9) ^ 2) :
    m * inW + m * (2 * (inW * (maxP - 1) + 1) + m * rawW) + (m * rawW + iaddG) +
      cmpG + m + rawW + (2 * rawW + subG) ≤
        (4 * (m + inW + maxP + outW + bw) + 32) ^ 5 := by
  let N := 4 * (m + inW + maxP + outW + bw) + 32
  have hN32 : 32 ≤ N := by dsimp [N]; omega
  have hraw : rawW ≤ outW + bw + 1 := by omega
  have hmN : m ≤ N := by dsimp [N]; omega
  have hinN : inW ≤ N := by dsimp [N]; omega
  have hmaxPN : maxP ≤ N := by dsimp [N]; omega
  have hrawN : rawW ≤ N := by dsimp [N]; omega
  have hiadd_N : iaddG ≤ N ^ 4 := by
    have h2m : 2 * m + rawW + rawW + 8 ≤ N := by dsimp [N]; omega
    exact le_trans hiadd (Nat.pow_le_pow_left h2m 4)
  have h1 : m * inW ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hmN hinN
  have h2 : m * (2 * (inW * (maxP - 1) + 1) + m * rawW) ≤ 4 * N ^ 3 := by
    have hinp : inW * (maxP - 1) ≤ N ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul hinN (le_trans (Nat.sub_le _ 1) hmaxPN)
    have hmr : m * rawW ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hmN hrawN
    have hfac : 2 * (inW * (maxP - 1) + 1) + m * rawW ≤ 4 * N ^ 2 := by nlinarith
    refine le_trans (Nat.mul_le_mul_left m hfac) ?_
    rw [show 4 * N ^ 3 = N * (4 * N ^ 2) from by ring]; exact Nat.mul_le_mul_right _ hmN
  have h3 : cmpG ≤ N ^ 3 := by
    have h1c : m + 1 ≤ N := by dsimp [N]; omega
    have h2c : 2 * rawW + (5 * rawW + 2) ≤ N ^ 2 := by nlinarith
    refine le_trans hcmp (le_trans (Nat.mul_le_mul h1c h2c) ?_)
    rw [show N ^ 3 = N * N ^ 2 from by ring]
  have h4 : subG ≤ N ^ 2 := by
    have h9 : rawW + 9 ≤ N := by dsimp [N]; omega
    exact le_trans hsub (Nat.pow_le_pow_left h9 2)
  have hpoly : N ^ 2 + 4 * N ^ 3 + (N ^ 2 + N ^ 4) + N ^ 3 + N + N + (2 * N + N ^ 2) ≤ 32 * N ^ 4 := by
    have hp1 : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hp2 : N ^ 2 ≤ N ^ 3 := by rw [show N ^ 3 = N * N ^ 2 from by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
    have hp3 : N ^ 3 ≤ N ^ 4 := by rw [show N ^ 4 = N * N ^ 3 from by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmul : m * rawW ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hmN hrawN
  have hp5 : 32 * N ^ 4 ≤ N ^ 5 := by rw [show N ^ 5 = N * N ^ 4 from by ring]; exact Nat.mul_le_mul_right _ hN32
  have hrawN2 : 2 * rawW ≤ 2 * N := Nat.mul_le_mul_left 2 hrawN
  have hsum : m * inW + m * (2 * (inW * (maxP - 1) + 1) + m * rawW) + (m * rawW + iaddG) +
      cmpG + m + rawW + (2 * rawW + subG) ≤
        N ^ 2 + 4 * N ^ 3 + (N ^ 2 + N ^ 4) + N ^ 3 + N + N + (2 * N + N ^ 2) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 h2) (Nat.add_le_add hmul hiadd_N)) h3) hmN) hrawN) (Nat.add_le_add hrawN2 h4)
  exact le_trans hsum (le_trans hpoly hp5)

/-- Full semantic, structural, depth (`≤ 22`), polynomial size, and unit-weight specification of
`crtReconTC0 ps inW outW` for any nonempty duplicate-free prime list `ps`. -/
theorem crtReconTC0_spec (ps : List Nat) (inW outW : Nat) (hne : ps ≠ [])
    (hpr : ∀ p ∈ ps, IsPrime p) (hnd : ps.Nodup) :
    (crtReconTC0 ps inW outW).WellFormed ∧
    (crtReconTC0 ps inW outW).varCount = ps.length * inW ∧
    (crtReconTC0 ps inW outW).outputs.length = outW ∧
    (crtReconTC0 ps inW outW).depth ≤ 22 ∧
    (crtReconTC0 ps inW outW).gates.length ≤
      (4 * (ps.length + inW + ps.foldl max 2 + outW + bitWidth (ps.length * prodList ps)) + 32) ^ 5 ∧
    (crtReconTC0 ps inW outW).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = ps.length * inW →
      (crtReconTC0 ps inW outW).eval x = natToBits outW
        (crtReconNat ps ((List.range ps.length).map fun i => bitsToNat ((x.drop (i * inW)).take inW))) := by
  by_cases hout0 : outW = 0
  · subst hout0
    have heq : crtReconTC0 ps inW 0 = constFalseMulti (ps.length * inW) 0 := by simp [crtReconTC0]
    obtain ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := constFalseMulti_spec (ps.length * inW) 0
    rw [heq]; refine ⟨hwf, hvc, hol, by omega, by rw [hgl]; exact Nat.zero_le _, by omega, fun x _ => ?_⟩
    rw [hev x]; rfl
  · have hne_b : ¬(ps = [] ∨ outW = 0) := fun h => h.elim hne hout0
    rw [show crtReconTC0 ps inW outW = crtReconTC0Body ps inW outW by simp only [crtReconTC0, hne_b, ↓reduceIte]]
    dsimp only [crtReconTC0Body]
    set m := ps.length; set M := prodList ps; set rawW := max outW (bitWidth (m * M) + 1)
    set maxP := ps.foldl max 2
    have hm_pos : 0 < m := List.length_pos_of_ne_nil hne
    have hM_pos : 0 < M := prodList_pos ps fun p hp => by have := (hpr p hp).1; omega
    have hmaxP_ge2 : 2 ≤ maxP := foldl_max_ge_init ps 2
    have hraw_pos : 0 < rawW := by omega
    have hout_le : outW ≤ rawW := Nat.le_max_left _ _
    have hmM_lt : m * M < 2 ^ rawW := Nat.lt_of_lt_of_le (lt_pow_bitWidth (m * M))
      (Nat.pow_le_pow_right (by omega) (Nat.le_trans (Nat.le_succ _) (Nat.le_max_right _ _)))
    let st0 := inputTC0Layer (m * inW)
    let termLists := (List.range m).map fun i =>
      (List.range inW).map fun j => (i * inW + j, 2 ^ j % ps.getD i 1)
    let preds := (List.range m).flatMap fun i =>
      let p := ps.getD i 1; let mi := M / p; let inv := invMod mi p
      (List.range rawW).map fun b (s : Nat) => ((((s % p) * inv) % p) * mi).testBit b
    let stU := appendUnaryTables st0 (inW * (maxP - 1)) preds termLists
    let inpAdd (k : Nat) : WireSrc := .wire (stU.2.getD ((k / rawW) * (m * rawW) + ((k / rawW) * rawW + k % rawW)) 0)
    let addC := iaddTC0 m rawW rawW; let stAdd := appendTC0Subcircuit stU.1 addC inpAdd
    let cmpPairs := (List.range (m + 1)).map fun q => (cmpGeTC0 rawW,
      fun j => if j < rawW then WireSrc.wire (stAdd.2.getD j 0) else WireSrc.const ((q * M).testBit (j - rawW)))
    let stCmp := appendParallelSubcircuits cmpPairs stAdd.1
    let geWires := stCmp.2.map fun out => out.getD 0 0
    let eqGates := (List.range m).map fun q => TC0GateOp.ltf [geWires.getD q 0, geWires.getD (q + 1) 0] [1, -1] 1
    let stEq := appendLTFLayer stCmp.1 eqGates
    let qmGates := (List.range rawW).map fun b =>
      let srcs := ((List.range m).filter fun q => (q * M).testBit b).map fun q => stEq.2.getD q 0
      TC0GateOp.ltf srcs (List.replicate srcs.length 1) 1
    let stQM := appendLTFLayer stEq.1 qmGates
    let inpSub (j : Nat) : WireSrc := if j < rawW then .wire (stAdd.2.getD j 0) else .wire (stQM.2.getD (j - rawW) 0)
    let subC := subTC0 rawW; let stSub := appendTC0Subcircuit stQM.1 subC inpSub
    have h0 := inputTC0Layer_spec (m * inW)
    have h0_wt : (TC0MultiCircuit.mk (m * inW) st0 []).maxAbsWeight ≤ 1 := by rw [h0.2.2.2.2.1]; decide
    have htl_len : termLists.length = m := by simp [termLists]
    have hpreds_len : preds.length = m * rawW := by
      have hm_eq : ∀ i ∈ List.range m, ((List.range rawW).map fun b (s : Nat) =>
          ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
            (M / ps.getD i 1)).testBit b).length = rawW := fun _ _ => by simp
      rw [List.length_flatMap]; rw [show (List.range m).map (fun i => ((List.range rawW).map fun b (s : Nat) =>
        ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
          (M / ps.getD i 1)).testBit b).length) = List.replicate m rawW by
        apply List.ext_getElem <;> simp, List.sum_replicate, smul_eq_mul]
    obtain ⟨hu_len, hu_olen, hu_olt, hu_val, hu_D, hu_wt, hu_ev⟩ := appendUnaryTables_spec (m * inW) 0 1 st0
      (inW * (maxP - 1)) preds termLists h0.2.1 h0.2.2.1 h0_wt fun r hr q hq => by
        rw [htl_len] at hr; simp [termLists, hr] at hq; obtain ⟨j, hj, rfl⟩ := hq
        rw [h0.1]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right inW hr)
    have hu_wt' : (TC0MultiCircuit.mk (m * inW) stU.1 []).maxAbsWeight ≤ 1 :=
      by simpa [TC0MultiCircuit.maxAbsWeight] using le_trans hu_wt (by decide)
    obtain ⟨hadd_wf, hadd_vc, hadd_ol, hadd_dp, hadd_gl, hadd_wt, hadd_ev⟩ := iaddTC0_spec m rawW rawW
    have hstU_w_lt : ∀ i < m, ∀ b < rawW, stU.2.getD (i * (m * rawW) + (i * rawW + b)) 0 < stU.1.length :=
        fun i hi b hb => by
      have hidx : i * (m * rawW) + (i * rawW + b) < stU.2.length := by
        rw [hu_olen, htl_len, hpreds_len]
        have h1 : i * rawW + b < m * rawW :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
      rw [List.getD_eq_getElem _ _ hidx]; exact hu_olt _ (List.getElem_mem hidx)
    have hinpAdd_ok : ∀ k < addC.varCount, WireSrc.valid (m * inW) stU.1.length (inpAdd k) ∧
        (match inpAdd k with | .wire u => u < stU.1.length | _ => True) := fun k hk => by
      rw [hadd_vc] at hk
      have hlt := hstU_w_lt (k / rawW) ((Nat.div_lt_iff_lt_mul hraw_pos).mpr hk) (k % rawW) (Nat.mod_lt k hraw_pos)
      exact ⟨hlt, hlt⟩
    have hadd_val :=
      appendTC0Subcircuit_valid (m * inW) stU.1 addC inpAdd hu_val hadd_wf fun k hk => (hinpAdd_ok k hk).1
    have hadd_ev_c := appendTC0Subcircuit_eval stU.1 addC inpAdd hadd_wf fun k hk => (hinpAdd_ok k hk).2
    have hadd_dp_c := appendTC0Subcircuit_depths stU.1.length 3 11 stU.1 addC inpAdd le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stU.1 3 hu_D u)
      (fun d hd => le_trans (hu_D d hd) (by omega)) (by dsimp only [addC]; omega)
      fun k hk => (hinpAdd_ok k hk).2
    have hadd_bd := appendTC0Subcircuit_bounds stU.1 addC inpAdd
    have hadd_wt' : (TC0MultiCircuit.mk 0 stAdd.1 []).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk 0 stAdd.1 []).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stAdd.1 stAdd.2).maxAbsWeight := by
        simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hadd_bd.1]; exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using hu_wt') hadd_wt
    have hadd_w_lt : ∀ b < rawW, stAdd.2.getD b 0 < stAdd.1.length := fun b hb => by
      have hb' : b < stAdd.2.length := by rw [hadd_val.2.2.2, hadd_ol]; exact hb
      rw [List.getD_eq_getElem _ _ hb']; exact hadd_val.1 _ (List.getElem_mem hb')
    obtain ⟨hge_wf, hge_vc, hge_ol, hge_dp, hge_gl, hge_wt, hge_ev⟩ := cmpGeTC0_spec rawW
    obtain ⟨hcmp_hb, hcmp_len, hcmp_olen, hcmp_outs, hcmp_val, hcmp_dp, hcmp_dl, hcmp_wt, hcmp_ev⟩ :=
      appendParallelSubcircuits_spec (m * inW) stAdd.1.length 11 14 1 cmpPairs stAdd.1 le_rfl hadd_val.2.1
        (fun u _ => tc0Depths_getD_le_of_mem_le stAdd.1 11 hadd_dp_c.2 u)
        (fun d hd => le_trans (hadd_dp_c.2 d hd) (by omega)) hadd_wt' fun p hp => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
          refine ⟨hge_wf, by dsimp only; omega, hge_wt, fun j hj => ?_⟩
          rw [hge_vc] at hj; dsimp only; by_cases hjr : j < rawW
          · simp only [hjr, ↓reduceIte, WireSrc.valid]; exact ⟨hadd_w_lt j hjr, hadd_w_lt j hjr⟩
          · simp [hjr, WireSrc.valid]
    have hgeW_len : geWires.length = m + 1 := by
      dsimp only [geWires]; rw [List.length_map, hcmp_olen]; simp [cmpPairs]
    have hgeW_lt : ∀ q < m + 1, geWires.getD q 0 < stCmp.1.length := fun q hq => by
      have hq' : q < cmpPairs.length := by simp [cmpPairs, hq]
      have ho := hcmp_outs q hq'
      have h0_out : 0 < (stCmp.2.getD q []).length := by rw [ho.1]; simp [cmpPairs, hge_ol]
      have hget : geWires.getD q 0 = (stCmp.2.getD q []).getD 0 0 := by
        dsimp only [geWires]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hcmp_olen]; exact hq'), List.getElem_map,
          List.getD_eq_getElem stCmp.2 [] (by rw [hcmp_olen]; exact hq')]
      rw [hget, List.getD_eq_getElem _ _ h0_out]; exact ho.2 _ (List.getElem_mem h0_out)
    obtain ⟨heq_len, heq_olen, heq_olt, heq_val, heq_D, heq_wt, heq_ev⟩ := appendLTFLayer_step_m2 (m * inW) 14 1 1
      stCmp.1 eqGates hcmp_val hcmp_dl (by simpa [TC0MultiCircuit.maxAbsWeight] using hcmp_wt) fun g hg => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hq
        refine ⟨_, _, _, rfl, rfl, fun s hs => ?_, fun wt hwt => ?_⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at *
        · rcases hs with rfl | rfl <;> [exact hgeW_lt q (by omega); exact hgeW_lt (q + 1) (by omega)]
        · rcases hwt with rfl | rfl <;> decide
    have heq_w_lt : ∀ q < m, stEq.2.getD q 0 < stEq.1.length := fun q hq => by
      have hq' : q < stEq.2.length := by rw [heq_olen]; simp [eqGates, hq]
      rw [List.getD_eq_getElem _ _ hq']; exact heq_olt _ (List.getElem_mem hq')
    obtain ⟨hqm_len, hqm_olen, hqm_olt, hqm_val, hqm_D, hqm_wt, hqm_ev⟩ := appendLTFLayer_step_m2 (m * inW) 15 1 1
      stEq.1 qmGates heq_val heq_D (le_trans heq_wt (by decide)) fun g hg => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hg
        refine ⟨_, _, _, rfl, by simp, fun s hs => ?_, fun wt hwt => ?_⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact heq_w_lt q (List.mem_range.mp (List.mem_filter.mp hq).1)
        · rw [(List.mem_replicate.mp hwt).2]; decide
    obtain ⟨hsub_wf, hsub_vc, hsub_ol, hsub_dp, hsub_gl, hsub_wt, hsub_ev⟩ := subTC0_spec rawW
    have hadd_lt_qm : ∀ j < rawW, stAdd.2.getD j 0 < stQM.1.length := fun j hj => by
      have h1 : stAdd.2.getD j 0 < stCmp.1.length := Nat.lt_of_lt_of_le (hadd_w_lt j hj) hcmp_hb
      have h2 : stAdd.2.getD j 0 < stEq.1.length := by rw [heq_len]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
      rw [hqm_len]; exact Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)
    have hqm_w_lt : ∀ b < rawW, stQM.2.getD b 0 < stQM.1.length := fun b hb => by
      have hb' : b < stQM.2.length := by rw [hqm_olen]; simp [qmGates, hb]
      rw [List.getD_eq_getElem _ _ hb']; exact hqm_olt _ (List.getElem_mem hb')
    have hinpSub_ok : ∀ j < subC.varCount, WireSrc.valid (m * inW) stQM.1.length (inpSub j) ∧
        (match inpSub j with | .wire u => u < stQM.1.length | _ => True) := fun j hj => by
      rw [hsub_vc] at hj; dsimp only [inpSub]; by_cases hjr : j < rawW
      · simp only [hjr, ↓reduceIte, WireSrc.valid]; exact ⟨hadd_lt_qm j hjr, hadd_lt_qm j hjr⟩
      · simp only [hjr, ↓reduceIte, WireSrc.valid]
        exact ⟨hqm_w_lt (j - rawW) (by omega), hqm_w_lt (j - rawW) (by omega)⟩
    have hsub_val :=
      appendTC0Subcircuit_valid (m * inW) stQM.1 subC inpSub hqm_val hsub_wf fun j hj => (hinpSub_ok j hj).1
    have hsub_ev_c := appendTC0Subcircuit_eval stQM.1 subC inpSub hsub_wf fun j hj => (hinpSub_ok j hj).2
    have hsub_dp_c := appendTC0Subcircuit_depths stQM.1.length 16 22 stQM.1 subC inpSub le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stQM.1 16 hqm_D u)
      (fun d hd => le_trans (hqm_D d hd) (by omega)) (by dsimp only [subC]; omega)
      fun j hj => (hinpSub_ok j hj).2
    have hsub_bd := appendTC0Subcircuit_bounds stQM.1 subC inpSub
    have hwt_out : (TC0MultiCircuit.mk (m * inW) stSub.1 (stSub.2.take outW)).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk (m * inW) stSub.1 (stSub.2.take outW)).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stSub.1 stSub.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hsub_bd.1]
      exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using le_trans hqm_wt (by decide)) hsub_wt
    have hcmp_size : natSum cmpPairs (fun p => p.1.varCount + p.1.gates.length) ≤
        (m + 1) * (2 * rawW + (5 * rawW + 2)) := by
      dsimp only [cmpPairs]; rw [natSum_map_m2]
      calc natSum (List.range (m + 1)) (fun _ => (cmpGeTC0 rawW).varCount + (cmpGeTC0 rawW).gates.length)
          ≤ natSum (List.range (m + 1)) (fun _ => 2 * rawW + (5 * rawW + 2)) :=
            natSum_range_le_m2 fun _ _ => by rw [hge_vc]; exact Nat.add_le_add_left hge_gl _
        _ = (m + 1) * (2 * rawW + (5 * rawW + 2)) := natSum_range_const_m2 _ _
    have hsize : stSub.1.length ≤ (4 * (m + inW + maxP + outW + bitWidth (m * M)) + 32) ^ 5 := by
      rw [hsub_val.2.2.1, hsub_vc, hqm_len, List.length_map, List.length_range, heq_len, List.length_map,
        List.length_range, hcmp_len, hadd_val.2.2.1, hadd_vc, hu_len, h0.1, htl_len, hpreds_len]
      have hsubG : subC.gates.length ≤ (rawW + 9) ^ 2 := hsub_gl
      have haddG : addC.gates.length ≤ (2 * m + rawW + rawW + 8) ^ 4 := hadd_gl
      have hcmps : natSum cmpPairs (fun p => p.1.varCount + p.1.gates.length) ≤
          (m + 1) * (2 * rawW + (5 * rawW + 2)) := hcmp_size
      have heq_sum : m * inW + m * (2 * (inW * (maxP - 1) + 1) + m * rawW) + m * rawW +
          addC.gates.length + natSum cmpPairs (fun p => p.1.varCount + p.1.gates.length) +
          m + rawW + 2 * rawW + subC.gates.length =
          m * inW + m * (2 * (inW * (maxP - 1) + 1) + m * rawW) + (m * rawW + addC.gates.length) +
          natSum cmpPairs (fun p => p.1.varCount + p.1.gates.length) + m + rawW +
          (2 * rawW + subC.gates.length) := by ring
      rw [heq_sum]
      exact crtRecon_size_bound (m := m) (inW := inW) (maxP := maxP) (outW := outW)
        (bw := bitWidth (m * M)) (rawW := rawW) (iaddG := addC.gates.length)
        (cmpG := natSum cmpPairs fun p => p.1.varCount + p.1.gates.length) (subG := subC.gates.length)
        rfl haddG hcmps hsubG
    refine ⟨⟨fun o ho => hsub_val.1 o (List.mem_of_mem_take ho), hsub_val.2.1⟩, rfl,
      by rw [List.length_take, hsub_val.2.2.2, hsub_ol]; exact Nat.min_eq_left hout_le,
      depth_le_of_mem_le _ 22 hsub_dp_c.2, hsize, hwt_out, fun x hx => ?_⟩
    let rs := (List.range m).map fun i => bitsToNat ((x.drop (i * inW)).take inW)
    set Z := crtRawSum ps rs
    have hZ_lt_mM : Z < m * M := crtRawSum_lt hne hpr rs
    have hZ_lt : Z < 2 ^ rawW := lt_trans hZ_lt_mM hmM_lt
    set v0 := tc0EvalGates x st0 []; set vU := tc0EvalGates x stU.1 []
    set vAdd := tc0EvalGates x stAdd.1 []; set vCmp := tc0EvalGates x stCmp.1 []
    set vEq := tc0EvalGates x stEq.1 []; set vQM := tc0EvalGates x stQM.1 []
    have hv0_at : ∀ s < m * inW, lookup v0 s = lookup x s := fun s hs => by
      dsimp only [v0]; rw [h0.2.2.2.2.2 x, lookup_eq_getElem_m2 (by simp [hs])]; simp
    obtain ⟨_, hu_eval⟩ := hu_ev x
    have hS_mod : ∀ i < m,
        natSum (termLists.getD i []) (fun q => (lookup v0 q.1).toNat * q.2) % ps.getD i 1 =
          rs.getD i 0 % ps.getD i 1 := fun i hi => by
      have hterm_i : termLists.getD i [] = (List.range inW).map fun j => (i * inW + j, 2 ^ j % ps.getD i 1) := by
        simp [termLists, hi]
      have hrs_i : rs.getD i 0 = bitsToNat ((x.drop (i * inW)).take inW) := by simp [rs, hi]
      have hsub_len : ((x.drop (i * inW)).take inW).length = inW := by
        rw [List.length_take, List.length_drop, hx]
        have : (i + 1) * inW ≤ m * inW := Nat.mul_le_mul_right inW hi; rw [Nat.succ_mul] at this; omega
      rw [hterm_i, natSum_map_m2, hrs_i, bitsToNat_mod_eq_natSum, hsub_len]; congr 1
      refine natSum_range_congr_m2 fun j hj => ?_
      have hmul : (i + 1) * inW ≤ m * inW := Nat.mul_le_mul_right inW hi; rw [Nat.succ_mul] at hmul
      rw [hv0_at _ (by omega), lookup_eq_getElem_m2 (l := (x.drop (i * inW)).take inW) (by rw [hsub_len]; exact hj),
        lookup_eq_getElem_m2 (l := x) (by omega : i * inW + j < x.length), List.getElem_take, List.getElem_drop]
    have hS_le : ∀ i < m, natSum (termLists.getD i []) (fun q => (lookup v0 q.1).toNat * q.2) ≤ inW * (maxP - 1) :=
        fun i hi => by
      have hpi : IsPrime (ps.getD i 1) := by
        rw [List.getD_eq_getElem _ _ hi]; exact hpr _ (List.getElem_mem hi)
      have hpi_le : ps.getD i 1 ≤ maxP := by
        rw [List.getD_eq_getElem _ _ hi]; exact foldl_max_mem_le ps 2 _ (List.getElem_mem hi)
      have hpi_pos : 0 < ps.getD i 1 := by have := hpi.1; omega
      rw [show termLists.getD i [] = (List.range inW).map fun j => (i * inW + j, 2 ^ j % ps.getD i 1) from by
        simp [termLists, hi], natSum_map_m2]
      calc natSum (List.range inW) _ ≤ natSum (List.range inW) (fun _ => maxP - 1) := natSum_range_le_m2 fun j _ =>
            Nat.le_trans (Nat.mul_le_mul_right _ (Bool.toNat_le _))
              (by rw [Nat.one_mul]; have := Nat.mod_lt (2 ^ j) hpi_pos; omega)
        _ = inW * (maxP - 1) := natSum_range_const_m2 inW (maxP - 1)
    have hpreds_get : ∀ i < m, ∀ b < rawW, preds.getD (i * rawW + b) (fun _ => false) = fun (s : Nat) =>
        ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
          (M / ps.getD i 1)).testBit b := fun i hi b hb => by
      have hidx : i * rawW + b < preds.length := by
        rw [hpreds_len]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
      rw [List.getD_eq_getElem _ _ hidx]
      have hflat : ∀ (k : Nat), k < m → ((List.range rawW).map fun b (s : Nat) =>
          ((((s % ps.getD k 1) * invMod (M / ps.getD k 1) (ps.getD k 1)) % ps.getD k 1) *
            (M / ps.getD k 1)).testBit b).length = rawW := fun _ _ => by simp
      have hget : (let xs := List.flatMap (fun i => (List.range rawW).map fun b s =>
          ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
            (M / ps.getD i 1)).testBit b) (List.range m)
          xs[i * rawW + b]?) = some (fun (s : Nat) =>
          ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
            (M / ps.getD i 1)).testBit b) := by
        clear * - hi hb
        have : ∀ K, i < K → (let xs := List.flatMap (fun i => (List.range rawW).map fun b s =>
            ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
              (M / ps.getD i 1)).testBit b) (List.range K)
            xs[i * rawW + b]?) = some (fun (s : Nat) =>
            ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
              (M / ps.getD i 1)).testBit b) := by
          intro K; induction K with | zero => intro h; cases h | succ K ihK =>
            intro hiK; dsimp only
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            have hlenK : (List.flatMap (fun i => (List.range rawW).map fun b s =>
                ((((s % ps.getD i 1) * invMod (M / ps.getD i 1) (ps.getD i 1)) % ps.getD i 1) *
                  (M / ps.getD i 1)).testBit b) (List.range K)).length = K * rawW := by
              clear * -
              rw [List.length_flatMap]; induction K with | zero => simp | succ J ihk =>
                rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, ihk,
                  List.sum_singleton, List.length_map, List.length_range, Nat.succ_mul]
            by_cases hi_lt : i < K
            · rw [List.getElem?_append_left (by
                rw [hlenK]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (i * rawW))
                  (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi_lt))]; exact ihK hi_lt
            · have hieq : i = K := by omega
              subst hieq; rw [List.getElem?_append_right (by rw [hlenK]; exact Nat.le_add_right _ _),
                hlenK, Nat.add_sub_cancel_left]; simp [hb]
        dsimp only at this ⊢; exact this m hi
      rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hget; exact hget
    have hvU_term : ∀ i < m, ∀ b < rawW, lookup vU (stU.2.getD (i * (m * rawW) + (i * rawW + b)) 0) =
        (crtAlpha ps rs i * (M / ps.getD i 1)).testBit b := fun i hi b hb => by
      have hidx : i * rawW + b < preds.length := by
        rw [hpreds_len]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)
      have hm_ev := hu_eval i (by rw [htl_len]; exact hi) (hS_le i hi) (i * rawW + b) hidx
      rw [hpreds_len, hpreds_get i hi b hb] at hm_ev
      dsimp only [v0, vU] at hm_ev ⊢; rw [hm_ev]; congr 2; dsimp only [crtAlpha]; rw [hS_mod i hi]
      rw [Nat.mul_mod (rs.getD i 0 % _), Nat.mod_mod, ← Nat.mul_mod]
    have hinpAdd_word : evalWireSrcWord x vU addC.varCount inpAdd =
        (List.range m).flatMap fun i => natToBits rawW (crtAlpha ps rs i * (M / ps.getD i 1)) := by
      apply List.ext_getElem
      · rw [evalWireSrcWord, List.length_map, List.length_range, hadd_vc, List.length_flatMap,
          show (List.range m).map (fun i => (natToBits rawW (crtAlpha ps rs i * (M / ps.getD i 1))).length) =
            List.replicate m rawW by apply List.ext_getElem <;> simp [natToBits_length],
          List.sum_replicate, smul_eq_mul]
      · intro k hk1 hk2; rw [evalWireSrcWord, List.length_map, List.length_range, hadd_vc] at hk1
        simp only [evalWireSrcWord, List.getElem_map, List.getElem_range]; dsimp only [inpAdd, WireSrc.eval]
        have hi : k / rawW < m := (Nat.div_lt_iff_lt_mul hraw_pos).mpr hk1
        have hb : k % rawW < rawW := Nat.mod_lt k hraw_pos
        rw [hvU_term (k / rawW) hi (k % rawW) hb]
        clear * - hi hb hraw_pos
        have hflat : ∀ K, k / rawW < K →
            (let xs := (List.range K).flatMap (fun i =>
              natToBits rawW (crtAlpha ps rs i * (M / ps.getD i 1)));
            xs[k]?) =
            some ((crtAlpha ps rs (k / rawW) * (M / ps.getD (k / rawW) 1)).testBit (k % rawW)) := by
          intro K; induction K with | zero => intro h; cases h | succ K ihK =>
            intro hK; dsimp only; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
            have hlenK : (List.flatMap (fun i =>
                natToBits rawW (crtAlpha ps rs i * (M / ps.getD i 1))) (List.range K)).length = K * rawW := by
              clear * -
              rw [List.length_flatMap]; induction K with | zero => simp | succ J ihk =>
                rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, ihk,
                  List.sum_singleton, natToBits_length, Nat.succ_mul]
            by_cases hlt : k / rawW < K
            · have hk_lt : k < K * rawW := (Nat.div_lt_iff_lt_mul hraw_pos).mp hlt
              rw [List.getElem?_append_left (by rw [hlenK]; exact hk_lt)]; exact ihK hlt
            · have heq : k / rawW = K := by omega
              have hge : K * rawW ≤ k := by rw [← heq]; exact Nat.div_mul_le_self k rawW
              have hsub : k - K * rawW = k % rawW := by rw [← heq, Nat.mul_comm]; exact (Nat.mod_def k rawW).symm
              rw [List.getElem?_append_right (by rw [hlenK]; exact hge), hlenK, hsub, heq]
              rw [List.getElem?_eq_getElem (by rw [natToBits_length]; exact hb),
                getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb)]
        have hg := hflat m hi; dsimp only at hg; rw [List.getElem?_eq_getElem hk2, Option.some.injEq] at hg
        exact hg.symm
    have hadd_eval_eq : stAdd.2.map (lookup vAdd) = natToBits rawW Z := by
      rw [(hadd_ev_c x).2, hinpAdd_word, hadd_ev _ (by
        rw [List.length_flatMap]; induction m with | zero => simp | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, ihm,
            List.sum_singleton, natToBits_length, Nat.succ_mul])]
      congr 1; dsimp only [Z, crtRawSum]
      refine natSum_range_congr_m2 fun i hi => ?_
      have hdrop : ((List.range m).flatMap fun i =>
          natToBits rawW (crtAlpha ps rs i * (M / ps.getD i 1))).drop (i * rawW) =
          natToBits rawW (crtAlpha ps rs i * (M / ps.getD i 1)) ++
            ((List.range (m - (i + 1))).map (i + 1 + ·)).flatMap fun j =>
              natToBits rawW (crtAlpha ps rs j * (M / ps.getD j 1)) := by
        have hsplit : List.range m = List.range i ++ (i :: (List.range (m - (i + 1))).map (i + 1 + ·)) := by
          clear * - hi
          have hsub : ∀ k, List.range (i + 1 + k) = List.range i ++ (i :: (List.range k).map (i + 1 + ·)) := by
            intro k; induction k with
            | zero => simp [List.range_succ]
            | succ k ihk =>
                rw [Nat.add_succ, List.range_succ, ihk, List.range_succ, List.map_append,
                  List.map_singleton, List.append_assoc]; rfl
          have hr := hsub (m - (i + 1))
          rwa [show i + 1 + (m - (i + 1)) = m from by omega] at hr
        rw [hsplit, List.flatMap_append, List.flatMap_cons]
        have hlen_pre : ((List.range i).flatMap fun j =>
            natToBits rawW (crtAlpha ps rs j * (M / ps.getD j 1))).length = i * rawW := by
          clear * -
          rw [List.length_flatMap]; induction i with | zero => simp | succ i ihi =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, ihi,
              List.sum_singleton, natToBits_length, Nat.succ_mul]
        have hdrop_pre : ((List.range i).flatMap fun j =>
            natToBits rawW (crtAlpha ps rs j * (M / ps.getD j 1))).drop (i * rawW) = [] := by
          rw [← hlen_pre, List.drop_length]
        rw [List.drop_append, hdrop_pre, hlen_pre, Nat.sub_self, List.drop_zero,
          List.nil_append, List.flatMap_map]
      rw [hdrop, List.take_left' (natToBits_length _ _), bitsToNat_natToBits]
      have hterm_lt : crtAlpha ps rs i * (M / ps.getD i 1) < 2 ^ rawW := by
        have hpi : IsPrime ps[i] := hpr _ (List.getElem_mem hi)
        have hlt_M : crtAlpha ps rs i * (M / ps.getD i 1) < M := by
          have hpos : 0 < M / ps[i] := by
            rw [prodList_div_eq hi (by have := hpi.1; omega)]
            exact prodList_pos _ fun q hq => by have := (hpr q (List.mem_of_mem_eraseIdx hq)).1; omega
          rw [List.getD_eq_getElem ps 1 hi]
          calc crtAlpha ps rs i * (M / ps[i]) < ps[i] * (M / ps[i]) :=
                Nat.mul_lt_mul_of_pos_right (crtAlpha_lt hpr rs hi) hpos
            _ = M := by rw [prodList_div_eq hi (by have := hpi.1; omega), prodList_eraseIdx_mul ps i hi]
        exact lt_trans (lt_of_lt_of_le hlt_M (Nat.le_mul_of_pos_left M hm_pos)) hmM_lt
      exact Nat.mod_eq_of_lt hterm_lt
    have hvAdd_bit : ∀ b < rawW, lookup vAdd (stAdd.2.getD b 0) = Z.testBit b := fun b hb => by
      have hg := congrArg (fun l : List Bool => l.getD b false) hadd_eval_eq
      rw [List.getD_eq_getElem (stAdd.2.map (lookup vAdd)) false
          (by rw [List.length_map, hadd_val.2.2.2, hadd_ol]; exact hb),
        List.getElem_map,
        List.getD_eq_getElem (natToBits rawW Z) false (by rw [natToBits_length]; exact hb),
        getElem_natToBits_m2 rawW Z b (by rw [natToBits_length]; exact hb)] at hg
      rw [List.getD_eq_getElem stAdd.2 0 (by rw [hadd_val.2.2.2, hadd_ol]; exact hb)]
      exact hg
    have hvCmp_ge : ∀ q < m + 1, lookup vCmp (geWires.getD q 0) = decide (q * M ≤ Z) := fun q hq => by
      have hq' : q < cmpPairs.length := by simp [cmpPairs, hq]
      have hgw : geWires.getD q 0 = (stCmp.2.getD q []).getD 0 0 := by
        dsimp only [geWires]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hcmp_olen]; exact hq'), List.getElem_map,
          List.getD_eq_getElem stCmp.2 [] (by rw [hcmp_olen]; exact hq')]
      have hev_q := (hcmp_ev x).2 q hq'
      have houts_q := hcmp_outs q hq'
      have hlen1 : (stCmp.2.getD q []).length = 1 := by rw [houts_q.1]; simp [cmpPairs, hge_ol]
      have hmem0 : lookup vCmp ((stCmp.2.getD q []).getD 0 0) = ((cmpPairs[q]).1.eval
          (evalWireSrcWord x vAdd (cmpPairs[q]).1.varCount (cmpPairs[q]).2)).getD 0 false := by
        have hm0 := congrArg (fun l : List Bool => l.getD 0 false) hev_q
        have hlen0 : 0 < (stCmp.2.getD q []).length := by omega
        rw [List.getD_eq_getElem ((stCmp.2.getD q []).map (lookup vCmp)) false
          (by rw [List.length_map]; exact hlen0), List.getElem_map] at hm0
        rw [List.getD_eq_getElem (stCmp.2.getD q []) 0 hlen0]; exact hm0
      rw [hgw, hmem0]
      have hpair_q : cmpPairs[q] = (cmpGeTC0 rawW, fun j =>
          if j < rawW then .wire (stAdd.2.getD j 0) else .const ((q * M).testBit (j - rawW))) := by
        simp [cmpPairs, List.getElem_map]
      rw [hpair_q]
      have hword_q : evalWireSrcWord x vAdd (cmpGeTC0 rawW).varCount (fun j =>
          if j < rawW then .wire (stAdd.2.getD j 0) else .const ((q * M).testBit (j - rawW))) =
          natToBits rawW Z ++ natToBits rawW (q * M) := by
        apply List.ext_getElem
        · rw [evalWireSrcWord, List.length_map, List.length_range, hge_vc, List.length_append,
            natToBits_length, natToBits_length, Nat.two_mul]
        · intro j hj1 _; rw [evalWireSrcWord, List.length_map, List.length_range, hge_vc] at hj1
          simp only [evalWireSrcWord, List.getElem_map, List.getElem_range]
          by_cases hjr : j < rawW
          · simp only [hjr, ↓reduceIte, WireSrc.eval, hvAdd_bit j hjr]
            rw [List.getElem_append_left (by rw [natToBits_length]; exact hjr),
              getElem_natToBits_m2 rawW Z j (by rw [natToBits_length]; exact hjr)]
          · simp only [hjr, ↓reduceIte, WireSrc.eval]
            rw [List.getElem_append_right (by rw [natToBits_length]; omega)]
            simp only [natToBits_length]
            exact (getElem_natToBits_m2 rawW (q * M) (j - rawW) (by rw [natToBits_length]; omega)).symm
      rw [hword_q, hge_ev _ (by rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
        List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
        bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hZ_lt,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right M (by omega : q ≤ m)) hmM_lt)]; rfl
    obtain ⟨heq_pre, heq_new⟩ := heq_ev x; obtain ⟨hqm_pre, hqm_new⟩ := hqm_ev x
    have hvEq_q : ∀ q < m, lookup vEq (stEq.2.getD q 0) = decide (Z / M = q) := fun q hq => by
      have he := heq_new q (by simp [eqGates, hq])
      have helem : eqGates[q]'(by simp [eqGates, hq]) =
          TC0GateOp.ltf [geWires.getD q 0, geWires.getD (q + 1) 0] [1, -1] 1 := by simp [eqGates]
      rw [helem, eval_ltf2_m2, hvCmp_ge q (by omega), hvCmp_ge (q + 1) (by omega)] at he
      dsimp only [vEq]; rw [he]
      by_cases h1 : q * M ≤ Z <;> by_cases h2 : (q + 1) * M ≤ Z
      · have hne_q : Z / M ≠ q := fun hd => by
          have := Nat.lt_div_mul_add hM_pos (a := Z); rw [hd] at this
          have hadd : (q + 1) * M = q * M + M := Nat.succ_mul q M; omega
        simp [h1, h2, hne_q]
      · have heq_q : Z / M = q := by
          have hdm : M * (Z / M) + Z % M = Z := Nat.div_add_mod Z M
          have hmlt : Z % M < M := Nat.mod_lt Z hM_pos
          by_contra hne_q; rcases Nat.lt_or_gt_of_ne hne_q with hlt | hgt
          · have hmul_l : (Z / M + 1) * M ≤ q * M := Nat.mul_le_mul_right M hlt
            rw [Nat.succ_mul, Nat.mul_comm (Z / M) M] at hmul_l; omega
          · have hmul_r : (q + 1) * M ≤ (Z / M) * M := Nat.mul_le_mul_right M hgt
            rw [Nat.mul_comm (Z / M) M] at hmul_r; omega
        simp [h1, h2, heq_q]
      · have hadd : (q + 1) * M = q * M + M := Nat.succ_mul q M; omega
      · have hne_q : Z / M ≠ q := fun hd => h1 (by rw [← hd]; exact Nat.div_mul_le_self Z M)
        simp [h1, h2, hne_q]
    have hvQM_b : ∀ b < rawW, lookup vQM (stQM.2.getD b 0) = ((Z / M) * M).testBit b := fun b hb => by
      have he := hqm_new b (by simp [qmGates, hb])
      have helem : qmGates[b]'(by simp [qmGates, hb]) = TC0GateOp.ltf
          (((List.range m).filter fun q => (q * M).testBit b).map fun q => stEq.2.getD q 0)
          (List.replicate ((List.range m).filter fun q => (q * M).testBit b).length 1) 1 := by
        simp [qmGates]
      apply Bool.eq_iff_iff.mpr; dsimp only [vQM]
      rw [he, helem]; dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
      have hlen_f : (((List.range m).filter fun q => (q * M).testBit b).map fun q => stEq.2.getD q 0).length =
          ((List.range m).filter fun q => (q * M).testBit b).length := by simp
      rw [← hlen_f, ltfWireSum_replicate_one_m2, intSum_ltf_any_ge_one_m2]
      have hqm_lt : Z / M < m := by
        by_contra hge; have h1 : m ≤ Z / M := Nat.le_of_not_lt hge
        have h2 : m * M ≤ (Z / M) * M := Nat.mul_le_mul_right M h1
        have h3 : (Z / M) * M ≤ Z := Nat.div_mul_le_self Z M
        omega
      constructor
      · rintro ⟨w, hw, hw1⟩; obtain ⟨q, hqf, rfl⟩ := List.mem_map.mp hw
        have hq := List.mem_filter.mp hqf
        rw [hvEq_q q (List.mem_range.mp hq.1), decide_eq_true_eq] at hw1
        rw [hw1]; exact of_decide_eq_true (by simpa using hq.2)
      · intro hbit; refine ⟨stEq.2.getD (Z / M) 0, List.mem_map.mpr
          ⟨Z / M, List.mem_filter.mpr ⟨List.mem_range.mpr hqm_lt, by simpa using hbit⟩, rfl⟩, ?_⟩
        rw [hvEq_q (Z / M) hqm_lt, decide_eq_true_eq]
    have hinpSub_word : evalWireSrcWord x vQM subC.varCount inpSub =
        natToBits rawW Z ++ natToBits rawW ((Z / M) * M) := by
      apply List.ext_getElem
      · rw [evalWireSrcWord, List.length_map, List.length_range, hsub_vc, List.length_append,
          natToBits_length, natToBits_length, Nat.two_mul]
      · intro j hj1 _; rw [evalWireSrcWord, List.length_map, List.length_range, hsub_vc] at hj1
        simp only [evalWireSrcWord, List.getElem_map, List.getElem_range]; dsimp only [inpSub, WireSrc.eval]
        by_cases hjr : j < rawW
        · simp only [hjr, ↓reduceIte]
          have hpre_z : lookup vQM (stAdd.2.getD j 0) = lookup vAdd (stAdd.2.getD j 0) := by
            have h1 : stAdd.2.getD j 0 < stCmp.1.length := Nat.lt_of_lt_of_le (hadd_w_lt j hjr) hcmp_hb
            rw [hqm_pre _ (by rw [heq_len]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)), heq_pre _ h1,
              (hcmp_ev x).1 _ (hadd_w_lt j hjr)]
          rw [hpre_z, hvAdd_bit j hjr, List.getElem_append_left (by rw [natToBits_length]; exact hjr),
            getElem_natToBits_m2 rawW Z j (by rw [natToBits_length]; exact hjr)]
        · simp only [hjr, ↓reduceIte]
          rw [hvQM_b (j - rawW) (by omega), List.getElem_append_right (by rw [natToBits_length]; omega)]
          simp only [natToBits_length]
          exact (getElem_natToBits_m2 rawW ((Z / M) * M) (j - rawW) (by rw [natToBits_length]; omega)).symm
    have hsub_eval_eq : stSub.2.map (lookup (tc0EvalGates x stSub.1 [])) = natToBits rawW (crtReconNat ps rs) := by
      rw [(hsub_ev_c x).2, hinpSub_word, hsub_ev _ (by
        rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
        List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
        bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hZ_lt,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self Z M) hZ_lt)]
      congr 1; exact (crtReconNat_spec hpr hnd rs).2.1.symm
    dsimp only [TC0MultiCircuit.eval]
    rw [List.map_take, hsub_eval_eq, natToBits_take_prefix_m2 outW rawW _ hout_le]

/-! ## Section 2: Constant-Depth `TC⁰` Iterated Multiplication, Product, and Powering -/

private theorem bitWidth_le_add_one_m2 {x k : Nat} (hx : x < 2 ^ k) : bitWidth x ≤ k + 1 := by
  have h1 : 2 ^ bitWidth x ≤ 2 * (x + 1) := two_pow_bitWidth_le x
  have h2 : 2 * (x + 1) ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ']; omega
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (le_trans h1 h2)

private theorem iterProd_eq_prodList_m2 (xs : List Nat) : iterProd xs = prodList xs := by
  dsimp only [iterProd]
  suffices h : ∀ (l : List Nat) (acc : Nat), l.foldl (· * ·) acc = acc * prodList l by
    simpa using h xs 1
  intro l; induction l with
  | nil => intro acc; simp [prodList]
  | cons a as ih =>
      intro acc; simp only [List.foldl_cons, prodList, ih]; exact Nat.mul_assoc acc a (prodList as)

private theorem length_flatMap_range_const {α : Type} (m w : Nat) (f : Nat → List α)
    (hf : ∀ i < m, (f i).length = w) : ((List.range m).flatMap f).length = m * w := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf m (Nat.lt_succ_self m), Nat.succ_mul]

private theorem flatMap_range_constLen_getD {α : Type} (m w : Nat) (hw : 0 < w) (d : α)
    (f : Nat → List α) (hf : ∀ i < m, (f i).length = w) (k : Nat) (hk : k < m * w) :
    ((List.range m).flatMap f).getD k d = (f (k / w)).getD (k % w) d := by
  have hopt : ∀ M, (∀ i < M, (f i).length = w) → k < M * w →
      ((List.range M).flatMap f).getD k d = (f (k / w)).getD (k % w) d := by
    intro M; induction M with
    | zero => intro _ h0; simp at h0
    | succ M ih =>
        intro hfM hkM
        have hlenM : ((List.range M).flatMap f).length = M * w :=
          length_flatMap_range_const M w f fun i hi => hfM i (Nat.lt_succ_of_lt hi)
        let xs := (List.range M).flatMap f
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        by_cases hlt : k < M * w
        · have hk_xs : k < xs.length := by rw [hlenM]; exact hlt
          have hk_app : k < (xs ++ f M).length := by rw [List.length_append]; omega
          rw [List.getD_eq_getElem (xs ++ f M) d hk_app, List.getElem_append_left hk_xs,
            ← List.getD_eq_getElem xs d hk_xs]
          exact ih (fun i hi => hfM i (Nat.lt_succ_of_lt hi)) hlt
        · have hge : M * w ≤ k := Nat.le_of_not_lt hlt
          have hdm : w * (k / w) + k % w = k := Nat.div_add_mod k w
          have hmod : k % w < w := Nat.mod_lt k hw
          have hdiv : k / w = M := by
            by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hl | hg
            · have : (k / w + 1) * w ≤ M * w := Nat.mul_le_mul_right w hl
              rw [Nat.succ_mul, Nat.mul_comm (k / w) w] at this; omega
            · have : (M + 1) * w ≤ (k / w) * w := Nat.mul_le_mul_right w hg
              rw [Nat.mul_comm (k / w) w] at this; omega
          have hsub : k - M * w = k % w := by
            have := hdm; rw [hdiv, Nat.mul_comm w M] at this; omega
          have hk_app : k < (xs ++ f M).length := by
            rw [List.length_append, hlenM, hfM M (Nat.lt_succ_self M), ← Nat.succ_mul]; exact hkM
          have hfm_lt : k % w < (f M).length := by rw [hfM M (Nat.lt_succ_self M)]; exact hmod
          have hsub_xs : k - xs.length = k % w := by rw [hlenM]; exact hsub
          rw [List.getD_eq_getElem (xs ++ f M) d hk_app, hdiv, List.getD_eq_getElem (f M) d hfm_lt,
            List.getElem_append_right (by rw [hlenM]; exact hge)]
          congr 1
  exact hopt m hf hk

private theorem flatMap_range_constLen_drop_take {α : Type} (m w : Nat) (f : Nat → List α)
    (hf : ∀ i < m, (f i).length = w) (j : Nat) (hj : j < m) :
    (((List.range m).flatMap f).drop (j * w)).take w = f j := by
  have hsplit : List.range m = List.range j ++ (j :: (List.range (m - (j + 1))).map (j + 1 + ·)) := by
    have hsub : ∀ r, List.range (j + 1 + r) = List.range j ++ (j :: (List.range r).map (j + 1 + ·)) := by
      intro r; induction r with | zero => simp [List.range_succ] | succ r ihr =>
        rw [Nat.add_succ, List.range_succ, ihr, List.range_succ, List.map_append,
          List.map_singleton, List.append_assoc]; rfl
    have hr := hsub (m - (j + 1))
    rwa [show j + 1 + (m - (j + 1)) = m from by omega] at hr
  have hlen_pre : ((List.range j).flatMap f).length = j * w :=
    length_flatMap_range_const j w f fun i hi => hf i (lt_trans hi hj)
  have hdrop_pre : ((List.range j).flatMap f).drop (j * w) = [] := by
    rw [← hlen_pre, List.drop_length]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.drop_append, hdrop_pre, hlen_pre,
    Nat.sub_self, List.drop_zero, List.nil_append, List.take_left' (hf j hj)]

private theorem iterProd_lt_pow_mul (n : Nat) (xs : List Nat) (hne : xs ≠ [])
    (h : ∀ a ∈ xs, a < 2 ^ n) : iterProd xs < 2 ^ (xs.length * n) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a l ih =>
      rw [iterProd_eq_prodList_m2, prodList, ← iterProd_eq_prodList_m2]
      have ha : a < 2 ^ n := h a List.mem_cons_self
      cases l with
      | nil => simp [iterProd, ha]
      | cons b t =>
          have hl := ih (List.cons_ne_nil b t) fun y hy => h y (List.mem_cons_of_mem a hy)
          rw [List.length_cons, Nat.succ_mul, Nat.add_comm ((b :: t).length * n) n, Nat.pow_add 2]
          by_cases ha0 : a = 0
          · subst ha0; rw [Nat.zero_mul]; exact Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos _)
          · have h1 : a * iterProd (b :: t) < a * 2 ^ ((b :: t).length * n) :=
              Nat.mul_lt_mul_of_pos_left hl (Nat.pos_of_ne_zero ha0)
            have h2 : a * 2 ^ ((b :: t).length * n) < 2 ^ n * 2 ^ ((b :: t).length * n) :=
              Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
            exact lt_trans h1 h2

private theorem iterProd_replicate_m2 (k x : Nat) : iterProd (List.replicate k x) = x ^ k := by
  rw [iterProd_eq_prodList_m2]
  induction k with
  | zero => simp [prodList]
  | succ k ih => rw [List.replicate_succ, prodList, ih, Nat.pow_succ', Nat.mul_comm]

private theorem nat_pow_lt_pow_mul {x n : Nat} (hx : x < 2 ^ n) : ∀ m : Nat, x ^ (m + 1) < 2 ^ ((m + 1) * n)
  | 0 => by simpa using hx
  | m + 1 => by
      have ih := nat_pow_lt_pow_mul hx m
      rw [Nat.pow_succ', Nat.succ_mul, Nat.add_comm ((m + 1) * n) n, Nat.pow_add 2]
      by_cases hx0 : x = 0
      · subst hx0; rw [Nat.zero_mul]; exact Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos _)
      · have h1 : x * x ^ (m + 1) < x * 2 ^ ((m + 1) * n) :=
          Nat.mul_lt_mul_of_pos_left ih (Nat.pos_of_ne_zero hx0)
        have h2 : x * 2 ^ ((m + 1) * n) < 2 ^ n * 2 ^ ((m + 1) * n) :=
          Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
        exact lt_trans h1 h2

private theorem testBit_eq_false_of_lt_pow {x k j : Nat} (hx : x < 2 ^ k) (hkj : k ≤ j) :
    x.testBit j = false := by
  have hj : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hkj)
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hj]

private theorem ltfWireSum_map_weights_m2 (vals : Word) (l : List Nat) (ws_fn : Nat → Nat) (w_fn : Nat → Int) :
    ltfWireSum vals (l.map ws_fn) (l.map w_fn) =
      intSum l fun j => if lookup vals (ws_fn j) then w_fn j else 0 := by
  induction l with
  | nil => simp [ltfWireSum, intSum]
  | cons a tl ih =>
      dsimp only [ltfWireSum] at ih ⊢
      rw [List.map_cons, List.map_cons, List.zip_cons_cons, intSum_cons, intSum_cons, ih]

private theorem eqConst_intSum_iff (l : List Nat) (f g : Nat → Bool) :
    ((natSum l fun j => if f j then 1 else 0 : Int) ≤
      intSum l fun j => if g j then (if f j then (1 : Int) else -1) else 0) ↔
    ∀ j ∈ l, g j = f j := by
  have hle : ∀ xs : List Nat,
      intSum xs (fun j => if g j then (if f j then (1 : Int) else -1) else 0) ≤
        (natSum xs fun j => if f j then 1 else 0 : Int) := by
    intro xs; induction xs with
    | nil => simp [intSum, natSum]
    | cons a tl ih =>
        rw [intSum_cons, natSum_cons, Int.natCast_add]
        by_cases hfa : f a = true <;> by_cases hga : g a = true <;> simp [hfa, hga] <;> omega
  induction l with
  | nil => simp [intSum, natSum]
  | cons a tl ih =>
      have htl := hle tl
      rw [intSum_cons, natSum_cons, Int.natCast_add]
      constructor
      · intro hsum j hj
        have hga : g a = f a := by
          by_cases hfa : f a = true <;> by_cases hga' : g a = true <;>
            simp [hfa, hga'] at hsum ⊢ <;> omega
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hga
        · refine ih.mp ?_ j hj'
          by_cases hfa : f a = true <;> by_cases hga' : g a = true <;>
            simp [hfa, hga'] at hsum hga <;> omega
      · intro hall
        have ha : g a = f a := hall a List.mem_cons_self
        have htl_ge := ih.mpr fun j hj => hall j (List.mem_cons_of_mem _ hj)
        by_cases hfa : f a = true <;> simp [ha, hfa] at * <;> omega

/-- Constant-output `TC⁰` circuit `constBitsTC0 inW outW c` outputting `natToBits outW c` in
depth `≤ 1`, weight `0`, and exactly `2` gates regardless of bit widths. -/
def constBitsTC0 (inW outW c : Nat) : TC0MultiCircuit :=
  let st := appendLTFLayer ([] : List TC0GateOp) [TC0GateOp.ltf [] [] 0, TC0GateOp.ltf [] [] 1]
  { varCount := inW, gates := st.1, outputs := (List.range outW).map fun b => if c.testBit b then 0 else 1 }

/-- Structural, depth (`≤ 1`), constant-size (`2` gates), zero-weight, and semantic specification
of `constBitsTC0 inW outW c`. -/
theorem constBitsTC0_spec (inW outW c : Nat) :
    (constBitsTC0 inW outW c).WellFormed ∧
    (constBitsTC0 inW outW c).varCount = inW ∧
    (constBitsTC0 inW outW c).outputs.length = outW ∧
    (constBitsTC0 inW outW c).depth ≤ 1 ∧
    (constBitsTC0 inW outW c).gates.length = 2 ∧
    (constBitsTC0 inW outW c).maxAbsWeight = 0 ∧
    ∀ x : Word, (constBitsTC0 inW outW c).eval x = natToBits outW c := by
  dsimp only [constBitsTC0]
  obtain ⟨hlen, _, _, hval, hdp, hwt, hev⟩ := appendLTFLayer_step_m2 inW 0 0 0
    ([] : List TC0GateOp) [TC0GateOp.ltf [] [] 0, TC0GateOp.ltf [] [] 1]
    (fun i => (by cases i.2)) (fun d hd => by simp [tc0Depths] at hd) (by simp [TC0MultiCircuit.maxAbsWeight])
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact ⟨[], [], _, rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩)
  have hwt0 : (TC0MultiCircuit.mk inW
      (appendLTFLayer [] [TC0GateOp.ltf [] [] 0, TC0GateOp.ltf [] [] 1]).1
      ((List.range outW).map fun b => if c.testBit b then 0 else 1)).maxAbsWeight = 0 := by
    have hm : (TC0MultiCircuit.mk inW
        (appendLTFLayer [] [TC0GateOp.ltf [] [] 0, TC0GateOp.ltf [] [] 1]).1
        ((List.range outW).map fun b => if c.testBit b then 0 else 1)).maxAbsWeight =
        (TC0MultiCircuit.mk 0
          (appendLTFLayer [] [TC0GateOp.ltf [] [] 0, TC0GateOp.ltf [] [] 1]).1 []).maxAbsWeight := by
      simp [TC0MultiCircuit.maxAbsWeight]
    rw [hm]; exact Nat.eq_zero_of_le_zero hwt
  refine ⟨⟨fun o ho => ?_, hval⟩, rfl, by simp, depth_le_of_mem_le _ 1 hdp, by simpa using hlen, hwt0, fun x => ?_⟩
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ho
    by_cases hb : c.testBit b <;> simp [hb, hlen]
  · apply eq_natToBits_of_lookup_m2 _ outW c (by simp [TC0MultiCircuit.eval]) fun b hb => ?_
    dsimp only [TC0MultiCircuit.eval]
    rw [lookup_eq_getElem_m2 (by simp [hb]), List.getElem_map, List.getElem_map, List.getElem_range]
    have h0 := (hev x).2 0 (by decide)
    have h1 := (hev x).2 1 (by decide)
    simp only [List.getD, TC0GateOp.eval, ltfWireSum] at h0 h1
    by_cases hcb : c.testBit b
    · simp only [hcb, ↓reduceIte]; exact h0
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte]; exact h1

private def imulTC0Body (m n : Nat) : TC0MultiCircuit :=
  let B := m * n
  let ps := smallPrimes B
  let rW := bitWidth (smallPrimesBound B)
  let st0 := inputTC0Layer B
  let mulPairs := ps.map fun p => (iterModMulPrimeTC0 p m n rW, fun j => WireSrc.wire j)
  let stMul := appendParallelSubcircuits mulPairs st0
  let crtC := crtReconTC0 ps rW B
  let inpCRT (k : Nat) : WireSrc := .wire ((stMul.2.getD (k / rW) []).getD (k % rW) 0)
  let stCRT := appendTC0Subcircuit stMul.1 crtC inpCRT
  { varCount := B, gates := stCRT.1, outputs := stCRT.2 }

/-- Constant-depth `TC⁰` iterated multiplication circuit `imulTC0 m n` (`depth ≤ 30`, unit weight
`|w| ≤ 1`, polynomial size) computing the `m * n`-bit product of `m` `n`-bit unsigned integers
via parallel small-prime discrete logarithms and constructive CRT reconstruction. -/
def imulTC0 (m n : Nat) : TC0MultiCircuit :=
  if m = 0 ∨ n = 0 then constFalseMulti (m * n) (m * n) else imulTC0Body m n

private theorem imul_size_bound {B plen rW maxP bw mulG crtG : Nat}
    (hB : 1 ≤ B) (hplen : plen ≤ B) (hrW : rW ≤ 32 * (B + 16) ^ 2 + 2)
    (hmaxP : maxP ≤ 16 * (B + 16) ^ 2) (hbw : bw ≤ 3 * B + 7)
    (hmul : mulG ≤ plen * (B + (2 * B + 16 * (B + 16) ^ 2 + rW + 6) ^ 4))
    (hcrt : crtG ≤ (4 * (plen + rW + maxP + B + bw) + 32) ^ 5) :
    B + mulG + plen * rW + crtG ≤ (1024 * (B + 16) ^ 2) ^ 5 := by
  let K := (B + 16) ^ 2
  have hK : 289 ≤ K := by dsimp [K]; nlinarith
  have hBK : B ≤ K := by dsimp [K]; nlinarith
  have hrWK : rW ≤ 33 * K := by dsimp [K] at hK ⊢; omega
  have hmaxPK : maxP ≤ 16 * K := hmaxP
  have hbwK : bw ≤ 33 * K := by omega
  have hmG : 2 * B + 16 * K + rW + 6 ≤ 52 * K := by omega
  have hmul1 : mulG ≤ K * (K + (52 * K) ^ 4) := by
    refine le_trans hmul (Nat.mul_le_mul (le_trans hplen hBK) ?_)
    exact Nat.add_le_add hBK (Nat.pow_le_pow_left hmG 4)
  have hmul2 : mulG ≤ (64 * K) ^ 5 := by
    have hk1 : K ≤ (52 * K) ^ 4 := by
      have hk14 : K ≤ (52 * K) ^ 1 := by rw [Nat.pow_one]; omega
      have hpow14 : (52 * K) ^ 1 ≤ (52 * K) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      exact le_trans hk14 hpow14
    have hsum4 : K + (52 * K) ^ 4 ≤ 2 * (52 * K) ^ 4 := by
      have : K + (52 * K) ^ 4 ≤ (52 * K) ^ 4 + (52 * K) ^ 4 := Nat.add_le_add_right hk1 _
      exact le_trans this (le_of_eq (Nat.two_mul _).symm)
    have hmul_k : K * (2 * (52 * K) ^ 4) ≤ (64 * K) ^ 5 := by
      have hc : 2 * 52 ^ 4 ≤ 64 ^ 5 := by
        have h64 : 64 ^ 5 = 64 * 64 ^ 4 := by rw [← Nat.pow_succ']
        have h52 : 52 ^ 4 ≤ 64 ^ 4 := Nat.pow_le_pow_left (by decide) 4
        exact h64 ▸ Nat.mul_le_mul (by decide : 2 ≤ 64) h52
      calc K * (2 * (52 * K) ^ 4) = (2 * 52 ^ 4) * K ^ 5 := by ring
        _ ≤ 64 ^ 5 * K ^ 5 := Nat.mul_le_mul_right _ hc
        _ = (64 * K) ^ 5 := by ring
    exact le_trans hmul1 (le_trans (Nat.mul_le_mul_left K hsum4) hmul_k)
  have hcrv : plen * rW ≤ (64 * K) ^ 5 := by
    have h1 : plen * rW ≤ K * (33 * K) := Nat.mul_le_mul (le_trans hplen hBK) hrWK
    have hk25 : K ^ 2 ≤ K ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have h33 : 33 ≤ 64 ^ 5 := le_trans (by decide : 33 ≤ 64) (Nat.le_self_pow (by decide : 5 ≠ 0) 64)
    have h2 : K * (33 * K) ≤ (64 * K) ^ 5 := by
      calc K * (33 * K) = 33 * K ^ 2 := by ring
        _ ≤ 64 ^ 5 * K ^ 5 := Nat.mul_le_mul h33 hk25
        _ = (64 * K) ^ 5 := by ring
    exact le_trans h1 h2
  have hcrt_base : 4 * (plen + rW + maxP + B + bw) + 32 ≤ 512 * K := by omega
  have hcrt1 : crtG ≤ (512 * K) ^ 5 := le_trans hcrt (Nat.pow_le_pow_left hcrt_base 5)
  have h512 : 4 * (512 * K) ^ 5 ≤ (1024 * K) ^ 5 := by
    have hc : 4 * 512 ^ 5 ≤ 1024 ^ 5 := by
      have h25 : 2 ^ 5 * 512 ^ 5 = 1024 ^ 5 := by ring
      exact h25 ▸ Nat.mul_le_mul_right _ (by decide : 4 ≤ 2 ^ 5)
    calc 4 * (512 * K) ^ 5 = (4 * 512 ^ 5) * K ^ 5 := by ring
      _ ≤ 1024 ^ 5 * K ^ 5 := Nat.mul_le_mul_right _ hc
      _ = (1024 * K) ^ 5 := by ring
  have h64_512 : (64 * K) ^ 5 ≤ (512 * K) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hB_512 : B ≤ (512 * K) ^ 5 := by
    calc B ≤ K := hBK
      _ ≤ 512 * K := by omega
      _ ≤ (512 * K) ^ 5 := Nat.le_self_pow (by decide) _
  have hsum4 : B + mulG + plen * rW + crtG ≤ 4 * (512 * K) ^ 5 := by
    have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hB_512 (le_trans hmul2 h64_512))
      (le_trans hcrv h64_512)) hcrt1
    have h4eq : (512 * K) ^ 5 + (512 * K) ^ 5 + (512 * K) ^ 5 + (512 * K) ^ 5 = 4 * (512 * K) ^ 5 := by ring
    exact h4eq ▸ hs
  exact le_trans hsum4 h512

/-- Full semantic, structural, depth (`≤ 30`), polynomial size, and unit-weight specification of
`imulTC0 m n` for all `m, n : Nat`. -/
theorem imulTC0_spec (m n : Nat) :
    (imulTC0 m n).WellFormed ∧
    (imulTC0 m n).varCount = m * n ∧
    (imulTC0 m n).outputs.length = m * n ∧
    (imulTC0 m n).depth ≤ 30 ∧
    (imulTC0 m n).gates.length ≤ (1024 * (m * n + 16) ^ 2) ^ 5 ∧
    (imulTC0 m n).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = m * n →
      (imulTC0 m n).eval x =
        natToBits (m * n) (iterProd ((List.range m).map fun i => bitsToNat ((x.drop (i * n)).take n))) := by
  by_cases hzero : m = 0 ∨ n = 0
  · have hm0 : m * n = 0 := by rcases hzero with rfl | rfl <;> simp
    have heq : imulTC0 m n = constFalseMulti (m * n) (m * n) := by simp [imulTC0, hzero]
    obtain ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := constFalseMulti_spec (m * n) (m * n)
    rw [heq]; refine ⟨hwf, hvc, hol, by omega, ?_, by omega, fun x _ => ?_⟩
    · rw [hgl, hm0]; exact Nat.zero_le _
    · rw [hev x, hm0]; rfl
  · have hm_pos : 0 < m := by omega
    have hn_pos : 0 < n := by omega
    rw [show imulTC0 m n = imulTC0Body m n by simp [imulTC0, hzero]]
    dsimp only [imulTC0Body]
    set B := m * n
    have hB_pos : 0 < B := Nat.mul_pos hm_pos hn_pos
    set ps := smallPrimes B
    set rW := bitWidth (smallPrimesBound B)
    have hrW_pos : 0 < rW := one_le_bitWidth _
    obtain ⟨hpr, hnd, _, hple_bd, h2B_prim, hprim_ub, hps_len⟩ := primorial_spec B
    have hne : ps ≠ [] := by
      intro hnil
      have hpr0 : prodList ps = 1 := by rw [hnil]; rfl
      have h1 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB_pos
      have h2 : 2 ^ B ≤ prodList ps := h2B_prim
      omega
    have hrW_bd : ∀ p ∈ ps, p ≤ 2 ^ rW := fun p hp =>
      le_of_lt (lt_of_le_of_lt (hple_bd p hp) (lt_pow_bitWidth (smallPrimesBound B)))
    let st0 := inputTC0Layer B
    let mulPairs := ps.map fun p => (iterModMulPrimeTC0 p m n rW, fun j => WireSrc.wire j)
    let stMul := appendParallelSubcircuits mulPairs st0
    let crtC := crtReconTC0 ps rW B
    let inpCRT (k : Nat) : WireSrc := .wire ((stMul.2.getD (k / rW) []).getD (k % rW) 0)
    let stCRT := appendTC0Subcircuit stMul.1 crtC inpCRT
    have h0 := inputTC0Layer_spec B
    have h0_wt : (TC0MultiCircuit.mk B st0 []).maxAbsWeight ≤ 1 := by rw [h0.2.2.2.2.1]; decide
    have hmul_mem : ∀ q ∈ mulPairs,
        q.1.WellFormed ∧ 0 + q.1.depth ≤ 8 ∧ q.1.maxAbsWeight ≤ 1 ∧
          ∀ j < q.1.varCount, WireSrc.valid B st0.length (q.2 j) ∧
            (match q.2 j with | .wire u => u < st0.length | _ => True) := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hwf, hvc, _, hdp, _, hwt, _⟩ := iterModMulPrimeTC0_spec p m n rW (hpr p hp) hm_pos (hrW_bd p hp)
      refine ⟨hwf, by dsimp only; omega, hwt, fun j hj => ?_⟩
      rw [hvc] at hj; dsimp only [WireSrc.valid]; rw [h0.1]; exact ⟨hj, hj⟩
    obtain ⟨hmul_hb, hmul_len, hmul_olen, hmul_outs, hmul_val, hmul_dp, hmul_dl, hmul_wt, hmul_ev⟩ :=
      appendParallelSubcircuits_spec B st0.length 0 8 1 mulPairs st0 le_rfl h0.2.1
        (fun w _ => tc0Depths_getD_le_of_mem_le st0 0 h0.2.2.1 w)
        (fun d hd => le_trans (h0.2.2.1 d hd) (by omega)) h0_wt hmul_mem
    obtain ⟨hcrt_wf, hcrt_vc, hcrt_ol, hcrt_dp, hcrt_gl, hcrt_wt, hcrt_ev⟩ := crtReconTC0_spec ps rW B hne hpr hnd
    have hinpCRT_ok : ∀ k < crtC.varCount, WireSrc.valid B stMul.1.length (inpCRT k) ∧
        (match inpCRT k with | .wire u => u < stMul.1.length | _ => True) := fun k hk => by
      rw [hcrt_vc] at hk
      have hi : k / rW < ps.length := (Nat.div_lt_iff_lt_mul hrW_pos).mpr hk
      have hb : k % rW < rW := Nat.mod_lt k hrW_pos
      have ho := hmul_outs (k / rW) (by simp [mulPairs, hi])
      have h0l : k % rW < (stMul.2.getD (k / rW) []).length := by
        rw [ho.1]; simp [mulPairs, (iterModMulPrimeTC0_spec ps[k / rW] m n rW
          (hpr _ (List.getElem_mem hi)) hm_pos (hrW_bd _ (List.getElem_mem hi))).2.2.1, hb]
      have hlt : (stMul.2.getD (k / rW) []).getD (k % rW) 0 < stMul.1.length := by
        rw [List.getD_eq_getElem _ _ h0l]; exact ho.2 _ (List.getElem_mem h0l)
      exact ⟨hlt, hlt⟩
    have hcrt_val := appendTC0Subcircuit_valid B stMul.1 crtC inpCRT hmul_val hcrt_wf
      fun k hk => (hinpCRT_ok k hk).1
    have hcrt_ev_c := appendTC0Subcircuit_eval stMul.1 crtC inpCRT hcrt_wf
      fun k hk => (hinpCRT_ok k hk).2
    have hcrt_dp_c := appendTC0Subcircuit_depths stMul.1.length 8 30 stMul.1 crtC inpCRT le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stMul.1 8 hmul_dl u)
      (fun d hd => le_trans (hmul_dl d hd) (by omega)) (by dsimp only [crtC]; omega)
      fun k hk => (hinpCRT_ok k hk).2
    have hcrt_bd := appendTC0Subcircuit_bounds stMul.1 crtC inpCRT
    have hwt_out : (TC0MultiCircuit.mk B stCRT.1 stCRT.2).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk B stCRT.1 stCRT.2).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stCRT.1 stCRT.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hcrt_bd.1]
      exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using hmul_wt) hcrt_wt
    have hmulG_bd : natSum mulPairs (fun q => q.1.varCount + q.1.gates.length) ≤
        ps.length * (B + (2 * B + 16 * (B + 16) ^ 2 + rW + 6) ^ 4) := by
      dsimp only [mulPairs]; rw [natSum_map_m2]
      have hloop : ∀ qs : List Nat, (∀ p ∈ qs, IsPrime p) → (∀ p ∈ qs, p ≤ smallPrimesBound B) →
          (∀ p ∈ qs, p ≤ 2 ^ rW) →
          natSum qs (fun p => (iterModMulPrimeTC0 p m n rW).varCount +
            (iterModMulPrimeTC0 p m n rW).gates.length) ≤
            qs.length * (B + (2 * B + 16 * (B + 16) ^ 2 + rW + 6) ^ 4) := by
        intro qs; induction qs with
        | nil => intro _ _ _; simp [natSum]
        | cons p rest ih =>
            intro hqp hqb hqw
            rw [natSum_cons_m2, List.length_cons, Nat.succ_mul, Nat.add_comm _ (natSum rest _)]
            have hsp := iterModMulPrimeTC0_spec p m n rW (hqp p List.mem_cons_self) hm_pos
              (hqw p List.mem_cons_self)
            have hpl : p ≤ 16 * (B + 16) ^ 2 :=
              le_trans (hqb p List.mem_cons_self) (smallPrimesBound_le_quad B)
            have hmnB : m + n ≤ 2 * B := by
              have : m ≤ m * n := Nat.le_mul_of_pos_right m hn_pos
              have : n ≤ m * n := Nat.le_mul_of_pos_left n hm_pos
              omega
            have hterm : (iterModMulPrimeTC0 p m n rW).varCount + (iterModMulPrimeTC0 p m n rW).gates.length ≤
                B + (2 * B + 16 * (B + 16) ^ 2 + rW + 6) ^ 4 := by
              rw [hsp.2.1]
              exact Nat.add_le_add_left (le_trans hsp.2.2.2.2.1 (Nat.pow_le_pow_left (by omega) 4)) _
            exact Nat.add_le_add (ih (fun q hq => hqp q (List.mem_cons_of_mem _ hq))
              (fun q hq => hqb q (List.mem_cons_of_mem _ hq))
              (fun q hq => hqw q (List.mem_cons_of_mem _ hq))) hterm
      exact hloop ps hpr hple_bd hrW_bd
    have hsize : stCRT.1.length ≤ (1024 * (B + 16) ^ 2) ^ 5 := by
      rw [hcrt_val.2.2.1, hcrt_vc, hmul_len, h0.1]
      have hrW_ub : rW ≤ 32 * (B + 16) ^ 2 + 2 := by
        have h1 : rW < 2 ^ rW := Nat.lt_two_pow_self
        have h2 : 2 ^ rW ≤ 2 * (smallPrimesBound B + 1) := two_pow_bitWidth_le _
        have h3 : smallPrimesBound B ≤ 16 * (B + 16) ^ 2 := smallPrimesBound_le_quad B
        omega
      have hmaxP_ub : ps.foldl max 2 ≤ 16 * (B + 16) ^ 2 :=
        le_trans (smallPrimesMax_spec B).2.2 (smallPrimesBound_le_quad B)
      have hbw_ub : bitWidth (ps.length * prodList ps) ≤ 3 * B + 7 := by
        have hprim_pos : 0 < prodList ps := prodList_pos ps fun p hp => by have := (hpr p hp).1; omega
        have hsb : smallPrimesBound B + 1 ≤ 2 ^ (B + 6) := by
          have h1 := smallPrimesBound_le_two_pow B
          have h2 : 1 ≤ 2 ^ (B + 5) := Nat.one_le_two_pow
          rw [Nat.pow_succ']; omega
        have hlt : ps.length * prodList ps < 2 ^ (3 * B + 6) := by
          have hle1 : ps.length * prodList ps ≤ B * prodList ps := Nat.mul_le_mul_right _ hps_len
          have hlt2 : B * prodList ps < 2 ^ B * prodList ps :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self hprim_pos
          have hlt3 : prodList ps < 2 ^ B * (smallPrimesBound B + 1) := hprim_ub
          have hlt4 : 2 ^ B * prodList ps < 2 ^ B * (2 ^ B * 2 ^ (B + 6)) :=
            Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt3 (Nat.mul_le_mul_left _ hsb)) (Nat.pow_pos (by omega))
          have hpow : 2 ^ B * (2 ^ B * 2 ^ (B + 6)) = 2 ^ (3 * B + 6) := by
            rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
          exact hpow ▸ lt_of_le_of_lt hle1 (lt_trans hlt2 hlt4)
        exact bitWidth_le_add_one_m2 hlt
      exact imul_size_bound hB_pos hps_len hrW_ub hmaxP_ub hbw_ub hmulG_bd hcrt_gl
    refine ⟨⟨hcrt_val.1, hcrt_val.2.1⟩, rfl, by rw [hcrt_val.2.2.2, hcrt_ol],
      depth_le_of_mem_le _ 30 hcrt_dp_c.2, hsize, hwt_out, fun x hx => ?_⟩
    let xs := (List.range m).map fun i => bitsToNat ((x.drop (i * n)).take n)
    let vMul := tc0EvalGates x stMul.1 []
    have hv0_at : ∀ j < B, lookup (tc0EvalGates x st0 []) j = lookup x j := fun j hj => by
      rw [h0.2.2.2.2.2 x, lookup_eq_getElem_m2 (by simp [hj])]; simp
    have hmul_out_eval : ∀ i (hi : i < ps.length),
        (stMul.2.getD i []).map (lookup vMul) = natToBits rW (iterProd xs % ps[i]) := fun i hi => by
      have hi_m : i < mulPairs.length := by simp [mulPairs, hi]
      have hev_i := (hmul_ev x).2 i hi_m
      have hpair_i : mulPairs[i] = (iterModMulPrimeTC0 ps[i] m n rW, fun j => .wire j) := by
        simp [mulPairs, List.getElem_map]
      have hspec_i := iterModMulPrimeTC0_spec ps[i] m n rW
        (hpr _ (List.getElem_mem hi)) hm_pos (hrW_bd _ (List.getElem_mem hi))
      have hword_i : evalWireSrcWord x (tc0EvalGates x st0 []) (mulPairs[i]).1.varCount (mulPairs[i]).2 = x := by
        rw [hpair_i]; apply List.ext_getElem
        · dsimp only [evalWireSrcWord]; rw [List.length_map, List.length_range, hspec_i.2.1, hx]
        · intro j hj1 hj2; dsimp only [evalWireSrcWord] at hj1 ⊢
          rw [List.length_map, List.length_range, hspec_i.2.1] at hj1
          rw [List.getElem_map, List.getElem_range]
          dsimp only [WireSrc.eval]; rw [hv0_at j hj1, lookup_eq_getElem_m2 hj2]
      rw [hev_i, hword_i, hpair_i]; exact hspec_i.2.2.2.2.2.2 x hx
    let modWordFn := fun i => natToBits rW (iterProd xs % ps.getD i 1)
    have hmod_len : ∀ i < ps.length, (modWordFn i).length = rW := fun _ _ => natToBits_length _ _
    have hcrt_word : evalWireSrcWord x vMul crtC.varCount inpCRT =
        (List.range ps.length).flatMap modWordFn := by
      apply List.ext_getElem
      · dsimp only [evalWireSrcWord]
        rw [List.length_map, List.length_range, hcrt_vc, length_flatMap_range_const _ _ _ hmod_len]
      · intro k hk1 hk2
        dsimp only [evalWireSrcWord] at hk1 ⊢
        rw [List.length_map, List.length_range, hcrt_vc] at hk1
        rw [List.getElem_map, List.getElem_range]; dsimp only [inpCRT, WireSrc.eval]
        have hi : k / rW < ps.length := (Nat.div_lt_iff_lt_mul hrW_pos).mpr hk1
        have hb : k % rW < rW := Nat.mod_lt k hrW_pos
        have ho := hmul_outs (k / rW) (by simp [mulPairs, hi])
        have hlen_o : (stMul.2.getD (k / rW) []).length = rW := by
          rw [ho.1]; simp [mulPairs, (iterModMulPrimeTC0_spec ps[k / rW] m n rW
            (hpr _ (List.getElem_mem hi)) hm_pos (hrW_bd _ (List.getElem_mem hi))).2.2.1]
        have hbit : lookup vMul ((stMul.2.getD (k / rW) []).getD (k % rW) 0) =
            (iterProd xs % ps[k / rW]).testBit (k % rW) := by
          have hg := congrArg (fun l : List Bool => l.getD (k % rW) false) (hmul_out_eval (k / rW) hi)
          rw [List.getD_eq_getElem _ false (by rw [List.length_map, hlen_o]; exact hb), List.getElem_map,
            List.getD_eq_getElem (natToBits rW (iterProd xs % ps[k / rW])) false
              (by rw [natToBits_length]; exact hb),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb)] at hg
          rw [List.getD_eq_getElem (stMul.2.getD (k / rW) []) 0 (by rw [hlen_o]; exact hb)]; exact hg
        rw [hbit, ← List.getD_eq_getElem _ false hk2,
          flatMap_range_constLen_getD ps.length rW hrW_pos false modWordFn hmod_len k hk1]
        dsimp only [modWordFn]
        rw [List.getD_eq_getElem _ false (by rw [natToBits_length]; exact hb),
          getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb), List.getD_eq_getElem ps 1 hi]
    have hprod_lt : iterProd xs < prodList ps := by
      have hxs_len : xs.length = m := by simp [xs]
      have hxs_ne : xs ≠ [] := by intro h0'; rw [h0', List.length_nil] at hxs_len; omega
      have hlt_pow : iterProd xs < 2 ^ B := by
        have h := iterProd_lt_pow_mul n xs hxs_ne fun a ha => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          exact lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega)
            (le_trans (List.length_take_le _ _) (Nat.le_refl _)))
        rwa [hxs_len] at h
      exact lt_of_lt_of_le hlt_pow h2B_prim
    dsimp only [TC0MultiCircuit.eval]
    rw [(hcrt_ev_c x).2, hcrt_word,
      hcrt_ev _ (length_flatMap_range_const ps.length rW modWordFn hmod_len)]
    congr 1
    apply crtReconNat_unique hpr hnd _ hprod_lt
    intro j hj
    have hdrop : (((List.range ps.length).flatMap modWordFn).drop (j * rW)).take rW =
        natToBits rW (iterProd xs % ps[j]) := by
      rw [flatMap_range_constLen_drop_take ps.length rW modWordFn hmod_len j hj]
      dsimp only [modWordFn]; rw [List.getD_eq_getElem ps 1 hj]
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, List.length_range]; exact hj),
      List.getElem_map, List.getElem_range, hdrop, bitsToNat_natToBits]
    have hmod_lt : iterProd xs % ps[j] < 2 ^ rW := by
      have hp_ge : 2 ≤ ps[j] := (hpr _ (List.getElem_mem hj)).1
      exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (hrW_bd _ (List.getElem_mem hj))
    rw [Nat.mod_eq_of_lt hmod_lt, Nat.mod_mod]

/-- Constant-depth `TC⁰` two-factor `n`-bit binary multiplier `mulTC0 n` (`depth ≤ 30`, unit
weight, polynomial size), obtained as the `m = 2` specialization of `imulTC0`. -/
def mulTC0 (n : Nat) : TC0MultiCircuit := imulTC0 2 n

/-- Semantic, structural, depth (`≤ 30`), polynomial size, and unit-weight specification of
`mulTC0 n`, computing the `2 * n`-bit product `X * Y` of two `n`-bit operands. -/
theorem mulTC0_spec (n : Nat) :
    (mulTC0 n).WellFormed ∧
    (mulTC0 n).varCount = 2 * n ∧
    (mulTC0 n).outputs.length = 2 * n ∧
    (mulTC0 n).depth ≤ 30 ∧
    (mulTC0 n).gates.length ≤ (1024 * (2 * n + 16) ^ 2) ^ 5 ∧
    (mulTC0 n).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * n →
      (mulTC0 n).eval x = natToBits (2 * n) (bitsToNat (x.take n) * bitsToNat (x.drop n)) := by
  obtain ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := imulTC0_spec 2 n
  refine ⟨hwf, hvc, hol, hdp, hgl, hwt, fun x hx => ?_⟩
  dsimp only [mulTC0]; rw [hev x hx]
  have htake : (x.drop n).take n = x.drop n :=
    List.take_of_length_le (by rw [List.length_drop, hx]; omega)
  simp [iterProd, List.range_succ, htake]

private def powConstTC0Body (n k outW : Nat) : TC0MultiCircuit :=
  let st0 := inputTC0Layer n
  let stMul := appendTC0Subcircuit st0 (imulTC0 k n) fun j => .wire (j % n)
  let stZ := appendLTFLayer stMul.1 [TC0GateOp.ltf [] [] 1]
  let zWire := stZ.2.getD 0 0
  let outs := (List.range outW).map fun b => if b < k * n then stMul.2.getD b 0 else zWire
  { varCount := n, gates := stZ.1, outputs := outs }

/-- Constant-depth `TC⁰` constant-exponent powering circuit `powConstTC0 n k outW` (`depth ≤ 31`,
unit weight, polynomial size in `k * n`) computing `outW` bits of `X^k` for `X < 2^n`. -/
def powConstTC0 (n k outW : Nat) : TC0MultiCircuit :=
  if k = 0 then constBitsTC0 n outW 1
  else if n = 0 ∨ outW = 0 then constBitsTC0 n outW 0
  else powConstTC0Body n k outW

/-- Semantic, structural, depth (`≤ 31`), polynomial size, and unit-weight specification of
`powConstTC0 n k outW` for all `n, k, outW : Nat`. -/
theorem powConstTC0_spec (n k outW : Nat) :
    (powConstTC0 n k outW).WellFormed ∧
    (powConstTC0 n k outW).varCount = n ∧
    (powConstTC0 n k outW).outputs.length = outW ∧
    (powConstTC0 n k outW).depth ≤ 31 ∧
    (powConstTC0 n k outW).gates.length ≤ (2048 * (k * n + 16) ^ 2) ^ 5 ∧
    (powConstTC0 n k outW).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = n →
      (powConstTC0 n k outW).eval x = natToBits outW ((bitsToNat x) ^ k) := by
  by_cases hk0 : k = 0
  · subst hk0
    have heq : powConstTC0 n 0 outW = constBitsTC0 n outW 1 := by simp [powConstTC0]
    obtain ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := constBitsTC0_spec n outW 1
    rw [heq]; refine ⟨hwf, hvc, hol, by omega, ?_, by omega, fun x _ => by simp [hev x]⟩
    rw [hgl, Nat.zero_mul]; exact by decide
  · by_cases hno : n = 0 ∨ outW = 0
    · have heq : powConstTC0 n k outW = constBitsTC0 n outW 0 := by simp [powConstTC0, hk0, hno]
      obtain ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := constBitsTC0_spec n outW 0
      rw [heq]; refine ⟨hwf, hvc, hol, by omega, ?_, by omega, fun x hx => ?_⟩
      · rw [hgl]
        have h256 : 256 = 16 ^ 2 := rfl
        have hmin : (2048 * 256) ^ 5 ≤ (2048 * (k * n + 16) ^ 2) ^ 5 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left 2048
            (h256 ▸ Nat.pow_le_pow_left (by omega : 16 ≤ k * n + 16) 2)) 5
        have h2 : 2 ≤ (2048 * 256) ^ 5 := by decide
        exact le_trans h2 hmin
      · rw [hev x]; rcases hno with rfl | rfl
        · rw [List.length_eq_zero_iff.mp hx]; simp [bitsToNat, Nat.zero_pow (Nat.pos_of_ne_zero hk0)]
        · rfl
    · have hn_pos : 0 < n := by omega
      have hk_pos : 0 < k := by omega
      rw [show powConstTC0 n k outW = powConstTC0Body n k outW by simp [powConstTC0, hk0, hno]]
      dsimp only [powConstTC0Body]
      let st0 := inputTC0Layer n
      let mulC := imulTC0 k n
      let inpMul (j : Nat) : WireSrc := .wire (j % n)
      let stMul := appendTC0Subcircuit st0 mulC inpMul
      let stZ := appendLTFLayer stMul.1 [TC0GateOp.ltf [] [] 1]
      let zWire := stZ.2.getD 0 0
      let outs := (List.range outW).map fun b => if b < k * n then stMul.2.getD b 0 else zWire
      have h0 := inputTC0Layer_spec n
      have h0_wt : (TC0MultiCircuit.mk n st0 []).maxAbsWeight ≤ 1 := by rw [h0.2.2.2.2.1]; decide
      obtain ⟨hmul_wf, hmul_vc, hmul_ol, hmul_dp, hmul_gl, hmul_wt, hmul_ev⟩ := imulTC0_spec k n
      have hinp_ok : ∀ j < mulC.varCount, WireSrc.valid n st0.length (inpMul j) ∧
          (match inpMul j with | .wire u => u < st0.length | _ => True) := fun j _ => by
        dsimp only [inpMul, WireSrc.valid]; rw [h0.1]; exact ⟨Nat.mod_lt j hn_pos, Nat.mod_lt j hn_pos⟩
      have hmul_val := appendTC0Subcircuit_valid n st0 mulC inpMul h0.2.1 hmul_wf fun j hj => (hinp_ok j hj).1
      have hmul_ev_c := appendTC0Subcircuit_eval st0 mulC inpMul hmul_wf fun j hj => (hinp_ok j hj).2
      have hmul_dp_c := appendTC0Subcircuit_depths st0.length 0 30 st0 mulC inpMul le_rfl
        (fun w _ => tc0Depths_getD_le_of_mem_le st0 0 h0.2.2.1 w)
        (fun d hd => le_trans (h0.2.2.1 d hd) (by omega)) (by dsimp only [mulC]; omega)
        fun j hj => (hinp_ok j hj).2
      have hmul_bd := appendTC0Subcircuit_bounds st0 mulC inpMul
      have hmul_wt' : (TC0MultiCircuit.mk n stMul.1 []).maxAbsWeight ≤ 1 := by
        have hm1 : (TC0MultiCircuit.mk n stMul.1 []).maxAbsWeight =
            (TC0MultiCircuit.mk 0 stMul.1 stMul.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
        rw [hm1, hmul_bd.1]
        exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using h0_wt) hmul_wt
      obtain ⟨hz_len, hz_olen, hz_olt, hz_val, hz_dp, hz_wt, hz_ev⟩ := appendLTFLayer_step_m2 n 30 1 1
        stMul.1 [TC0GateOp.ltf [] [] 1] hmul_val.2.1 hmul_dp_c.2
        (by simpa [TC0MultiCircuit.maxAbsWeight] using hmul_wt')
        (fun g hg => by
          rcases List.mem_singleton.mp hg with rfl
          exact ⟨[], [], 1, rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩)
      have hz_w_lt : zWire < stZ.1.length := by
        have h0z : 0 < stZ.2.length := by rw [hz_olen]; decide
        dsimp only [zWire]; rw [List.getD_eq_getElem _ _ h0z]; exact hz_olt _ (List.getElem_mem h0z)
      have hwt_out : (TC0MultiCircuit.mk n stZ.1 outs).maxAbsWeight ≤ 1 := by
        have hm1 : (TC0MultiCircuit.mk n stZ.1 outs).maxAbsWeight =
            (TC0MultiCircuit.mk 0 stZ.1 []).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
        rw [hm1]; exact hz_wt
      have hsize : stZ.1.length ≤ (2048 * (k * n + 16) ^ 2) ^ 5 := by
        rw [hz_len, List.length_singleton, hmul_val.2.2.1, hmul_vc, h0.1]
        let K := (k * n + 16) ^ 2
        have hknK1 : k * n + 1 ≤ K := by
          have h1 : k * n + 1 ≤ k * n + 16 := by omega
          exact le_trans h1 (Nat.le_self_pow (by decide : 2 ≠ 0) _)
        have hnk : n ≤ k * n := Nat.le_mul_of_pos_left n hk_pos
        have hsum1 : n + k * n + 1 ≤ 2 * K := by omega
        have hk1 : 2 * K ≤ (1024 * K) ^ 5 := by
          have h256 : 16 ^ 2 ≤ K := Nat.pow_le_pow_left (by omega : 16 ≤ k * n + 16) 2
          have hpow : 1024 * K ≤ (1024 * K) ^ 5 := Nat.le_self_pow (by decide : 5 ≠ 0) _
          omega
        have hle2 : 2 * (1024 * K) ^ 5 ≤ (2048 * K) ^ 5 := by
          have hc : 2 * 1024 ^ 5 ≤ 2048 ^ 5 := by
            have h25 : 2 ^ 5 * 1024 ^ 5 = 2048 ^ 5 := by ring
            exact h25 ▸ Nat.mul_le_mul_right _ (by decide : 2 ≤ 2 ^ 5)
          calc 2 * (1024 * K) ^ 5 = (2 * 1024 ^ 5) * K ^ 5 := by ring
            _ ≤ 2048 ^ 5 * K ^ 5 := Nat.mul_le_mul_right _ hc
            _ = (2048 * K) ^ 5 := by ring
        have hadd : n + k * n + mulC.gates.length + 1 = (n + k * n + 1) + mulC.gates.length := by ring
        have hgl_k : mulC.gates.length ≤ (1024 * K) ^ 5 := hmul_gl
        have hsum2 := Nat.add_le_add hsum1 hgl_k
        have hsum3 : 2 * K + (1024 * K) ^ 5 ≤ 2 * (1024 * K) ^ 5 := by
          have := Nat.add_le_add_right hk1 ((1024 * K) ^ 5)
          exact le_trans this (le_of_eq (Nat.two_mul _).symm)
        exact hadd ▸ le_trans (le_trans hsum2 hsum3) hle2
      refine ⟨⟨fun o ho => ?_, hz_val⟩, rfl, by simp, depth_le_of_mem_le _ 31 hz_dp, hsize, hwt_out,
        fun x hx => ?_⟩
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ho
        by_cases hb : b < k * n
        · simp only [hb, ↓reduceIte]
          have hb' : b < stMul.2.length := by rw [hmul_val.2.2.2, hmul_ol]; exact hb
          rw [List.getD_eq_getElem _ _ hb', hz_len]
          exact Nat.lt_of_lt_of_le (hmul_val.1 _ (List.getElem_mem hb')) (Nat.le_add_right _ _)
        · simp only [hb, ↓reduceIte]; exact hz_w_lt
      · apply eq_natToBits_of_lookup_m2 _ outW ((bitsToNat x) ^ k) (by simp [TC0MultiCircuit.eval]) fun b hb => ?_
        dsimp only [TC0MultiCircuit.eval]
        rw [lookup_eq_getElem_m2 (by simp [hb]), List.getElem_map, List.getElem_map, List.getElem_range]
        by_cases hbk : b < k * n
        · simp only [hbk, ↓reduceIte]
          have hb_mul : b < stMul.2.length := by rw [hmul_val.2.2.2, hmul_ol]; exact hbk
          have hst_lt : stMul.2.getD b 0 < stMul.1.length := by
            rw [List.getD_eq_getElem _ _ hb_mul]; exact hmul_val.1 _ (List.getElem_mem hb_mul)
          rw [(hz_ev x).1 _ hst_lt]
          have hxlen : ∀ i, i < k → ((fun _ : Nat => x) i).length = n := fun _ _ => hx
          have hword_mul : evalWireSrcWord x (tc0EvalGates x st0 []) mulC.varCount inpMul =
              (List.range k).flatMap fun _ => x := by
            apply List.ext_getElem
            · dsimp only [evalWireSrcWord]
              rw [List.length_map, List.length_range, hmul_vc,
                length_flatMap_range_const k n (fun _ => x) hxlen]
            · intro j hj1 hj2; dsimp only [evalWireSrcWord] at hj1 ⊢
              rw [List.length_map, List.length_range, hmul_vc] at hj1
              rw [List.getElem_map, List.getElem_range]; dsimp only [inpMul, WireSrc.eval]
              have h0j : lookup (tc0EvalGates x st0 []) (j % n) = lookup x (j % n) := by
                rw [h0.2.2.2.2.2 x, lookup_eq_getElem_m2 (by simp [Nat.mod_lt j hn_pos])]; simp
              rw [h0j, lookup_eq_getElem_m2 (by rw [hx]; exact Nat.mod_lt j hn_pos),
                ← List.getD_eq_getElem _ false hj2,
                flatMap_range_constLen_getD k n hn_pos false (fun _ => x) hxlen j hj1,
                List.getD_eq_getElem _ false (by rw [hx]; exact Nat.mod_lt j hn_pos)]
          have hmul_out_eq : stMul.2.map (lookup (tc0EvalGates x stMul.1 [])) =
              natToBits (k * n) ((bitsToNat x) ^ k) := by
            rw [(hmul_ev_c x).2, hword_mul, hmul_ev _ (length_flatMap_range_const k n (fun _ => x) hxlen)]
            congr 1; rw [← iterProd_replicate_m2 k (bitsToNat x)]
            congr 1; apply List.ext_getElem <;> simp only [List.length_map, List.length_range, List.length_replicate]
            intro i hi1 _; rw [List.getElem_map, List.getElem_range, List.getElem_replicate]
            rw [flatMap_range_constLen_drop_take k n (fun _ => x) hxlen i hi1]
          have hg := congrArg (fun l : List Bool => l.getD b false) hmul_out_eq
          rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hb_mul), List.getElem_map,
            List.getD_eq_getElem (natToBits (k * n) ((bitsToNat x) ^ k)) false (by rw [natToBits_length]; exact hbk),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hbk)] at hg
          rw [List.getD_eq_getElem stMul.2 0 hb_mul]; exact hg
        · simp only [hbk, ↓reduceIte]
          have hz0 : lookup (tc0EvalGates x stZ.1 []) (stZ.2.getD 0 0) = false := by
            have hev0 := (hz_ev x).2 0 (by decide)
            simpa [TC0GateOp.eval, ltfWireSum] using hev0
          rw [hz0]
          have hpow_lt : (bitsToNat x) ^ k < 2 ^ (k * n) := by
            rw [show k = (k - 1) + 1 from by omega]
            exact nat_pow_lt_pow_mul (by rw [← hx]; exact bitsToNat_lt x) (k - 1)
          exact (testBit_eq_false_of_lt_pow hpow_lt (by omega)).symm

private def eqConstGate (eBase eW e : Nat) : TC0GateOp :=
  if e < 2 ^ eW then
    TC0GateOp.ltf ((List.range eW).map (eBase + ·)) ((List.range eW).map fun j => if e.testBit j then 1 else -1)
      (natSum (List.range eW) fun j => if e.testBit j then 1 else 0 : Int)
  else TC0GateOp.ltf [] [] 1

private def powTC0Body (n maxE eW outW : Nat) : TC0MultiCircuit :=
  let st0 := inputTC0Layer (n + eW)
  let powPairs := (List.range (maxE + 1)).map fun e => (powConstTC0 n e outW, fun j => WireSrc.wire j)
  let stPows := appendParallelSubcircuits powPairs st0
  let eqGates := (List.range (maxE + 1)).map fun e => eqConstGate n eW e
  let stEqs := appendLTFLayer stPows.1 eqGates
  let andGates := (List.range (maxE + 1)).flatMap fun e =>
    (List.range outW).map fun b => TC0GateOp.ltf [stEqs.2.getD e 0, (stPows.2.getD e []).getD b 0] [1, 1] 2
  let stAnd := appendLTFLayer stEqs.1 andGates
  let orGates := (List.range outW).map fun b =>
    TC0GateOp.ltf ((List.range (maxE + 1)).map fun e => stAnd.2.getD (e * outW + b) 0)
      (List.replicate (maxE + 1) 1) 1
  let stOr := appendLTFLayer stAnd.1 orGates
  { varCount := n + eW, gates := stOr.1, outputs := stOr.2 }

/-- Constant-depth `TC⁰` bounded-exponent powering circuit `powTC0 n maxE eW outW` (`depth ≤ 34`,
unit weight, size polynomial in `n, eW, maxE, outW`) computing `outW` bits of `X^E` for any
`n`-bit base `X` and `eW`-bit exponent `E ≤ maxE`. -/
def powTC0 (n maxE eW outW : Nat) : TC0MultiCircuit :=
  if outW = 0 then constBitsTC0 (n + eW) 0 0 else powTC0Body n maxE eW outW

private theorem powTC0_size_aux {n eW maxE outW pwG S K : Nat}
    (hS : S = n + eW + maxE * n + maxE + outW + 16) (hK : K = S ^ 2)
    (hpw : pwG ≤ (maxE + 1) * (n + (2048 * (maxE * n + 16) ^ 2) ^ 5)) :
    (n + eW) + pwG + (maxE + 1) + (maxE + 1) * outW + outW ≤ (4096 * K) ^ 6 := by
  have hS16 : 16 ≤ S := by omega
  have hSK : S ≤ K := hK ▸ Nat.le_self_pow (by decide : 2 ≠ 0) S
  have h1 : n + eW ≤ K := le_trans (by omega) hSK
  have hme : maxE + 1 ≤ K := le_trans (by omega) hSK
  have houtK : outW ≤ K := le_trans (by omega) hSK
  have hsubK : (maxE * n + 16) ^ 2 ≤ K := hK ▸ Nat.pow_le_pow_left (by omega : maxE * n + 16 ≤ S) 2
  have hmul_sum : pwG ≤ K * (K + (2048 * K) ^ 5) :=
    le_trans hpw (Nat.mul_le_mul hme (Nat.add_le_add (by omega)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsubK) 5)))
  have hk3 : K ≤ (2048 * K) ^ 5 :=
    le_trans (Nat.le_mul_of_pos_left K (by decide : 0 < 2048))
      (Nat.le_self_pow (by decide : 5 ≠ 0) (2048 * K))
  have h2K : K + (2048 * K) ^ 5 ≤ 2 * (2048 * K) ^ 5 := by
    have := Nat.add_le_add_right hk3 ((2048 * K) ^ 5); exact le_trans this (le_of_eq (Nat.two_mul _).symm)
  have hm_prod : K * (K + (2048 * K) ^ 5) ≤ 2 * 2048 ^ 5 * K ^ 6 := by
    calc K * (K + (2048 * K) ^ 5) ≤ K * (2 * (2048 * K) ^ 5) := Nat.mul_le_mul_left K h2K
      _ = 2 * 2048 ^ 5 * K ^ 6 := by ring
  have hk_1 : n + eW + (maxE + 1) + (maxE + 1) * outW + outW ≤ 2048 ^ 5 * K ^ 6 := by
    have h256K : 256 ≤ K := hK ▸ Nat.pow_le_pow_left hS16 2
    have hk2 : (maxE + 1) * outW ≤ K ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hme houtK
    have hk26 : K ^ 2 ≤ K ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlin : n + eW + (maxE + 1) + (maxE + 1) * outW + outW ≤ 4 * K ^ 2 := by
      have : K ≤ K ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) K
      omega
    exact le_trans hlin (Nat.mul_le_mul
      (le_trans (by decide : 4 ≤ 2048) (Nat.le_self_pow (by decide : 5 ≠ 0) 2048)) hk26)
  have htot : (n + eW) + pwG + (maxE + 1) + (maxE + 1) * outW + outW ≤ 3 * 2048 ^ 5 * K ^ 6 := by
    have hs1 := Nat.add_le_add hk_1 (le_trans hmul_sum hm_prod)
    have hre : n + eW + (maxE + 1) + (maxE + 1) * outW + outW + pwG =
        n + eW + pwG + (maxE + 1) + (maxE + 1) * outW + outW := by ring
    have h3eq : 2048 ^ 5 * K ^ 6 + 2 * 2048 ^ 5 * K ^ 6 = 3 * 2048 ^ 5 * K ^ 6 := by ring
    rw [← hre]; exact le_trans hs1 (le_of_eq h3eq)
  have hm3 : 3 * 2048 ^ 5 * K ^ 6 ≤ (4096 * K) ^ 6 := by
    have hc : 3 * 2048 ^ 5 ≤ 4096 ^ 6 := by
      have hpow6 : 4096 ^ 6 = 4096 * 4096 ^ 5 := by rw [← Nat.pow_succ']
      have hle5 : 2048 ^ 5 ≤ 4096 ^ 5 := Nat.pow_le_pow_left (by decide) 5
      exact hpow6 ▸ Nat.mul_le_mul (by decide : 3 ≤ 4096) hle5
    calc 3 * 2048 ^ 5 * K ^ 6 ≤ 4096 ^ 6 * K ^ 6 := Nat.mul_le_mul_right _ hc
      _ = (4096 * K) ^ 6 := by ring
  exact le_trans htot hm3

/-- Semantic, structural, depth (`≤ 34`), polynomial size, and unit-weight specification of
`powTC0 n maxE eW outW` for all `n, maxE, eW, outW : Nat` and exponents `E ≤ maxE`. -/
theorem powTC0_spec (n maxE eW outW : Nat) :
    (powTC0 n maxE eW outW).WellFormed ∧
    (powTC0 n maxE eW outW).varCount = n + eW ∧
    (powTC0 n maxE eW outW).outputs.length = outW ∧
    (powTC0 n maxE eW outW).depth ≤ 34 ∧
    (powTC0 n maxE eW outW).gates.length ≤ (4096 * (n + eW + maxE * n + maxE + outW + 16) ^ 2) ^ 6 ∧
    (powTC0 n maxE eW outW).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = n + eW → bitsToNat (x.drop n) ≤ maxE →
      (powTC0 n maxE eW outW).eval x = natToBits outW ((bitsToNat (x.take n)) ^ (bitsToNat (x.drop n))) := by
  by_cases hout0 : outW = 0
  · subst hout0
    have heq : powTC0 n maxE eW 0 = constBitsTC0 (n + eW) 0 0 := by simp [powTC0]
    obtain ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := constBitsTC0_spec (n + eW) 0 0
    rw [heq]; refine ⟨hwf, hvc, hol, by omega, ?_, by omega, fun x _ _ => ?_⟩
    · rw [hgl]
      have hmin : (4096 * 16 ^ 2) ^ 6 ≤ (4096 * (n + eW + maxE * n + maxE + 0 + 16) ^ 2) ^ 6 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 4096
          (Nat.pow_le_pow_left (by omega : 16 ≤ n + eW + maxE * n + maxE + 0 + 16) 2)) 6
      have h2 : 2 ≤ (4096 * 16 ^ 2) ^ 6 :=
        le_trans (by decide : 2 ≤ 4096 * 16 ^ 2) (Nat.le_self_pow (by decide : 6 ≠ 0) _)
      exact le_trans h2 hmin
    · rw [hev x]; rfl
  · rw [show powTC0 n maxE eW outW = powTC0Body n maxE eW outW by simp [powTC0, hout0]]
    dsimp only [powTC0Body]
    let st0 := inputTC0Layer (n + eW)
    let powPairs := (List.range (maxE + 1)).map fun e => (powConstTC0 n e outW, fun j => WireSrc.wire j)
    let stPows := appendParallelSubcircuits powPairs st0
    let eqGates := (List.range (maxE + 1)).map fun e => eqConstGate n eW e
    let stEqs := appendLTFLayer stPows.1 eqGates
    let andGates := (List.range (maxE + 1)).flatMap fun e =>
      (List.range outW).map fun b => TC0GateOp.ltf [stEqs.2.getD e 0, (stPows.2.getD e []).getD b 0] [1, 1] 2
    let stAnd := appendLTFLayer stEqs.1 andGates
    let orGates := (List.range outW).map fun b =>
      TC0GateOp.ltf ((List.range (maxE + 1)).map fun e => stAnd.2.getD (e * outW + b) 0)
        (List.replicate (maxE + 1) 1) 1
    let stOr := appendLTFLayer stAnd.1 orGates
    have h0 := inputTC0Layer_spec (n + eW)
    have h0_wt : (TC0MultiCircuit.mk (n + eW) st0 []).maxAbsWeight ≤ 1 := by rw [h0.2.2.2.2.1]; decide
    have hpow_mem : ∀ p ∈ powPairs, p.1.WellFormed ∧ 0 + p.1.depth ≤ 31 ∧ p.1.maxAbsWeight ≤ 1 ∧
        ∀ j < p.1.varCount, WireSrc.valid (n + eW) st0.length (p.2 j) ∧
          (match p.2 j with | .wire u => u < st0.length | _ => True) := by
      intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hwf, hvc, _, hdp, _, hwt, _⟩ := powConstTC0_spec n e outW
      refine ⟨hwf, by dsimp only; omega, hwt, fun j hj => ?_⟩
      rw [hvc] at hj; dsimp only [WireSrc.valid]; rw [h0.1]; exact ⟨by omega, by omega⟩
    obtain ⟨hpw_hb, hpw_len, hpw_olen, hpw_outs, hpw_val, hpw_dp, hpw_dl, hpw_wt, hpw_ev⟩ :=
      appendParallelSubcircuits_spec (n + eW) st0.length 0 31 1 powPairs st0 le_rfl h0.2.1
        (fun w _ => tc0Depths_getD_le_of_mem_le st0 0 h0.2.2.1 w)
        (fun d hd => le_trans (h0.2.2.1 d hd) (by omega)) h0_wt hpow_mem
    have heq_step : ∀ g ∈ eqGates, ∃ ws wts th, g = TC0GateOp.ltf ws wts th ∧ ws.length = wts.length ∧
        (∀ u ∈ ws, u < stPows.1.length) ∧ (∀ wt ∈ wts, Int.natAbs wt ≤ 1) := by
      intro g hg; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
      dsimp only [eqConstGate]; split_ifs
      · refine ⟨_, _, _, rfl, by simp, fun u hu => ?_, fun wt hwt => ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hj
          exact Nat.lt_of_lt_of_le (by rw [h0.1]; omega) hpw_hb
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hwt; by_cases hb : e.testBit j <;> simp [hb]
      · exact ⟨[], [], 1, rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
    obtain ⟨heq_len, heq_olen, heq_olt, heq_val, heq_dl, heq_wt, heq_ev⟩ := appendLTFLayer_step_m2 (n + eW)
      31 1 1 stPows.1 eqGates hpw_val hpw_dl (by simpa [TC0MultiCircuit.maxAbsWeight] using hpw_wt) heq_step
    have heq_lt : ∀ e ≤ maxE, stEqs.2.getD e 0 < stEqs.1.length := fun e he => by
      have hidx : e < stEqs.2.length := by rw [heq_olen]; simp [eqGates, he]
      rw [List.getD_eq_getElem _ _ hidx]; exact heq_olt _ (List.getElem_mem hidx)
    have hpw_bit_lt : ∀ e ≤ maxE, ∀ b < outW, (stPows.2.getD e []).getD b 0 < stEqs.1.length := fun e he b hb => by
      have he' : e < powPairs.length := by simp [powPairs, he]
      have ho := hpw_outs e he'
      have hb' : b < (stPows.2.getD e []).length := by
        rw [ho.1]; simp [powPairs, (powConstTC0_spec n e outW).2.2.1, hb]
      rw [List.getD_eq_getElem _ _ hb', heq_len]
      exact Nat.lt_of_lt_of_le (ho.2 _ (List.getElem_mem hb')) (Nat.le_add_right _ _)
    have hand_len : andGates.length = (maxE + 1) * outW := by
      clear * -
      dsimp only [andGates]; rw [List.length_flatMap]
      have : ∀ K, ((List.range K).map fun e => ((List.range outW).map fun b =>
          TC0GateOp.ltf [stEqs.2.getD e 0, (stPows.2.getD e []).getD b 0] [1, 1] 2).length).sum = K * outW := by
        intro K; induction K with | zero => simp | succ K ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, ih, List.sum_singleton,
            List.length_map, List.length_range, Nat.succ_mul]
      exact this (maxE + 1)
    have hand_step : ∀ g ∈ andGates, ∃ ws wts th, g = TC0GateOp.ltf ws wts th ∧ ws.length = wts.length ∧
        (∀ u ∈ ws, u < stEqs.1.length) ∧ (∀ wt ∈ wts, Int.natAbs wt ≤ 1) := by
      intro g hg
      obtain ⟨e, he, hg'⟩ := List.mem_flatMap.mp hg
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg'
      rw [List.mem_range] at he hb
      refine ⟨_, _, _, rfl, rfl, fun u hu => ?_, fun wt hwt => ?_⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      · rcases hu with rfl | rfl <;> [exact heq_lt e (by omega); exact hpw_bit_lt e (by omega) b hb]
      · rcases hwt with rfl | rfl <;> decide
    obtain ⟨hand_glen, hand_olen, hand_olt, hand_val, hand_dl, hand_wt, hand_ev⟩ := appendLTFLayer_step_m2 (n + eW)
      32 1 1 stEqs.1 andGates heq_val heq_dl (le_trans heq_wt (by decide)) hand_step
    have hand_lt : ∀ e ≤ maxE, ∀ b < outW, stAnd.2.getD (e * outW + b) 0 < stAnd.1.length := fun e he b hb => by
      have hidx : e * outW + b < stAnd.2.length := by
        rw [hand_olen, hand_len]
        have hmul : (e + 1) * outW ≤ (maxE + 1) * outW := Nat.mul_le_mul_right outW (by omega)
        rw [Nat.succ_mul] at hmul; omega
      rw [List.getD_eq_getElem _ _ hidx]; exact hand_olt _ (List.getElem_mem hidx)
    have hor_step : ∀ g ∈ orGates, ∃ ws wts th, g = TC0GateOp.ltf ws wts th ∧ ws.length = wts.length ∧
        (∀ u ∈ ws, u < stAnd.1.length) ∧ (∀ wt ∈ wts, Int.natAbs wt ≤ 1) := by
      intro g hg; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hb
      refine ⟨_, _, _, rfl, by simp, fun u hu => ?_, fun wt hwt => ?_⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu; exact hand_lt e (by rw [List.mem_range] at he; omega) b hb
      · rw [(List.mem_replicate.mp hwt).2]; decide
    obtain ⟨hor_glen, hor_olen, hor_olt, hor_val, hor_dl, hor_wt, hor_ev⟩ := appendLTFLayer_step_m2 (n + eW)
      33 1 1 stAnd.1 orGates hand_val hand_dl (le_trans hand_wt (by decide)) hor_step
    have hwt_out : (TC0MultiCircuit.mk (n + eW) stOr.1 stOr.2).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk (n + eW) stOr.1 stOr.2).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stOr.1 []).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1]; exact le_trans hor_wt (by decide)
    have hpw_size : natSum powPairs (fun p => p.1.varCount + p.1.gates.length) ≤
        (maxE + 1) * (n + (2048 * (maxE * n + 16) ^ 2) ^ 5) := by
      dsimp only [powPairs]; rw [natSum_map_m2]
      calc natSum (List.range (maxE + 1))
            (fun e => (powConstTC0 n e outW).varCount + (powConstTC0 n e outW).gates.length)
          ≤ natSum (List.range (maxE + 1)) (fun _ => n + (2048 * (maxE * n + 16) ^ 2) ^ 5) :=
            natSum_range_le_m2 fun e he => by
              have hsp := powConstTC0_spec n e outW; rw [hsp.2.1]
              have hle_m : e * n ≤ maxE * n := Nat.mul_le_mul_right n (by omega)
              exact Nat.add_le_add_left (le_trans hsp.2.2.2.2.1
                (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) 5)) _
        _ = (maxE + 1) * (n + (2048 * (maxE * n + 16) ^ 2) ^ 5) := natSum_range_const_m2 _ _
    have hsize : stOr.1.length ≤ (4096 * (n + eW + maxE * n + maxE + outW + 16) ^ 2) ^ 6 := by
      rw [hor_glen, List.length_map, List.length_range, hand_glen, hand_len, heq_len, List.length_map,
        List.length_range, hpw_len, h0.1]
      exact powTC0_size_aux rfl rfl hpw_size
    refine ⟨⟨hor_olt, hor_val⟩, rfl, by rw [hor_olen]; simp [orGates], depth_le_of_mem_le _ 34 hor_dl,
      hsize, hwt_out, fun x hx hE => ?_⟩
    set X := bitsToNat (x.take n); set E := bitsToNat (x.drop n)
    have hE_lt : E < 2 ^ eW := lt_of_lt_of_le (bitsToNat_lt _)
      (Nat.pow_le_pow_right (by omega) (by rw [List.length_drop, hx]; omega))
    have hv0_at : ∀ j < n + eW, lookup (tc0EvalGates x st0 []) j = lookup x j := fun j hj => by
      rw [h0.2.2.2.2.2 x, lookup_eq_getElem_m2 (by simp [hj])]; simp
    have hpow_eval : ∀ e (he : e ≤ maxE),
        (stPows.2.getD e []).map (lookup (tc0EvalGates x stPows.1 [])) = natToBits outW (X ^ e) := fun e he => by
      have he' : e < powPairs.length := by simp [powPairs, he]
      have hev_e := (hpw_ev x).2 e he'
      have hpair_e : powPairs[e] = (powConstTC0 n e outW, fun j => .wire j) := by simp [powPairs, List.getElem_map]
      have hspec_e := powConstTC0_spec n e outW
      have hword_e : evalWireSrcWord x (tc0EvalGates x st0 []) (powPairs[e]).1.varCount (powPairs[e]).2 =
          x.take n := by
        rw [hpair_e]; apply List.ext_getElem
        · dsimp only [evalWireSrcWord]
          rw [List.length_map, List.length_range, hspec_e.2.1, List.length_take, hx]; omega
        · intro j hj1 _; dsimp only [evalWireSrcWord] at hj1 ⊢
          rw [List.length_map, List.length_range, hspec_e.2.1] at hj1
          rw [List.getElem_map, List.getElem_range]; dsimp only [WireSrc.eval]
          rw [hv0_at j (by omega), lookup_eq_getElem_m2 (by rw [hx]; omega), List.getElem_take]
      rw [hev_e, hword_e, hpair_e]; exact hspec_e.2.2.2.2.2.2 (x.take n) (by rw [List.length_take, hx]; omega)
    obtain ⟨heq_pre, heq_new⟩ := heq_ev x
    have hvEq_e : ∀ e ≤ maxE, lookup (tc0EvalGates x stEqs.1 []) (stEqs.2.getD e 0) = decide (E = e) :=
        fun e he => by
      have hev := heq_new e (by simp [eqGates, he])
      have helem : eqGates[e]'(by simp [eqGates, he]) = eqConstGate n eW e := by simp [eqGates]
      rw [hev, helem]; dsimp only [eqConstGate]
      by_cases hlt : e < 2 ^ eW
      · simp only [hlt, ↓reduceIte, TC0GateOp.eval]
        rw [ltfWireSum_map_weights_m2, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        have hpre : ∀ j ∈ List.range eW, lookup (tc0EvalGates x stPows.1 []) (n + j) = (x.drop n).getD j false := by
          intro j hj; rw [List.mem_range] at hj
          rw [(hpw_ev x).1 _ (by rw [h0.1]; omega), hv0_at _ (by omega),
            lookup_eq_getElem_m2 (by rw [hx]; omega),
            List.getD_eq_getElem _ _ (by rw [List.length_drop, hx]; omega), List.getElem_drop]
        have hcongr : (intSum (List.range eW) fun j =>
            if lookup (tc0EvalGates x stPows.1 []) (n + j) then (if e.testBit j then (1 : Int) else -1) else 0) =
            intSum (List.range eW) fun j =>
              if (x.drop n).getD j false then (if e.testBit j then (1 : Int) else -1) else 0 := by
          have hloop : ∀ l : List Nat, (∀ j ∈ l, lookup (tc0EvalGates x stPows.1 []) (n + j) =
              (x.drop n).getD j false) →
              (intSum l fun j => if lookup (tc0EvalGates x stPows.1 []) (n + j) then
                (if e.testBit j then (1 : Int) else -1) else 0) =
                intSum l fun j => if (x.drop n).getD j false then (if e.testBit j then (1 : Int) else -1) else 0 := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ih =>
                intro hl; rw [intSum_cons, intSum_cons, hl a List.mem_cons_self,
                  ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
          exact hloop (List.range eW) hpre
        rw [hcongr, eqConst_intSum_iff]
        constructor
        · intro hall
          have hbits : x.drop n = natToBits eW e :=
            eq_natToBits_of_lookup_m2 _ eW e (by rw [List.length_drop, hx]; omega) fun j hj => by
              rw [lookup_eq_getElem_m2 (by rw [List.length_drop, hx]; omega),
                ← List.getD_eq_getElem (x.drop n) false (by rw [List.length_drop, hx]; omega)]
              exact hall j (List.mem_range.mpr hj)
          dsimp only [E]; rw [hbits, bitsToNat_natToBits, Nat.mod_eq_of_lt hlt]
        · intro hEe j hj; rw [List.mem_range] at hj; subst hEe
          rw [List.getD_eq_getElem _ _ (by rw [List.length_drop, hx]; omega),
            ← lookup_eq_getElem_m2 (by rw [List.length_drop, hx]; omega)]
          exact (testBit_bitsToNat (x.drop n) j).symm
      · simp only [hlt, ↓reduceIte, TC0GateOp.eval, ltfWireSum]
        have hne_e : E ≠ e := fun h => hlt (h ▸ hE_lt)
        simp [hne_e]
    obtain ⟨hand_pre, hand_new⟩ := hand_ev x
    have hvAnd_eb : ∀ e ≤ maxE, ∀ b < outW,
        lookup (tc0EvalGates x stAnd.1 []) (stAnd.2.getD (e * outW + b) 0) =
          (decide (E = e) && (X ^ e).testBit b) := fun e he b hb => by
      have hidx : e * outW + b < andGates.length := by
        rw [hand_len]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega))
      have hev := hand_new (e * outW + b) hidx
      have helem : andGates[e * outW + b]'hidx =
          TC0GateOp.ltf [stEqs.2.getD e 0, (stPows.2.getD e []).getD b 0] [1, 1] 2 := by
        have hout_pos : 0 < outW := by omega
        let rowFn := fun e' =>
          (List.range outW).map fun b' =>
            TC0GateOp.ltf [stEqs.2.getD e' 0, (stPows.2.getD e' []).getD b' 0] [1, 1] 2
        have hrow_len : ∀ e' < maxE + 1, (rowFn e').length = outW := fun _ _ => by simp [rowFn]
        have hidx_lt : e * outW + b < (maxE + 1) * outW := by rw [← hand_len]; exact hidx
        have hdiv : (e * outW + b) / outW = e := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hout_pos, Nat.div_eq_of_lt hb, Nat.zero_add]
        have hmod : (e * outW + b) % outW = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
        dsimp only [andGates]
        rw [← List.getD_eq_getElem _ (TC0GateOp.ltf [] [] 1) hidx,
          flatMap_range_constLen_getD (maxE + 1) outW hout_pos (TC0GateOp.ltf [] [] 1) rowFn hrow_len
            (e * outW + b) hidx_lt]
        dsimp only [rowFn]
        rw [List.getD_eq_getElem _ _ (by simp [hmod, hb]), List.getElem_map, List.getElem_range, hdiv, hmod]
      have hpw_pre : lookup (tc0EvalGates x stEqs.1 []) ((stPows.2.getD e []).getD b 0) = (X ^ e).testBit b := by
        have he' : e < powPairs.length := by simp [powPairs, he]
        have ho := hpw_outs e he'
        have hb' : b < (stPows.2.getD e []).length := by
          rw [ho.1]; simp [powPairs, (powConstTC0_spec n e outW).2.2.1, hb]
        rw [List.getD_eq_getElem (stPows.2.getD e []) 0 hb', heq_pre _ (ho.2 _ (List.getElem_mem hb'))]
        have hg := congrArg (fun l : List Bool => l.getD b false) (hpow_eval e he)
        rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hb'), List.getElem_map,
          List.getD_eq_getElem (natToBits outW (X ^ e)) false (by rw [natToBits_length]; exact hb),
          getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb)] at hg
        exact hg
      rw [hev, helem, eval_ltf2_m2, hvEq_e e he, hpw_pre]
      cases decide (E = e) <;> cases (X ^ e).testBit b <;> simp
    obtain ⟨_, hor_new⟩ := hor_ev x
    have hstOr_len : stOr.2.length = outW := by rw [hor_olen]; simp [orGates]
    apply eq_natToBits_of_lookup_m2 _ outW (X ^ E)
      (by dsimp only [TC0MultiCircuit.eval]; rw [List.length_map, hstOr_len]) fun b hb => ?_
    dsimp only [TC0MultiCircuit.eval]
    have hget : stOr.2[b]'(by rw [hstOr_len]; exact hb) = stOr.2.getD b 0 :=
      (List.getD_eq_getElem _ _ (by rw [hstOr_len]; exact hb)).symm
    rw [lookup_eq_getElem_m2 (by rw [List.length_map, hstOr_len]; exact hb), List.getElem_map, hget]
    have hev := hor_new b (by simp [orGates, hb])
    have helem : orGates[b]'(by simp [orGates, hb]) =
        TC0GateOp.ltf ((List.range (maxE + 1)).map fun e => stAnd.2.getD (e * outW + b) 0)
          (List.replicate (maxE + 1) 1) 1 := by simp [orGates]
    apply Bool.eq_iff_iff.mpr; rw [hev, helem]; dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
    have hrep : List.replicate (maxE + 1) (1 : Int) =
        List.replicate ((List.range (maxE + 1)).map fun e => stAnd.2.getD (e * outW + b) 0).length 1 := by simp
    rw [hrep, ltfWireSum_replicate_one_m2, intSum_ltf_any_ge_one_m2]
    constructor
    · rintro ⟨w, hw, hw1⟩; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw; rw [List.mem_range] at he
      rw [hvAnd_eb e (by omega) b hb, Bool.and_eq_true, decide_eq_true_eq] at hw1
      rw [hw1.1]; exact hw1.2
    · intro hbit; refine ⟨stAnd.2.getD (E * outW + b) 0,
        List.mem_map.mpr ⟨E, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [hvAnd_eb E hE b hb]; simp [hbit]

/-! ## Section 3: Beame–Cook–Hoover Constant-Depth `TC⁰` Exact Binary Integer Division -/

private theorem testBit_mul_two_pow (a k b : Nat) :
    (a * 2 ^ k).testBit b = if k ≤ b then a.testBit (b - k) else false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hkb : k ≤ b
  · simp only [hkb, ↓reduceIte]
    rw [show b = k + (b - k) from by omega, Nat.add_sub_cancel_left, Nat.pow_add,
      Nat.mul_comm a (2 ^ k), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos k)]
  · simp only [hkb, ↓reduceIte]
    rw [show k = (k - b) + b from by omega, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos b), show k - b = (k - b - 1) + 1 from by omega,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.and_comm, Nat.and_one_is_mod, Nat.mul_mod_left]
    decide

private theorem testBit_div_pow_two (a k b : Nat) : (a / 2 ^ k).testBit b = a.testBit (k + b) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem natToBits_drop_eq (a b v : Nat) :
    (natToBits (a + b) v).drop a = natToBits b (v / 2 ^ a) := by
  apply eq_natToBits_of_lookup_m2 _ b (v / 2 ^ a)
    (by rw [List.length_drop, natToBits_length]; omega) fun j hj => by
      rw [lookup_eq_getElem_m2 (by rw [List.length_drop, natToBits_length]; omega),
        List.getElem_drop, getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; omega), testBit_div_pow_two]

private theorem exists_msb_lt : ∀ m D : Nat, 0 < D → D < 2 ^ m →
    ∃ s < m, D.testBit s = true ∧ ∀ t, s < t → t < m → D.testBit t = false
  | 0, _, h0, h1 => by simp at h1; omega
  | m + 1, D, hpos, hlt => by
      by_cases hm : D.testBit m = true
      · exact ⟨m, Nat.lt_succ_self m, hm, fun t h1 h2 => by omega⟩
      · have hdm : D < 2 ^ m := by
          have hdm_eq : 2 ^ m * (D / 2 ^ m) + D % 2 ^ m = D := Nat.div_add_mod D (2 ^ m)
          have hq_lt2 : D / 2 ^ m < 2 := by
            by_contra hge; have h1 : 2 ≤ D / 2 ^ m := Nat.le_of_not_lt hge
            have h2 : 2 ^ m * 2 ≤ 2 ^ m * (D / 2 ^ m) := Nat.mul_le_mul_left _ h1
            rw [← Nat.pow_succ] at h2; omega
          have hq0 : D / 2 ^ m = 0 := by
            by_contra hne
            have h1 : D / 2 ^ m = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hq_lt2) (Nat.pos_of_ne_zero hne)
            have htb : D.testBit m = false := Bool.eq_false_iff.mpr hm
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, h1] at htb
            exact absurd htb (by decide)
          have hmod : D % 2 ^ m < 2 ^ m := Nat.mod_lt D (Nat.two_pow_pos m)
          rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm_eq; exact hdm_eq ▸ hmod
        obtain ⟨s, hsl, hs1, hs2⟩ := exists_msb_lt m D hpos hdm
        refine ⟨s, Nat.lt_succ_of_lt hsl, hs1, fun t h1 h2 => ?_⟩
        by_cases htm : t = m
        · subst htm; exact Bool.eq_false_iff.mpr hm
        · exact hs2 t h1 (by omega)

private theorem msb_bounds {n D s : Nat} (hD_lt : D < 2 ^ n) (hs_lt : s < n)
    (hs1 : D.testBit s = true) (hs2 : ∀ t, s < t → t < n → D.testBit t = false) :
    2 ^ s ≤ D ∧ D < 2 ^ (s + 1) := by
  have hlo : 2 ^ s ≤ D := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, bne_iff_ne, ne_eq] at hs1
    have hq_pos : 0 < D / 2 ^ s := Nat.pos_of_ne_zero fun h0' => by simp [h0'] at hs1
    calc 2 ^ s = 2 ^ s * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ s * (D / 2 ^ s) := Nat.mul_le_mul_left _ hq_pos
      _ ≤ 2 ^ s * (D / 2 ^ s) + D % 2 ^ s := Nat.le_add_right _ _
      _ = D := Nat.div_add_mod D (2 ^ s)
  have hup : ∀ r, s + 1 + r ≤ n → D < 2 ^ (s + 1 + r) → D < 2 ^ (s + 1) := by
    intro r; induction r with
    | zero => intro _ hlt; simpa using hlt
    | succ r ih =>
        intro hr hlt
        have htr : D.testBit (s + 1 + r) = false := hs2 (s + 1 + r) (by omega) hr
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at htr
        have hdm : 2 ^ (s + 1 + r) * (D / 2 ^ (s + 1 + r)) + D % 2 ^ (s + 1 + r) = D :=
          Nat.div_add_mod D (2 ^ (s + 1 + r))
        have hq_lt2 : D / 2 ^ (s + 1 + r) < 2 := by
          by_contra hge; have h1 : 2 ≤ D / 2 ^ (s + 1 + r) := Nat.le_of_not_lt hge
          have h2 : 2 ^ (s + 1 + r) * 2 ≤ 2 ^ (s + 1 + r) * (D / 2 ^ (s + 1 + r)) := Nat.mul_le_mul_left _ h1
          rw [← Nat.pow_succ, show (s + 1 + r).succ = s + 1 + (r + 1) from rfl] at h2; omega
        have hq0 : D / 2 ^ (s + 1 + r) = 0 := by
          by_contra hne
          have h1 : D / 2 ^ (s + 1 + r) = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hq_lt2) (Nat.pos_of_ne_zero hne)
          simp [h1] at htr
        have hmod : D % 2 ^ (s + 1 + r) < 2 ^ (s + 1 + r) := Nat.mod_lt D (Nat.two_pow_pos _)
        have hlt' : D < 2 ^ (s + 1 + r) := by rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm; rw [← hdm]; exact hmod
        exact ih (by omega) hlt'
  exact ⟨hlo, hup (n - (s + 1)) (by omega) (by rwa [show s + 1 + (n - (s + 1)) = n from by omega])⟩

private theorem intSum_neg_one_le_zero (vals : Word) (l : List Nat) :
    intSum l (fun w => if lookup vals w then (-1 : Int) else 0) ≤ 0 := by
  induction l with
  | nil => simp [intSum]
  | cons a tl ih => rw [intSum_cons]; cases lookup vals a <;> simp <;> omega

private theorem intSum_neg_one_ge_zero_iff (vals : Word) (l : List Nat) :
    (0 ≤ intSum l (fun w => if lookup vals w then (-1 : Int) else 0)) ↔ ∀ w ∈ l, lookup vals w = false := by
  induction l with
  | nil => simp [intSum]
  | cons a tl ih =>
      have hle := intSum_neg_one_le_zero vals tl
      rw [intSum_cons]; constructor
      · intro hsum w hw
        have ha : lookup vals a = false := by
          by_cases ha' : lookup vals a = true
          · simp [ha'] at hsum; omega
          · exact Bool.eq_false_iff.mpr ha'
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ha
        · exact ih.mp (by rw [ha] at hsum; simpa using hsum) w hw'
      · intro hall
        have ha := hall a List.mem_cons_self
        have htl := ih.mpr fun w hw => hall w (List.mem_cons_of_mem _ hw)
        simp [ha, htl]

private theorem ltfWireSum_replicate_neg_one (vals : Word) (ws : List Nat) :
    ltfWireSum vals ws (List.replicate ws.length (-1 : Int)) =
      intSum ws (fun w => if lookup vals w then (-1 : Int) else 0) := by
  induction ws with
  | nil => simp [ltfWireSum, intSum]
  | cons a l ih =>
      dsimp only [ltfWireSum] at ih ⊢
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons, intSum_cons, ih]

private def msbGate (dBase n k : Nat) : TC0GateOp :=
  TC0GateOp.ltf ((List.range (k + 1)).map fun j => dBase + (n - 1 - k) + j) (1 :: List.replicate k (-1)) 1

private theorem msbGate_eval (x vals : Word) (dBase n k D : Nat) (hk : k < n)
    (hD : ∀ t < n, lookup vals (dBase + t) = D.testBit t) :
    (msbGate dBase n k).eval x vals = true ↔
      (D.testBit (n - 1 - k) = true ∧ ∀ t, n - 1 - k < t → t < n → D.testBit t = false) := by
  have hr : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
    clear * -
    induction k with | zero => simp | succ k ih =>
      rw [List.range_succ]; conv_rhs => rw [List.range_succ]
      rw [List.map_append, List.map_singleton, ih, List.cons_append]
  dsimp only [msbGate, TC0GateOp.eval]
  rw [hr, List.map_cons, Nat.add_zero, decide_eq_true_eq]
  dsimp only [ltfWireSum]
  rw [List.zip_cons_cons, intSum_cons]
  have hmap_len : (((List.range k).map (· + 1)).map fun j => dBase + (n - 1 - k) + j).length = k := by simp
  have htl_eq : intSum (List.zip (((List.range k).map (· + 1)).map fun j => dBase + (n - 1 - k) + j)
      (List.replicate k (-1 : Int))) (fun p => if lookup vals p.1 then p.2 else 0) =
      intSum (((List.range k).map (· + 1)).map fun j => dBase + (n - 1 - k) + j)
        (fun w => if lookup vals w then (-1 : Int) else 0) := by
    have hltf := ltfWireSum_replicate_neg_one vals (((List.range k).map (· + 1)).map fun j => dBase + (n - 1 - k) + j)
    rw [hmap_len] at hltf; exact hltf
  rw [htl_eq]
  have hle_tl := intSum_neg_one_le_zero vals (((List.range k).map (· + 1)).map fun j => dBase + (n - 1 - k) + j)
  have h0 : lookup vals (dBase + (n - 1 - k)) = D.testBit (n - 1 - k) := hD _ (by omega)
  constructor
  · intro hsum
    have hfirst : lookup vals (dBase + (n - 1 - k)) = true := by
      by_contra hf; have hf' : lookup vals (dBase + (n - 1 - k)) = false := Bool.eq_false_iff.mpr hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte] at hsum; omega
    have hge0 : 0 ≤ intSum (((List.range k).map (· + 1)).map fun j => dBase + (n - 1 - k) + j)
        (fun w => if lookup vals w then (-1 : Int) else 0) := by
      simp only [hfirst, ↓reduceIte] at hsum; omega
    have hall := (intSum_neg_one_ge_zero_iff vals _).mp hge0
    refine ⟨h0 ▸ hfirst, fun t ht1 ht2 => ?_⟩
    have hw := hall (dBase + (n - 1 - k) + (t - (n - 1 - k))) (List.mem_map.mpr ⟨t - (n - 1 - k),
      List.mem_map.mpr ⟨t - (n - 1 - k) - 1, List.mem_range.mpr (by omega), by omega⟩, rfl⟩)
    rw [show dBase + (n - 1 - k) + (t - (n - 1 - k)) = dBase + t from by omega, hD t ht2] at hw
    exact hw
  · rintro ⟨h1, hrest⟩
    have hfirst : lookup vals (dBase + (n - 1 - k)) = true := h0.trans h1
    have hge0 : 0 ≤ intSum (((List.range k).map (· + 1)).map fun j => dBase + (n - 1 - k) + j)
        (fun w => if lookup vals w then (-1 : Int) else 0) := by
      apply (intSum_neg_one_ge_zero_iff vals _).mpr
      intro w hw; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hj; rw [List.mem_range] at hr'
      rw [show dBase + (n - 1 - k) + (r + 1) = dBase + (n - 1 - k + r + 1) from by omega,
        hD _ (by omega)]
      exact hrest _ (by omega) (by omega)
    simp only [hfirst, ↓reduceIte]; omega

/-- Reciprocal series `bchRecipSum n u = ∑_{j < 2n+1} u^j * 2^{n*(2n - j)}` for Beame–Cook–Hoover
integer division. -/
def bchRecipSum (n u : Nat) : Nat :=
  natSum (List.range (2 * n + 1)) fun j => u ^ j * 2 ^ (n * (2 * n - j))

private theorem bch_telescoping_aux (n u : Nat) (hu : u ≤ 2 ^ n) : ∀ m : Nat,
    (2 ^ n - u) * (natSum (List.range (m + 1)) fun j => u ^ j * 2 ^ (n * (m - j))) + u ^ (m + 1) =
      2 ^ (n * (m + 1))
  | 0 => by simp [natSum]; omega
  | m + 1 => by
      have ih := bch_telescoping_aux n u hu m
      have hsplit : natSum (List.range (m + 2)) (fun j => u ^ j * 2 ^ (n * (m + 1 - j))) =
          2 ^ n * (natSum (List.range (m + 1)) fun j => u ^ j * 2 ^ (n * (m - j))) + u ^ (m + 1) := by
        rw [List.range_succ, natSum_append_m2, natSum_cons_m2, show natSum [] (fun j =>
          u ^ j * 2 ^ (n * (m + 1 - j))) = 0 from rfl, Nat.add_zero, Nat.sub_self, Nat.mul_zero,
          Nat.pow_zero, Nat.mul_one]
        congr 1
        have hcongr : ∀ K, K ≤ m + 1 →
            natSum (List.range K) (fun j => u ^ j * 2 ^ (n * (m + 1 - j))) =
              2 ^ n * natSum (List.range K) (fun j => u ^ j * 2 ^ (n * (m - j))) := by
          intro K; induction K with | zero => intro _; simp [natSum] | succ K ihK =>
            intro hK
            rw [List.range_succ, natSum_append_m2, natSum_append_m2, ihK (by omega),
              natSum_cons_m2, natSum_cons_m2,
              show natSum [] (fun j => u ^ j * 2 ^ (n * (m + 1 - j))) = 0 from rfl,
              show natSum [] (fun j => u ^ j * 2 ^ (n * (m - j))) = 0 from rfl]
            simp only [Nat.add_zero, Nat.mul_add]
            congr 1
            rw [show m + 1 - K = (m - K) + 1 from by omega, Nat.mul_succ, Nat.add_comm (n * (m - K)) n,
              Nat.pow_add, Nat.mul_left_comm (u ^ K) (2 ^ n) (2 ^ (n * (m - K)))]
        exact hcongr (m + 1) le_rfl
      rw [hsplit, Nat.mul_add, Nat.mul_left_comm (2 ^ n - u) (2 ^ n) _]
      calc 2 ^ n * ((2 ^ n - u) * natSum (List.range (m + 1)) fun j => u ^ j * 2 ^ (n * (m - j))) +
            (2 ^ n - u) * u ^ (m + 1) + u ^ (m + 2)
          = 2 ^ n * ((2 ^ n - u) * natSum (List.range (m + 1)) fun j => u ^ j * 2 ^ (n * (m - j))) +
            ((2 ^ n - u) * u ^ (m + 1) + u * u ^ (m + 1)) := by
              rw [show u ^ (m + 2) = u * u ^ (m + 1) from by rw [Nat.pow_succ]; ring, Nat.add_assoc]
        _ = 2 ^ n * ((2 ^ n - u) * natSum (List.range (m + 1)) fun j => u ^ j * 2 ^ (n * (m - j))) +
            2 ^ n * u ^ (m + 1) := by
              congr 1; rw [← Nat.add_mul, Nat.sub_add_cancel hu]
        _ = 2 ^ n * (((2 ^ n - u) * natSum (List.range (m + 1)) fun j => u ^ j * 2 ^ (n * (m - j))) +
            u ^ (m + 1)) := by rw [← Nat.mul_add]
        _ = 2 ^ n * 2 ^ (n * (m + 1)) := by rw [ih]
        _ = 2 ^ (n * (m + 2)) := by rw [← Nat.pow_add, show n + n * (m + 1) = n * (m + 2) from by ring]

/-- Exact integer telescoping identity for `bchRecipSum`:
`(2^n - u) * bchRecipSum n u + u^(2n+1) = 2^{n*(2n+1)}` whenever `u ≤ 2^n`. -/
theorem bchRecipSum_telescoping (n u : Nat) (hu : u ≤ 2 ^ n) :
    (2 ^ n - u) * bchRecipSum n u + u ^ (2 * n + 1) = 2 ^ (n * (2 * n + 1)) := by
  exact bch_telescoping_aux n u hu (2 * n)

private theorem bch_div_bounds {n X D k₀ : Nat} (hn : 0 < n) (hX : X < 2 ^ n)
    (hD_pos : 0 < D) (hk₀ : k₀ < n) (hDp_lo : 2 ^ (n - 1) ≤ D * 2 ^ k₀) (hDp_hi : D * 2 ^ k₀ < 2 ^ n) :
    let D' := D * 2 ^ k₀
    let Xk := X * 2 ^ k₀
    let u := 2 ^ n - D'
    let W := n * (2 * n + 1)
    let S := bchRecipSum n u
    let q₀ := (Xk * S) / 2 ^ W
    (1 ≤ u ∧ u ≤ 2 ^ (n - 1) ∧ u < 2 ^ n) ∧
    S < 2 ^ W ∧
    q₀ < 2 ^ n ∧
    D * q₀ ≤ X ∧
    X ≤ D * q₀ + D ∧
    let rem₀ := X - D * q₀
    let adj := decide (D ≤ rem₀)
    (q₀ + adj.toNat = X / D ∧ (if adj then 0 else rem₀) = X % D) := by
  intro D' Xk u W S q₀
  have h2n1_eq : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 from by omega]
    rw [Nat.pow_succ', Nat.two_mul]
  have hD'_pos : 0 < D' := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hDp_lo
  have hu_bd : 1 ≤ u ∧ u ≤ 2 ^ (n - 1) ∧ u < 2 ^ n := by dsimp [u]; omega
  have htel : D' * S + u ^ (2 * n + 1) = 2 ^ W := by
    have ht := bchRecipSum_telescoping n u (le_of_lt hu_bd.2.2)
    rwa [show 2 ^ n - u = D' from by dsimp [u]; omega] at ht
  have huK_pos : 0 < u ^ (2 * n + 1) := Nat.pow_pos hu_bd.1
  have hS_lt : S < 2 ^ W := by
    have h1 : S ≤ D' * S := Nat.le_mul_of_pos_left S hD'_pos
    omega
  have hDq0_le : D' * q₀ ≤ Xk := by
    have hqW : q₀ * 2 ^ W ≤ Xk * S := Nat.div_mul_le_self (Xk * S) (2 ^ W)
    have hmul : (D' * q₀) * 2 ^ W ≤ Xk * 2 ^ W := by
      calc (D' * q₀) * 2 ^ W = D' * (q₀ * 2 ^ W) := by ring
        _ ≤ D' * (Xk * S) := Nat.mul_le_mul_left D' hqW
        _ = Xk * (D' * S) := by ring
        _ ≤ Xk * 2 ^ W := Nat.mul_le_mul_left Xk (by omega : D' * S ≤ 2 ^ W)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos W)
  have hDq_X : D * q₀ ≤ X := by
    have hmul : (D * q₀) * 2 ^ k₀ ≤ X * 2 ^ k₀ := by
      simpa [D', Xk, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hDq0_le
    exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos k₀)
  have hq0_lt : q₀ < 2 ^ n := by
    have hq_le : q₀ ≤ D * q₀ := Nat.le_mul_of_pos_left q₀ hD_pos
    omega
  have hX_le : X ≤ D * q₀ + D := by
    have hXk_lt : Xk < 2 ^ (2 * n) := by
      have hk_pow : 2 ^ k₀ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (le_of_lt hk₀)
      have h1 : X * 2 ^ k₀ < 2 ^ (n + k₀) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hX (Nat.two_pow_pos k₀)
      have h2 : 2 ^ (n + k₀) ≤ 2 ^ (2 * n) := by
        rw [Nat.two_mul, Nat.pow_add, Nat.pow_add]; exact Nat.mul_le_mul_left _ hk_pow
      exact lt_of_lt_of_le h1 h2
    have huK_le : u ^ (2 * n + 1) ≤ 2 ^ ((n - 1) * (2 * n + 1)) := by
      calc u ^ (2 * n + 1) ≤ (2 ^ (n - 1)) ^ (2 * n + 1) := Nat.pow_le_pow_left hu_bd.2.1 _
        _ = 2 ^ ((n - 1) * (2 * n + 1)) := (Nat.pow_mul 2 (n - 1) (2 * n + 1)).symm
    have hW_exp : 2 * n + (n - 1) * (2 * n + 1) < W := by
      have h1 : 2 * n + (n - 1) * (2 * n + 1) + 1 = n * (2 * n + 1) := by
        calc 2 * n + (n - 1) * (2 * n + 1) + 1
            = (n - 1) * (2 * n + 1) + 1 * (2 * n + 1) := by omega
          _ = (n - 1 + 1) * (2 * n + 1) := (Nat.add_mul (n - 1) 1 (2 * n + 1)).symm
          _ = n * (2 * n + 1) := by rw [Nat.sub_add_cancel hn]
      dsimp [W]; omega
    have hXkuK_lt : Xk * u ^ (2 * n + 1) < 2 ^ W := by
      have h1 : Xk * u ^ (2 * n + 1) < 2 ^ (2 * n) * 2 ^ ((n - 1) * (2 * n + 1)) :=
        Nat.mul_lt_mul_of_lt_of_le' hXk_lt huK_le huK_pos
      rw [← Nat.pow_add] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (le_of_lt hW_exp))
    have hdiv_lt : Xk * S < (q₀ + 1) * 2 ^ W := by
      have h := Nat.lt_div_mul_add (Nat.two_pow_pos W) (a := Xk * S)
      rwa [Nat.succ_mul]
    have hmul_D' : Xk * (D' * S) < (D' * (q₀ + 1)) * 2 ^ W := by
      calc Xk * (D' * S) = D' * (Xk * S) := by ring
        _ < D' * ((q₀ + 1) * 2 ^ W) := Nat.mul_lt_mul_of_pos_left hdiv_lt hD'_pos
        _ = (D' * (q₀ + 1)) * 2 ^ W := by ring
    have hmul_W : Xk * 2 ^ W < (D' * (q₀ + 1) + 1) * 2 ^ W := by
      have hds_eq : Xk * 2 ^ W = Xk * (D' * S) + Xk * u ^ (2 * n + 1) := by
        rw [← Nat.mul_add, htel]
      rw [hds_eq, Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add hmul_D' hXkuK_lt
    have hXk_le : Xk ≤ D' * (q₀ + 1) := by
      have := Nat.lt_of_mul_lt_mul_right hmul_W; omega
    have hmul_k : X * 2 ^ k₀ ≤ (D * (q₀ + 1)) * 2 ^ k₀ := by
      calc X * 2 ^ k₀ = Xk := rfl
        _ ≤ D' * (q₀ + 1) := hXk_le
        _ = (D * (q₀ + 1)) * 2 ^ k₀ := by dsimp [D']; ring
    have hX_le' := Nat.le_of_mul_le_mul_right hmul_k (Nat.two_pow_pos k₀)
    rwa [Nat.mul_add, Nat.mul_one] at hX_le'
  refine ⟨hu_bd, hS_lt, hq0_lt, hDq_X, hX_le, ?_⟩
  intro rem₀ adj
  by_cases hadj : D ≤ rem₀
  · have hrem_eq : rem₀ = D := by dsimp [rem₀] at hadj ⊢; omega
    have hadj_t : adj = true := decide_eq_true hadj
    have hX_eq : X = D * (q₀ + 1) := by
      dsimp [rem₀] at hrem_eq
      calc X = D * q₀ + D := by omega
        _ = D * (q₀ + 1) := by ring
    rw [hadj_t]; simp only [Bool.toNat_true, ↓reduceIte]
    rw [hX_eq, Nat.mul_div_right _ hD_pos, Nat.mul_mod_right]; exact ⟨rfl, rfl⟩
  · have hadj_f : adj = false := decide_eq_false hadj
    have hrem_lt : rem₀ < D := Nat.lt_of_not_le hadj
    have hX_eq : X = D * q₀ + rem₀ := by dsimp [rem₀]; omega
    rw [hadj_f]; simp only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
    have hdm : D * (X / D) + X % D = X := Nat.div_add_mod X D
    have hmlt : X % D < D := Nat.mod_lt X hD_pos
    have hq_eq : q₀ = X / D := by
      by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hl | hg
      · have : D * (q₀ + 1) ≤ D * (X / D) := Nat.mul_le_mul_left D hl
        rw [Nat.mul_succ] at this; omega
      · have : D * (X / D + 1) ≤ D * q₀ := Nat.mul_le_mul_left D hg
        rw [Nat.mul_succ] at this; omega
    exact ⟨hq_eq, by rw [← hq_eq] at hdm; dsimp [rem₀]; omega⟩

private def dmNorm (n : Nat) : List TC0GateOp × List Nat :=
  let st0 := inputTC0Layer (2 * n)
  let msbGates := (List.range n).map fun k => msbGate n n k
  let stMSB := appendLTFLayer st0 msbGates
  let andDGates := (List.range n).flatMap fun k =>
    (List.range n).map fun b =>
      if k ≤ b then TC0GateOp.ltf [stMSB.2.getD k 0, n + (b - k)] [1, 1] 2 else TC0GateOp.ltf [] [] 1
  let andXGates := (List.range n).flatMap fun k =>
    (List.range (2 * n)).map fun b =>
      if k ≤ b ∧ b - k < n then TC0GateOp.ltf [stMSB.2.getD k 0, b - k] [1, 1] 2 else TC0GateOp.ltf [] [] 1
  let stAnd := appendLTFLayer stMSB.1 (andDGates ++ andXGates)
  let orDGates := (List.range n).map fun b =>
    TC0GateOp.ltf ((List.range n).map fun k => stAnd.2.getD (k * n + b) 0) (List.replicate n 1) 1
  let orXGates := (List.range (2 * n)).map fun b =>
    TC0GateOp.ltf ((List.range n).map fun k => stAnd.2.getD (n * n + k * (2 * n) + b) 0)
      (List.replicate n 1) 1
  appendLTFLayer stAnd.1 (orDGates ++ orXGates)

private theorem dmNorm_spec (n : Nat) (hn_pos : 0 < n) :
    let st := dmNorm n
    st.1.length = 2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) ∧
    st.2.length = 3 * n ∧
    (∀ idx < 3 * n, st.2.getD idx 0 < st.1.length) ∧
    (∀ i : Fin st.1.length, (st.1[i.val]).valid (2 * n) i.val = true) ∧
    (∀ d ∈ tc0Depths st.1, d ≤ 3) ∧
    (TC0MultiCircuit.mk 0 st.1 []).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * n → 0 < bitsToNat (x.drop n) →
      let X := bitsToNat (x.take n)
      let D := bitsToNat (x.drop n)
      ∃ k₀ < n, 2 ^ (n - 1) ≤ D * 2 ^ k₀ ∧ D * 2 ^ k₀ < 2 ^ n ∧
        let vNorm := tc0EvalGates x st.1 []
        (∀ u < 2 * n, lookup vNorm u = lookup x u) ∧
        (∀ b < n, lookup vNorm (st.2.getD b 0) = (D * 2 ^ k₀).testBit b) ∧
        (∀ b < 2 * n, lookup vNorm (st.2.getD (n + b) 0) = (X * 2 ^ k₀).testBit b) := by
  dsimp only [dmNorm]
  let st0 := inputTC0Layer (2 * n)
  let msbGates := (List.range n).map fun k => msbGate n n k
  let stMSB := appendLTFLayer st0 msbGates
  let andDGates := (List.range n).flatMap fun k =>
    (List.range n).map fun b =>
      if k ≤ b then TC0GateOp.ltf [stMSB.2.getD k 0, n + (b - k)] [1, 1] 2 else TC0GateOp.ltf [] [] 1
  let andXGates := (List.range n).flatMap fun k =>
    (List.range (2 * n)).map fun b =>
      if k ≤ b ∧ b - k < n then TC0GateOp.ltf [stMSB.2.getD k 0, b - k] [1, 1] 2 else TC0GateOp.ltf [] [] 1
  let stAnd := appendLTFLayer stMSB.1 (andDGates ++ andXGates)
  let orDGates := (List.range n).map fun b =>
    TC0GateOp.ltf ((List.range n).map fun k => stAnd.2.getD (k * n + b) 0) (List.replicate n 1) 1
  let orXGates := (List.range (2 * n)).map fun b =>
    TC0GateOp.ltf ((List.range n).map fun k => stAnd.2.getD (n * n + k * (2 * n) + b) 0)
      (List.replicate n 1) 1
  let stNorm := appendLTFLayer stAnd.1 (orDGates ++ orXGates)
  have h0 := inputTC0Layer_spec (2 * n)
  have h0_wt : (TC0MultiCircuit.mk (2 * n) st0 []).maxAbsWeight ≤ 1 := by rw [h0.2.2.2.2.1]; decide
  have hmsb_step : ∀ g ∈ msbGates, ∃ ws wts th, g = TC0GateOp.ltf ws wts th ∧ ws.length = wts.length ∧
      (∀ u ∈ ws, u < st0.length) ∧ (∀ wt ∈ wts, Int.natAbs wt ≤ 1) := by
    intro g hg; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk
    refine ⟨_, _, _, rfl, by simp, fun u hu => ?_, fun wt hwt => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hj; rw [h0.1]; omega
    · rcases List.mem_cons.mp hwt with rfl | htl
      · decide
      · rw [(List.mem_replicate.mp htl).2]; decide
  obtain ⟨hmsb_len, hmsb_olen, hmsb_olt, hmsb_val, hmsb_dp, hmsb_wt, hmsb_ev⟩ :=
    appendLTFLayer_step_m2 (2 * n) 0 1 1 st0 msbGates h0.2.1 h0.2.2.1 h0_wt hmsb_step
  have hmsb_wt1 : (TC0MultiCircuit.mk (2 * n) stMSB.1 []).maxAbsWeight ≤ 1 := le_trans hmsb_wt (by decide)
  have hmsb_lt : ∀ k < n, stMSB.2.getD k 0 < stMSB.1.length := fun k hk => by
    have hk' : k < stMSB.2.length := by rw [hmsb_olen]; simp [msbGates, hk]
    rw [List.getD_eq_getElem _ _ hk']; exact hmsb_olt _ (List.getElem_mem hk')
  have handD_len : andDGates.length = n * n :=
    length_flatMap_range_const n n _ fun _ _ => by simp
  have handX_len : andXGates.length = n * (2 * n) :=
    length_flatMap_range_const n (2 * n) _ fun _ _ => by simp
  have hand_step : ∀ g ∈ andDGates ++ andXGates, ∃ ws wts th, g = TC0GateOp.ltf ws wts th ∧
      ws.length = wts.length ∧ (∀ u ∈ ws, u < stMSB.1.length) ∧ (∀ wt ∈ wts, Int.natAbs wt ≤ 1) := by
    intro g hg; rcases List.mem_append.mp hg with hgD | hgX
    · obtain ⟨k, hk, hg'⟩ := List.mem_flatMap.mp hgD
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg'; rw [List.mem_range] at hk hb
      split_ifs with hkb
      · refine ⟨_, _, _, rfl, rfl, fun u hu => ?_, fun wt hwt => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hmsb_lt k hk
          · rw [hmsb_len, h0.1]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwt
          rcases hwt with rfl | rfl <;> decide
      · exact ⟨[], [], 1, rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · obtain ⟨k, hk, hg'⟩ := List.mem_flatMap.mp hgX
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg'; rw [List.mem_range] at hk hb
      split_ifs with hkb
      · refine ⟨_, _, _, rfl, rfl, fun u hu => ?_, fun wt hwt => ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hmsb_lt k hk
          · rw [hmsb_len, h0.1]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwt
          rcases hwt with rfl | rfl <;> decide
      · exact ⟨[], [], 1, rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  obtain ⟨hand_len, hand_olen, hand_olt, hand_val, hand_dp, hand_wt, hand_ev⟩ :=
    appendLTFLayer_step_m2 (2 * n) 1 1 1 stMSB.1 (andDGates ++ andXGates) hmsb_val hmsb_dp hmsb_wt1 hand_step
  have hand_w_lt : ∀ idx < n * n + n * (2 * n), stAnd.2.getD idx 0 < stAnd.1.length := fun idx hi => by
    have hi' : idx < stAnd.2.length := by
      rw [hand_olen, List.length_append, handD_len, handX_len]; exact hi
    rw [List.getD_eq_getElem _ _ hi']; exact hand_olt _ (List.getElem_mem hi')
  have hnorm_step : ∀ g ∈ orDGates ++ orXGates, ∃ ws wts th, g = TC0GateOp.ltf ws wts th ∧
      ws.length = wts.length ∧ (∀ u ∈ ws, u < stAnd.1.length) ∧ (∀ wt ∈ wts, Int.natAbs wt ≤ 1) := by
    intro g hg; rcases List.mem_append.mp hg with hgD | hgX
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hgD; rw [List.mem_range] at hb
      refine ⟨_, _, _, rfl, by simp, fun u hu => ?_, fun wt hwt => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hk
        apply hand_w_lt
        have h1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
        rw [Nat.succ_mul] at h1; omega
      · rw [(List.mem_replicate.mp hwt).2]; decide
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hgX; rw [List.mem_range] at hb
      refine ⟨_, _, _, rfl, by simp, fun u hu => ?_, fun wt hwt => ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hk
        apply hand_w_lt
        have h1 : (k + 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right (2 * n) hk
        rw [Nat.succ_mul] at h1; omega
      · rw [(List.mem_replicate.mp hwt).2]; decide
  obtain ⟨hnorm_len, hnorm_olen, hnorm_olt, hnorm_val, hnorm_dp, hnorm_wt, hnorm_ev⟩ :=
    appendLTFLayer_step_m2 (2 * n) 2 1 1 stAnd.1 (orDGates ++ orXGates) hand_val hand_dp
      (le_trans hand_wt (by decide)) hnorm_step
  have hnorm_w_lt : ∀ idx < 3 * n, stNorm.2.getD idx 0 < stNorm.1.length := fun idx hi => by
    have hi' : idx < stNorm.2.length := by
      rw [hnorm_olen, List.length_append]; simp [orDGates, orXGates]; omega
    rw [List.getD_eq_getElem _ _ hi']; exact hnorm_olt _ (List.getElem_mem hi')
  have htot_len : stNorm.1.length = 2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) := by
    rw [hnorm_len, List.length_append,
      show orDGates.length + orXGates.length = n + 2 * n by simp [orDGates, orXGates],
      hand_len, List.length_append, handD_len, handX_len, hmsb_len, List.length_map, List.length_range, h0.1]
  have hol_eq : stNorm.2.length = 3 * n := by
    rw [hnorm_olen, List.length_append]; simp [orDGates, orXGates]; omega
  have hwt_0 : (TC0MultiCircuit.mk 0 stNorm.1 []).maxAbsWeight ≤ 1 := by
    have hm : (TC0MultiCircuit.mk 0 stNorm.1 []).maxAbsWeight =
        (TC0MultiCircuit.mk (2 * n) stNorm.1 []).maxAbsWeight := rfl
    rw [hm]; exact le_trans hnorm_wt (by decide)
  refine ⟨htot_len, hol_eq, hnorm_w_lt, hnorm_val, hnorm_dp, hwt_0, fun x hx hD_pos => ?_⟩
  let X := bitsToNat (x.take n); let D := bitsToNat (x.drop n)
  have hX_lt : X < 2 ^ n := lt_of_lt_of_le (bitsToNat_lt _)
    (Nat.pow_le_pow_right (by omega) (by rw [List.length_take, hx]; omega))
  have hD_lt : D < 2 ^ n := lt_of_lt_of_le (bitsToNat_lt _)
    (Nat.pow_le_pow_right (by omega) (by rw [List.length_drop, hx]; omega))
  obtain ⟨s₀, hs₀_lt, hs₀_1, hs₀_rest⟩ := exists_msb_lt n D hD_pos hD_lt
  let k₀ := n - 1 - s₀
  have hk₀_lt : k₀ < n := by clear * - hs₀_lt; omega
  obtain ⟨hD_lo, hD_hi⟩ := msb_bounds hD_lt hs₀_lt hs₀_1 hs₀_rest
  have hDp_lo : 2 ^ (n - 1) ≤ D * 2 ^ k₀ := by
    calc 2 ^ (n - 1) = 2 ^ s₀ * 2 ^ k₀ := by
          rw [← Nat.pow_add, show s₀ + k₀ = n - 1 from by clear * - hs₀_lt; omega]
      _ ≤ D * 2 ^ k₀ := Nat.mul_le_mul_right _ hD_lo
  have hDp_hi : D * 2 ^ k₀ < 2 ^ n := by
    calc D * 2 ^ k₀ < 2 ^ (s₀ + 1) * 2 ^ k₀ := Nat.mul_lt_mul_of_pos_right hD_hi (Nat.two_pow_pos k₀)
      _ = 2 ^ n := by rw [← Nat.pow_add, show s₀ + 1 + k₀ = n from by clear * - hs₀_lt; omega]
  let v0 := tc0EvalGates x st0 []; let vMSB := tc0EvalGates x stMSB.1 []
  let vAnd := tc0EvalGates x stAnd.1 []; let vNorm := tc0EvalGates x stNorm.1 []
  have hv0_at : ∀ j < 2 * n, lookup v0 j = lookup x j := fun j hj => by
    dsimp only [v0]; rw [h0.2.2.2.2.2 x, lookup_eq_getElem_m2 (by simp [hj])]; simp
  have hv0_X : ∀ b < n, lookup v0 b = X.testBit b := fun b hb => by
    rw [hv0_at b (by omega)]; dsimp only [X]
    rw [testBit_bitsToNat (x.take n) b,
      lookup_eq_getElem_m2 (by rw [hx]; omega),
      lookup_eq_getElem_m2 (by rw [List.length_take, hx]; omega), List.getElem_take]
  have hv0_D : ∀ b < n, lookup v0 (n + b) = D.testBit b := fun b hb => by
    rw [hv0_at (n + b) (by omega)]; dsimp only [D]
    rw [testBit_bitsToNat (x.drop n) b,
      lookup_eq_getElem_m2 (by rw [hx]; omega),
      lookup_eq_getElem_m2 (by rw [List.length_drop, hx]; omega), List.getElem_drop]
  have hvMSB_D : ∀ b < n, lookup vMSB (n + b) = D.testBit b := fun b hb => by
    rw [(hmsb_ev x).1 _ (by rw [h0.1]; omega), hv0_D b hb]
  have hvMSB_X : ∀ b < n, lookup vMSB b = X.testBit b := fun b hb => by
    rw [(hmsb_ev x).1 _ (by rw [h0.1]; omega), hv0_X b hb]
  have hvMSB_k : ∀ k < n, lookup vMSB (stMSB.2.getD k 0) = decide (k = k₀) := fun k hk => by
    have he := (hmsb_ev x).2 k (by simp [msbGates, hk])
    have helem : msbGates[k]'(by simp [msbGates, hk]) = msbGate n n k := by simp [msbGates]
    rw [helem] at he; dsimp only [vMSB]; rw [he]
    apply Bool.eq_iff_iff.mpr; rw [msbGate_eval x v0 n n k D hk hv0_D, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, hrest⟩; by_contra hne
      rcases Nat.lt_or_gt_of_ne (show n - 1 - k ≠ s₀ by clear * - hk hs₀_lt hne; omega) with hl | hg
      · exact Bool.false_ne_true (hrest s₀ hl hs₀_lt ▸ hs₀_1)
      · exact Bool.false_ne_true (hs₀_rest (n - 1 - k) hg (by omega) ▸ h1)
    · intro hkk; subst hkk
      exact ⟨by rw [show n - 1 - k₀ = s₀ from by clear * - hs₀_lt; omega]; exact hs₀_1,
        fun t ht1 ht2 => hs₀_rest t (by clear * - hs₀_lt ht1; omega) ht2⟩
  have hvAnd_D : ∀ k < n, ∀ b < n,
      lookup vAnd (stAnd.2.getD (k * n + b) 0) = (decide (k = k₀) && (D * 2 ^ k).testBit b) :=
      fun k hk b hb => by
    have hidx : k * n + b < (andDGates ++ andXGates).length := by
      rw [List.length_append, handD_len, handX_len]
      have h1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk; rw [Nat.succ_mul] at h1; omega
    have he := (hand_ev x).2 (k * n + b) hidx
    rw [← List.getD_eq_getElem (andDGates ++ andXGates) (TC0GateOp.ltf [] [] 1) hidx] at he
    have hkbn : k * n + b < andDGates.length := by
      rw [handD_len]; have h1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk; rw [Nat.succ_mul] at h1; omega
    have helem : (andDGates ++ andXGates).getD (k * n + b) (TC0GateOp.ltf [] [] 1) =
        (if k ≤ b then TC0GateOp.ltf [stMSB.2.getD k 0, n + (b - k)] [1, 1] 2
          else TC0GateOp.ltf [] [] 1) := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_append_left hkbn,
        ← List.getD_eq_getElem _ (TC0GateOp.ltf [] [] 1) hkbn]
      dsimp only [andDGates]
      have hrow : ∀ r < n, ((List.range n).map fun b' =>
          if r ≤ b' then TC0GateOp.ltf [stMSB.2.getD r 0, n + (b' - r)] [1, 1] 2
          else TC0GateOp.ltf [] [] 1).length = n := fun _ _ => by simp
      rw [flatMap_range_constLen_getD n n hn_pos _ _ hrow (k * n + b) (handD_len ▸ hkbn)]
      have hdv : (k * n + b) / n = k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt hb, Nat.zero_add]
      have hmd : (k * n + b) % n = b := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rw [hdv, hmd, List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map, List.getElem_range]
    dsimp only [vAnd, stAnd]; rw [he, helem]
    by_cases hkb : k ≤ b
    · simp only [hkb, ↓reduceIte, eval_ltf2_m2]
      change decide (2 ≤ (if lookup vMSB (stMSB.2.getD k 0) then 1 else 0) +
        (if lookup vMSB (n + (b - k)) then 1 else 0)) = _
      rw [hvMSB_k k hk, hvMSB_D (b - k) (by omega), testBit_mul_two_pow]
      simp only [hkb, ite_true]; cases decide (k = k₀) <;> cases D.testBit (b - k) <;> simp
    · simp only [hkb, ite_false, TC0GateOp.eval, ltfWireSum, testBit_mul_two_pow]; simp
  have hvAnd_X : ∀ k < n, ∀ b < 2 * n,
      lookup vAnd (stAnd.2.getD (n * n + k * (2 * n) + b) 0) = (decide (k = k₀) && (X * 2 ^ k).testBit b) :=
      fun k hk b hb => by
    have hidx : n * n + k * (2 * n) + b < (andDGates ++ andXGates).length := by
      rw [List.length_append, handD_len, handX_len]
      have h1 : (k + 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right (2 * n) hk
      rw [Nat.succ_mul] at h1; omega
    have he := (hand_ev x).2 (n * n + k * (2 * n) + b) hidx
    rw [← List.getD_eq_getElem (andDGates ++ andXGates) (TC0GateOp.ltf [] [] 1) hidx] at he
    have hge_D : andDGates.length ≤ n * n + k * (2 * n) + b := by rw [handD_len]; omega
    have hxidx : k * (2 * n) + b < andXGates.length := by
      rw [handX_len]; have h1 : (k + 1) * (2 * n) ≤ n * (2 * n) := Nat.mul_le_mul_right (2 * n) hk
      rw [Nat.succ_mul] at h1; omega
    have helem : (andDGates ++ andXGates).getD (n * n + k * (2 * n) + b) (TC0GateOp.ltf [] [] 1) =
        (if k ≤ b ∧ b - k < n then TC0GateOp.ltf [stMSB.2.getD k 0, b - k] [1, 1] 2
          else TC0GateOp.ltf [] [] 1) := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_append_right hge_D]
      have hsub : n * n + k * (2 * n) + b - andDGates.length = k * (2 * n) + b := by rw [handD_len]; omega
      simp only [hsub]; rw [← List.getD_eq_getElem _ (TC0GateOp.ltf [] [] 1) hxidx]
      dsimp only [andXGates]
      have hrow : ∀ r < n, ((List.range (2 * n)).map fun b' =>
          if r ≤ b' ∧ b' - r < n then TC0GateOp.ltf [stMSB.2.getD r 0, b' - r] [1, 1] 2
          else TC0GateOp.ltf [] [] 1).length = 2 * n := fun _ _ => by simp
      rw [flatMap_range_constLen_getD n (2 * n) (by omega) _ _ hrow (k * (2 * n) + b) (handX_len ▸ hxidx)]
      have hdv : (k * (2 * n) + b) / (2 * n) = k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * n), Nat.div_eq_of_lt hb, Nat.zero_add]
      have hmd : (k * (2 * n) + b) % (2 * n) = b := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      rw [hdv, hmd, List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map, List.getElem_range]
    dsimp only [vAnd, stAnd]; rw [he, helem]
    by_cases hkb : k ≤ b ∧ b - k < n
    · simp only [hkb.1, hkb.2, and_self, ite_true, eval_ltf2_m2]
      change decide (2 ≤ (if lookup vMSB (stMSB.2.getD k 0) then 1 else 0) +
        (if lookup vMSB (b - k) then 1 else 0)) = _
      rw [hvMSB_k k hk, hvMSB_X (b - k) hkb.2, testBit_mul_two_pow]
      simp only [hkb.1, ite_true]; cases decide (k = k₀) <;> cases X.testBit (b - k) <;> simp
    · simp only [hkb, ite_false, TC0GateOp.eval, ltfWireSum, testBit_mul_two_pow]
      by_cases hkb1 : k ≤ b
      · have hbn : n ≤ b - k := by omega
        simp only [hkb1, ite_true, testBit_eq_false_of_lt_pow hX_lt hbn]; simp
      · simp only [hkb1, ite_false]; simp
  have hvNorm_D : ∀ b < n, lookup vNorm (stNorm.2.getD b 0) = (D * 2 ^ k₀).testBit b := fun b hb => by
    have hidx : b < (orDGates ++ orXGates).length := by rw [List.length_append]; simp [orDGates, orXGates]; omega
    have he := (hnorm_ev x).2 b hidx
    rw [← List.getD_eq_getElem (orDGates ++ orXGates) (TC0GateOp.ltf [] [] 1) hidx] at he
    have hbD : b < orDGates.length := by simp [orDGates, hb]
    have helem : (orDGates ++ orXGates).getD b (TC0GateOp.ltf [] [] 1) =
        TC0GateOp.ltf ((List.range n).map fun k => stAnd.2.getD (k * n + b) 0) (List.replicate n 1) 1 := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_append_left hbD]; simp [orDGates]
    apply Bool.eq_iff_iff.mpr; dsimp only [vNorm, stNorm]; rw [he, helem]
    dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
    have hrep : List.replicate n (1 : Int) =
        List.replicate ((List.range n).map fun k => stAnd.2.getD (k * n + b) 0).length 1 := by simp
    rw [hrep, ltfWireSum_replicate_one_m2, intSum_ltf_any_ge_one_m2]
    constructor
    · rintro ⟨w, hw, hw1⟩; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw; rw [List.mem_range] at hk
      rw [hvAnd_D k hk b hb, Bool.and_eq_true, decide_eq_true_eq] at hw1
      rw [← hw1.1]; exact hw1.2
    · intro hbit; refine ⟨stAnd.2.getD (k₀ * n + b) 0, List.mem_map.mpr ⟨k₀, List.mem_range.mpr hk₀_lt, rfl⟩, ?_⟩
      rw [hvAnd_D k₀ hk₀_lt b hb]; simp [hbit]
  have hvNorm_X : ∀ b < 2 * n, lookup vNorm (stNorm.2.getD (n + b) 0) = (X * 2 ^ k₀).testBit b :=
      fun b hb => by
    have hidx : n + b < (orDGates ++ orXGates).length := by rw [List.length_append]; simp [orDGates, orXGates]; omega
    have he := (hnorm_ev x).2 (n + b) hidx
    rw [← List.getD_eq_getElem (orDGates ++ orXGates) (TC0GateOp.ltf [] [] 1) hidx] at he
    have hge_D : orDGates.length ≤ n + b := by simp [orDGates]
    have helem : (orDGates ++ orXGates).getD (n + b) (TC0GateOp.ltf [] [] 1) =
        TC0GateOp.ltf ((List.range n).map fun k => stAnd.2.getD (n * n + k * (2 * n) + b) 0)
          (List.replicate n 1) 1 := by
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_append_right hge_D]
      have hsub : n + b - orDGates.length = b := by simp [orDGates]
      simp only [hsub]; simp [orXGates]
    apply Bool.eq_iff_iff.mpr; dsimp only [vNorm, stNorm]; rw [he, helem]
    dsimp only [TC0GateOp.eval]; rw [decide_eq_true_eq]
    have hrep : List.replicate n (1 : Int) =
        List.replicate ((List.range n).map fun k => stAnd.2.getD (n * n + k * (2 * n) + b) 0).length 1 := by simp
    rw [hrep, ltfWireSum_replicate_one_m2, intSum_ltf_any_ge_one_m2]
    constructor
    · rintro ⟨w, hw, hw1⟩; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw; rw [List.mem_range] at hk
      rw [hvAnd_X k hk b hb, Bool.and_eq_true, decide_eq_true_eq] at hw1
      rw [← hw1.1]; exact hw1.2
    · intro hbit; refine ⟨stAnd.2.getD (n * n + k₀ * (2 * n) + b) 0,
        List.mem_map.mpr ⟨k₀, List.mem_range.mpr hk₀_lt, rfl⟩, ?_⟩
      rw [hvAnd_X k₀ hk₀_lt b hb]; simp [hbit]
  have hvNorm_0 : ∀ u < 2 * n, lookup vNorm u = lookup x u := fun u hu => by
    have h1 : u < stMSB.1.length := by rw [hmsb_len, h0.1]; omega
    have h2 : u < stAnd.1.length := by rw [hand_len]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    dsimp only [vNorm, stNorm]
    rw [(hnorm_ev x).1 _ h2, (hand_ev x).1 _ h1, (hmsb_ev x).1 _ (by rw [h0.1]; exact hu), hv0_at u hu]
  exact ⟨k₀, hk₀_lt, hDp_lo, hDp_hi, hvNorm_0, hvNorm_D, hvNorm_X⟩

private def dmRecip (n : Nat) : List TC0GateOp × List Nat × List Nat :=
  let K := 2 * n + 1
  let W := n * K
  let stNorm := dmNorm n
  let inpSubU (j : Nat) : WireSrc :=
    if j < n + 1 then .const (j == n)
    else if j - (n + 1) < n then .wire (stNorm.2.getD (j - (n + 1)) 0)
    else .const false
  let stU := appendTC0Subcircuit stNorm.1 (subTC0 (n + 1)) inpSubU
  let powPairs := (List.range K).map fun j => (powConstTC0 n j (j * n + 1), fun b => WireSrc.wire (stU.2.getD b 0))
  let stPows := appendParallelSubcircuits powPairs stU.1
  let inpSumS (idx : Nat) : WireSrc :=
    let j := idx / W; let b := idx % W; let sh := n * (2 * n - j)
    if sh ≤ b ∧ b - sh < j * n + 1 then .wire ((stPows.2.getD j []).getD (b - sh) 0) else .const false
  let stSumS := appendTC0Subcircuit stPows.1 (iaddTC0 K W W) inpSumS
  (stSumS.1, stNorm.2, stSumS.2)

private theorem dmRecip_spec (n : Nat) (hn_pos : 0 < n) :
    let K := 2 * n + 1
    let W := n * K
    let r := dmRecip n
    (∃ gU powG gSum,
      r.1.length = 2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) +
        powG + (K * W + gSum) ∧
      gU ≤ (n + 10) ^ 2 ∧
      powG ≤ K * (n + (2048 * (2 * n * n + 16) ^ 2) ^ 5) ∧
      gSum ≤ (2 * K + W + W + 8) ^ 4) ∧
    r.2.1 = (dmNorm n).2 ∧
    r.2.2.length = W ∧
    (∀ u < 2 * n, u < r.1.length) ∧
    (∀ idx < 3 * n, r.2.1.getD idx 0 < r.1.length) ∧
    (∀ b < W, r.2.2.getD b 0 < r.1.length) ∧
    (∀ i : Fin r.1.length, (r.1[i.val]).valid (2 * n) i.val = true) ∧
    (∀ d ∈ tc0Depths r.1, d ≤ 48) ∧
    (TC0MultiCircuit.mk 0 r.1 []).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * n → 0 < bitsToNat (x.drop n) →
      let X := bitsToNat (x.take n)
      let D := bitsToNat (x.drop n)
      ∃ k₀ < n, 2 ^ (n - 1) ≤ D * 2 ^ k₀ ∧ D * 2 ^ k₀ < 2 ^ n ∧
        let S := bchRecipSum n (2 ^ n - D * 2 ^ k₀)
        let v := tc0EvalGates x r.1 []
        S < 2 ^ W ∧
        (∀ u < 2 * n, lookup v u = lookup x u) ∧
        (∀ b < W, lookup v (r.2.2.getD b 0) = S.testBit b) ∧
        (∀ b < 2 * n, lookup v (r.2.1.getD (n + b) 0) = (X * 2 ^ k₀).testBit b) := by
  dsimp only [dmRecip]
  let K := 2 * n + 1
  let W := n * K
  have hK_pos : 0 < K := by omega
  have hW_pos : 0 < W := Nat.mul_pos hn_pos hK_pos
  let stNorm := dmNorm n
  let inpSubU (j : Nat) : WireSrc :=
    if j < n + 1 then .const (j == n)
    else if j - (n + 1) < n then .wire (stNorm.2.getD (j - (n + 1)) 0)
    else .const false
  let subUC := subTC0 (n + 1)
  let stU := appendTC0Subcircuit stNorm.1 subUC inpSubU
  let powPairs := (List.range K).map fun j =>
    (powConstTC0 n j (j * n + 1), fun b => WireSrc.wire (stU.2.getD b 0))
  let stPows := appendParallelSubcircuits powPairs stU.1
  let inpSumS (idx : Nat) : WireSrc :=
    let j := idx / W; let b := idx % W; let sh := n * (2 * n - j)
    if sh ≤ b ∧ b - sh < j * n + 1 then .wire ((stPows.2.getD j []).getD (b - sh) 0) else .const false
  let sumC := iaddTC0 K W W
  let stSumS := appendTC0Subcircuit stPows.1 sumC inpSumS
  obtain ⟨hnorm_len, hnorm_olen, hnorm_w_lt, hnorm_val, hnorm_dp, hnorm_wt, hnorm_ev⟩ :=
    dmNorm_spec n hn_pos
  obtain ⟨hu_wf, hu_vc, hu_ol, hu_dp, hu_gl, hu_wt, hu_ev⟩ := subTC0_spec (n + 1)
  have hinpU_ok : ∀ j < subUC.varCount, WireSrc.valid (2 * n) stNorm.1.length (inpSubU j) ∧
      (match inpSubU j with | .wire u => u < stNorm.1.length | _ => True) := fun j hj => by
    rw [hu_vc] at hj; dsimp only [inpSubU]; split_ifs with h1 h2
    · simp [WireSrc.valid]
    · simp only [WireSrc.valid]; exact ⟨hnorm_w_lt _ (by omega), hnorm_w_lt _ (by omega)⟩
    · simp [WireSrc.valid]
  have hu_val := appendTC0Subcircuit_valid (2 * n) stNorm.1 subUC inpSubU hnorm_val hu_wf
    fun j hj => (hinpU_ok j hj).1
  have hu_ev_c := appendTC0Subcircuit_eval stNorm.1 subUC inpSubU hu_wf fun j hj => (hinpU_ok j hj).2
  have hu_dp_c := appendTC0Subcircuit_depths stNorm.1.length 3 9 stNorm.1 subUC inpSubU le_rfl
    (fun u _ => tc0Depths_getD_le_of_mem_le stNorm.1 3 hnorm_dp u)
    (fun d hd => le_trans (hnorm_dp d hd) (by omega)) (by dsimp only [subUC]; omega)
    fun j hj => (hinpU_ok j hj).2
  have hu_bd := appendTC0Subcircuit_bounds stNorm.1 subUC inpSubU
  have hu_wt' : (TC0MultiCircuit.mk 0 stU.1 []).maxAbsWeight ≤ 1 := by
    have hm1 : (TC0MultiCircuit.mk 0 stU.1 []).maxAbsWeight =
        (TC0MultiCircuit.mk 0 stU.1 stU.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
    rw [hm1, hu_bd.1]; exact max_le hnorm_wt hu_wt
  have hu_w_lt : ∀ b < n, stU.2.getD b 0 < stU.1.length := fun b hb => by
    have hb' : b < stU.2.length := by rw [hu_val.2.2.2, hu_ol]; omega
    rw [List.getD_eq_getElem _ _ hb']; exact hu_val.1 _ (List.getElem_mem hb')
  have hpow_mem : ∀ p ∈ powPairs, p.1.WellFormed ∧ 9 + p.1.depth ≤ 40 ∧ p.1.maxAbsWeight ≤ 1 ∧
      ∀ b < p.1.varCount, WireSrc.valid (2 * n) stU.1.length (p.2 b) ∧
        (match p.2 b with | .wire u => u < stU.1.length | _ => True) := by
    intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hwf, hvc, _, hdp, _, hwt, _⟩ := powConstTC0_spec n j (j * n + 1)
    refine ⟨hwf, by dsimp only; omega, hwt, fun b hb => ?_⟩
    rw [hvc] at hb; dsimp only [WireSrc.valid]; exact ⟨hu_w_lt b hb, hu_w_lt b hb⟩
  obtain ⟨hpw_hb, hpw_len, hpw_olen, hpw_outs, hpw_val, hpw_dp, hpw_dl, hpw_wt, hpw_ev⟩ :=
    appendParallelSubcircuits_spec (2 * n) stU.1.length 9 40 1 powPairs stU.1 le_rfl hu_val.2.1
      (fun u _ => tc0Depths_getD_le_of_mem_le stU.1 9 hu_dp_c.2 u)
      (fun d hd => le_trans (hu_dp_c.2 d hd) (by omega)) hu_wt' hpow_mem
  obtain ⟨hsum_wf, hsum_vc, hsum_ol, hsum_dp, hsum_gl, hsum_wt, hsum_ev⟩ := iaddTC0_spec K W W
  have hinpSum_ok : ∀ idx < sumC.varCount, WireSrc.valid (2 * n) stPows.1.length (inpSumS idx) ∧
      (match inpSumS idx with | .wire u => u < stPows.1.length | _ => True) := fun idx hidx => by
    rw [hsum_vc] at hidx; dsimp only [inpSumS]; split_ifs with hc
    · have hj : idx / W < K := (Nat.div_lt_iff_lt_mul hW_pos).mpr hidx
      have ho := hpw_outs (idx / W) (by simp [powPairs, hj])
      have hb' : idx % W - n * (2 * n - idx / W) < (stPows.2.getD (idx / W) []).length := by
        rw [ho.1]; simp [powPairs, (powConstTC0_spec n (idx / W) (idx / W * n + 1)).2.2.1, hc.2]
      have hlt : (stPows.2.getD (idx / W) []).getD (idx % W - n * (2 * n - idx / W)) 0 < stPows.1.length := by
        rw [List.getD_eq_getElem _ _ hb']; exact ho.2 _ (List.getElem_mem hb')
      exact ⟨hlt, hlt⟩
    · simp [WireSrc.valid]
  have hsum_val := appendTC0Subcircuit_valid (2 * n) stPows.1 sumC inpSumS hpw_val hsum_wf
    fun idx hidx => (hinpSum_ok idx hidx).1
  have hsum_ev_c := appendTC0Subcircuit_eval stPows.1 sumC inpSumS hsum_wf
    fun idx hidx => (hinpSum_ok idx hidx).2
  have hsum_dp_c := appendTC0Subcircuit_depths stPows.1.length 40 48 stPows.1 sumC inpSumS le_rfl
    (fun u _ => tc0Depths_getD_le_of_mem_le stPows.1 40 hpw_dl u)
    (fun d hd => le_trans (hpw_dl d hd) (by omega)) (by dsimp only [sumC]; omega)
    fun idx hidx => (hinpSum_ok idx hidx).2
  have hsum_bd := appendTC0Subcircuit_bounds stPows.1 sumC inpSumS
  have hsum_wt' : (TC0MultiCircuit.mk 0 stSumS.1 []).maxAbsWeight ≤ 1 := by
    have hm1 : (TC0MultiCircuit.mk 0 stSumS.1 []).maxAbsWeight =
        (TC0MultiCircuit.mk 0 stSumS.1 stSumS.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
    rw [hm1, hsum_bd.1]; exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using hpw_wt) hsum_wt
  have hnorm_lt_sumS : ∀ idx < 3 * n, stNorm.2.getD idx 0 < stSumS.1.length := fun idx hidx => by
    have h1 : stNorm.2.getD idx 0 < stU.1.length := by
      rw [hu_val.2.2.1]
      exact Nat.lt_of_lt_of_le (hnorm_w_lt idx hidx)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have h2 : stNorm.2.getD idx 0 < stPows.1.length := Nat.lt_of_lt_of_le h1 hpw_hb
    rw [hsum_val.2.2.1]
    exact Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hsumS_w_lt : ∀ b < W, stSumS.2.getD b 0 < stSumS.1.length := fun b hb => by
    have hb' : b < stSumS.2.length := by rw [hsum_val.2.2.2, hsum_ol]; exact hb
    rw [List.getD_eq_getElem _ _ hb']; exact hsum_val.1 _ (List.getElem_mem hb')
  have h0_lt_sumS : ∀ u < 2 * n, u < stSumS.1.length := fun u hu => by
    have h1 : u < stNorm.1.length := by rw [hnorm_len]; clear * - hu; omega
    have h2 : u < stU.1.length := by
      rw [hu_val.2.2.1]
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have h3 : u < stPows.1.length := Nat.lt_of_lt_of_le h2 hpw_hb
    rw [hsum_val.2.2.1]
    exact Nat.lt_of_lt_of_le h3 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hpowG_bd : natSum powPairs (fun p => p.1.varCount + p.1.gates.length) ≤
      K * (n + (2048 * (2 * n * n + 16) ^ 2) ^ 5) := by
    dsimp only [powPairs]; rw [natSum_map_m2]
    calc natSum (List.range K) (fun j => (powConstTC0 n j (j * n + 1)).varCount +
          (powConstTC0 n j (j * n + 1)).gates.length)
        ≤ natSum (List.range K) (fun _ => n + (2048 * (2 * n * n + 16) ^ 2) ^ 5) :=
          natSum_range_le_m2 fun j hj => by
            have hsp := powConstTC0_spec n j (j * n + 1); rw [hsp.2.1]
            have hjn : j * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
            exact Nat.add_le_add_left (le_trans hsp.2.2.2.2.1
              (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left (by omega) 2)) 5)) _
      _ = K * (n + (2048 * (2 * n * n + 16) ^ 2) ^ 5) := natSum_range_const_m2 _ _
  have hlen_bd : ∃ gU powG gSum,
      stSumS.1.length = 2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) +
        powG + (K * W + gSum) ∧
      gU ≤ (n + 10) ^ 2 ∧
      powG ≤ K * (n + (2048 * (2 * n * n + 16) ^ 2) ^ 5) ∧
      gSum ≤ (2 * K + W + W + 8) ^ 4 := by
    refine ⟨subUC.gates.length, natSum powPairs (fun p => p.1.varCount + p.1.gates.length),
      sumC.gates.length, ?_, hu_gl, hpowG_bd, hsum_gl⟩
    rw [hsum_val.2.2.1, hsum_vc, hpw_len, hu_val.2.2.1, hu_vc, hnorm_len]
    ac_rfl
  refine ⟨hlen_bd, rfl, by rw [hsum_val.2.2.2, hsum_ol], h0_lt_sumS, hnorm_lt_sumS, hsumS_w_lt,
    hsum_val.2.1, hsum_dp_c.2, hsum_wt', fun x hx hD_pos => ?_⟩
  let X := bitsToNat (x.take n); let D := bitsToNat (x.drop n)
  have hX_lt : X < 2 ^ n := lt_of_lt_of_le (bitsToNat_lt _)
    (Nat.pow_le_pow_right (by omega) (by rw [List.length_take, hx]; omega))
  have hD_lt : D < 2 ^ n := lt_of_lt_of_le (bitsToNat_lt _)
    (Nat.pow_le_pow_right (by omega) (by rw [List.length_drop, hx]; omega))
  obtain ⟨k₀, hk₀_lt, hDp_lo, hDp_hi, hvNorm_0, hvNorm_D, hvNorm_X⟩ := hnorm_ev x hx hD_pos
  obtain ⟨hu_bd, hS_lt, _, _, _, _⟩ := bch_div_bounds hn_pos hX_lt hD_pos hk₀_lt hDp_lo hDp_hi
  let D' := D * 2 ^ k₀; let u := 2 ^ n - D'; let S := bchRecipSum n u
  let vNorm := tc0EvalGates x stNorm.1 []; let vU := tc0EvalGates x stU.1 []
  let vPows := tc0EvalGates x stPows.1 []; let vSumS := tc0EvalGates x stSumS.1 []
  have hinpU_word : evalWireSrcWord x vNorm subUC.varCount inpSubU =
      natToBits (n + 1) (2 ^ n) ++ natToBits (n + 1) D' := by
    apply List.ext_getElem
    · dsimp only [evalWireSrcWord]
      rw [List.length_map, List.length_range, hu_vc, List.length_append, natToBits_length,
        natToBits_length, Nat.two_mul]
    · intro j hj1 _; dsimp only [evalWireSrcWord] at hj1 ⊢
      rw [List.length_map, List.length_range, hu_vc] at hj1
      rw [List.getElem_map, List.getElem_range]; dsimp only [inpSubU, WireSrc.eval]
      split_ifs with h1 h2
      · rw [List.getElem_append_left (by rw [natToBits_length]; exact h1),
          getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact h1)]
        by_cases hjn : j = n
        · subst hjn; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
        · have hbeq : (j == n) = false := beq_eq_false_iff_ne.mpr hjn
          have hnj : ¬n ≤ j := by omega
          rw [hbeq]; symm; rw [← Nat.one_mul (2 ^ n), testBit_mul_two_pow]; simp only [hnj, ite_false]
      · have hdv : lookup vNorm (stNorm.2.getD (j - (n + 1)) 0) = D'.testBit (j - (n + 1)) :=
          hvNorm_D _ h2
        change lookup vNorm (stNorm.2.getD (j - (n + 1)) 0) = _
        rw [hdv, List.getElem_append_right (by rw [natToBits_length]; omega)]
        simp only [natToBits_length]
        exact (getElem_natToBits_m2 (n + 1) D' (j - (n + 1)) (by rw [natToBits_length]; omega)).symm
      · rw [List.getElem_append_right (by rw [natToBits_length]; omega)]
        simp only [natToBits_length]
        rw [getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; omega)]
        have hjn : j - (n + 1) = n := by omega
        rw [hjn]; exact (testBit_eq_false_of_lt_pow hDp_hi (by omega)).symm
  have hvU_eq : stU.2.map (lookup vU) = natToBits (n + 1) u := by
    rw [(hu_ev_c x).2, hinpU_word, hu_ev _ (by
      rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
      List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
      bitsToNat_natToBits, bitsToNat_natToBits,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega : n < n + 1)),
      Nat.mod_eq_of_lt (lt_trans hDp_hi (Nat.pow_lt_pow_right (by omega) (by omega : n < n + 1)))]
  have hvU_bit : ∀ b < n, lookup vU (stU.2.getD b 0) = u.testBit b := fun b hb => by
    have hg := congrArg (fun l : List Bool => l.getD b false) hvU_eq
    have hb' : b < stU.2.length := by rw [hu_val.2.2.2, hu_ol]; omega
    rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hb'), List.getElem_map,
      List.getD_eq_getElem (natToBits (n + 1) u) false (by rw [natToBits_length]; omega),
      getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; omega)] at hg
    rw [List.getD_eq_getElem stU.2 0 hb']; exact hg
  have hpow_eval : ∀ j (hj : j < K),
      (stPows.2.getD j []).map (lookup vPows) = natToBits (j * n + 1) (u ^ j) := fun j hj => by
    have hj' : j < powPairs.length := by simp [powPairs, hj]
    have hev_j := (hpw_ev x).2 j hj'
    have hpair_j : powPairs[j] = (powConstTC0 n j (j * n + 1), fun b => WireSrc.wire (stU.2.getD b 0)) := by
      simp [powPairs, List.getElem_map]
    have hspec_j := powConstTC0_spec n j (j * n + 1)
    have hword_j : evalWireSrcWord x vU (powPairs[j]).1.varCount (powPairs[j]).2 = natToBits n u := by
      rw [hpair_j]; apply List.ext_getElem
      · dsimp only [evalWireSrcWord]; rw [List.length_map, List.length_range, hspec_j.2.1, natToBits_length]
      · intro b hb1 _; dsimp only [evalWireSrcWord] at hb1 ⊢
        rw [List.length_map, List.length_range, hspec_j.2.1] at hb1
        rw [List.getElem_map, List.getElem_range]; dsimp only [WireSrc.eval]
        rw [hvU_bit b hb1, getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb1)]
    rw [hev_j, hword_j, hpair_j, hspec_j.2.2.2.2.2.2 _ (natToBits_length n u), bitsToNat_natToBits,
      Nat.mod_eq_of_lt hu_bd.2.2]
  let termFn := fun j => natToBits W (u ^ j * 2 ^ (n * (2 * n - j)))
  have hterm_len : ∀ j < K, (termFn j).length = W := fun _ _ => natToBits_length _ _
  have hinpSum_word : evalWireSrcWord x vPows sumC.varCount inpSumS = (List.range K).flatMap termFn := by
    apply List.ext_getElem
    · dsimp only [evalWireSrcWord]
      rw [List.length_map, List.length_range, hsum_vc, length_flatMap_range_const K W termFn hterm_len]
    · intro idx hidx1 hidx2; dsimp only [evalWireSrcWord] at hidx1 ⊢
      rw [List.length_map, List.length_range, hsum_vc] at hidx1
      rw [List.getElem_map, List.getElem_range]; dsimp only [inpSumS, WireSrc.eval]
      have hj : idx / W < K := (Nat.div_lt_iff_lt_mul hW_pos).mpr hidx1
      have hb : idx % W < W := Nat.mod_lt idx hW_pos
      rw [← List.getD_eq_getElem _ false hidx2,
        flatMap_range_constLen_getD K W hW_pos false termFn hterm_len idx hidx1]
      dsimp only [termFn]; rw [List.getD_eq_getElem _ false (by rw [natToBits_length]; exact hb),
        getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb), testBit_mul_two_pow]
      by_cases hc : n * (2 * n - idx / W) ≤ idx % W ∧
          idx % W - n * (2 * n - idx / W) < idx / W * n + 1
      · simp only [hc.1, hc.2, and_self, ite_true]
        have ho := hpw_outs (idx / W) (by simp [powPairs, hj])
        have hlen_o : (stPows.2.getD (idx / W) []).length = idx / W * n + 1 := by
          rw [ho.1]; simp [powPairs, (powConstTC0_spec n (idx / W) (idx / W * n + 1)).2.2.1]
        have hg := congrArg (fun l : List Bool => l.getD (idx % W - n * (2 * n - idx / W)) false)
          (hpow_eval (idx / W) hj)
        rw [List.getD_eq_getElem _ false (by rw [List.length_map, hlen_o]; exact hc.2), List.getElem_map,
          List.getD_eq_getElem (natToBits (idx / W * n + 1) (u ^ (idx / W))) false
            (by rw [natToBits_length]; exact hc.2),
          getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hc.2)] at hg
        rw [List.getD_eq_getElem _ 0 (by rw [hlen_o]; exact hc.2), hg]
      · simp only [hc, ite_false]
        have hu_pow_lt : u ^ (idx / W) < 2 ^ (idx / W * n + 1) := by
          cases hj0 : idx / W with
          | zero => simp
          | succ m =>
              exact lt_trans (nat_pow_lt_pow_mul hu_bd.2.2 m)
                (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
        by_cases hsh : n * (2 * n - idx / W) ≤ idx % W
        · simp only [hsh, ite_true]; exact (testBit_eq_false_of_lt_pow hu_pow_lt (by omega)).symm
        · simp only [hsh, ite_false]
  have hvSumS_eq : stSumS.2.map (lookup vSumS) = natToBits W S := by
    rw [(hsum_ev_c x).2, hinpSum_word, hsum_ev _ (length_flatMap_range_const K W termFn hterm_len)]
    congr 1; dsimp only [S, bchRecipSum]
    refine natSum_range_congr_m2 fun j hj => ?_
    rw [flatMap_range_constLen_drop_take K W termFn hterm_len j hj]
    dsimp only [termFn]; rw [bitsToNat_natToBits]
    have hterm_lt : u ^ j * 2 ^ (n * (2 * n - j)) < 2 ^ W := by
      have hpow_le : u ^ j ≤ 2 ^ (j * n) := by
        calc u ^ j ≤ (2 ^ n) ^ j := Nat.pow_le_pow_left (le_of_lt hu_bd.2.2) j
          _ = 2 ^ (j * n) := by rw [← Nat.pow_mul, Nat.mul_comm j n]
      have hmul_le : u ^ j * 2 ^ (n * (2 * n - j)) ≤ 2 ^ (2 * n * n) := by
        have h1 : u ^ j * 2 ^ (n * (2 * n - j)) ≤ 2 ^ (j * n) * 2 ^ (n * (2 * n - j)) :=
          Nat.mul_le_mul_right _ hpow_le
        have hexp : j * n + n * (2 * n - j) = 2 * n * n := by
          have hj2 : j ≤ 2 * n := by omega
          calc j * n + n * (2 * n - j) = n * j + n * (2 * n - j) := by rw [Nat.mul_comm]
            _ = n * (j + (2 * n - j)) := by rw [← Nat.mul_add]
            _ = n * (2 * n) := by congr 1; omega
            _ = 2 * n * n := by ring
        rw [← Nat.pow_add, hexp] at h1; exact h1
      exact lt_of_le_of_lt hmul_le (Nat.pow_lt_pow_right (by omega) (by clear * - hn_pos; dsimp [W, K]; nlinarith))
    exact Nat.mod_eq_of_lt hterm_lt
  have hvSumS_bit : ∀ b < W, lookup vSumS (stSumS.2.getD b 0) = S.testBit b := fun b hb => by
    have hb' : b < stSumS.2.length := by rw [hsum_val.2.2.2, hsum_ol]; exact hb
    have hg := congrArg (fun l : List Bool => l.getD b false) hvSumS_eq
    rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hb'), List.getElem_map,
      List.getD_eq_getElem (natToBits W S) false (by rw [natToBits_length]; exact hb),
      getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb)] at hg
    rw [List.getD_eq_getElem stSumS.2 0 hb']; exact hg
  have hvSumS_X : ∀ b < 2 * n, lookup vSumS (stNorm.2.getD (n + b) 0) = (X * 2 ^ k₀).testBit b := fun b hb => by
    have hlt_n : stNorm.2.getD (n + b) 0 < stNorm.1.length := hnorm_w_lt _ (by omega)
    have hlt_u : stNorm.2.getD (n + b) 0 < stU.1.length := by
      rw [hu_val.2.2.1]; exact Nat.lt_of_lt_of_le hlt_n (by omega)
    have hlt_p : stNorm.2.getD (n + b) 0 < stPows.1.length := Nat.lt_of_lt_of_le hlt_u hpw_hb
    dsimp only [vSumS]
    rw [(hsum_ev_c x).1 _ hlt_p, (hpw_ev x).1 _ hlt_u, (hu_ev_c x).1 _ hlt_n, hvNorm_X b hb]
  have hvSumS_0 : ∀ u₀ < 2 * n, lookup vSumS u₀ = lookup x u₀ := fun u₀ hu₀ => by
    have hlt_n : u₀ < stNorm.1.length := by rw [hnorm_len]; omega
    have hlt_u : u₀ < stU.1.length := by rw [hu_val.2.2.1]; exact Nat.lt_of_lt_of_le hlt_n (by omega)
    have hlt_p : u₀ < stPows.1.length := Nat.lt_of_lt_of_le hlt_u hpw_hb
    dsimp only [vSumS]
    rw [(hsum_ev_c x).1 _ hlt_p, (hpw_ev x).1 _ hlt_u, (hu_ev_c x).1 _ hlt_n, hvNorm_0 u₀ hu₀]
  exact ⟨k₀, hk₀_lt, hDp_lo, hDp_hi, hS_lt, hvSumS_0, hvSumS_bit, hvSumS_X⟩

private def divModTC0Body (n : Nat) : TC0MultiCircuit :=
  let K := 2 * n + 1
  let W := n * K
  let r := dmRecip n
  let normOuts := r.2.1
  let sumSWires := r.2.2
  let inpMulXkS (j : Nat) : WireSrc :=
    if j < W then (if j < 2 * n then .wire (normOuts.getD (n + j) 0) else .const false)
    else .wire (sumSWires.getD (j - W) 0)
  let stProdXkS := appendTC0Subcircuit r.1 (mulTC0 W) inpMulXkS
  let q0Wires := (stProdXkS.2.drop W).take n
  let inpMulDq0 (j : Nat) : WireSrc :=
    if j < n then .wire (n + j) else .wire (q0Wires.getD (j - n) 0)
  let stDq0 := appendTC0Subcircuit stProdXkS.1 (mulTC0 n) inpMulDq0
  let inpRem0 (j : Nat) : WireSrc :=
    if j < n then .wire j else .wire (stDq0.2.getD (j - n) 0)
  let stRem0 := appendTC0Subcircuit stDq0.1 (subTC0 n) inpRem0
  let inpAdj (j : Nat) : WireSrc :=
    if j < n then .wire (stRem0.2.getD j 0) else .wire (n + (j - n))
  let stAdj := appendTC0Subcircuit stRem0.1 (cmpGeTC0 n) inpAdj
  let inpAddQ (j : Nat) : WireSrc :=
    if j < n then .wire (q0Wires.getD j 0)
    else if j = n then .wire (stAdj.2.getD 0 0)
    else .const false
  let stQ := appendTC0Subcircuit stAdj.1 (addTwoTC0 n) inpAddQ
  let maskRGates := (List.range n).map fun b =>
    TC0GateOp.ltf [stRem0.2.getD b 0, stAdj.2.getD 0 0] [1, -1] 1
  let stR := appendLTFLayer stQ.1 maskRGates
  { varCount := 2 * n, gates := stR.1, outputs := stQ.2.take n ++ stR.2 }

/-- Constant-depth `TC⁰` Beame–Cook–Hoover exact binary integer division and remainder circuit
`divModTC0 n` (`depth ≤ 123`, unit weight `|w| ≤ 1`, polynomial size), computing `natToBits n
(X / D) ++ natToBits n (X % D)` for all `n`-bit `X < 2^n` and `0 < D < 2^n`. -/
def divModTC0 (n : Nat) : TC0MultiCircuit :=
  if n = 0 then constBitsTC0 0 0 0 else divModTC0Body n

private theorem divMod_size_aux {n K W S gU powG gSum gXkS gDq0 gRem gAdj gQ : Nat}
    (hn : 1 ≤ n) (hK : K = 2 * n + 1) (hW : W = n * K) (hS : S = (n + 4) ^ 4)
    (hgU : gU ≤ (n + 10) ^ 2)
    (hpow : powG ≤ K * (n + (2048 * (2 * n * n + 16) ^ 2) ^ 5))
    (hgSum : gSum ≤ (2 * K + W + W + 8) ^ 4)
    (hgXkS : gXkS ≤ (1024 * (2 * W + 16) ^ 2) ^ 5)
    (hgDq0 : gDq0 ≤ (1024 * (2 * n + 16) ^ 2) ^ 5)
    (hgRem : gRem ≤ (n + 9) ^ 2)
    (hgAdj : gAdj ≤ 5 * n + 2)
    (hgQ : gQ ≤ (n + 6) ^ 2) :
    2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) + powG +
      (K * W + gSum) + (2 * W + gXkS) + (2 * n + gDq0) + (2 * n + gRem) + (2 * n + gAdj) +
      (2 * n + gQ) + n ≤ (131072 * S) ^ 6 := by
  have hS625 : 625 ≤ S := by
    rw [hS]; exact le_trans (by decide : 625 ≤ 5 ^ 4) (Nat.pow_le_pow_left (by omega : 5 ≤ n + 4) 4)
  have hnS : n ≤ S := by
    rw [hS]; exact le_trans (by omega : n ≤ n + 4) (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hnn : n * n ≤ (n + 4) ^ 2 := by clear * - hn; nlinarith
  have hS2 : (n + 4) ^ 2 ≤ S := by
    rw [hS]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have h16_sq : 16 ≤ (n + 4) ^ 2 := by clear * - hn; nlinarith
  have hnW : n ≤ W := by rw [hW, hK]; exact Nat.le_mul_of_pos_right n (by omega)
  have hW_le : W ≤ 3 * (n + 4) ^ 2 := by rw [hW, hK]; clear * - hn; nlinarith
  have hpow6_bound : ∀ X : Nat, X ≤ 65536 * S → X ≤ (65536 * S) ^ 6 := fun X hX =>
    le_trans hX (Nat.le_self_pow (by decide : 6 ≠ 0) (65536 * S))
  have hlow_sum : 2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) +
      (2 * n + gRem) + (2 * n + gAdj) + (2 * n + gQ) + n ≤ (65536 * S) ^ 6 := by
    have h2nn : n * (2 * n) ≤ 2 * (n + 4) ^ 2 := by clear * - hn; nlinarith
    have hsq1 : (n + 10) ^ 2 ≤ 8 * (n + 4) ^ 2 := by clear * - hn; nlinarith
    have hsq2 : (n + 9) ^ 2 ≤ 8 * (n + 4) ^ 2 := by clear * - hn; nlinarith
    have hsq3 : (n + 6) ^ 2 ≤ 4 * (n + 4) ^ 2 := by clear * - hn; nlinarith
    have hlin : 2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) +
        (2 * n + gRem) + (2 * n + gAdj) + (2 * n + gQ) + n ≤ 65536 * S := by
      omega
    exact hpow6_bound _ hlin
  have hpowG : powG ≤ (65536 * S) ^ 6 := by
    have hKS : K ≤ S := by
      have h2 : K ≤ (n + 4) ^ 2 := by rw [hK]; clear * - hn; nlinarith
      rw [hS]; exact le_trans h2 (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
    have h2n16 : 2 * n * n + 16 ≤ 4 * (n + 4) ^ 2 := by clear * - hn; nlinarith
    have h2n16_sq : (2 * n * n + 16) ^ 2 ≤ 16 * S := by
      have h1 : (2 * n * n + 16) ^ 2 ≤ (4 * (n + 4) ^ 2) ^ 2 := Nat.pow_le_pow_left h2n16 2
      have h2 : (4 * (n + 4) ^ 2) ^ 2 = 16 * (n + 4) ^ 4 := by clear * -; ring
      omega
    have hbase : 2048 * (2 * n * n + 16) ^ 2 ≤ 32768 * S := by omega
    have hpow5 : (2048 * (2 * n * n + 16) ^ 2) ^ 5 ≤ (32768 * S) ^ 5 := Nat.pow_le_pow_left hbase 5
    have hn_le : n ≤ (32768 * S) ^ 5 :=
      le_trans hnS (le_trans (by omega : S ≤ 32768 * S) (Nat.le_self_pow (by decide : 5 ≠ 0) _))
    have hsum2 : n + (2048 * (2 * n * n + 16) ^ 2) ^ 5 ≤ 2 * (32768 * S) ^ 5 := by omega
    have h32_65 : (32768 * S) ^ 5 ≤ (65536 * S) ^ 5 :=
      Nat.pow_le_pow_left (by omega : 32768 * S ≤ 65536 * S) 5
    calc powG ≤ K * (n + (2048 * (2 * n * n + 16) ^ 2) ^ 5) := hpow
      _ ≤ S * (2 * (32768 * S) ^ 5) := Nat.mul_le_mul hKS hsum2
      _ = (2 * S) * (32768 * S) ^ 5 := by ac_rfl
      _ ≤ (65536 * S) * (65536 * S) ^ 5 := Nat.mul_le_mul (by omega) h32_65
      _ = (65536 * S) ^ 1 * (65536 * S) ^ 5 := by rw [Nat.pow_one]
      _ = (65536 * S) ^ 6 := by rw [← Nat.pow_add]
  have hsumS : K * W + gSum ≤ (65536 * S) ^ 6 := by
    have hKW : K * W ≤ 9 * S ^ 2 := by
      have h1 : K ≤ 3 * (n + 4) := by omega
      have h2 : W ≤ 3 * (n + 4) ^ 2 := hW_le
      have h3 : 3 * (n + 4) * (3 * (n + 4) ^ 2) = 9 * (n + 4) ^ 3 := by clear * -; ring
      have h4 : (n + 4) ^ 3 ≤ S := by rw [hS]; exact Nat.pow_le_pow_right (by omega) (by decide)
      calc K * W ≤ 3 * (n + 4) * (3 * (n + 4) ^ 2) := Nat.mul_le_mul h1 h2
        _ = 9 * (n + 4) ^ 3 := h3
        _ ≤ 9 * S ^ 2 := by clear * - h4 hS625; nlinarith
    have hbase : 2 * K + W + W + 8 ≤ 16 * S := by omega
    have hg1 : gSum ≤ (16 * S) ^ 4 := le_trans hgSum (Nat.pow_le_pow_left hbase 4)
    have hKW6 : K * W ≤ (16 * S) ^ 4 := by
      have hs24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h9 : 9 ≤ 16 ^ 4 := by decide
      calc K * W ≤ 9 * S ^ 2 := hKW
        _ ≤ 16 ^ 4 * S ^ 4 := Nat.mul_le_mul h9 hs24
        _ = (16 * S) ^ 4 := (Nat.mul_pow 16 S 4).symm
    have h16_65 : (16 * S) ^ 4 ≤ (65536 * S) ^ 4 :=
      Nat.pow_le_pow_left (by omega : 16 * S ≤ 65536 * S) 4
    have h2_le_sq : 2 ≤ (65536 * S) ^ 2 :=
      le_trans (by decide : 2 ≤ 65536 * 625)
        (le_trans (by omega : 65536 * 625 ≤ 65536 * S) (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    calc K * W + gSum ≤ (16 * S) ^ 4 + (16 * S) ^ 4 := Nat.add_le_add hKW6 hg1
      _ = 2 * (16 * S) ^ 4 := by ring
      _ ≤ (65536 * S) ^ 2 * (65536 * S) ^ 4 := Nat.mul_le_mul h2_le_sq h16_65
      _ = (65536 * S) ^ 6 := (Nat.pow_add _ 2 4).symm
  have hxkS : 2 * W + gXkS ≤ (65536 * S) ^ 6 := by
    have h2W16 : 2 * W + 16 ≤ 7 * (n + 4) ^ 2 := by omega
    have hsq : (2 * W + 16) ^ 2 ≤ 49 * S := by
      have h1 : (2 * W + 16) ^ 2 ≤ (7 * (n + 4) ^ 2) ^ 2 := Nat.pow_le_pow_left h2W16 2
      have h2 : (7 * (n + 4) ^ 2) ^ 2 = 49 * (n + 4) ^ 4 := by ring
      omega
    have hbase : 1024 * (2 * W + 16) ^ 2 ≤ 50176 * S := by omega
    have hgx : gXkS ≤ (50176 * S) ^ 5 := le_trans hgXkS (Nat.pow_le_pow_left hbase 5)
    have hw5 : 2 * W ≤ (50176 * S) ^ 5 :=
      le_trans (by omega : 2 * W ≤ 50176 * S) (Nat.le_self_pow (by decide : 5 ≠ 0) _)
    have h50_65 : (50176 * S) ^ 5 ≤ (65536 * S) ^ 5 :=
      Nat.pow_le_pow_left (by omega : 50176 * S ≤ 65536 * S) 5
    have h2_le : 2 ≤ 65536 * S := by omega
    calc 2 * W + gXkS ≤ (50176 * S) ^ 5 + (50176 * S) ^ 5 := Nat.add_le_add hw5 hgx
      _ = 2 * (50176 * S) ^ 5 := by ring
      _ ≤ (65536 * S) * (65536 * S) ^ 5 := Nat.mul_le_mul h2_le h50_65
      _ = (65536 * S) ^ 1 * (65536 * S) ^ 5 := by rw [Nat.pow_one]
      _ = (65536 * S) ^ 6 := by rw [← Nat.pow_add]
  have hdq0 : gDq0 ≤ (65536 * S) ^ 6 := by
    have h1 : 2 * n + 16 ≤ 2 * W + 16 := by omega
    have h2 : 1024 * (2 * n + 16) ^ 2 ≤ 50176 * S := by
      have ha : (2 * n + 16) ^ 2 ≤ (2 * W + 16) ^ 2 := Nat.pow_le_pow_left h1 2
      have h2W16 : 2 * W + 16 ≤ 7 * (n + 4) ^ 2 := by omega
      have hsq : (2 * W + 16) ^ 2 ≤ 49 * S := by
        have hb1 : (2 * W + 16) ^ 2 ≤ (7 * (n + 4) ^ 2) ^ 2 := Nat.pow_le_pow_left h2W16 2
        have hb2 : (7 * (n + 4) ^ 2) ^ 2 = 49 * (n + 4) ^ 4 := by ring
        omega
      omega
    have h3 : gDq0 ≤ (50176 * S) ^ 5 := le_trans hgDq0 (Nat.pow_le_pow_left h2 5)
    have h5 : 50176 * S ≤ 65536 * S := by omega
    calc gDq0 ≤ (50176 * S) ^ 5 := h3
      _ ≤ (65536 * S) ^ 5 := Nat.pow_le_pow_left h5 5
      _ ≤ (65536 * S) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hre : 2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) + powG +
      (K * W + gSum) + (2 * W + gXkS) + (2 * n + gDq0) + (2 * n + gRem) + (2 * n + gAdj) +
      (2 * n + gQ) + n =
      (2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) +
        (2 * n + gRem) + (2 * n + gAdj) + (2 * n + gQ) + n) +
      powG + (K * W + gSum) + (2 * W + gXkS) + (2 * n + gDq0) := by ring
  have hdq0_tot : 2 * n + gDq0 ≤ 2 * (65536 * S) ^ 6 := by
    have h2n6 : 2 * n ≤ (65536 * S) ^ 6 := hpow6_bound _ (by omega)
    omega
  have hsum_all : (2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) +
        (2 * n + gRem) + (2 * n + gAdj) + (2 * n + gQ) + n) +
      powG + (K * W + gSum) + (2 * W + gXkS) + (2 * n + gDq0) ≤ 6 * (65536 * S) ^ 6 := by
    have ha := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlow_sum hpowG) hsumS) hxkS) hdq0_tot
    omega
  have h6_64 : 6 * (65536 * S) ^ 6 ≤ (131072 * S) ^ 6 := by
    calc 6 * (65536 * S) ^ 6 ≤ 2 ^ 6 * (65536 * S) ^ 6 := Nat.mul_le_mul_right _ (by decide : 6 ≤ 2 ^ 6)
      _ = (2 * (65536 * S)) ^ 6 := (Nat.mul_pow 2 (65536 * S) 6).symm
      _ = (131072 * S) ^ 6 := by rw [← Nat.mul_assoc]
  exact hre ▸ le_trans hsum_all h6_64

/-- Full semantic, structural, depth (`≤ 123`), polynomial size, and unit-weight specification of
`divModTC0 n` for all `n : Nat`, computing `natToBits n (X / D) ++ natToBits n (X % D)` whenever
`0 < D < 2^n`. -/
theorem divModTC0_spec (n : Nat) :
    (divModTC0 n).WellFormed ∧
    (divModTC0 n).varCount = 2 * n ∧
    (divModTC0 n).outputs.length = 2 * n ∧
    (divModTC0 n).depth ≤ 123 ∧
    (divModTC0 n).gates.length ≤ (131072 * (n + 4) ^ 4) ^ 6 ∧
    (divModTC0 n).maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = 2 * n → 0 < bitsToNat (x.drop n) →
      (divModTC0 n).eval x =
        natToBits n (bitsToNat (x.take n) / bitsToNat (x.drop n)) ++
          natToBits n (bitsToNat (x.take n) % bitsToNat (x.drop n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have heq : divModTC0 0 = constBitsTC0 0 0 0 := by simp [divModTC0]
    obtain ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := constBitsTC0_spec 0 0 0
    rw [heq]; refine ⟨hwf, hvc, hol, by omega, ?_, by omega, fun x hx hD => ?_⟩
    · rw [hgl]; have h2 : 2 ≤ 131072 * 4 ^ 4 := by decide
      exact le_trans h2 (Nat.le_self_pow (by decide : 6 ≠ 0) _)
    · rw [List.length_eq_zero_iff.mp hx] at hD; simp [bitsToNat] at hD
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    rw [show divModTC0 n = divModTC0Body n by simp [divModTC0, hn0]]
    let K := 2 * n + 1
    let W := n * K
    have hK_pos : 0 < K := by omega
    have hW_pos : 0 < W := Nat.mul_pos hn_pos hK_pos
    have h2n_le_W : 2 * n ≤ W := by
      have h2K : 2 ≤ K := by omega
      have := Nat.mul_le_mul_left n h2K; dsimp [W]; omega
    have hn_le_W : n ≤ W := by omega
    let r := dmRecip n
    let normOuts := r.2.1
    let sumSWires := r.2.2
    let inpMulXkS (j : Nat) : WireSrc :=
      if j < W then (if j < 2 * n then .wire (normOuts.getD (n + j) 0) else .const false)
      else .wire (sumSWires.getD (j - W) 0)
    let xkSC := mulTC0 W
    let stProdXkS := appendTC0Subcircuit r.1 xkSC inpMulXkS
    let q0Wires := (stProdXkS.2.drop W).take n
    let inpMulDq0 (j : Nat) : WireSrc :=
      if j < n then .wire (n + j) else .wire (q0Wires.getD (j - n) 0)
    let dq0C := mulTC0 n
    let stDq0 := appendTC0Subcircuit stProdXkS.1 dq0C inpMulDq0
    let inpRem0 (j : Nat) : WireSrc :=
      if j < n then .wire j else .wire (stDq0.2.getD (j - n) 0)
    let rem0C := subTC0 n
    let stRem0 := appendTC0Subcircuit stDq0.1 rem0C inpRem0
    let inpAdj (j : Nat) : WireSrc :=
      if j < n then .wire (stRem0.2.getD j 0) else .wire (n + (j - n))
    let adjC := cmpGeTC0 n
    let stAdj := appendTC0Subcircuit stRem0.1 adjC inpAdj
    let inpAddQ (j : Nat) : WireSrc :=
      if j < n then .wire (q0Wires.getD j 0)
      else if j = n then .wire (stAdj.2.getD 0 0)
      else .const false
    let addQC := addTwoTC0 n
    let stQ := appendTC0Subcircuit stAdj.1 addQC inpAddQ
    let maskRGates := (List.range n).map fun b =>
      TC0GateOp.ltf [stRem0.2.getD b 0, stAdj.2.getD 0 0] [1, -1] 1
    let stR := appendLTFLayer stQ.1 maskRGates
    obtain ⟨⟨gU, powG, gSum, hr_len_eq, hgU, hpowG_bd, hsum_gl⟩, _, _, hr_0_lt,
        hr_norm_lt, hr_sum_lt, hr_val, hr_dp, hr_wt, hr_rec_ev⟩ := dmRecip_spec n hn_pos
    obtain ⟨hxk_wf, hxk_vc, hxk_ol, hxk_dp, hxk_gl, hxk_wt, hxk_ev⟩ := mulTC0_spec W
    have hinpXk_ok : ∀ j < xkSC.varCount, WireSrc.valid (2 * n) r.1.length (inpMulXkS j) ∧
        (match inpMulXkS j with | .wire u => u < r.1.length | _ => True) := fun j hj => by
      rw [hxk_vc] at hj; dsimp only [inpMulXkS]; split_ifs with h1 h2
      · exact ⟨hr_norm_lt _ (by omega), hr_norm_lt _ (by omega)⟩
      · simp [WireSrc.valid]
      · exact ⟨hr_sum_lt _ (by show j - W < W; clear * - hj h1; omega),
          hr_sum_lt _ (by show j - W < W; clear * - hj h1; omega)⟩
    have hxk_val := appendTC0Subcircuit_valid (2 * n) r.1 xkSC inpMulXkS hr_val hxk_wf
      fun j hj => (hinpXk_ok j hj).1
    have hxk_ev_c := appendTC0Subcircuit_eval r.1 xkSC inpMulXkS hxk_wf
      fun j hj => (hinpXk_ok j hj).2
    have hxk_dp_c := appendTC0Subcircuit_depths r.1.length 48 78 r.1 xkSC inpMulXkS le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le r.1 48 hr_dp u)
      (fun d hd => le_trans (hr_dp d hd) (by omega)) (by dsimp only [xkSC]; omega)
      fun j hj => (hinpXk_ok j hj).2
    have hxk_bd := appendTC0Subcircuit_bounds r.1 xkSC inpMulXkS
    have hxk_wt' : (TC0MultiCircuit.mk 0 stProdXkS.1 []).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk 0 stProdXkS.1 []).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stProdXkS.1 stProdXkS.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hxk_bd.1]; exact max_le hr_wt hxk_wt
    have hq0_len : q0Wires.length = n := by
      dsimp only [q0Wires]; rw [List.length_take, List.length_drop, hxk_val.2.2.2, hxk_ol]; omega
    have hq0_w_lt : ∀ b < n, q0Wires.getD b 0 < stProdXkS.1.length := fun b hb => by
      have hb' : b < q0Wires.length := by rw [hq0_len]; exact hb
      rw [List.getD_eq_getElem _ _ hb']
      exact hxk_val.1 _ (List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hb')))
    have h0_lt_xkS : ∀ u < 2 * n, u < stProdXkS.1.length := fun u hu => by
      rw [hxk_val.2.2.1]
      exact Nat.lt_of_lt_of_le (hr_0_lt u hu)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    obtain ⟨hdq_wf, hdq_vc, hdq_ol, hdq_dp, hdq_gl, hdq_wt, hdq_ev⟩ := mulTC0_spec n
    have hinpDq_ok : ∀ j < dq0C.varCount, WireSrc.valid (2 * n) stProdXkS.1.length (inpMulDq0 j) ∧
        (match inpMulDq0 j with | .wire u => u < stProdXkS.1.length | _ => True) := fun j hj => by
      rw [hdq_vc] at hj; dsimp only [inpMulDq0]; split_ifs with h1
      · exact ⟨h0_lt_xkS _ (by omega), h0_lt_xkS _ (by omega)⟩
      · exact ⟨hq0_w_lt _ (by omega), hq0_w_lt _ (by omega)⟩
    have hdq_val := appendTC0Subcircuit_valid (2 * n) stProdXkS.1 dq0C inpMulDq0 hxk_val.2.1 hdq_wf
      fun j hj => (hinpDq_ok j hj).1
    have hdq_ev_c := appendTC0Subcircuit_eval stProdXkS.1 dq0C inpMulDq0 hdq_wf
      fun j hj => (hinpDq_ok j hj).2
    have hdq_dp_c := appendTC0Subcircuit_depths stProdXkS.1.length 78 108 stProdXkS.1 dq0C inpMulDq0 le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stProdXkS.1 78 hxk_dp_c.2 u)
      (fun d hd => le_trans (hxk_dp_c.2 d hd) (by omega)) (by dsimp only [dq0C]; omega)
      fun j hj => (hinpDq_ok j hj).2
    have hdq_bd := appendTC0Subcircuit_bounds stProdXkS.1 dq0C inpMulDq0
    have hdq_wt' : (TC0MultiCircuit.mk 0 stDq0.1 []).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk 0 stDq0.1 []).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stDq0.1 stDq0.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hdq_bd.1]; exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using hxk_wt') hdq_wt
    have hdq_w_lt : ∀ b < 2 * n, stDq0.2.getD b 0 < stDq0.1.length := fun b hb => by
      have hb' : b < stDq0.2.length := by rw [hdq_val.2.2.2, hdq_ol]; exact hb
      rw [List.getD_eq_getElem _ _ hb']; exact hdq_val.1 _ (List.getElem_mem hb')
    obtain ⟨hrem_wf, hrem_vc, hrem_ol, hrem_dp, hrem_gl, hrem_wt, hrem_ev⟩ := subTC0_spec n
    have hinpRem_ok : ∀ j < rem0C.varCount, WireSrc.valid (2 * n) stDq0.1.length (inpRem0 j) ∧
        (match inpRem0 j with | .wire u => u < stDq0.1.length | _ => True) := fun j hj => by
      rw [hrem_vc] at hj; dsimp only [inpRem0]; split_ifs with h1
      · have hlt : j < stDq0.1.length := by
          rw [hdq_val.2.2.1]; exact Nat.lt_of_lt_of_le (h0_lt_xkS j (by omega)) (by omega)
        exact ⟨hlt, hlt⟩
      · exact ⟨hdq_w_lt _ (by omega), hdq_w_lt _ (by omega)⟩
    have hrem_val := appendTC0Subcircuit_valid (2 * n) stDq0.1 rem0C inpRem0 hdq_val.2.1 hrem_wf
      fun j hj => (hinpRem_ok j hj).1
    have hrem_ev_c := appendTC0Subcircuit_eval stDq0.1 rem0C inpRem0 hrem_wf
      fun j hj => (hinpRem_ok j hj).2
    have hrem_dp_c := appendTC0Subcircuit_depths stDq0.1.length 108 114 stDq0.1 rem0C inpRem0 le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stDq0.1 108 hdq_dp_c.2 u)
      (fun d hd => le_trans (hdq_dp_c.2 d hd) (by omega)) (by dsimp only [rem0C]; omega)
      fun j hj => (hinpRem_ok j hj).2
    have hrem_bd := appendTC0Subcircuit_bounds stDq0.1 rem0C inpRem0
    have hrem_wt' : (TC0MultiCircuit.mk 0 stRem0.1 []).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk 0 stRem0.1 []).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stRem0.1 stRem0.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hrem_bd.1]; exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using hdq_wt') hrem_wt
    have hrem_w_lt : ∀ b < n, stRem0.2.getD b 0 < stRem0.1.length := fun b hb => by
      have hb' : b < stRem0.2.length := by rw [hrem_val.2.2.2, hrem_ol]; exact hb
      rw [List.getD_eq_getElem _ _ hb']; exact hrem_val.1 _ (List.getElem_mem hb')
    obtain ⟨hadj_wf, hadj_vc, hadj_ol, hadj_dp, hadj_gl, hadj_wt, hadj_ev⟩ := cmpGeTC0_spec n
    have hinpAdj_ok : ∀ j < adjC.varCount, WireSrc.valid (2 * n) stRem0.1.length (inpAdj j) ∧
        (match inpAdj j with | .wire u => u < stRem0.1.length | _ => True) := fun j hj => by
      rw [hadj_vc] at hj; dsimp only [inpAdj]; split_ifs with h1
      · exact ⟨hrem_w_lt _ h1, hrem_w_lt _ h1⟩
      · have hlt : n + (j - n) < stRem0.1.length := by
          rw [hrem_val.2.2.1, hdq_val.2.2.1]
          exact Nat.lt_of_lt_of_le (h0_lt_xkS _ (by omega)) (by omega)
        exact ⟨hlt, hlt⟩
    have hadj_val := appendTC0Subcircuit_valid (2 * n) stRem0.1 adjC inpAdj hrem_val.2.1 hadj_wf
      fun j hj => (hinpAdj_ok j hj).1
    have hadj_ev_c := appendTC0Subcircuit_eval stRem0.1 adjC inpAdj hadj_wf
      fun j hj => (hinpAdj_ok j hj).2
    have hadj_dp_c := appendTC0Subcircuit_depths stRem0.1.length 114 117 stRem0.1 adjC inpAdj le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stRem0.1 114 hrem_dp_c.2 u)
      (fun d hd => le_trans (hrem_dp_c.2 d hd) (by omega)) (by dsimp only [adjC]; omega)
      fun j hj => (hinpAdj_ok j hj).2
    have hadj_bd := appendTC0Subcircuit_bounds stRem0.1 adjC inpAdj
    have hadj_wt' : (TC0MultiCircuit.mk 0 stAdj.1 []).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk 0 stAdj.1 []).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stAdj.1 stAdj.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hadj_bd.1]; exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using hrem_wt') hadj_wt
    have hadj_w_lt : stAdj.2.getD 0 0 < stAdj.1.length := by
      have h0a : 0 < stAdj.2.length := by rw [hadj_val.2.2.2, hadj_ol]; decide
      rw [List.getD_eq_getElem _ _ h0a]; exact hadj_val.1 _ (List.getElem_mem h0a)
    have hq0_lt_adj : ∀ b < n, q0Wires.getD b 0 < stAdj.1.length := fun b hb => by
      have h1 : q0Wires.getD b 0 < stDq0.1.length := by
        rw [hdq_val.2.2.1]; exact Nat.lt_of_lt_of_le (hq0_w_lt b hb) (by omega)
      have h2 : q0Wires.getD b 0 < stRem0.1.length := by rw [hrem_val.2.2.1]; exact Nat.lt_of_lt_of_le h1 (by omega)
      rw [hadj_val.2.2.1]; exact Nat.lt_of_lt_of_le h2 (by omega)
    obtain ⟨hq_wf, hq_vc, hq_ol, hq_dp, hq_gl, hq_wt, hq_ev⟩ := addTwoTC0_spec n
    have hinpAddQ_ok : ∀ j < addQC.varCount, WireSrc.valid (2 * n) stAdj.1.length (inpAddQ j) ∧
        (match inpAddQ j with | .wire u => u < stAdj.1.length | _ => True) := fun j hj => by
      rw [hq_vc] at hj; dsimp only [inpAddQ]; split_ifs with h1 h2
      · exact ⟨hq0_lt_adj _ h1, hq0_lt_adj _ h1⟩
      · exact ⟨hadj_w_lt, hadj_w_lt⟩
      · simp [WireSrc.valid]
    have hq_val := appendTC0Subcircuit_valid (2 * n) stAdj.1 addQC inpAddQ hadj_val.2.1 hq_wf
      fun j hj => (hinpAddQ_ok j hj).1
    have hq_ev_c := appendTC0Subcircuit_eval stAdj.1 addQC inpAddQ hq_wf
      fun j hj => (hinpAddQ_ok j hj).2
    have hq_dp_c := appendTC0Subcircuit_depths stAdj.1.length 117 122 stAdj.1 addQC inpAddQ le_rfl
      (fun u _ => tc0Depths_getD_le_of_mem_le stAdj.1 117 hadj_dp_c.2 u)
      (fun d hd => le_trans (hadj_dp_c.2 d hd) (by omega)) (by dsimp only [addQC]; omega)
      fun j hj => (hinpAddQ_ok j hj).2
    have hq_bd := appendTC0Subcircuit_bounds stAdj.1 addQC inpAddQ
    have hq_wt' : (TC0MultiCircuit.mk (2 * n) stQ.1 []).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk (2 * n) stQ.1 []).maxAbsWeight =
          (TC0MultiCircuit.mk 0 stQ.1 stQ.2).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1, hq_bd.1]; exact max_le (by simpa [TC0MultiCircuit.maxAbsWeight] using hadj_wt') hq_wt
    have hmask_step : ∀ g ∈ maskRGates, ∃ ws wts th, g = TC0GateOp.ltf ws wts th ∧ ws.length = wts.length ∧
        (∀ u ∈ ws, u < stQ.1.length) ∧ (∀ wt ∈ wts, Int.natAbs wt ≤ 1) := by
      intro g hg; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hb
      refine ⟨_, _, _, rfl, rfl, fun u hu => ?_, fun wt hwt => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · have h1 : stRem0.2.getD b 0 < stAdj.1.length := by
            rw [hadj_val.2.2.1]; exact Nat.lt_of_lt_of_le (hrem_w_lt b hb) (by omega)
          rw [hq_val.2.2.1]; exact Nat.lt_of_lt_of_le h1 (by omega)
        · rw [hq_val.2.2.1]; exact Nat.lt_of_lt_of_le hadj_w_lt (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwt
        rcases hwt with rfl | rfl <;> decide
    obtain ⟨hr_len, hr_olen, hr_olt, hr_val, hr_dp, hr_wt, hr_ev⟩ :=
      appendLTFLayer_step_m2 (2 * n) 122 1 1 stQ.1 maskRGates hq_val.2.1 hq_dp_c.2 hq_wt' hmask_step
    have hwt_out : (TC0MultiCircuit.mk (2 * n) stR.1 (stQ.2.take n ++ stR.2)).maxAbsWeight ≤ 1 := by
      have hm1 : (TC0MultiCircuit.mk (2 * n) stR.1 (stQ.2.take n ++ stR.2)).maxAbsWeight =
          (TC0MultiCircuit.mk (2 * n) stR.1 []).maxAbsWeight := by simp [TC0MultiCircuit.maxAbsWeight]
      rw [hm1]; exact le_trans hr_wt (by decide)
    have hsize : stR.1.length ≤ (131072 * (n + 4) ^ 4) ^ 6 := by
      have hlen_shape : stR.1.length =
          2 * n + n + (n * n + n * (2 * n)) + (n + 2 * n) + (2 * (n + 1) + gU) +
            powG + (K * W + gSum) + (2 * W + xkSC.gates.length) + (2 * n + dq0C.gates.length) +
            (2 * n + rem0C.gates.length) + (2 * n + adjC.gates.length) + (2 * n + addQC.gates.length) + n := by
        rw [hr_len, List.length_map, List.length_range, hq_val.2.2.1, hq_vc, hadj_val.2.2.1, hadj_vc,
          hrem_val.2.2.1, hrem_vc, hdq_val.2.2.1, hdq_vc, hxk_val.2.2.1, hxk_vc, hr_len_eq]
        dsimp only [K, W]; simp only [Nat.add_assoc]
      rw [hlen_shape]
      exact divMod_size_aux hn_pos rfl rfl rfl hgU hpowG_bd hsum_gl hxk_gl hdq_gl hrem_gl hadj_gl hq_gl
    have hwf_out : (TC0MultiCircuit.mk (2 * n) stR.1 (stQ.2.take n ++ stR.2)).WellFormed := by
      refine ⟨fun o ho => ?_, hr_val⟩
      rcases List.mem_append.mp ho with hqo | hro
      · rw [hr_len]; exact Nat.lt_of_lt_of_le (hq_val.1 o (List.mem_of_mem_take hqo)) (Nat.le_add_right _ _)
      · exact hr_olt o hro
    have hol_out : (stQ.2.take n ++ stR.2).length = 2 * n := by
      rw [List.length_append, List.length_take, hq_val.2.2.2, hq_ol, hr_olen]; simp [maskRGates]; omega
    dsimp only [divModTC0Body]
    refine ⟨hwf_out, rfl, hol_out, depth_le_of_mem_le _ 123 hr_dp, hsize, hwt_out, fun x hx hD_pos => ?_⟩
    let X := bitsToNat (x.take n); let D := bitsToNat (x.drop n)
    have hX_lt : X < 2 ^ n := lt_of_lt_of_le (bitsToNat_lt _)
      (Nat.pow_le_pow_right (by omega) (by rw [List.length_take, hx]; omega))
    have hD_lt : D < 2 ^ n := lt_of_lt_of_le (bitsToNat_lt _)
      (Nat.pow_le_pow_right (by omega) (by rw [List.length_drop, hx]; omega))
    obtain ⟨k₀, hk₀_lt, hDp_lo, hDp_hi, hS_lt, hr_0, hr_S, hr_Xk⟩ := hr_rec_ev x hx hD_pos
    obtain ⟨_, _, hq0_lt, hDq_X, _, hq_r_eq⟩ := bch_div_bounds hn_pos hX_lt hD_pos hk₀_lt hDp_lo hDp_hi
    let D' := D * 2 ^ k₀; let Xk := X * 2 ^ k₀; let u := 2 ^ n - D'; let S := bchRecipSum n u
    let q₀ := (Xk * S) / 2 ^ W; let rem₀ := X - D * q₀; let adj := decide (D ≤ rem₀)
    have hXk_lt : Xk < 2 ^ (2 * n) := by
      have hk_pow : 2 ^ k₀ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (le_of_lt hk₀_lt)
      have h1' : X * 2 ^ k₀ < 2 ^ (n + k₀) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hX_lt (Nat.two_pow_pos k₀)
      have h2' : 2 ^ (n + k₀) ≤ 2 ^ (2 * n) := by
        rw [Nat.two_mul, Nat.pow_add, Nat.pow_add]; exact Nat.mul_le_mul_left _ hk_pow
      exact lt_of_lt_of_le h1' h2'
    have hx_X : ∀ b < n, lookup x b = X.testBit b := fun b hb => by
      dsimp only [X]; rw [testBit_bitsToNat (x.take n) b,
        lookup_eq_getElem_m2 (by rw [hx]; omega),
        lookup_eq_getElem_m2 (by rw [List.length_take, hx]; omega), List.getElem_take]
    have hx_D : ∀ b < n, lookup x (n + b) = D.testBit b := fun b hb => by
      dsimp only [D]; rw [testBit_bitsToNat (x.drop n) b,
        lookup_eq_getElem_m2 (by rw [hx]; omega),
        lookup_eq_getElem_m2 (by rw [List.length_drop, hx]; omega), List.getElem_drop]
    let vRec := tc0EvalGates x r.1 []; let vXkS := tc0EvalGates x stProdXkS.1 []
    let vDq0 := tc0EvalGates x stDq0.1 []; let vRem0 := tc0EvalGates x stRem0.1 []
    let vAdj := tc0EvalGates x stAdj.1 []; let vQ := tc0EvalGates x stQ.1 []; let vR := tc0EvalGates x stR.1 []
    have hinpXk_word : evalWireSrcWord x vRec xkSC.varCount inpMulXkS =
        natToBits W Xk ++ natToBits W S := by
      apply List.ext_getElem
      · dsimp only [evalWireSrcWord]
        rw [List.length_map, List.length_range, hxk_vc, List.length_append, natToBits_length,
          natToBits_length, Nat.two_mul]
      · intro j hj1 _; dsimp only [evalWireSrcWord] at hj1 ⊢
        rw [List.length_map, List.length_range, hxk_vc] at hj1
        rw [List.getElem_map, List.getElem_range]; dsimp only [inpMulXkS]
        split_ifs with h1 h2 <;> simp only [WireSrc.eval]
        · dsimp only [vRec, normOuts, r]
          rw [hr_Xk j h2, List.getElem_append_left (by rw [natToBits_length]; exact h1),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact h1)]
        · rw [List.getElem_append_left (by rw [natToBits_length]; exact h1),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact h1)]
          exact (testBit_eq_false_of_lt_pow hXk_lt (by omega)).symm
        · dsimp only [vRec, sumSWires, r]
          rw [hr_S (j - W) (by show j - W < W; clear * - hj1 h1; omega),
            List.getElem_append_right (by rw [natToBits_length]; omega)]
          simp only [natToBits_length]
          exact (getElem_natToBits_m2 W S (j - W) (by rw [natToBits_length]; omega)).symm
    have hxk_eval_eq : stProdXkS.2.map (lookup vXkS) = natToBits (W + W) (Xk * S) := by
      rw [(hxk_ev_c x).2, hinpXk_word, hxk_ev _ (by
        rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
        List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
        bitsToNat_natToBits, bitsToNat_natToBits]
      have hXk_ltW : Xk < 2 ^ W := lt_of_lt_of_le hXk_lt (Nat.pow_le_pow_right (by omega) h2n_le_W)
      rw [Nat.mod_eq_of_lt hXk_ltW, Nat.mod_eq_of_lt hS_lt, Nat.two_mul]
    have hq0_eval_eq : q0Wires.map (lookup vXkS) = natToBits n q₀ := by
      dsimp only [q0Wires]
      rw [List.map_take, List.map_drop, hxk_eval_eq, natToBits_drop_eq, natToBits_take_prefix_m2 n W q₀ hn_le_W]
    have hq0_bit : ∀ b < n, lookup vXkS (q0Wires.getD b 0) = q₀.testBit b := fun b hb => by
      have hb' : b < q0Wires.length := by rw [hq0_len]; exact hb
      have hg := congrArg (fun l : List Bool => l.getD b false) hq0_eval_eq
      rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hb'), List.getElem_map,
        List.getD_eq_getElem (natToBits n q₀) false (by rw [natToBits_length]; exact hb),
        getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb)] at hg
      rw [List.getD_eq_getElem q0Wires 0 hb']; exact hg
    have hvXkS_0 : ∀ u₀ < 2 * n, lookup vXkS u₀ = lookup x u₀ := fun u₀ hu₀ => by
      dsimp only [vXkS]; rw [(hxk_ev_c x).1 _ (hr_0_lt u₀ hu₀), hr_0 u₀ hu₀]
    have hinpDq_word : evalWireSrcWord x vXkS dq0C.varCount inpMulDq0 =
        natToBits n D ++ natToBits n q₀ := by
      apply List.ext_getElem
      · dsimp only [evalWireSrcWord]
        rw [List.length_map, List.length_range, hdq_vc, List.length_append, natToBits_length,
          natToBits_length, Nat.two_mul]
      · intro j hj1 _; dsimp only [evalWireSrcWord] at hj1 ⊢
        rw [List.length_map, List.length_range, hdq_vc] at hj1
        rw [List.getElem_map, List.getElem_range]; dsimp only [inpMulDq0]
        split_ifs with h1 <;> simp only [WireSrc.eval]
        · rw [hvXkS_0 (n + j) (by omega), hx_D j h1,
            List.getElem_append_left (by rw [natToBits_length]; exact h1),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact h1)]
        · rw [hq0_bit (j - n) (by omega), List.getElem_append_right (by rw [natToBits_length]; omega)]
          simp only [natToBits_length]
          exact (getElem_natToBits_m2 n q₀ (j - n) (by rw [natToBits_length]; omega)).symm
    have hdq_eval_eq : stDq0.2.map (lookup vDq0) = natToBits (2 * n) (D * q₀) := by
      rw [(hdq_ev_c x).2, hinpDq_word, hdq_ev _ (by
        rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
        List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
        bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hD_lt, Nat.mod_eq_of_lt hq0_lt]
    have hdq_bit : ∀ b < n, lookup vDq0 (stDq0.2.getD b 0) = (D * q₀).testBit b := fun b hb => by
      have hb' : b < stDq0.2.length := by rw [hdq_val.2.2.2, hdq_ol]; omega
      have hg := congrArg (fun l : List Bool => l.getD b false) hdq_eval_eq
      rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hb'), List.getElem_map,
        List.getD_eq_getElem (natToBits (2 * n) (D * q₀)) false (by rw [natToBits_length]; omega),
        getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; omega)] at hg
      rw [List.getD_eq_getElem stDq0.2 0 hb']; exact hg
    have hvDq_0 : ∀ u₀ < 2 * n, lookup vDq0 u₀ = lookup x u₀ := fun u₀ hu₀ => by
      dsimp only [vDq0]; rw [(hdq_ev_c x).1 _ (h0_lt_xkS u₀ hu₀), hvXkS_0 u₀ hu₀]
    have hinpRem_word : evalWireSrcWord x vDq0 rem0C.varCount inpRem0 =
        natToBits n X ++ natToBits n (D * q₀) := by
      apply List.ext_getElem
      · dsimp only [evalWireSrcWord]
        rw [List.length_map, List.length_range, hrem_vc, List.length_append, natToBits_length,
          natToBits_length, Nat.two_mul]
      · intro j hj1 _; dsimp only [evalWireSrcWord] at hj1 ⊢
        rw [List.length_map, List.length_range, hrem_vc] at hj1
        rw [List.getElem_map, List.getElem_range]; dsimp only [inpRem0]
        split_ifs with h1 <;> simp only [WireSrc.eval]
        · rw [hvDq_0 j (by omega), hx_X j h1, List.getElem_append_left (by rw [natToBits_length]; exact h1),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact h1)]
        · rw [hdq_bit (j - n) (by omega), List.getElem_append_right (by rw [natToBits_length]; omega)]
          simp only [natToBits_length]
          exact (getElem_natToBits_m2 n (D * q₀) (j - n) (by rw [natToBits_length]; omega)).symm
    have hrem_eval_eq : stRem0.2.map (lookup vRem0) = natToBits n rem₀ := by
      rw [(hrem_ev_c x).2, hinpRem_word, hrem_ev _ (by
        rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
        List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
        bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hX_lt,
        Nat.mod_eq_of_lt (lt_of_le_of_lt hDq_X hX_lt)]
    have hrem_bit : ∀ b < n, lookup vRem0 (stRem0.2.getD b 0) = rem₀.testBit b := fun b hb => by
      have hb' : b < stRem0.2.length := by rw [hrem_val.2.2.2, hrem_ol]; exact hb
      have hg := congrArg (fun l : List Bool => l.getD b false) hrem_eval_eq
      rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact hb'), List.getElem_map,
        List.getD_eq_getElem (natToBits n rem₀) false (by rw [natToBits_length]; exact hb),
        getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hb)] at hg
      rw [List.getD_eq_getElem stRem0.2 0 hb']; exact hg
    have hvRem_0 : ∀ u₀ < 2 * n, lookup vRem0 u₀ = lookup x u₀ := fun u₀ hu₀ => by
      dsimp only [vRem0]
      rw [(hrem_ev_c x).1 _ (by rw [hdq_val.2.2.1]; exact Nat.lt_of_lt_of_le (h0_lt_xkS u₀ hu₀) (by omega)),
        hvDq_0 u₀ hu₀]
    have hinpAdj_word : evalWireSrcWord x vRem0 adjC.varCount inpAdj =
        natToBits n rem₀ ++ natToBits n D := by
      apply List.ext_getElem
      · dsimp only [evalWireSrcWord]
        rw [List.length_map, List.length_range, hadj_vc, List.length_append, natToBits_length,
          natToBits_length, Nat.two_mul]
      · intro j hj1 _; dsimp only [evalWireSrcWord] at hj1 ⊢
        rw [List.length_map, List.length_range, hadj_vc] at hj1
        rw [List.getElem_map, List.getElem_range]; dsimp only [inpAdj]
        split_ifs with h1 <;> simp only [WireSrc.eval]
        · rw [hrem_bit j h1, List.getElem_append_left (by rw [natToBits_length]; exact h1),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact h1)]
        · rw [hvRem_0 (n + (j - n)) (by omega), hx_D (j - n) (by omega),
            List.getElem_append_right (by rw [natToBits_length]; omega)]
          simp only [natToBits_length]
          exact (getElem_natToBits_m2 n D (j - n) (by rw [natToBits_length]; omega)).symm
    have hadj_eval_eq : stAdj.2.map (lookup vAdj) = [adj] := by
      rw [(hadj_ev_c x).2, hinpAdj_word, hadj_ev _ (by
        rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
        List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
        bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hX_lt),
        Nat.mod_eq_of_lt hD_lt]
    have hadj_bit : lookup vAdj (stAdj.2.getD 0 0) = adj := by
      have h0a : 0 < stAdj.2.length := by rw [hadj_val.2.2.2, hadj_ol]; decide
      have hg := congrArg (fun l : List Bool => l.getD 0 false) hadj_eval_eq
      rw [List.getD_eq_getElem _ false (by rw [List.length_map]; exact h0a), List.getElem_map] at hg
      rw [List.getD_eq_getElem stAdj.2 0 h0a]; simpa using hg
    have hvAdj_q0 : ∀ b < n, lookup vAdj (q0Wires.getD b 0) = q₀.testBit b := fun b hb => by
      have h1 : q0Wires.getD b 0 < stDq0.1.length := by
        rw [hdq_val.2.2.1]; exact Nat.lt_of_lt_of_le (hq0_w_lt b hb) (by omega)
      have h2 : q0Wires.getD b 0 < stRem0.1.length := by rw [hrem_val.2.2.1]; exact Nat.lt_of_lt_of_le h1 (by omega)
      dsimp only [vAdj]
      rw [(hadj_ev_c x).1 _ h2, (hrem_ev_c x).1 _ h1, (hdq_ev_c x).1 _ (hq0_w_lt b hb), hq0_bit b hb]
    have hinpAddQ_word : evalWireSrcWord x vAdj addQC.varCount inpAddQ =
        natToBits n q₀ ++ natToBits n adj.toNat := by
      apply List.ext_getElem
      · dsimp only [evalWireSrcWord]
        rw [List.length_map, List.length_range, hq_vc, List.length_append, natToBits_length,
          natToBits_length, Nat.two_mul]
      · intro j hj1 _; dsimp only [evalWireSrcWord] at hj1 ⊢
        rw [List.length_map, List.length_range, hq_vc] at hj1
        rw [List.getElem_map, List.getElem_range]; dsimp only [inpAddQ]
        split_ifs with h1 h2 <;> simp only [WireSrc.eval]
        · rw [hvAdj_q0 j h1, List.getElem_append_left (by rw [natToBits_length]; exact h1),
            getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact h1)]
        · rw [hadj_bit, List.getElem_append_right (by rw [natToBits_length]; omega)]
          simp only [natToBits_length, show j - n = 0 from by omega]
          rw [getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; exact hn_pos)]
          cases adj <;> simp
        · rw [List.getElem_append_right (by rw [natToBits_length]; omega)]
          simp only [natToBits_length]
          rw [getElem_natToBits_m2 _ _ _ (by rw [natToBits_length]; omega)]
          have h_adj : adj.toNat < 2 ^ 1 := by cases adj <;> decide
          exact (testBit_eq_false_of_lt_pow h_adj (by clear * - h1 h2; omega)).symm
    have hq_eval_eq : (stQ.2.take n).map (lookup vQ) = natToBits n (q₀ + adj.toNat) := by
      have hfull : stQ.2.map (lookup vQ) = natToBits (n + 1) (q₀ + adj.toNat) := by
        rw [(hq_ev_c x).2, hinpAddQ_word, hq_ev _ (by
          rw [List.length_append, natToBits_length, natToBits_length, Nat.two_mul]),
          List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _),
          bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hq0_lt,
          Nat.mod_eq_of_lt (lt_of_lt_of_le (by cases adj <;> simp) (Nat.pow_le_pow_right (by omega) hn_pos))]
      have htake := congrArg (List.take n) hfull
      rw [← List.map_take, natToBits_take_prefix_m2 n (n + 1) _ (by omega)] at htake
      exact htake
    have hR_eval_eq : stR.2.map (lookup vR) = natToBits n (if adj then 0 else rem₀) := by
      apply eq_natToBits_of_lookup_m2 _ n (if adj then 0 else rem₀)
        (by rw [List.length_map, hr_olen]; simp [maskRGates]) fun b hb => by
        have hb' : b < stR.2.length := by rw [hr_olen]; simp [maskRGates, hb]
        rw [lookup_eq_getElem_m2 (by rw [List.length_map]; exact hb'), List.getElem_map,
          ← List.getD_eq_getElem stR.2 0 hb']
        have he := (hr_ev x).2 b (by simp [maskRGates, hb])
        have helem : maskRGates[b]'(by simp [maskRGates, hb]) =
            TC0GateOp.ltf [stRem0.2.getD b 0, stAdj.2.getD 0 0] [1, -1] 1 := by simp [maskRGates]
        dsimp only [vR]; rw [he, helem, eval_ltf2_m2]
        have hpre_rem : lookup vQ (stRem0.2.getD b 0) = rem₀.testBit b := by
          have h1 : stRem0.2.getD b 0 < stAdj.1.length := by
            rw [hadj_val.2.2.1]; exact Nat.lt_of_lt_of_le (hrem_w_lt b hb) (by omega)
          dsimp only [vQ]; rw [(hq_ev_c x).1 _ h1, (hadj_ev_c x).1 _ (hrem_w_lt b hb), hrem_bit b hb]
        have hpre_adj : lookup vQ (stAdj.2.getD 0 0) = adj := by
          dsimp only [vQ]; rw [(hq_ev_c x).1 _ hadj_w_lt, hadj_bit]
        rw [hpre_rem, hpre_adj]
        rcases Bool.dichotomy adj with ha | ha <;>
          rcases Bool.dichotomy (rem₀.testBit b) with hb | hb <;> simp [ha, hb]
    have hQ_final : (stQ.2.take n).map (lookup vR) = natToBits n (X / D) := by
      have hpre : (stQ.2.take n).map (lookup vR) = (stQ.2.take n).map (lookup vQ) := by
        apply List.map_congr_left; intro o ho
        exact (hr_ev x).1 o (hq_val.1 o (List.mem_of_mem_take ho))
      rw [hpre, hq_eval_eq, hq_r_eq.1]
    dsimp only [TC0MultiCircuit.eval]
    rw [List.map_append, hQ_final, hR_eval_eq, hq_r_eq.2]

end PNP.BeameCookHooverTC0Division
