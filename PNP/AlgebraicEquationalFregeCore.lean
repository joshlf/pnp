/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlgebraicEquationalFregeDefs
import PNP.FregeTreeAndLogDepthEquiv

/-!
# Algebraic Equational Frege Simulations (`IPS`, `IPS_LIN`, `PCR`, `PC`, `DAG-Frege`)

This module proves polynomial-size simulations linking `AlgFrege` (defined in
`PNP.AlgebraicEquationalFregeDefs`) with the algebraic and propositional proof-system hierarchy
over arbitrary commutative rings and fields:
1. `algFrege_p_simulates_in_ips`: `IPS_R` and `IPS_LIN_R` `p`-simulate `AlgFrege_R`.
2. `pcr_p_simulates_in_algFrege` & `pc_p_simulates_in_algFrege`: `AlgFrege_R` `p`-simulates `PCR_R`
   and `PC_R` over every nontrivial commutative ring `R`.
3. `dagFrege_p_simulates_in_algFrege`: `AlgFrege_R` `p`-simulates `DAG`-Frege over every
   nontrivial commutative ring `R` via idempotent Boolean case-splitting on `Term3` templates.

## Prior Art & Attribution

Builds on `PNP.AlgebraicEquationalFregeDefs`, `PNP.IdealProofSystemSimulations`,
`PNP.AlgebraicProofSimulations`, `PNP.PolynomialCalculusPHPCore`, and `PNP.FregeTreeAndLogDepthEquiv`,
alongside Lean 4 proof-complexity priors in `cslib-community/cslib-frontier` and
`open-goat/pequalnp-proofs` (`L109`).
-/

namespace PNP.AlgebraicEquationalFrege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.IdealProofSystem
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

/-! ## Section 4: Polynomial-Size Compilation of `AlgFrege` into `IPS` and `IPS_LIN` -/

private def hasBaseXWires {R : Type} [CommRing R] {n m : Nat} (b : AlgBuilder R (n + m + n)) : Prop :=
  ∀ {S : Type} [CommRing S] (ι : R →+* S) (xyz : Fin (n + m + n) → S) (u : Fin n),
    b.evalWire ι xyz (3 + u.val) = xyz ⟨u.val, by omega⟩

private theorem hasBaseXWires_mono {R : Type} [CommRing R] {n m : Nat}
    {b₁ b₂ : AlgBuilder R (n + m + n)} (hp : b₁.IsPrefix b₂) (hl : 3 + n ≤ b₁.gates.length)
    (hb : hasBaseXWires b₁) : hasBaseXWires b₂ := by
  intro S _ ι xyz u
  rw [hp.evalWire_eq (by omega)]
  exact hb ι xyz u

/-- Compile an `AlgFormula R n` into a `PureInX` wire of an `IPS` builder `AlgBuilder R (n + m + n)`
in at most `f.size` gates. -/
private def emitAlgFormula {R : Type} [CommRing R] {n m : Nat} (b : AlgBuilder R (n + m + n)) :
    AlgFormula R n → AlgBuilder R (n + m + n) × Nat
  | .const c => b.emitConst c
  | .var v => (b, 3 + v.val)
  | .add f g =>
      let r1 := emitAlgFormula b f
      let r2 := emitAlgFormula r1.1 g
      r2.1.emitAdd r1.2 r2.2
  | .mul f g =>
      let r1 := emitAlgFormula b f
      let r2 := emitAlgFormula r1.1 g
      r2.1.emitMul r1.2 r2.2
  | .neg f =>
      let r1 := emitAlgFormula b f
      r1.1.emitNeg r1.2

private theorem emitAlgFormula_spec {R : Type} [CommRing R] {n m : Nat} :
    ∀ (f : AlgFormula R n) {b : AlgBuilder R (n + m + n)},
      b.Seeded → 3 + n ≤ b.gates.length → hasBaseXWires b →
      b.IsPrefix (emitAlgFormula b f).1 ∧
      (emitAlgFormula b f).1.gates.length ≤ b.gates.length + f.size ∧
      (emitAlgFormula b f).2 < (emitAlgFormula b f).1.gates.length ∧
      PureInX (emitAlgFormula b f).1 (emitAlgFormula b f).2 ∧
      ∀ {S : Type} [CommRing S] (ι : R →+* S) (xyz : Fin (n + m + n) → S),
        (emitAlgFormula b f).1.evalWire ι xyz (emitAlgFormula b f).2 =
          f.evalHom ι (fun u => xyz ⟨u.val, by omega⟩)
  | .const c, b, _, _, _ => by
      dsimp only [emitAlgFormula, AlgFormula.size]
      refine ⟨(b.emitConst_spec c (RingHom.id R) (fun _ => 0)).1,
        by rw [(b.emitConst_spec c (RingHom.id R) (fun _ => 0)).2.1],
        (b.emitConst_spec c (RingHom.id R) (fun _ => 0)).2.2.1,
        fun ι x₁ x₂ _ => by rw [(b.emitConst_spec c ι x₁).2.2.2.1, (b.emitConst_spec c ι x₂).2.2.2.1],
        fun ι xyz => by rw [(b.emitConst_spec c ι xyz).2.2.2.1]; rfl⟩
  | .var v, b, _, hl, hb => by
      dsimp only [emitAlgFormula, AlgFormula.size]
      exact ⟨AlgBuilder.IsPrefix.refl b, Nat.le_add_right _ _, by omega,
        fun ι x₁ x₂ heq => by rw [hb ι x₁ v, hb ι x₂ v, heq v], fun ι xyz => hb ι xyz v⟩
  | .add f g, b, hs, hl, hb => by
      dsimp only [emitAlgFormula, AlgFormula.size]
      have h1 := emitAlgFormula_spec f hs hl hb
      have h2 := emitAlgFormula_spec g (hs.mono h1.1) (le_trans hl h1.1.length_le) (hasBaseXWires_mono h1.1 hl hb)
      let b2 := (emitAlgFormula (emitAlgFormula b f).1 g).1
      let w1 := (emitAlgFormula b f).2; let w2 := (emitAlgFormula (emitAlgFormula b f).1 g).2
      have hadd := (b2.emitAdd_spec w1 w2 (RingHom.id R) (fun _ => 0)).2.1
      dsimp only [b2, w1, w2] at hadd
      refine ⟨h1.1.trans (h2.1.trans (b2.emitAdd_spec w1 w2 (RingHom.id R) (fun _ => 0)).1),
        by omega,
        (b2.emitAdd_spec w1 w2 (RingHom.id R) (fun _ => 0)).2.2.1,
        fun ι x₁ x₂ heq => by
          rw [(b2.emitAdd_spec w1 w2 ι x₁).2.2.2.1, (b2.emitAdd_spec w1 w2 ι x₂).2.2.2.1,
            h2.1.evalWire_eq h1.2.2.1, h2.1.evalWire_eq h1.2.2.1,
            h1.2.2.2.1 ι x₁ x₂ heq, h2.2.2.2.1 ι x₁ x₂ heq],
        fun ι xyz => by
          rw [(b2.emitAdd_spec w1 w2 ι xyz).2.2.2.1, h2.1.evalWire_eq h1.2.2.1,
            h1.2.2.2.2 ι xyz, h2.2.2.2.2 ι xyz]; rfl⟩
  | .mul f g, b, hs, hl, hb => by
      dsimp only [emitAlgFormula, AlgFormula.size]
      have h1 := emitAlgFormula_spec f hs hl hb
      have h2 := emitAlgFormula_spec g (hs.mono h1.1) (le_trans hl h1.1.length_le) (hasBaseXWires_mono h1.1 hl hb)
      let b2 := (emitAlgFormula (emitAlgFormula b f).1 g).1
      let w1 := (emitAlgFormula b f).2; let w2 := (emitAlgFormula (emitAlgFormula b f).1 g).2
      have hmul := (b2.emitMul_spec w1 w2 (RingHom.id R) (fun _ => 0)).2.1
      dsimp only [b2, w1, w2] at hmul
      refine ⟨h1.1.trans (h2.1.trans (b2.emitMul_spec w1 w2 (RingHom.id R) (fun _ => 0)).1),
        by omega,
        (b2.emitMul_spec w1 w2 (RingHom.id R) (fun _ => 0)).2.2.1,
        fun ι x₁ x₂ heq => by
          rw [(b2.emitMul_spec w1 w2 ι x₁).2.2.2.1, (b2.emitMul_spec w1 w2 ι x₂).2.2.2.1,
            h2.1.evalWire_eq h1.2.2.1, h2.1.evalWire_eq h1.2.2.1,
            h1.2.2.2.1 ι x₁ x₂ heq, h2.2.2.2.1 ι x₁ x₂ heq],
        fun ι xyz => by
          rw [(b2.emitMul_spec w1 w2 ι xyz).2.2.2.1, h2.1.evalWire_eq h1.2.2.1,
            h1.2.2.2.2 ι xyz, h2.2.2.2.2 ι xyz]; rfl⟩
  | .neg f, b, hs, hl, hb => by
      dsimp only [emitAlgFormula, AlgFormula.size]
      have h1 := emitAlgFormula_spec f hs hl hb
      let b1 := (emitAlgFormula b f).1; let w1 := (emitAlgFormula b f).2
      have hneg := (AlgBuilder.emitNeg_spec (hs.mono h1.1) w1 (RingHom.id R) (fun _ => 0)).2.1
      dsimp only [b1, w1] at hneg
      refine ⟨h1.1.trans (AlgBuilder.emitNeg_spec (hs.mono h1.1) w1 (RingHom.id R) (fun _ => 0)).1,
        by omega,
        (AlgBuilder.emitNeg_spec (hs.mono h1.1) w1 (RingHom.id R) (fun _ => 0)).2.2.1,
        fun ι x₁ x₂ heq => by
          rw [(AlgBuilder.emitNeg_spec (hs.mono h1.1) w1 ι x₁).2.2.2.1,
            (AlgBuilder.emitNeg_spec (hs.mono h1.1) w1 ι x₂).2.2.2.1, h1.2.2.2.1 ι x₁ x₂ heq],
        fun ι xyz => by
          rw [(AlgBuilder.emitNeg_spec (hs.mono h1.1) w1 ι xyz).2.2.2.1, h1.2.2.2.2 ι xyz]; rfl⟩

private structure AlgToIPSState {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (prev : List (AlgFormula R n × AlgFormula R n)) where
  b : IPSBld R (cnfToPolySystem R cnf)
  hs : b.Seeded
  hlen : 3 + n ≤ b.gates.length
  hbase : hasBaseXWires b
  wires : List Nat
  wlen : wires.length = prev.length
  wspec : ∀ (k : Nat) (hk : k < prev.length),
    let w := wires[k]'(wlen.symm ▸ hk)
    w < b.gates.length ∧ LinearInYZ b w ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      b.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) w =
        prev[k].1.evalHom ι x - prev[k].2.evalHom ι x

private def emitAlgStepData {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (prev : List (AlgFormula R n × AlgFormula R n))
    (b : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n)) (wires : List Nat)
    (l : AlgEqLine R n) : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n) × List Nat × Nat :=
  let out : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n) × Nat :=
    match l.rule with
    | .ringAx _ => (b, 0)
    | .refl _ => (b, 0)
    | .symm i => b.emitNeg (wires.getD i 0)
    | .trans i j => b.emitAdd (wires.getD i 0) (wires.getD j 0)
    | .congrAdd i j => b.emitAdd (wires.getD i 0) (wires.getD j 0)
    | .congrMul i j =>
        let f1 := (prev.getD i (.const 0, .const 0)).1
        let g2 := (prev.getD j (.const 0, .const 0)).2
        let s1 := emitAlgFormula b f1
        let s2 := emitAlgFormula s1.1 g2
        let s3 := s2.1.emitMul s1.2 (wires.getD j 0)
        let s4 := s3.1.emitMul s2.2 (wires.getD i 0)
        s4.1.emitAdd s3.2 s4.2
    | .congrNeg i => b.emitNeg (wires.getD i 0)
    | .axiomEq idx =>
        if h : idx < (cnfToPolySystem R cnf).length then
          b.emitVar ⟨n + idx, by omega⟩
        else
          (b, 0)
    | .boolEq v => b.emitVar ⟨n + (cnfToPolySystem R cnf).length + v.val, by omega⟩
    | .idealAdd i j => b.emitAdd (wires.getD i 0) (wires.getD j 0)
    | .idealMul h i =>
        let s1 := emitAlgFormula b h
        s1.1.emitMul s1.2 (wires.getD i 0)
  (out.1, wires ++ [out.2], out.2)

private def emitAlgStepToIPS {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {prev : List (AlgFormula R n × AlgFormula R n)} (st : AlgToIPSState cnf prev)
    (l : AlgEqLine R n) : AlgBuilder R (n + (cnfToPolySystem R cnf).length + n) × Nat :=
  let r := emitAlgStepData cnf prev st.b st.wires l
  (r.1, r.2.2)

private theorem algStepNeg_spec {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {prev : List (AlgFormula R n × AlgFormula R n)} (st : AlgToIPSState cnf prev)
    {i : Nat} (hi : i < prev.length) {lhs rhs : AlgFormula R n}
    (heq : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      -(prev[i].1.evalHom ι x - prev[i].2.evalHom ι x) = lhs.evalHom ι x - rhs.evalHom ι x)
    (hsize : 1 ≤ lhs.size + rhs.size + 1) :
    let res := st.b.emitNeg (st.wires.getD i 0)
    st.b.IsPrefix res.1 ∧ res.1.gates.length ≤ st.b.gates.length + (lhs.size + rhs.size + 1) + 1 ∧
    res.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      res.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) res.2 =
        lhs.evalHom ι x - rhs.evalHom ι x := by
  have hw := st.wspec i hi
  have hget : st.wires.getD i 0 = st.wires[i]'(st.wlen.symm ▸ hi) := by
    simp [List.getD, hi, st.wlen]
  dsimp only; rw [hget]
  let w := st.wires[i]'(st.wlen.symm ▸ hi)
  refine ⟨(AlgBuilder.emitNeg_spec st.hs w (RingHom.id R) (fun _ => 0)).1,
    by rw [(AlgBuilder.emitNeg_spec st.hs w (RingHom.id R) (fun _ => 0)).2.1]; omega,
    (AlgBuilder.emitNeg_spec st.hs w (RingHom.id R) (fun _ => 0)).2.2.1,
    linearInYZ_emitNeg st.hs hw.2.1, fun ι x => ?_⟩
  rw [(AlgBuilder.emitNeg_spec st.hs w ι _).2.2.2.1, hw.2.2 ι x, heq ι x]

private theorem algStepAdd_spec {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {prev : List (AlgFormula R n × AlgFormula R n)} (st : AlgToIPSState cnf prev)
    {i j : Nat} (hi : i < prev.length) (hj : j < prev.length) {lhs rhs : AlgFormula R n}
    (heq : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      (prev[i].1.evalHom ι x - prev[i].2.evalHom ι x) +
        (prev[j].1.evalHom ι x - prev[j].2.evalHom ι x) =
      lhs.evalHom ι x - rhs.evalHom ι x)
    (hsize : 1 ≤ lhs.size + rhs.size + 1) :
    let res := st.b.emitAdd (st.wires.getD i 0) (st.wires.getD j 0)
    st.b.IsPrefix res.1 ∧ res.1.gates.length ≤ st.b.gates.length + (lhs.size + rhs.size + 1) + 1 ∧
    res.2 < res.1.gates.length ∧ LinearInYZ res.1 res.2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      res.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) res.2 =
        lhs.evalHom ι x - rhs.evalHom ι x := by
  have hwi := st.wspec i hi; have hwj := st.wspec j hj
  have hgi : st.wires.getD i 0 = st.wires[i]'(st.wlen.symm ▸ hi) := by
    simp [List.getD, hi, st.wlen]
  have hgj : st.wires.getD j 0 = st.wires[j]'(st.wlen.symm ▸ hj) := by
    simp [List.getD, hj, st.wlen]
  dsimp only; rw [hgi, hgj]
  let wi := st.wires[i]'(st.wlen.symm ▸ hi); let wj := st.wires[j]'(st.wlen.symm ▸ hj)
  refine ⟨(st.b.emitAdd_spec wi wj (RingHom.id R) (fun _ => 0)).1,
    by rw [(st.b.emitAdd_spec wi wj (RingHom.id R) (fun _ => 0)).2.1]; omega,
    (st.b.emitAdd_spec wi wj (RingHom.id R) (fun _ => 0)).2.2.1,
    linearInYZ_emitAdd hwi.2.1 hwj.2.1, fun ι x => ?_⟩
  rw [(st.b.emitAdd_spec wi wj ι _).2.2.2.1, hwi.2.2 ι x, hwj.2.2 ι x, heq ι x]

private theorem algStepToIPS_spec {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {prev : List (AlgFormula R n × AlgFormula R n)} (st : AlgToIPSState cnf prev)
    (l : AlgEqLine R n) (hl : l.Valid (cnfToAlgAxioms R cnf) prev) :
    let res := emitAlgStepToIPS st l
    st.b.IsPrefix res.1 ∧
    res.1.gates.length ≤ st.b.gates.length + l.size + 1 ∧
    res.2 < res.1.gates.length ∧
    LinearInYZ res.1 res.2 ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      res.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) res.2 =
        l.lhs.evalHom ι x - l.rhs.evalHom ι x := by
  cases hrl : l.rule with
  | ringAx ax =>
      rw [AlgEqLine.Valid, hrl] at hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData]; rw [hrl]; dsimp only
      refine ⟨AlgBuilder.IsPrefix.refl _, by omega, by have := st.hlen; omega,
        linearInYZ_zero st.hs, fun ι x => ?_⟩
      rw [(st.hs.base_wires ι _).2.1, hl.1, hl.2, ax.evalHom_eq ι x, sub_self]
  | refl f =>
      rw [AlgEqLine.Valid, hrl] at hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData]; rw [hrl]; dsimp only
      refine ⟨AlgBuilder.IsPrefix.refl _, by omega, by have := st.hlen; omega,
        linearInYZ_zero st.hs, fun ι x => ?_⟩
      rw [(st.hs.base_wires ι _).2.1, hl.1, hl.2, sub_self]
  | symm i =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hi, hl1, hr1⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData, AlgEqLine.size]; rw [hrl]; dsimp only
      exact algStepNeg_spec st hi (fun ι x => by rw [hl1, hr1]; ring) (by omega)
  | trans i j =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hi, hj, hmid, hl1, hr2⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData, AlgEqLine.size]; rw [hrl]; dsimp only
      exact algStepAdd_spec st hi hj (fun ι x => by rw [hl1, hr2, hmid]; ring) (by omega)
  | congrAdd i j =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hi, hj, hl1, hr2⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData, AlgEqLine.size]; rw [hrl]; dsimp only
      exact algStepAdd_spec st hi hj (fun ι x => by
        rw [hl1, hr2]; simp only [AlgFormula.evalHom]; ring) (by omega)
  | congrMul i j =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hi, hj, hl1, hr2⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData]; rw [hrl]; dsimp only
      have hwi := st.wspec i hi; have hwj := st.wspec j hj
      have hpi : (prev.getD i (.const 0, .const 0)) = prev[i] := by simp [List.getD, hi]
      have hpj : (prev.getD j (.const 0, .const 0)) = prev[j] := by simp [List.getD, hj]
      have hgi : st.wires.getD i 0 = st.wires[i]'(st.wlen.symm ▸ hi) := by
        simp [List.getD, hi, st.wlen]
      have hgj : st.wires.getD j 0 = st.wires[j]'(st.wlen.symm ▸ hj) := by
        simp [List.getD, hj, st.wlen]
      rw [hpi, hpj, hgi, hgj]
      let wi := st.wires[i]'(st.wlen.symm ▸ hi)
      let wj := st.wires[j]'(st.wlen.symm ▸ hj)
      let f1 := prev[i].1
      let g2 := prev[j].2
      let s1 := emitAlgFormula st.b f1
      let s2 := emitAlgFormula s1.1 g2
      let s3 := s2.1.emitMul s1.2 wj
      let s4 := s3.1.emitMul s2.2 wi
      let s5 := s4.1.emitAdd s3.2 s4.2
      have hf1 := emitAlgFormula_spec f1 st.hs st.hlen st.hbase
      have hg2 := emitAlgFormula_spec g2 (st.hs.mono hf1.1) (le_trans st.hlen hf1.1.length_le)
        (hasBaseXWires_mono hf1.1 st.hlen st.hbase)
      have hm10 := s2.1.emitMul_spec s1.2 wj (RingHom.id R) (fun _ => 0)
      have hm20 := s3.1.emitMul_spec s2.2 wi (RingHom.id R) (fun _ => 0)
      have ha0 := s4.1.emitAdd_spec s3.2 s4.2 (RingHom.id R) (fun _ => 0)
      have p12 : st.b.IsPrefix s2.1 := hf1.1.trans hg2.1
      have p23 : s2.1.IsPrefix s3.1 := hm10.1
      have p34 : s3.1.IsPrefix s4.1 := hm20.1
      have p45 : s4.1.IsPrefix s5.1 := ha0.1
      have hs_lin3 : LinearInYZ s3.1 s3.2 :=
        linearInYZ_emitMul_pure_left (pureInX_mono hg2.1 hf1.2.2.1 hf1.2.2.2.1)
          (linearInYZ_mono p12 hwj.1 hwj.2.1)
      have hs_lin4 : LinearInYZ s4.1 s4.2 :=
        linearInYZ_emitMul_pure_left (pureInX_mono p23 hg2.2.2.1 hg2.2.2.2.1)
          (linearInYZ_mono (p12.trans p23) hwi.1 hwi.2.1)
      refine ⟨p12.trans (p23.trans (p34.trans p45)), ?_, ha0.2.2.1,
        linearInYZ_emitAdd (linearInYZ_mono p34 hm10.2.2.1 hs_lin3) hs_lin4, fun {S} _ ι x => ?_⟩
      · have l3 := hm10.2.1
        have l4 := hm20.2.1
        have l5 := ha0.2.1
        have hsz : l.size = prev[i].1.size + prev[j].1.size + 1 +
            (prev[i].2.size + prev[j].2.size + 1) + 1 := by
          simp only [AlgEqLine.size, hl1, hr2, AlgFormula.size]
        have h1pos : 1 ≤ prev[j].1.size := AlgFormula.size_pos _
        have h2pos : 1 ≤ prev[i].2.size := AlgFormula.size_pos _
        change s5.1.gates.length ≤ st.b.gates.length + l.size + 1
        dsimp only [f1, g2, s1, s2, s3, s4, s5] at hf1 hg2 l3 l4 l5 ⊢
        omega
      · let xyz : Fin (n + (cnfToPolySystem R cnf).length + n) → S :=
          fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
        change s5.1.evalWire ι xyz s5.2 = _
        rw [(s4.1.emitAdd_spec s3.2 s4.2 ι xyz).2.2.2.1,
          p34.evalWire_eq (s2.1.emitMul_spec s1.2 wj ι xyz).2.2.1,
          (s2.1.emitMul_spec s1.2 wj ι xyz).2.2.2.1,
          (s3.1.emitMul_spec s2.2 wi ι xyz).2.2.2.1,
          hg2.1.evalWire_eq hf1.2.2.1, hf1.2.2.2.2 ι xyz,
          p23.evalWire_eq hg2.2.2.1, hg2.2.2.2.2 ι xyz,
          p12.evalWire_eq hwj.1, (p12.trans p23).evalWire_eq hwi.1, hwj.2.2 ι x, hwi.2.2 ι x,
          hl1, hr2]
        have hbase_xyz : (fun u : Fin n => xyz ⟨u.val, by omega⟩) = x := by
          funext u; dsimp only [xyz, ipsAxiomSub]
          simp only [u.isLt, ↓reduceDIte, Fin.eta, AlgCircuit.evalHom_var]
        rw [hbase_xyz]
        simp only [AlgFormula.evalHom]
        ring
  | congrNeg i =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hi, hl1, hr1⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData, AlgEqLine.size]; rw [hrl]; dsimp only
      exact algStepNeg_spec st hi (fun ι x => by
        rw [hl1, hr1]; simp only [AlgFormula.evalHom]; ring) (by omega)
  | axiomEq idx =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hidx, hl1, hr1⟩ := hl
      have hidx' : idx < (cnfToPolySystem R cnf).length := by
        simpa [cnfToPolySystem, cnfToAlgAxioms] using hidx
      dsimp only [emitAlgStepToIPS, emitAlgStepData]; rw [hrl]; dsimp only
      simp only [hidx', ↓reduceDIte]
      have hv0 := st.b.emitVar_spec ⟨n + idx, by omega⟩ (RingHom.id R) (fun _ => 0)
      refine ⟨hv0.1,
        by rw [hv0.2.1]; omega,
        hv0.2.2.1,
        linearInYZ_emitVarY st.b ⟨idx, hidx'⟩, fun ι x => ?_⟩
      rw [(st.b.emitVar_spec ⟨n + idx, by omega⟩ ι _).2.2.2.1, hl1, hr1]
      dsimp only [ipsAxiomSub]
      have h1 : ¬ (n + idx < n) := by omega
      have h2 : n + idx < n + (cnfToPolySystem R cnf).length := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
      simp only [cnfToPolySystem, cnfToAlgAxioms, List.getElem_map, AlgFormula.evalHom, map_zero, sub_zero]
      exact (clauseToAlgFormula_evalHom_eq ι (cnf[idx]'(by simpa [cnfToAlgAxioms] using hidx)) x).symm
  | boolEq v =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hl1, hr1⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData]; rw [hrl]; dsimp only
      have hv0 := st.b.emitVar_spec ⟨n + (cnfToPolySystem R cnf).length + v.val, by omega⟩ (RingHom.id R) (fun _ => 0)
      refine ⟨hv0.1,
        by rw [hv0.2.1]; omega,
        hv0.2.2.1,
        linearInYZ_emitVarZ st.b v, fun ι x => ?_⟩
      rw [(st.b.emitVar_spec ⟨n + (cnfToPolySystem R cnf).length + v.val, by omega⟩ ι _).2.2.2.1, hl1, hr1]
      dsimp only [ipsAxiomSub]
      have h1 : ¬ (n + (cnfToPolySystem R cnf).length + v.val < n) := by omega
      have h2 : ¬ (n + (cnfToPolySystem R cnf).length + v.val < n + (cnfToPolySystem R cnf).length) := by omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, evalHom_boolAxiomCircuit,
        AlgFormula.evalHom]
      ring
  | idealAdd i j =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hi, hj, hri, hrj, hl1, hr1⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData, AlgEqLine.size]; rw [hrl]; dsimp only
      exact algStepAdd_spec st hi hj (fun ι x => by
        rw [hri, hrj, hl1, hr1]; simp only [AlgFormula.evalHom, map_zero, sub_zero]) (by omega)
  | idealMul h i =>
      rw [AlgEqLine.Valid, hrl] at hl
      obtain ⟨hi, hri, hl1, hr1⟩ := hl
      dsimp only [emitAlgStepToIPS, emitAlgStepData]; rw [hrl]; dsimp only
      have hwi := st.wspec i hi
      have hgi : st.wires.getD i 0 = st.wires[i]'(st.wlen.symm ▸ hi) := by
        simp [List.getD, hi, st.wlen]
      rw [hgi]
      let wi := st.wires[i]'(st.wlen.symm ▸ hi)
      let s1 := emitAlgFormula st.b h
      let s2 := s1.1.emitMul s1.2 wi
      have hh := emitAlgFormula_spec h st.hs st.hlen st.hbase
      have hm0 := s1.1.emitMul_spec s1.2 wi (RingHom.id R) (fun _ => 0)
      refine ⟨hh.1.trans hm0.1, ?_, hm0.2.2.1,
        linearInYZ_emitMul_pure_left hh.2.2.2.1 (linearInYZ_mono hh.1 hwi.1 hwi.2.1), fun {S} _ ι x => ?_⟩
      · have l2 := hm0.2.1
        have hsz : l.size = h.size + prev[i].1.size + 1 + 1 + 1 := by
          simp only [AlgEqLine.size, hl1, hr1, AlgFormula.size]
        change s2.1.gates.length ≤ st.b.gates.length + l.size + 1
        dsimp only [s1, s2] at hh l2 ⊢
        omega
      · let xyz : Fin (n + (cnfToPolySystem R cnf).length + n) → S :=
          fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x
        change s2.1.evalWire ι xyz s2.2 = _
        rw [(s1.1.emitMul_spec s1.2 wi ι xyz).2.2.2.1, hh.2.2.2.2 ι xyz, hh.1.evalWire_eq hwi.1,
          hwi.2.2 ι x, hri, hl1, hr1]
        have hbase_xyz : (fun u : Fin n => xyz ⟨u.val, by omega⟩) = x := by
          funext u; dsimp only [xyz, ipsAxiomSub]
          simp only [u.isLt, ↓reduceDIte, Fin.eta, AlgCircuit.evalHom_var]
        rw [hbase_xyz]
        simp only [AlgFormula.evalHom, map_zero, sub_zero]

private def stepAlgToIPSState {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {prev : List (AlgFormula R n × AlgFormula R n)} (st : AlgToIPSState cnf prev)
    (l : AlgEqLine R n) (hl : l.Valid (cnfToAlgAxioms R cnf) prev) :
    { st' : AlgToIPSState cnf (prev ++ [(l.lhs, l.rhs)]) //
      st'.b.gates.length ≤ st.b.gates.length + l.size + 1 } :=
  let res := emitAlgStepToIPS st l
  have hsp := algStepToIPS_spec st l hl
  ⟨{ b := res.1
     hs := st.hs.mono hsp.1
     hlen := le_trans st.hlen hsp.1.length_le
     hbase := hasBaseXWires_mono hsp.1 st.hlen st.hbase
     wires := st.wires ++ [res.2]
     wlen := by simp [st.wlen]
     wspec := fun k hk => by
       simp only [List.length_append, List.length_singleton] at hk
       let wL := st.wires ++ [res.2]; let pL := prev ++ [(l.lhs, l.rhs)]
       by_cases hk' : k < prev.length
       · have hwk := st.wspec k hk'
         have heqw : wL[k]'(by simp [wL, st.wlen]; omega) =
             st.wires[k]'(st.wlen.symm ▸ hk') := List.getElem_append_left (by rw [st.wlen]; exact hk')
         have heqp : pL[k]'(by simp [pL]; omega) = prev[k]'hk' := List.getElem_append_left hk'
         refine ⟨lt_of_lt_of_le (by rw [heqw]; exact hwk.1) hsp.1.length_le,
           by rw [heqw]; exact linearInYZ_mono hsp.1 hwk.1 hwk.2.1, fun ι x => ?_⟩
         change res.1.evalWire ι _ (wL[k]'(by simp [wL, st.wlen]; omega)) =
           (pL[k]'(by simp [pL]; omega)).1.evalHom ι x - (pL[k]'(by simp [pL]; omega)).2.evalHom ι x
         rw [heqw, heqp, hsp.1.evalWire_eq hwk.1, hwk.2.2 ι x]
       · have hkeq : k = prev.length := by omega
         subst hkeq
         have heqw : wL[prev.length]'(by simp [wL, st.wlen]) = res.2 := by simp [wL, st.wlen]
         have heqp : pL[prev.length]'(by simp [pL]) = (l.lhs, l.rhs) := by simp [pL]
         refine ⟨?_, ?_, fun ι x => ?_⟩
         · change wL[prev.length]'(by simp [wL, st.wlen]) < res.1.gates.length
           rw [heqw]; exact hsp.2.2.1
         · change LinearInYZ res.1 (wL[prev.length]'(by simp [wL, st.wlen]))
           rw [heqw]; exact hsp.2.2.2.1
         · change res.1.evalWire ι _ (wL[prev.length]'(by simp [wL, st.wlen])) =
             (pL[prev.length]'(by simp [pL])).1.evalHom ι x -
               (pL[prev.length]'(by simp [pL])).2.evalHom ι x
           rw [heqw, heqp]; exact hsp.2.2.2.2 ι x },
   hsp.2.1⟩

private def emitAlgLinesData {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (b : IPSBld R (cnfToPolySystem R cnf)) (wires : List Nat)
    (prev : List (AlgFormula R n × AlgFormula R n)) :
    List (AlgEqLine R n) → IPSBld R (cnfToPolySystem R cnf) × List Nat
  | [] => (b, wires)
  | l :: ls =>
      let r := emitAlgStepData cnf prev b wires l
      emitAlgLinesData cnf r.1 r.2.1 (prev ++ [(l.lhs, l.rhs)]) ls

private theorem emitAlgLinesData_spec {R : Type} [CommRing R] {n : Nat} (cnf : CNF n) :
    ∀ {prev : List (AlgFormula R n × AlgFormula R n)} (st : AlgToIPSState cnf prev)
      (ls : List (AlgEqLine R n)), AlgFregeValid (cnfToAlgAxioms R cnf) prev ls →
      let out := emitAlgLinesData cnf st.b st.wires prev ls
      let lp := prev ++ ls.map fun l => (l.lhs, l.rhs)
      out.1.Seeded ∧ 3 + n ≤ out.1.gates.length ∧ hasBaseXWires out.1 ∧
      out.2.length = lp.length ∧
      (∀ (k : Nat) (hk : k < lp.length),
        let w := out.2.getD k 0
        w < out.1.gates.length ∧ LinearInYZ out.1 w ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
          out.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) w =
            lp[k].1.evalHom ι x - lp[k].2.evalHom ι x) ∧
      out.1.gates.length ≤ st.b.gates.length + (ls.map AlgEqLine.size).sum + ls.length
  | prev, st, [], _ => by
      refine ⟨st.hs, st.hlen, st.hbase, by simp [emitAlgLinesData, st.wlen], fun k hk => ?_, by simp [emitAlgLinesData]⟩
      have hk' : k < prev.length := by simpa using hk
      have hwg : st.wires.getD k 0 = st.wires[k]'(st.wlen.symm ▸ hk') := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [st.wlen]; exact hk'), Option.getD_some]
      have hw := st.wspec k hk'
      dsimp only [emitAlgLinesData]
      rw [hwg]
      simpa only [List.map_nil, List.append_nil] using hw
  | prev, st, l :: ls, ⟨hl, hrest⟩ => by
      let step1 := stepAlgToIPSState st l hl
      have ih := emitAlgLinesData_spec cnf step1.1 ls hrest
      have hlen1 := step1.2
      have heqOut : emitAlgLinesData cnf st.b st.wires prev (l :: ls) =
          emitAlgLinesData cnf step1.1.b step1.1.wires (prev ++ [(l.lhs, l.rhs)]) ls := rfl
      have heqL : (prev ++ [(l.lhs, l.rhs)]) ++ ls.map (fun l => (l.lhs, l.rhs)) =
          prev ++ (l :: ls).map (fun l => (l.lhs, l.rhs)) := by simp [List.append_assoc]
      rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨?_, ?_, fun {S} _ ι xyz u => ?_, ?_, fun k hk => ?_, ?_⟩
      · simpa only [heqOut] using h1
      · simpa only [heqOut] using h2
      · simpa only [heqOut] using h3 ι xyz u
      · simpa only [heqOut, ← heqL] using h4
      · have hk' : k < ((prev ++ [(l.lhs, l.rhs)]) ++ ls.map (fun l => (l.lhs, l.rhs))).length := by
          rw [heqL]; exact hk
        have hwk := h5 k hk'
        refine ⟨by simpa only [heqOut] using hwk.1,
          fun {S} _ ι xyz => by simpa only [heqOut] using hwk.2.1 ι xyz,
          fun {S} _ ι x => ?_⟩
        simpa only [heqOut, heqL] using hwk.2.2 ι x
      · simp only [heqOut, List.map_cons, List.sum_cons, List.length_cons] at h6 ⊢; omega

/-- Compile any `AlgFregeProof R (cnfToAlgAxioms R cnf)` into both an `IPSProof` and a
`LinearIPSProof` over `cnfToPolySystem R cnf` with polynomial size bounds. -/
def algFregeToIPSAndLinearIPS {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgFregeProof R (cnfToAlgAxioms R cnf)) :
    { p : IPSProof R (cnfToPolySystem R cnf) × LinearIPSProof R (cnfToPolySystem R cnf) //
      p.1.size ≤ 2 * π.size + n + 4 ∧
      p.2.size ≤ (cnf.length + n) * (4 * n + cnf.length + 2 * π.size + 7) + 1 } := by
  let m := (cnfToPolySystem R cnf).length
  let b0 := initIPSBuilder R n m
  have hinit := initIPSBuilder_spec R n m
  let st0 : AlgToIPSState cnf [] :=
    { b := b0, hs := hinit.1, hlen := by have := hinit.2.1; dsimp only [b0]; omega,
      hbase := fun ι xyz u => hinit.2.2.2 ι xyz u, wires := [], wlen := rfl, wspec := fun _ hk => nomatch hk }
  let comp := emitAlgLinesData cnf st0.b st0.wires [] π.lines
  have hcomp := emitAlgLinesData_spec cnf st0 π.lines π.valid
  dsimp only at hcomp
  let lp := π.lines.map fun l => (l.lhs, l.rhs)
  let lpFull := ([] : List (AlgFormula R n × AlgFormula R n)) ++ lp
  have hlast_lt : π.lines.length - 1 < lpFull.length := by
    simp [lpFull, lp, Nat.sub_lt (List.length_pos_iff_ne_nil.mpr π.nonempty) zero_lt_one]
  have hw := hcomp.2.2.2.2.1 (π.lines.length - 1) hlast_lt
  let wOut := comp.2.getD (π.lines.length - 1) 0
  have hlast_eq : lpFull[π.lines.length - 1]'hlast_lt =
      ((π.lines.getLast π.nonempty).lhs, (π.lines.getLast π.nonempty).rhs) := by
    have hlt : π.lines.length - 1 < lp.length := by simpa [lpFull] using hlast_lt
    simp only [lpFull, List.nil_append, lp, List.getLast_eq_getElem, List.getElem_map]
  have hone : ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      comp.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) wOut = 1 := by
    intro S _ ι x
    have hwe' := hw.2.2 ι x
    change comp.1.evalWire ι (fun idx => (ipsAxiomSub R (cnfToPolySystem R cnf) idx).evalHom ι x) wOut =
        (lpFull[π.lines.length - 1]'hlast_lt).1.evalHom ι x -
          (lpFull[π.lines.length - 1]'hlast_lt).2.evalHom ι x at hwe'
    rw [hwe', congrArg Prod.fst hlast_eq, congrArg Prod.snd hlast_eq,
      π.derives_one_eq_zero.1, π.derives_one_eq_zero.2]
    simp [AlgFormula.evalHom]
  let pair := extractIPSAndLinearIPS (cnfToPolySystem R cnf) comp.1 wOut hw.2.1 hone
  have hsb := extractIPSAndLinearIPS_size_bounds (cnfToPolySystem R cnf) comp.1 wOut hw.2.1 hone
  have hgates : comp.1.gates.length ≤ 2 * π.size + n + 3 := by
    have hc := hcomp.2.2.2.2.2
    have hlen_le : π.lines.length ≤ (π.lines.map AlgEqLine.size).sum := by
      have aux : ∀ xs : List (AlgEqLine R n), xs.length ≤ (xs.map AlgEqLine.size).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, AlgEqLine.size]
            have : 1 ≤ x.lhs.size := AlgFormula.size_pos _; omega
      exact aux π.lines
    have hinit_len : b0.gates.length = 3 + n := hinit.2.1
    change comp.1.gates.length ≤ st0.b.gates.length + (π.lines.map AlgEqLine.size).sum + π.lines.length at hc
    dsimp only [st0, AlgFregeProof.size] at *
    omega
  refine ⟨pair, ?_, ?_⟩
  · rw [hsb.1]; omega
  · have hlin := hsb.2
    simp only [cnfToPolySystem, List.length_map] at hlin
    have hbd : comp.1.gates.length + 3 * n + cnf.length + 4 ≤
        4 * n + cnf.length + 2 * π.size + 7 := by omega
    exact le_trans hlin (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbd) 1)

/-- **`AlgFrege` `p`-Simulates in `IPS` and `LinearIPS` (`algFrege_p_simulates_in_ips`):**
Over every nontrivial commutative ring `R`, both `ipsCNFSystem R` and `linearIPSCNFSystem R`
`p`-simulate `algFregeCNFSystem R`. -/
theorem algFrege_p_simulates_in_ips (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (ipsCNFSystem R) (algFregeCNFSystem R) ∧
    PSimulates (linearIPSCNFSystem R) (algFregeCNFSystem R) := by
  constructor
  · refine ⟨4, 1, fun {n cnf} π => ?_⟩
    obtain ⟨pair, hs1, _⟩ := algFregeToIPSAndLinearIPS π
    refine ⟨pair.1, ?_⟩
    have hpi1 : 1 ≤ π.size := by dsimp only [AlgFregeProof.size]; omega
    dsimp only [ipsCNFSystem, algFregeCNFSystem] at *
    rw [pow_one]
    omega
  · refine ⟨21, 2, fun {n cnf} π => ?_⟩
    obtain ⟨pair, _, hs2⟩ := algFregeToIPSAndLinearIPS π
    refine ⟨pair.2, ?_⟩
    have hpi1 : 1 ≤ π.size := by dsimp only [AlgFregeProof.size]; omega
    have hc_le : cnf.length ≤ cnfSize cnf := by
      let rec go : ∀ cs : CNF n, cs.length ≤ cnfSize cs
        | [] => by simp [cnfSize]
        | c :: cs => by have := go cs; unfold cnfSize; simp only [List.length_cons]; omega
      exact go cnf
    dsimp only [linearIPSCNFSystem, algFregeCNFSystem] at *
    let Z := π.size + cnfSize cnf + n + 2
    have h1 : cnf.length + n ≤ 2 * Z := by dsimp only [Z]; omega
    have h2 : 4 * n + cnf.length + 2 * π.size + 7 ≤ 10 * Z := by dsimp only [Z]; omega
    have hmul : (cnf.length + n) * (4 * n + cnf.length + 2 * π.size + 7) ≤ 20 * (Z * Z) := by
      calc (cnf.length + n) * (4 * n + cnf.length + 2 * π.size + 7)
          ≤ (2 * Z) * (10 * Z) := Nat.mul_le_mul h1 h2
        _ = 20 * (Z * Z) := by ring
    have hZ_sq : 1 ≤ Z * Z := by dsimp only [Z]; nlinarith
    have hsq : Z ^ 2 = Z * Z := by ring
    calc pair.2.size ≤ (cnf.length + n) * (4 * n + cnf.length + 2 * π.size + 7) + 1 := hs2
      _ ≤ 20 * (Z * Z) + 1 := Nat.add_le_add_right hmul 1
      _ ≤ 21 * Z ^ 2 := by rw [← hsq]; nlinarith

/-! ## Section 5: `p`-Simulation of `PCR` and `PC` in `AlgFrege` -/

section PCRAndPCSimulation

open Classical

private theorem perm_cons_eraseIdx {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length), (xs[k]'hk :: xs.eraseIdx k).Perm xs
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Perm.refl _
  | x :: xs, k + 1, hk =>
      have hk' : k < xs.length := by simpa using hk
      (List.Perm.swap x (xs[k]'hk') (xs.eraseIdx k)).trans ((perm_cons_eraseIdx xs k hk').cons x)

private theorem perm_cube_step (S d L : Nat) (hS : 2 ≤ S) (hd : 2 ≤ d) :
    60 * S * (L + 2) * (L + 2) + 56 * (S + d) * (L + 3) + 40 ≤
      60 * (S + d) * (L + 3) * (L + 3) := by
  have hexp : 60 * (S + d) * (L + 3) * (L + 3) =
      60 * S * (L + 2) * (L + 2) + 120 * (S * L) + 300 * S +
        60 * (d * (L * L)) + 360 * (d * L) + 540 * d := by ring
  have h56 : 56 * (S + d) * (L + 3) = 56 * (S * L) + 168 * S + 56 * (d * L) + 168 * d := by ring
  omega

private theorem afPermStepBd (S_xs x_sz L : Nat) (hx : 1 ≤ x_sz) :
    40 * (x_sz + S_xs + (L + 1) + 2) * (L + 1 + 2) + 10 +
      (x_sz + (S_xs + L + 1) + 1) + (x_sz + S_xs + (L + 1) + 1) + 1 +
      (2 * x_sz + 1 + (60 * (S_xs + L + 2) * (L + 2) * (L + 2) + 10) +
        x_sz + (S_xs + L + 1) + x_sz + (S_xs + L + 1) + 3 +
        (x_sz + (S_xs + L + 1) + 1) + (x_sz + S_xs + (L + 1) + 1) + 1) ≤
    60 * (x_sz + S_xs + (L + 1) + 2) * (L + 1 + 2) * (L + 1 + 2) + 10 := by
  have h1 : x_sz + S_xs + (L + 1) + 2 ≤ (x_sz + S_xs + (L + 1) + 2) * (L + 3) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hstep := perm_cube_step (S_xs + L + 2) (x_sz + 1) L (by omega) (by omega)
  have hS : S_xs + L + 2 + (x_sz + 1) = x_sz + S_xs + (L + 1) + 2 := by omega
  have hr2 : L + 1 + 2 = L + 3 := by omega
  rw [hS] at hstep; rw [hr2]
  have h10 : 10 * (x_sz + S_xs + (L + 1) + 2) ≤ 10 * ((x_sz + S_xs + (L + 1) + 2) * (L + 3)) :=
    Nat.mul_le_mul_left 10 h1
  have ha1 : 40 * (x_sz + S_xs + (L + 1) + 2) * (L + 3) =
      40 * ((x_sz + S_xs + (L + 1) + 2) * (L + 3)) := Nat.mul_assoc _ _ _
  have ha2 : 56 * (x_sz + S_xs + (L + 1) + 2) * (L + 3) =
      56 * ((x_sz + S_xs + (L + 1) + 2) * (L + 3)) := Nat.mul_assoc _ _ _
  rw [ha1]; rw [ha2] at hstep
  have hlin : 10 + (x_sz + (S_xs + L + 1) + 1) + (x_sz + S_xs + (L + 1) + 1) + 1 +
      (2 * x_sz + 1 + 10 + x_sz + (S_xs + L + 1) + x_sz + (S_xs + L + 1) + 3 +
        (x_sz + (S_xs + L + 1) + 1) + (x_sz + S_xs + (L + 1) + 1) + 1) ≤
      10 * (x_sz + S_xs + (L + 1) + 2) + 40 := by omega
  omega

private theorem afPerm_weaken_bd {R : Type} [CommRing R] {n : Nat}
    (x : AlgFormula R n) (xs' ys : List (AlgFormula R n)) (idx : Nat)
    (hp : (x :: xs').Perm ys) (hp_rest : xs'.Perm (ys.eraseIdx idx))
    (f_xs' f_ys f_er f_x_xs' f_x_er : Nat)
    (hsx : f_xs' = (xs'.map AlgFormula.size).sum + xs'.length + 1)
    (hsy : f_ys = (ys.map AlgFormula.size).sum + ys.length + 1)
    (hse : f_er = ((ys.eraseIdx idx).map AlgFormula.size).sum + (ys.eraseIdx idx).length + 1)
    (hxs : f_x_xs' = x.size + f_xs' + 1) (hxer : f_x_er = x.size + f_er + 1) :
    40 * ((ys.map AlgFormula.size).sum + ys.length + 2) * (ys.length + 2) + 10 + f_x_er + f_ys + 1 +
      (2 * x.size + 1 +
        (60 * ((xs'.map AlgFormula.size).sum + xs'.length + 2) * (xs'.length + 2) * (xs'.length + 2) + 10) +
        x.size + f_xs' + x.size + f_er + 3 + f_x_xs' + f_ys + 1) ≤
    60 * (((x :: xs').map AlgFormula.size).sum + (x :: xs').length + 2) *
      ((x :: xs').length + 2) * ((x :: xs').length + 2) + 10 := by
  have hxs_s : (xs'.map AlgFormula.size).sum = ((ys.eraseIdx idx).map AlgFormula.size).sum :=
    (hp_rest.map AlgFormula.size).sum_eq
  have hxs_l : xs'.length = (ys.eraseIdx idx).length := hp_rest.length_eq
  have hys_s : (ys.map AlgFormula.size).sum = x.size + (xs'.map AlgFormula.size).sum := by
    rw [← (hp.map AlgFormula.size).sum_eq, List.map_cons, List.sum_cons]
  have hys_l : ys.length = xs'.length + 1 := hp.length_eq.symm
  have hbd := afPermStepBd (xs'.map AlgFormula.size).sum x.size xs'.length (AlgFormula.size_pos x)
  rw [hxs, hxer, hsx, hsy, hse, hys_l, hys_s, ← hxs_s, ← hxs_l, List.map_cons, List.sum_cons, List.length_cons]
  simp only [Nat.add_assoc] at hbd ⊢; exact hbd

private noncomputable def afProdListPermAux {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} :
    ∀ (k : Nat) (b : AlgFregeBuilder R axioms) {xs ys : List (AlgFormula R n)},
      xs.length = k → xs.Perm ys →
      AFRes b (AlgFormula.prodList R xs) (AlgFormula.prodList R ys)
        (60 * ((xs.map AlgFormula.size).sum + xs.length + 2) * (xs.length + 2) * (xs.length + 2) + 10)
  | 0, b, xs, ys, hlen, hp => by
      have hnil : xs = [] := List.length_eq_zero_iff.mp hlen
      subst hnil; obtain rfl := hp.symm.eq_nil
      exact (afRefl b (.const 1)).weaken (by simp [AlgFormula.size])
  | k + 1, b, xs, ys, hlen, hp => by
      match xs with
      | [] => exact absurd hlen (by simp)
      | x :: xs' =>
          classical
          let idx := ys.idxOf x
          have hk : idx < ys.length := List.idxOf_lt_length_of_mem (hp.mem_iff.mp List.mem_cons_self)
          have hxk : ys[idx]'hk = x := List.getElem_idxOf hk
          have hp_rest : xs'.Perm (ys.eraseIdx idx) := (List.perm_cons x).mp
            (hp.trans (by rw [← hxk]; exact (perm_cons_eraseIdx ys idx hk).symm))
          have hlen' : xs'.length = k := by simpa using hlen
          have rExt := afSymmM (afProdListExtract b ys idx hk)
          have rRes := rExt.chain fun b1 _ _ hExt =>
            let rSub := afCongrMulP (afRefl b1 x) (fun b2 _ => afProdListPermAux k b2 hlen' hp_rest)
            rSub.thenTransP fun b2 hp2 => by simp only [hxk] at hExt; exact afUseEq b2 (hExt.mono hp2)
          have hbd := afPerm_weaken_bd x xs' ys idx hp hp_rest
            (AlgFormula.prodList R xs').size (AlgFormula.prodList R ys).size
            (AlgFormula.prodList R (ys.eraseIdx idx)).size
            (x.mul (AlgFormula.prodList R xs')).size (x.mul (AlgFormula.prodList R (ys.eraseIdx idx))).size
            (AlgFormula.size_prodList xs') (AlgFormula.size_prodList ys)
            (AlgFormula.size_prodList (ys.eraseIdx idx)) rfl rfl
          exact rRes.weaken (by simpa [AlgFormula.prodList, hxk] using hbd)

/-- Derive `prodList xs = prodList ys` whenever `xs.Perm ys`. -/
noncomputable def afProdListPerm {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {xs ys : List (AlgFormula R n)} (hp : xs.Perm ys) :
    AFRes b (AlgFormula.prodList R xs) (AlgFormula.prodList R ys)
      (60 * ((xs.map AlgFormula.size).sum + xs.length + 2) * (xs.length + 2) * (xs.length + 2) + 10) :=
  afProdListPermAux xs.length b rfl hp

private noncomputable def afSumListPermAux {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} :
    ∀ (k : Nat) (b : AlgFregeBuilder R axioms) {xs ys : List (AlgFormula R n)},
      xs.length = k → xs.Perm ys →
      AFRes b (AlgFormula.sumList R xs) (AlgFormula.sumList R ys)
        (60 * ((xs.map AlgFormula.size).sum + xs.length + 2) * (xs.length + 2) * (xs.length + 2) + 10)
  | 0, b, xs, ys, hlen, hp => by
      have hnil : xs = [] := List.length_eq_zero_iff.mp hlen
      subst hnil; obtain rfl := hp.symm.eq_nil
      exact (afRefl b (.const 0)).weaken (by simp [AlgFormula.size])
  | k + 1, b, xs, ys, hlen, hp => by
      match xs with
      | [] => exact absurd hlen (by simp)
      | x :: xs' =>
          classical
          let idx := ys.idxOf x
          have hk : idx < ys.length := List.idxOf_lt_length_of_mem (hp.mem_iff.mp List.mem_cons_self)
          have hxk : ys[idx]'hk = x := List.getElem_idxOf hk
          have hp_rest : xs'.Perm (ys.eraseIdx idx) := (List.perm_cons x).mp
            (hp.trans (by rw [← hxk]; exact (perm_cons_eraseIdx ys idx hk).symm))
          have hlen' : xs'.length = k := by simpa using hlen
          have rExt := afSymmM (afSumListExtract b ys idx hk)
          have rRes := rExt.chain fun b1 _ _ hExt =>
            let rSub := afCongrAddP (afRefl b1 x) (fun b2 _ => afSumListPermAux k b2 hlen' hp_rest)
            rSub.thenTransP fun b2 hp2 => by simp only [hxk] at hExt; exact afUseEq b2 (hExt.mono hp2)
          have hbd := afPerm_weaken_bd x xs' ys idx hp hp_rest
            (AlgFormula.sumList R xs').size (AlgFormula.sumList R ys).size
            (AlgFormula.sumList R (ys.eraseIdx idx)).size
            (x.add (AlgFormula.sumList R xs')).size (x.add (AlgFormula.sumList R (ys.eraseIdx idx))).size
            (AlgFormula.size_sumList xs') (AlgFormula.size_sumList ys)
            (AlgFormula.size_sumList (ys.eraseIdx idx)) rfl rfl
          exact rRes.weaken (by simpa [AlgFormula.sumList, hxk] using hbd)

/-- Derive `sumList xs = sumList ys` whenever `xs.Perm ys`. -/
noncomputable def afSumListPerm {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {xs ys : List (AlgFormula R n)} (hp : xs.Perm ys) :
    AFRes b (AlgFormula.sumList R xs) (AlgFormula.sumList R ys)
      (60 * ((xs.map AlgFormula.size).sum + xs.length + 2) * (xs.length + 2) * (xs.length + 2) + 10) :=
  afSumListPermAux xs.length b rfl hp

/-- Variable-map encoding twin `PCR` variables `Fin (2 * n)` into `AlgFormula R n`. -/
def pcrVarMap (R : Type) [One R] {n : Nat} (idx : Fin (2 * n)) : AlgFormula R n :=
  if pcrPol idx then AlgFormula.var (pcrUnvar idx) else (AlgFormula.var (pcrUnvar idx)).oneSub

private theorem pcrVarMap_size_le (R : Type) [One R] {n : Nat} (idx : Fin (2 * n)) :
    (pcrVarMap R idx).size ≤ 4 := by
  dsimp only [pcrVarMap]; cases pcrPol idx <;> simp [AlgFormula.size]

/-- Algebraic formula representing monomial `μ : Fin M →₀ Nat` under variable map `vmap`. -/
noncomputable def monoFormula (R : Type) [One R] {n M : Nat} (vmap : Fin M → AlgFormula R n)
    (μ : Fin M →₀ Nat) : AlgFormula R n :=
  AlgFormula.prodList R ((algCore_monoVars μ).map vmap)

private theorem monoFormula_size_le {R : Type} [One R] {n M : Nat}
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4) (μ : Fin M →₀ Nat) :
    (monoFormula R vmap μ).size ≤ 5 * (μ.sum fun _ e => e) + 1 := by
  dsimp only [monoFormula]
  rw [AlgFormula.size_prodList, List.length_map, List.map_map, algCore_monoVars_length]
  have hsum : ∀ (xs : List (Fin M)), (xs.map (AlgFormula.size ∘ vmap)).sum ≤ 4 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_def] at ih ⊢
        have := hv a; omega
  have hs := hsum (algCore_monoVars μ); rw [algCore_monoVars_length] at hs; omega

/-- Sparse algebraic-formula sum of `p` evaluated over monomial list `ms`. -/
noncomputable def polyOnList (R : Type) [CommRing R] {n M : Nat} (vmap : Fin M → AlgFormula R n)
    (p : MvPolynomial (Fin M) R) (ms : List (Fin M →₀ Nat)) : AlgFormula R n :=
  AlgFormula.sumList R (ms.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ))

/-- Canonical `AlgFormula` representation of `p : MvPolynomial (Fin M) R`. -/
noncomputable def polyAlg (R : Type) [CommRing R] {n M : Nat} (vmap : Fin M → AlgFormula R n)
    (p : MvPolynomial (Fin M) R) : AlgFormula R n :=
  polyOnList R vmap p p.support.toList

private theorem polyOnList_zero_eq {R : Type} [CommRing R] {n M : Nat}
    (vmap : Fin M → AlgFormula R n) : polyAlg R vmap (0 : MvPolynomial (Fin M) R) = .const 0 := by
  simp [polyAlg, polyOnList, AlgFormula.sumList]

private theorem polyOnList_size_le {R : Type} [CommRing R] {n M : Nat}
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (p : MvPolynomial (Fin M) R) (ms : List (Fin M →₀ Nat)) (D : Nat)
    (hD : ∀ μ ∈ ms, (μ.sum fun _ e => e) ≤ D) :
    (polyOnList R vmap p ms).size ≤ ms.length * (5 * D + 4) + 1 := by
  dsimp only [polyOnList]; rw [AlgFormula.size_sumList, List.length_map, List.map_map]
  have hsum : (ms.map (AlgFormula.size ∘ fun μ => (AlgFormula.const (p.coeff μ)).mul
      (monoFormula R vmap μ))).sum ≤ ms.length * (5 * D + 3) := by
    induction ms with
    | nil => simp
    | cons μ rest ih =>
        have ih' := ih (fun ν hν => hD ν (List.mem_cons_of_mem μ hν))
        have hm := monoFormula_size_le vmap hv μ; have hd := hD μ List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_def, AlgFormula.size] at ih' ⊢
        have hm1 : (rest.length + 1) * (5 * D + 3) = rest.length * (5 * D + 3) + (5 * D + 3) := by ring
        omega
  have hm2 : ms.length * (5 * D + 4) = ms.length * (5 * D + 3) + ms.length := by ring
  omega

private theorem polyOnList_sum_sizes {R : Type} [CommRing R] {n M : Nat}
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (p : MvPolynomial (Fin M) R) (ms : List (Fin M →₀ Nat)) (D : Nat)
    (hD : ∀ μ ∈ ms, (μ.sum fun _ e => e) ≤ D) :
    ((ms.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).map
      AlgFormula.size).sum ≤ ms.length * (5 * D + 3) := by
  have := polyOnList_size_le vmap hv p ms D hD
  dsimp only [polyOnList] at this; rw [AlgFormula.size_sumList, List.length_map] at this
  have hm : ms.length * (5 * D + 4) = ms.length * (5 * D + 3) + ms.length := by ring
  omega

private def polyScale (L D : Nat) : Nat := (L + 2) ^ 3 * (D + 4) ^ 3

private theorem polyScale_mono {L₁ L₂ D₁ D₂ : Nat} (hL : L₁ ≤ L₂) (hD : D₁ ≤ D₂) :
    polyScale L₁ D₁ ≤ polyScale L₂ D₂ :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_left (by omega) 3)

private theorem polyScale_ge_512 (L D : Nat) : 512 ≤ polyScale L D :=
  polyScale_mono (Nat.zero_le L) (Nat.zero_le D)

private theorem polyScale_sq16 (L D : Nat) : 16 * ((L + 2) ^ 2 * (D + 4)) ≤ polyScale L D := by
  have ha : (L + 2) ^ 2 ≤ (L + 2) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hb : 16 * (D + 4) ≤ (D + 4) ^ 3 := by
    calc 16 * (D + 4) ≤ (D + 4) ^ 2 * (D + 4) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 4 ≤ D + 4) 2))
      _ = (D + 4) ^ 3 := by ring
  calc 16 * ((L + 2) ^ 2 * (D + 4)) = (L + 2) ^ 2 * (16 * (D + 4)) := by ring
    _ ≤ (L + 2) ^ 3 * (D + 4) ^ 3 := Nat.mul_le_mul ha hb

private theorem polyScale_lin32 (L D : Nat) : 32 * ((L + 2) * (D + 4)) ≤ polyScale L D := by
  have h1 : 2 * (L + 2) ≤ (L + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (L + 2) ^ 2 ≤ (L + 2) ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 16 * (D + 4) ≤ (D + 4) ^ 3 := by
    calc 16 * (D + 4) ≤ (D + 4) ^ 2 * (D + 4) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 4 ≤ D + 4) 2))
      _ = (D + 4) ^ 3 := by ring
  calc 32 * ((L + 2) * (D + 4)) = (2 * (L + 2)) * (16 * (D + 4)) := by ring
    _ ≤ (L + 2) ^ 3 * (D + 4) ^ 3 := Nat.mul_le_mul (le_trans h1 h2) h3

private theorem polyScale_succ_D (L D : Nat) : polyScale L (D + 1) ≤ 2 * polyScale L D := by
  have hex : 2 * (D + 4) ^ 3 = (D + 5) ^ 3 + (D ^ 3 + 9 * D ^ 2 + 21 * D + 3) := by ring
  have h54 : (D + 5) ^ 3 ≤ 2 * (D + 4) ^ 3 := by rw [hex]; exact Nat.le_add_right _ _
  calc polyScale L (D + 1) = (L + 2) ^ 3 * (D + 5) ^ 3 := rfl
    _ ≤ (L + 2) ^ 3 * (2 * (D + 4) ^ 3) := Nat.mul_le_mul_left _ h54
    _ = 2 * polyScale L D := by unfold polyScale; ring

private theorem list_mul_le_polyScale (L D A B : Nat) (hA : A ≤ 32) (hB : B ≤ 128) :
    L * (A * D + B) ≤ polyScale L D := by
  have h1 : A * D + B ≤ 32 * (D + 4) := by have := Nat.mul_le_mul_right D hA; omega
  have h2 : L * (A * D + B) ≤ 32 * ((L + 2) * (D + 4)) := by
    calc L * (A * D + B) ≤ L * (32 * (D + 4)) := Nat.mul_le_mul_left L h1
      _ ≤ (L + 2) * (32 * (D + 4)) := Nat.mul_le_mul_right _ (by omega)
      _ = 32 * ((L + 2) * (D + 4)) := by ring
  exact le_trans h2 (polyScale_lin32 L D)

private theorem mul_term_polyScale (L D A B : Nat) (hA : A ≤ 32) (hB : B ≤ 128) :
    (L + 2) * (L * (A * D + B) + 4 * L + 8) ≤ 3 * polyScale L D := by
  have h1 : A * D + B ≤ 32 * (D + 4) := by have := Nat.mul_le_mul_right D hA; omega
  have hL : L * (A * D + B) ≤ 32 * ((L + 2) * (D + 4)) := by
    calc L * (A * D + B) ≤ L * (32 * (D + 4)) := Nat.mul_le_mul_left L h1
      _ ≤ (L + 2) * (32 * (D + 4)) := Nat.mul_le_mul_right _ (by omega)
      _ = 32 * ((L + 2) * (D + 4)) := by ring
  have h4 : 4 * L + 8 ≤ 4 * ((L + 2) * (D + 4)) := by
    calc 4 * L + 8 = (4 * L + 8) * 1 := (Nat.mul_one _).symm
      _ ≤ (4 * L + 8) * (D + 4) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * ((L + 2) * (D + 4)) := by ring
  have hsum : L * (A * D + B) + 4 * L + 8 ≤ 36 * ((L + 2) * (D + 4)) := by omega
  have hmul : (L + 2) * (L * (A * D + B) + 4 * L + 8) ≤ 36 * ((L + 2) ^ 2 * (D + 4)) := by
    calc _ ≤ (L + 2) * (36 * ((L + 2) * (D + 4))) := Nat.mul_le_mul_left _ hsum
      _ = 36 * ((L + 2) ^ 2 * (D + 4)) := by ring
  exact le_trans hmul (le_trans (by omega : 36 * ((L + 2) ^ 2 * (D + 4)) ≤ 3 * (16 * ((L + 2) ^ 2 * (D + 4))))
    (Nat.mul_le_mul_left 3 (polyScale_sq16 L D)))

private theorem polyScale_sq_mul_le (L D : Nat) : (L + 2) * (L + 2) * (D + 2) ≤ polyScale L D := by
  have h : (L + 2) * (L + 2) = (L + 2) ^ 2 := by ring
  have h16 := polyScale_sq16 L D; rw [h]
  have : (L + 2) ^ 2 * (D + 2) ≤ (L + 2) ^ 2 * (D + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Cast endpoints of an `AFRes` along propositional formula equalities. -/
private def AFRes.cast {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {b : AlgFregeBuilder R axioms} {f₁ f₂ g₁ g₂ : AlgFormula R n} {B : Nat}
    (r : AFRes b f₁ g₁ B) (hf : f₁ = f₂) (hg : g₁ = g₂) : AFRes b f₂ g₂ B :=
  { b := r.b, idx := r.idx, pref := r.pref, size_le := r.size_le, hasEq := hf ▸ hg ▸ r.hasEq }

private theorem monoVars_count {M : Nat} (μ : Fin M →₀ Nat) (i : Fin M) :
    (algCore_monoVars μ).count i = μ i := by
  dsimp only [algCore_monoVars]
  have aux : ∀ (l : List (Fin M)) (j : Fin M), l.Nodup →
      ((l.flatMap fun a => List.replicate (μ a) a).count j) = if j ∈ l then μ j else 0 := by
    intro l j hl; induction l with
    | nil => simp
    | cons a as ih =>
        rw [List.nodup_cons] at hl
        simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2, List.mem_cons]
        by_cases hja : j = a
        · subst hja; simp [hl.1]
        · have : (a == j) = false := beq_false_of_ne (Ne.symm hja); simp [hja, this]
  rw [aux (List.finRange M) i (List.nodup_finRange M)]; simp [List.mem_finRange]

private theorem monoVars_perm_add_single {M : Nat} (v : Fin M) (μ : Fin M →₀ Nat) :
    (v :: algCore_monoVars μ).Perm (algCore_monoVars (μ + Finsupp.single v 1)) := by
  rw [List.perm_iff_count]; intro i
  rw [List.count_cons, monoVars_count, monoVars_count, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hvi : v = i
  · subst hvi; simp [Nat.add_comm]
  · simp [hvi, beq_false_of_ne hvi]

private noncomputable def monoFormula_mul_var {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (v : Fin M) (μ : Fin M →₀ Nat) (D : Nat) (hD : (μ.sum fun _ e => e) ≤ D) :
    AFRes b ((vmap v).mul (monoFormula R vmap μ)) (monoFormula R vmap (μ + Finsupp.single v 1))
      (400 * (D + 3) ^ 3) :=
  (afProdListPerm b ((monoVars_perm_add_single v μ).map vmap)).weaken (by
    have hl : (algCore_monoVars μ).length ≤ D := by rw [algCore_monoVars_length]; exact hD
    have hs : (((algCore_monoVars μ).map vmap).map AlgFormula.size).sum ≤ 4 * D := by
      have aux : ∀ xs : List (Fin M), ((xs.map vmap).map AlgFormula.size).sum ≤ 4 * xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := hv x; omega
      exact le_trans (aux _) (Nat.mul_le_mul_left 4 hl)
    have hv4 := hv v
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map]
    have ha1 : (vmap v).size + (((algCore_monoVars μ).map vmap).map AlgFormula.size).sum +
        ((algCore_monoVars μ).length + 1) + 2 ≤ 5 * (D + 3) := by omega
    have ha2 : (algCore_monoVars μ).length + 1 + 2 ≤ D + 3 := by omega
    have hmul : 60 * ((vmap v).size + (((algCore_monoVars μ).map vmap).map AlgFormula.size).sum +
        ((algCore_monoVars μ).length + 1) + 2) * ((algCore_monoVars μ).length + 1 + 2) *
        ((algCore_monoVars μ).length + 1 + 2) ≤ 300 * (D + 3) ^ 3 := by
      have h3 : (D + 3) ^ 3 = (D + 3) * (D + 3) * (D + 3) := by ring
      calc _ ≤ 60 * (5 * (D + 3)) * (D + 3) * (D + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60 ha1) ha2) ha2
        _ = 300 * (D + 3) ^ 3 := by rw [h3]; ring
    have hpow : 1 ≤ (D + 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega)

private theorem polyFilter_step_bd (rlen flen D : Nat) (hfl : flen ≤ rlen) :
    rlen * (5 * D + 4) + 1 ≤ 5 * ((rlen + 2) * (D + 2)) ∧
    flen * (5 * D + 4) + 1 ≤ 5 * ((rlen + 2) * (D + 2)) ∧
    2000 * (rlen + 2) * (rlen + 2) * (D + 2) + (320 * (5 * D + 1) + 1050) +
      200 * ((rlen + 2) * (D + 2)) ≤ 2000 * (rlen + 3) * (rlen + 3) * (D + 2) := by
  have h1 : 5 * D + 4 ≤ 5 * (D + 2) := by omega
  have h2 : rlen * (5 * D + 4) ≤ 5 * ((rlen + 2) * (D + 2)) - 10 := by
    have ha : rlen * (5 * D + 4) ≤ rlen * (5 * (D + 2)) := Nat.mul_le_mul_left rlen h1
    have hb : 5 * ((rlen + 2) * (D + 2)) = rlen * (5 * (D + 2)) + 10 * (D + 2) := by ring
    omega
  have h3 : flen * (5 * D + 4) ≤ rlen * (5 * D + 4) := Nat.mul_le_mul_right _ hfl
  have hstep : 2000 * (rlen + 3) * (rlen + 3) * (D + 2) =
      2000 * (rlen + 2) * (rlen + 2) * (D + 2) + 4000 * ((rlen + 2) * (D + 2)) + 2000 * (D + 2) := by ring
  have h4 : D + 2 ≤ (rlen + 2) * (D + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : 1 ≤ (rlen + 2) * (D + 2) := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [hstep]; omega

private noncomputable def afPolyOnListFilter {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (p : MvPolynomial (Fin M) R) (D : Nat) :
    ∀ (ms : List (Fin M →₀ Nat)), (∀ μ ∈ ms, (μ.sum fun _ e => e) ≤ D) →
      AFRes b (polyOnList R vmap p ms)
        (polyOnList R vmap p (ms.filter (fun μ => decide (p.coeff μ ≠ 0))))
        (2000 * (ms.length + 2) * (ms.length + 2) * (D + 2))
  | [], _ => (afRefl b (.const 0)).weaken (by
      simp only [AlgFormula.size, List.length_nil]
      have := Nat.mul_le_mul_left (2000 * 2 * 2) (by omega : 1 ≤ D + 2); omega)
  | μ :: rest, hD => by
      let hr := fun ν hν => hD ν (List.mem_cons_of_mem μ hν)
      let term := (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)
      let frest := rest.filter (fun ν => decide (p.coeff ν ≠ 0))
      have hm := monoFormula_size_le vmap hv μ; have hd := hD μ List.mem_cons_self
      have hsr := polyOnList_size_le vmap hv p rest D hr
      have hsf := polyOnList_size_le vmap hv p frest D (fun ν hν => hr ν (List.mem_filter.mp hν).1)
      have hbd := polyFilter_step_bd rest.length frest.length D (List.length_filter_le _ _)
      have hprod : 4 ≤ (rest.length + 2) * (D + 2) :=
        Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
      have hterm : term.size ≤ 5 * D + 3 := by dsimp only [term, AlgFormula.size]; omega
      have hterm_bd : term.size ≤ 5 * ((rest.length + 2) * (D + 2)) := by
        have hmul := Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left (D + 2) (by omega : 1 ≤ rest.length + 2))
        omega
      by_cases h0 : p.coeff μ = 0
      · have rZero : AFRes b term (.const 0) (320 * (5 * D + 1) + 1050) := by
          rw [show term = (AlgFormula.const (0 : R)).mul (monoFormula R vmap μ) by dsimp [term]; rw [h0]]
          exact (afZeroMul b (monoFormula R vmap μ)).weaken (by
            have := Nat.mul_le_mul_left 320 (le_trans hm (by omega : 5 * (μ.sum fun _ e => e) + 1 ≤ 5 * D + 1)); omega)
        have rComb := (afCongrAddP rZero (fun b1 _ => afPolyOnListFilter b1 vmap hv p D rest hr)).thenTransP
          fun b1 _ => afZeroAdd b1 (polyOnList R vmap p frest)
        rw [show (μ :: rest).filter (fun ν => decide (p.coeff ν ≠ 0)) = frest by simp [h0, frest]]
        exact (rComb.cast (by simp [polyOnList, term, AlgFormula.sumList]) rfl).weaken (by
          dsimp only [frest] at *
          have hsz0 : (AlgFormula.const (R := R) (n := n) (0 : R)).size = 1 := rfl
          have hsz_add : (term.add (polyOnList R vmap p rest)).size =
              term.size + (polyOnList R vmap p rest).size + 1 := rfl
          simp only [List.length_cons]
          rw [hsz_add, hsz0, show rest.length + 1 + 2 = rest.length + 3 by omega]
          omega)
      · have rComb := afCongrAddP (afRefl b term) (fun b1 _ => afPolyOnListFilter b1 vmap hv p D rest hr)
        rw [show (μ :: rest).filter (fun ν => decide (p.coeff ν ≠ 0)) = μ :: frest by simp [h0, frest]]
        exact (rComb.cast (by simp [polyOnList, term, AlgFormula.sumList])
          (by simp [polyOnList, term, frest, AlgFormula.sumList])).weaken (by
          dsimp only [frest] at *
          simp only [List.length_cons]
          rw [show rest.length + 1 + 2 = rest.length + 3 by omega]
          omega)

private noncomputable def afPolyOnListEq {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (p : MvPolynomial (Fin M) R) (D : Nat) (ms : List (Fin M →₀ Nat)) (hnd : ms.Nodup)
    (hsub : ∀ μ ∈ p.support, μ ∈ ms) (hD : ∀ μ ∈ ms, (μ.sum fun _ e => e) ≤ D) :
    AFRes b (polyAlg R vmap p) (polyOnList R vmap p ms) (6000 * polyScale ms.length D) :=
  let ms' := ms.filter (fun μ => decide (p.coeff μ ≠ 0))
  have hperm : ms'.Perm p.support.toList := by
    rw [List.perm_ext_iff_of_nodup (hnd.filter _) p.support.nodup_toList]
    intro μ; simp only [List.mem_filter, Finset.mem_toList, MvPolynomial.mem_support_iff, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub μ (MvPolynomial.mem_support_iff.mpr h), h⟩⟩
  let rF := afPolyOnListFilter b vmap hv p D ms hD
  let rC := rF.thenTransP fun b1 _ =>
    ((afSumListPerm b1 (hperm.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ))).cast
      rfl rfl : AFRes b1 (polyOnList R vmap p ms') (polyAlg R vmap p) _)
  (afSymmM rC).weaken (by
    let L := ms.length
    have hfl : ms'.length ≤ L := List.length_filter_le _ _
    have hpl : p.support.toList.length ≤ L := by rw [← hperm.length_eq]; exact hfl
    have hs1 := polyOnList_size_le vmap hv p ms D hD
    have hs2 := polyOnList_size_le vmap hv p p.support.toList D
      (fun μ hμ => hD μ (hsub μ (Finset.mem_toList.mp hμ)))
    have hs3 : (polyOnList R vmap p ms').size ≤ L * (5 * D + 4) + 1 :=
      le_trans (polyOnList_size_le vmap hv p ms' D (fun μ hμ => hD μ (List.mem_filter.mp hμ).1))
        (by have := Nat.mul_le_mul_right (5 * D + 4) hfl; omega)
    have hsf := polyOnList_sum_sizes vmap hv p ms' D (fun μ hμ => hD μ (List.mem_filter.mp hμ).1)
    have hps := polyScale_ge_512 L D
    have hfil : 2000 * (L + 2) * (L + 2) * (D + 2) ≤ 2000 * polyScale L D := by
      have h' := Nat.mul_le_mul_left 2000 (polyScale_sq_mul_le L D)
      simpa [Nat.mul_assoc] using h'
    have hsz1 : L * (5 * D + 4) ≤ polyScale L D := list_mul_le_polyScale L D 5 4 (by omega) (by omega)
    have hsz2 : p.support.toList.length * (5 * D + 4) ≤ polyScale L D :=
      le_trans (Nat.mul_le_mul_right _ hpl) hsz1
    have h5d3 : ms'.length * (5 * D + 3) + ms'.length + 2 ≤ 7 * ((L + 2) * (D + 4)) := by
      have ha : ms'.length * (5 * D + 3) ≤ 5 * ((L + 2) * (D + 4)) := by
        calc ms'.length * (5 * D + 3) ≤ L * (5 * D + 3) := Nat.mul_le_mul_right _ hfl
          _ ≤ (L + 2) * (5 * (D + 4)) := Nat.mul_le_mul (by omega) (by omega)
          _ = 5 * ((L + 2) * (D + 4)) := by ring
      have hb : ms'.length + 2 ≤ 2 * ((L + 2) * (D + 4)) := by
        have := Nat.mul_le_mul (by omega : ms'.length + 2 ≤ L + 2) (by omega : 1 ≤ D + 4); omega
      omega
    have hlin : (L + 2) * (D + 4) ≤ polyScale L D :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega : 1 ≤ 32)) (polyScale_lin32 L D)
    have hperm_bd : 60 * (((ms'.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).map
          AlgFormula.size).sum + ms'.length + 2) * (ms'.length + 2) * (ms'.length + 2) ≤
        500 * polyScale L D := by
      have h1 : ((ms'.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).map
          AlgFormula.size).sum + ms'.length + 2 ≤ 7 * ((L + 2) * (D + 4)) := by omega
      have ha : ms'.length + 2 ≤ L + 2 := by omega
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 60 h1) ha) ha
      have h3 : 60 * (7 * ((L + 2) * (D + 4))) * (L + 2) * (L + 2) = 420 * ((L + 2) ^ 3 * (D + 4)) := by ring
      have hc : (L + 2) ^ 3 * (D + 4) ≤ polyScale L D := by
        unfold polyScale; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) (D + 4))
      have h420 : 420 * ((L + 2) ^ 3 * (D + 4)) ≤ 420 * polyScale L D := Nat.mul_le_mul_left 420 hc
      have h4 : 420 * polyScale L D ≤ 500 * polyScale L D := Nat.mul_le_mul_right _ (by decide)
      exact le_trans (le_trans (le_trans h2 h3.le) h420) h4
    dsimp only [L] at hps hfil hsz1 hsz2 hlin hperm_bd hs3 ⊢
    dsimp only [polyOnList, polyAlg] at hs1 hs2 hs3 ⊢
    rw [List.length_map]
    omega)

private theorem list_zipWith_add_map {R : Type} {n M : Nat} (f₁ f₂ : (Fin M →₀ Nat) → AlgFormula R n) :
    ∀ ms : List (Fin M →₀ Nat),
      List.zipWith AlgFormula.add (ms.map f₁) (ms.map f₂) = ms.map (fun μ => (f₁ μ).add (f₂ μ))
  | [] => rfl
  | μ :: rest => by simp only [List.map_cons, List.zipWith_cons_cons, list_zipWith_add_map f₁ f₂ rest]

private theorem sumListMap_step_bd (B_x sf sg S_f S_g L : Nat) :
    B_x + (4 * (L + 2) * (S_f + S_g + L + 2) + 20) +
      ((sf + S_f + L + 1 + 1) + (sg + S_g + L + 1 + 1) + 3) +
      (sf + S_f + L + 1 + 1) + (sg + S_g + L + 1 + 1) + 1 ≤
    B_x + 4 * (L + 3) * (sf + S_f + (sg + S_g) + (L + 1) + 2) + 20 := by
  have hexp : 4 * (L + 3) * (sf + S_f + (sg + S_g) + (L + 1) + 2) =
      4 * (L + 2) * (S_f + S_g + L + 2) + 4 * (S_f + S_g + L + 2) +
        4 * (sf * L) + 12 * sf + 4 * (sg * L) + 12 * sg + 4 * L + 12 := by ring
  omega

/-- Pointwise `sumList` map congruence threading the builder across all elements. -/
private def afSumListMap {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {α : Type} (b : AlgFregeBuilder R axioms) (f g : α → AlgFormula R n) (B_step : α → Nat)
    (step : ∀ (b' : AlgFregeBuilder R axioms) (a : α), AFRes b' (f a) (g a) (B_step a)) :
    ∀ xs : List α,
      AFRes b (AlgFormula.sumList R (xs.map f)) (AlgFormula.sumList R (xs.map g))
        ((xs.map B_step).sum +
          4 * (xs.length + 2) * (((xs.map f).map AlgFormula.size).sum +
            ((xs.map g).map AlgFormula.size).sum + xs.length + 2) + 20)
  | [] => (afRefl b (.const 0)).weaken (by simp [AlgFormula.size])
  | x :: xs =>
      (afCongrAddP (step b x) (fun b1 _ => afSumListMap b1 f g B_step step xs)).weaken (by
        have hs1 := AlgFormula.size_sumList (xs.map f)
        have hs2 := AlgFormula.size_sumList (xs.map g)
        rw [List.length_map] at hs1 hs2
        have hbd := sumListMap_step_bd (B_step x) (f x).size (g x).size
          ((xs.map f).map AlgFormula.size).sum ((xs.map g).map AlgFormula.size).sum xs.length
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hs1 hs2 ⊢
        rw [show xs.length + 1 + 2 = xs.length + 3 by omega]
        omega)

private theorem list_sum_map_le_const {α : Type} (f : α → Nat) (C : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ C) → (xs.map f).sum ≤ xs.length * C
  | [], _ => by simp
  | x :: xs, hx => by
      have ih := list_sum_map_le_const f C xs (fun y hy => hx y (List.mem_cons_of_mem x hy))
      have hx' := hx x List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hm : (xs.length + 1) * C = xs.length * C + C := by ring
      omega

private theorem poly_deg_mem_le {R : Type} [CommRing R] {M : Nat}
    (p : MvPolynomial (Fin M) R) {μ : Fin M →₀ Nat} (hμ : μ ∈ p.support) :
    (μ.sum fun _ e => e) ≤ p.totalDegree :=
  Finset.le_sup (f := fun ν : Fin M →₀ Nat => ν.sum fun _ e => e) hμ

private theorem polyAlg_size_le {R : Type} [CommRing R] {n M : Nat}
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (p : MvPolynomial (Fin M) R) (D : Nat) (hp : p.totalDegree ≤ D) :
    (polyAlg R vmap p).size ≤ p.support.card * (5 * D + 4) + 1 := by
  simpa [polyAlg] using polyOnList_size_le vmap hv p p.support.toList D
    (fun μ hμ => le_trans (poly_deg_mem_le p (Finset.mem_toList.mp hμ)) hp)

private theorem polyAlg_size_polyScale {R : Type} [CommRing R] {n M : Nat}
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (p : MvPolynomial (Fin M) R) {L D : Nat} (hL : p.support.card ≤ L) (hD : p.totalDegree ≤ D) :
    (polyAlg R vmap p).size ≤ polyScale L D + 1 :=
  le_trans (polyAlg_size_le vmap hv p D hD) (by
    have := Nat.mul_le_mul_right (5 * D + 4) hL
    have := list_mul_le_polyScale L D 5 4 (by omega) (by omega)
    omega)

private noncomputable def afPolyMulConst {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (a : R) (p : MvPolynomial (Fin M) R) (D : Nat) (ms : List (Fin M →₀ Nat))
    (hD : ∀ μ ∈ ms, (μ.sum fun _ e => e) ≤ D) :
    AFRes b ((AlgFormula.const a).mul (polyOnList R vmap p ms)) (polyOnList R vmap (a • p) ms)
      (1000 * polyScale ms.length D) :=
  let f₀ : (Fin M →₀ Nat) → AlgFormula R n := fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)
  let r1 := afMulSumListLeft b (.const a) (ms.map f₀)
  let r1' := r1.cast rfl (by simp only [List.map_map]; rfl)
  let r2 := r1'.thenTransP fun b1 _ =>
    afSumListMap b1
      (fun μ => (AlgFormula.const a).mul (f₀ μ))
      (fun μ => (AlgFormula.const ((a • p).coeff μ)).mul (monoFormula R vmap μ))
      (fun μ => 12 * (monoFormula R vmap μ).size + 100)
      (fun b2 μ =>
        let rA := afSymmM (afMulAssoc b2 (.const a) (.const (p.coeff μ)) (monoFormula R vmap μ))
        let rAC := rA.thenTransP fun b3 _ =>
          afCongrMulP (afConstMul b3 a (p.coeff μ)) (fun b4 _ => afRefl b4 (monoFormula R vmap μ))
        have heq : (AlgFormula.const (a * p.coeff μ)).mul (monoFormula R vmap μ) =
            (AlgFormula.const ((a • p).coeff μ)).mul (monoFormula R vmap μ) := by
          rw [MvPolynomial.coeff_smul, smul_eq_mul]
        (rAC.weaken (by simp only [AlgFormula.size]; omega)).cast rfl heq)
      ms
  r2.weaken (by
    have hps := polyScale_ge_512 ms.length D
    have hsm1 : (ms.map fun μ => 12 * (monoFormula R vmap μ).size + 100).sum ≤
        4 * (ms.length * (15 * D + 28)) := by
      have h' := list_sum_map_le_const (fun μ => 12 * (monoFormula R vmap μ).size + 100) (60 * D + 112) ms
        fun μ hμ => by have := monoFormula_size_le vmap hv μ; have := hD μ hμ; omega
      have heq : ms.length * (60 * D + 112) = 4 * (ms.length * (15 * D + 28)) := by ring
      rw [heq] at h'; exact h'
    have hm1 := polyOnList_sum_sizes vmap hv p ms D hD
    have hm2 := polyOnList_sum_sizes vmap hv (a • p) ms D hD
    have hsmL : ((ms.map fun μ => (AlgFormula.const a).mul (f₀ μ)).map AlgFormula.size).sum ≤
        ms.length * (5 * D + 5) := by
      rw [List.map_map]
      exact list_sum_map_le_const (AlgFormula.size ∘ fun μ => (AlgFormula.const a).mul (f₀ μ)) (5 * D + 5) ms
        fun μ hμ => by have := monoFormula_size_le vmap hv μ; have := hD μ hμ; dsimp [f₀, AlgFormula.size]; omega
    have hmt1 := mul_term_polyScale ms.length D 5 5 (by omega) (by omega)
    have hmt2 := mul_term_polyScale ms.length D 10 9 (by omega) (by omega)
    have hl1 := list_mul_le_polyScale ms.length D 15 28 (by omega) (by omega)
    have hl2 := list_mul_le_polyScale ms.length D 5 4 (by omega) (by omega)
    have hsz1 := polyOnList_size_le vmap hv p ms D hD
    have hsz2 := polyOnList_size_le vmap hv (a • p) ms D hD
    have hmul1 : 20 * (((ms.map f₀).map AlgFormula.size).sum +
        (ms.length + 1) * ((AlgFormula.const (n := n) a).size + 1) + 2) * (ms.length + 2) ≤
        60 * polyScale ms.length D := by
      have hml : (ms.length + 1) * ((AlgFormula.const (n := n) a).size + 1) = 2 * ms.length + 2 := by
        simp only [AlgFormula.size]; ring
      have h1 : ((ms.map f₀).map AlgFormula.size).sum +
          (ms.length + 1) * ((AlgFormula.const (n := n) a).size + 1) + 2 ≤
          ms.length * (5 * D + 5) + 4 * ms.length + 8 := by
        have hex : ms.length * (5 * D + 5) = ms.length * (5 * D + 3) + 2 * ms.length := by ring
        dsimp only [f₀] at hm1 ⊢
        rw [hml, hex]; omega
      have h2 := Nat.mul_le_mul_left (ms.length + 2) h1
      have h3 : (((ms.map f₀).map AlgFormula.size).sum +
          (ms.length + 1) * ((AlgFormula.const (n := n) a).size + 1) + 2) * (ms.length + 2) ≤
          3 * polyScale ms.length D := by rw [Nat.mul_comm _ (ms.length + 2)]; exact le_trans h2 hmt1
      calc 20 * (((ms.map f₀).map AlgFormula.size).sum +
            (ms.length + 1) * ((AlgFormula.const (n := n) a).size + 1) + 2) * (ms.length + 2)
          = 20 * ((((ms.map f₀).map AlgFormula.size).sum +
            (ms.length + 1) * ((AlgFormula.const (n := n) a).size + 1) + 2) * (ms.length + 2)) := by ring
        _ ≤ 20 * (3 * polyScale ms.length D) := Nat.mul_le_mul_left 20 h3
        _ = 60 * polyScale ms.length D := by ring
    have hmul2 : 4 * (ms.length + 2) *
        (((ms.map fun μ => (AlgFormula.const a).mul (f₀ μ)).map AlgFormula.size).sum +
          ((ms.map fun μ => (AlgFormula.const ((a • p).coeff μ)).mul (monoFormula R vmap μ)).map
            AlgFormula.size).sum + ms.length + 2) ≤ 12 * polyScale ms.length D := by
      have h1 : ((ms.map fun μ => (AlgFormula.const a).mul (f₀ μ)).map AlgFormula.size).sum +
          ((ms.map fun μ => (AlgFormula.const ((a • p).coeff μ)).mul (monoFormula R vmap μ)).map
            AlgFormula.size).sum + ms.length + 2 ≤
          ms.length * (10 * D + 9) + 4 * ms.length + 8 := by
        have hex : ms.length * (10 * D + 9) = ms.length * (5 * D + 5) + ms.length * (5 * D + 3) + ms.length := by
          ring
        rw [hex]; omega
      have h2 := le_trans (Nat.mul_le_mul_left (ms.length + 2) h1) hmt2
      calc 4 * (ms.length + 2) *
            (((ms.map fun μ => (AlgFormula.const a).mul (f₀ μ)).map AlgFormula.size).sum +
              ((ms.map fun μ => (AlgFormula.const ((a • p).coeff μ)).mul (monoFormula R vmap μ)).map
                AlgFormula.size).sum + ms.length + 2)
          = 4 * ((ms.length + 2) *
            (((ms.map fun μ => (AlgFormula.const a).mul (f₀ μ)).map AlgFormula.size).sum +
              ((ms.map fun μ => (AlgFormula.const ((a • p).coeff μ)).mul (monoFormula R vmap μ)).map
                AlgFormula.size).sum + ms.length + 2)) := by ring
        _ ≤ 4 * (3 * polyScale ms.length D) := Nat.mul_le_mul_left 4 h2
        _ = 12 * polyScale ms.length D := by ring
    dsimp only [polyOnList, f₀] at hsz1 hsz2 hmul1 hmul2 ⊢
    rw [List.length_map] at *
    dsimp only [AlgFormula.size] at hsz1 hsz2 hmul1 hmul2 ⊢
    omega)

private noncomputable def afPolyAddOnList {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (p q : MvPolynomial (Fin M) R) (D : Nat) (ms : List (Fin M →₀ Nat))
    (hD : ∀ μ ∈ ms, (μ.sum fun _ e => e) ≤ D) :
    AFRes b ((polyOnList R vmap p ms).add (polyOnList R vmap q ms)) (polyOnList R vmap (p + q) ms)
      (2000 * polyScale ms.length D) :=
  let r1 := afSumListAddZip b
    (ms.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ))
    (ms.map fun μ => (AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ)) (by simp)
  let r1' := r1.cast rfl (congrArg (AlgFormula.sumList R) (list_zipWith_add_map _ _ ms))
  let r2 := r1'.thenTransP fun b1 _ =>
    afSumListMap b1
      (fun μ => ((AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).add
        ((AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ)))
      (fun μ => (AlgFormula.const ((p + q).coeff μ)).mul (monoFormula R vmap μ))
      (fun μ => 40 * (monoFormula R vmap μ).size + 140)
      (fun b2 μ =>
        let rD := afSymmM (afRightDistrib b2 (.const (p.coeff μ)) (.const (q.coeff μ))
          (monoFormula R vmap μ))
        let rDC := rD.thenTransP fun b3 _ =>
          afCongrMulP (afConstAdd b3 (p.coeff μ) (q.coeff μ)) (fun b4 _ => afRefl b4 (monoFormula R vmap μ))
        have heq : (AlgFormula.const (p.coeff μ + q.coeff μ)).mul (monoFormula R vmap μ) =
            (AlgFormula.const ((p + q).coeff μ)).mul (monoFormula R vmap μ) := by
          rw [AddMonoidAlgebra.coeff_add]; rfl
        (rDC.weaken (by simp only [AlgFormula.size]; omega)).cast rfl heq)
      ms
  r2.weaken (by
    have hps := polyScale_ge_512 ms.length D
    have hsm1 : (ms.map fun μ => 40 * (monoFormula R vmap μ).size + 140).sum ≤
        8 * (ms.length * (25 * D + 23)) := by
      have h' := list_sum_map_le_const (fun μ => 40 * (monoFormula R vmap μ).size + 140) (200 * D + 184) ms
        fun μ hμ => by have := monoFormula_size_le vmap hv μ; have := hD μ hμ; omega
      have heq : ms.length * (200 * D + 184) = 8 * (ms.length * (25 * D + 23)) := by ring
      rw [heq] at h'; exact h'
    have hm1 := polyOnList_sum_sizes vmap hv p ms D hD
    have hm2 := polyOnList_sum_sizes vmap hv q ms D hD
    have hm3 := polyOnList_sum_sizes vmap hv (p + q) ms D hD
    have hsmA : ((ms.map fun μ => ((AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).add
        ((AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ))).map AlgFormula.size).sum ≤
        ms.length * (10 * D + 7) := by
      rw [List.map_map]
      exact list_sum_map_le_const (AlgFormula.size ∘ fun μ =>
        ((AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).add
          ((AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ))) (10 * D + 7) ms fun μ hμ => by
        have := monoFormula_size_le vmap hv μ; have := hD μ hμ; dsimp [AlgFormula.size]; omega
    have hmt1 := mul_term_polyScale ms.length D 10 7 (by omega) (by omega)
    have hmt2 := mul_term_polyScale ms.length D 15 10 (by omega) (by omega)
    have hl1 := list_mul_le_polyScale ms.length D 25 23 (by omega) (by omega)
    have hl2 := list_mul_le_polyScale ms.length D 5 4 (by omega) (by omega)
    have hsz1 := polyOnList_size_le vmap hv p ms D hD
    have hsz2 := polyOnList_size_le vmap hv q ms D hD
    have hsz3 := polyOnList_size_le vmap hv (p + q) ms D hD
    have hmul1 : 64 * (((ms.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).map
          AlgFormula.size).sum +
        ((ms.map fun μ => (AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ)).map
          AlgFormula.size).sum + ms.length + 2) * (ms.length + 2) ≤ 192 * polyScale ms.length D := by
      have h1 : ((ms.map fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).map
            AlgFormula.size).sum +
          ((ms.map fun μ => (AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ)).map
            AlgFormula.size).sum + ms.length + 2 ≤
          ms.length * (10 * D + 7) + 4 * ms.length + 8 := by
        have hex : ms.length * (10 * D + 7) = ms.length * (5 * D + 3) + ms.length * (5 * D + 3) + ms.length := by
          ring
        rw [hex]; omega
      have h2 := le_trans (Nat.mul_le_mul_left (ms.length + 2) h1) hmt1
      rw [Nat.mul_comm (ms.length + 2) _] at h2
      calc 64 * _ * (ms.length + 2)
          = 64 * ((_ + ms.length + 2) * (ms.length + 2)) := by ring
        _ ≤ 64 * (3 * polyScale ms.length D) := Nat.mul_le_mul_left 64 h2
        _ = 192 * polyScale ms.length D := by ring
    have hmul2 : 4 * (ms.length + 2) *
        (((ms.map fun μ => ((AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).add
            ((AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ))).map AlgFormula.size).sum +
          ((ms.map fun μ => (AlgFormula.const ((p + q).coeff μ)).mul (monoFormula R vmap μ)).map
            AlgFormula.size).sum + ms.length + 2) ≤ 12 * polyScale ms.length D := by
      have h1 : ((ms.map fun μ => ((AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)).add
            ((AlgFormula.const (q.coeff μ)).mul (monoFormula R vmap μ))).map AlgFormula.size).sum +
          ((ms.map fun μ => (AlgFormula.const ((p + q).coeff μ)).mul (monoFormula R vmap μ)).map
            AlgFormula.size).sum + ms.length + 2 ≤
          ms.length * (15 * D + 10) + 4 * ms.length + 8 := by
        have hex : ms.length * (15 * D + 10) = ms.length * (10 * D + 7) + ms.length * (5 * D + 3) := by ring
        rw [hex]; omega
      have h2 := le_trans (Nat.mul_le_mul_left (ms.length + 2) h1) hmt2
      calc 4 * (ms.length + 2) * _
          = 4 * ((ms.length + 2) * _) := by ring
        _ ≤ 4 * (3 * polyScale ms.length D) := Nat.mul_le_mul_left 4 h2
        _ = 12 * polyScale ms.length D := by ring
    dsimp only [polyOnList] at hsz1 hsz2 hsz3 hmul1 hmul2 ⊢
    rw [List.length_map] at *
    dsimp only [AlgFormula.size] at hsz1 hsz2 hsz3 hmul1 hmul2 ⊢
    omega)

private noncomputable def afPolyLincomb {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (a c : R) (p q : MvPolynomial (Fin M) R) (D : Nat)
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) :
    AFRes b (((AlgFormula.const a).mul (polyAlg R vmap p)).add
        ((AlgFormula.const c).mul (polyAlg R vmap q)))
      (polyAlg R vmap (a • p + c • q))
      (30000 * polyScale (p.support.card + q.support.card) D) :=
  let U := (p.support ∪ q.support).toList
  have hnd : U.Nodup := Finset.nodup_toList _
  have hU_p : ∀ μ ∈ p.support, μ ∈ U := fun μ hμ => Finset.mem_toList.mpr (Finset.mem_union_left _ hμ)
  have hU_q : ∀ μ ∈ q.support, μ ∈ U := fun μ hμ => Finset.mem_toList.mpr (Finset.mem_union_right _ hμ)
  have hU_r : ∀ μ ∈ (a • p + c • q).support, μ ∈ U := fun μ hμ => by
    rw [Finset.mem_toList]
    exact (Finset.mem_union.mp (MvPolynomial.support_add hμ)).elim
      (fun h => Finset.mem_union_left _ (Finset.mem_of_subset MvPolynomial.support_smul h))
      (fun h => Finset.mem_union_right _ (Finset.mem_of_subset MvPolynomial.support_smul h))
  have hDU : ∀ μ ∈ U, (μ.sum fun _ e => e) ≤ D := fun μ hμ =>
    (Finset.mem_union.mp (Finset.mem_toList.mp hμ)).elim
      (fun h => le_trans (poly_deg_mem_le p h) hp) (fun h => le_trans (poly_deg_mem_le q h) hq)
  let r1 := afCongrMulP (afRefl b (.const a)) (fun b1 _ => afPolyOnListEq b1 vmap hv p D U hnd hU_p hDU)
  let r2 := r1.thenTransP fun b1 _ => afPolyMulConst b1 vmap hv a p D U hDU
  let rAdd := afCongrAddP r2 fun b1 _ =>
    (afCongrMulP (afRefl b1 (.const c)) (fun b2 _ => afPolyOnListEq b2 vmap hv q D U hnd hU_q hDU)).thenTransP
      fun b2 _ => afPolyMulConst b2 vmap hv c q D U hDU
  let rSum := rAdd.thenTransP fun b1 _ => afPolyAddOnList b1 vmap hv (a • p) (c • q) D U hDU
  let rFin := rSum.thenTransP fun b1 _ => afSymmM (afPolyOnListEq b1 vmap hv (a • p + c • q) D U hnd hU_r hDU)
  rFin.weaken (by
    let L := p.support.card + q.support.card
    have hUL : U.length ≤ L := by simpa only [U, Finset.length_toList] using Finset.card_union_le p.support q.support
    have hps := polyScale_mono hUL (le_refl D)
    have hge := polyScale_ge_512 L D
    have hsp := polyAlg_size_polyScale vmap hv p (by omega : p.support.card ≤ L) hp
    have hsq := polyAlg_size_polyScale vmap hv q (by omega : q.support.card ≤ L) hq
    have hr_c : (a • p + c • q).support.card ≤ L := by
      have hsub : (a • p + c • q).support ⊆ p.support ∪ q.support := fun μ hμ =>
        (Finset.mem_union.mp (MvPolynomial.support_add hμ)).elim
          (fun h => Finset.mem_union_left _ (Finset.mem_of_subset MvPolynomial.support_smul h))
          (fun h => Finset.mem_union_right _ (Finset.mem_of_subset MvPolynomial.support_smul h))
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hr_d : (a • p + c • q).totalDegree ≤ D := le_trans (MvPolynomial.totalDegree_add _ _) (max_le
      (le_trans (MvPolynomial.totalDegree_smul_le _ _) hp) (le_trans (MvPolynomial.totalDegree_smul_le _ _) hq))
    have hsr := polyAlg_size_polyScale vmap hv (a • p + c • q) hr_c hr_d
    have hlist : ∀ g : MvPolynomial (Fin M) R, (polyOnList R vmap g U).size ≤ polyScale L D + 1 := fun g =>
      le_trans (polyOnList_size_le vmap hv g U D hDU) (by
        have := Nat.mul_le_mul_right (5 * D + 4) hUL
        have := list_mul_le_polyScale L D 5 4 (by omega) (by omega); omega)
    have hpU := hlist p; have hqU := hlist q; have haU := hlist (a • p)
    have hcU := hlist (c • q); have hrU := hlist (a • p + c • q)
    dsimp only [L] at hps hge hsp hsq hsr hlist hpU hqU haU hcU hrU
    dsimp only [AlgFormula.size] at *
    omega)

private theorem pcrClausePoly_bounds {R : Type} [CommRing R] {n : Nat} :
    ∀ c : Clause n, (pcrClausePoly R c).support.card ≤ 1 ∧ (pcrClausePoly R c).totalDegree ≤ c.length
  | [] => ⟨by simpa [pcrClausePoly, polySize] using polySize_C_le (R := R) (n := 2 * n) 1,
      by simp [pcrClausePoly]⟩
  | l :: ls => by
      obtain ⟨hc, hd⟩ := pcrClausePoly_bounds (R := R) ls
      have h1 : (pcrClausePoly R (l :: ls)).support.card ≤ 1 := by
        simpa [pcrClausePoly, polySize] using le_trans (polySize_mul_le _ _)
          (Nat.mul_le_mul (polySize_X_le (R := R) (pcrVar l.var (!l.sign))) hc)
      have h2 : (pcrClausePoly R (l :: ls)).totalDegree ≤ (l :: ls).length := by
        simpa [pcrClausePoly, Nat.add_comm] using le_trans (MvPolynomial.totalDegree_mul _ _)
          (Nat.add_le_add (polyDeg_X_le _) hd)
      exact ⟨h1, h2⟩

private noncomputable def afPolyMulVar {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4)
    (v : Fin M) (p : MvPolynomial (Fin M) R) (D : Nat) (hp : p.totalDegree ≤ D) :
    AFRes b ((vmap v).mul (polyAlg R vmap p)) (polyAlg R vmap (MvPolynomial.X v * p))
      (14000 * polyScale p.support.card D) :=
  let ms := p.support.toList
  let q : MvPolynomial (Fin M) R := (MvPolynomial.X v : MvPolynomial (Fin M) R) * p
  let ms' := ms.map (· + Finsupp.single v 1)
  have hnd : ms'.Nodup := p.support.nodup_toList.map (fun _ _ h => add_right_cancel h)
  have hsub : ∀ ν ∈ q.support, ν ∈ ms' := fun ν hν => by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul (MvPolynomial.X v : MvPolynomial (Fin M) R) p hν) with
      ⟨mX, hmX, mφ, hmφ, rfl⟩
    rw [mem_support_X_eq_single hmX]
    exact List.mem_map.mpr ⟨mφ, Finset.mem_toList.mpr hmφ, add_comm _ _⟩
  have hD' : ∀ ν ∈ ms', (ν.sum fun _ e => e) ≤ D + 1 := fun ν hν => by
    obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hν
    have hμd := le_trans (poly_deg_mem_le p (Finset.mem_toList.mp hμ)) hp
    have hsum : (μ + Finsupp.single v 1).sum (fun _ e => e) = (μ.sum fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index (by simp)]
    omega
  let f₀ : (Fin M →₀ Nat) → AlgFormula R n := fun μ => (AlgFormula.const (p.coeff μ)).mul (monoFormula R vmap μ)
  let Bstep : (Fin M →₀ Nat) → Nat :=
    fun μ => 400 * ((μ.sum fun _ e => e) + 3) ^ 3 + 160 * (μ.sum fun _ e => e) + 400
  let r1 := afMulSumListLeft b (vmap v) (ms.map f₀)
  let r1' := r1.cast rfl (by simp only [List.map_map]; rfl)
  let r2 := r1'.thenTransP fun b1 _ =>
    afSumListMap b1
      (fun μ => (vmap v).mul (f₀ μ))
      (fun μ => (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
        (monoFormula R vmap (μ + Finsupp.single v 1)))
      Bstep (fun b2 μ =>
        let d := μ.sum fun _ e => e
        let m := monoFormula R vmap μ
        let m' := monoFormula R vmap (μ + Finsupp.single v 1)
        let rA := afSymmM (afMulAssoc b2 (vmap v) (.const (p.coeff μ)) m)
        let rB := rA.thenTransP fun b3 _ =>
          afCongrMulP (afMulComm b3 (vmap v) (.const (p.coeff μ))) (fun b4 _ => afRefl b4 m)
        let rC := rB.thenTransP fun b3 _ => afMulAssoc b3 (.const (p.coeff μ)) (vmap v) m
        let rD := rC.thenTransP fun b3 _ =>
          afCongrMulP (afRefl b3 (.const (p.coeff μ)))
            (fun b4 _ => monoFormula_mul_var b4 vmap hv v μ d (le_refl d))
        have heq : (AlgFormula.const (p.coeff μ)).mul m' =
            (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul m' := by
          rw [show q.coeff (μ + Finsupp.single v 1) = p.coeff μ by
            dsimp only [q]; rw [mul_comm, MvPolynomial.coeff_mul_X]]
        (rD.cast rfl heq).weaken (by
          have hm := monoFormula_size_le vmap hv μ
          have hm' := monoFormula_size_le vmap hv (μ + Finsupp.single v 1)
          have hsum : (μ + Finsupp.single v 1).sum (fun _ e => e) = d + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index (by simp)]
          have hvv := hv v
          dsimp only [Bstep, f₀, m, m', d] at *
          simp only [AlgFormula.size] at *
          omega))
      ms
  let r2' := r2.cast rfl (by simp only [polyOnList, ms', List.map_map, Function.comp_def])
  let r3 := r2'.thenTransP fun b1 _ => afSymmM (afPolyOnListEq b1 vmap hv q (D + 1) ms' hnd hsub hD')
  r3.weaken (by
    let L := p.support.card
    have hL : ms.length = L := by simp [ms, L]
    have hL' : ms'.length = L := by simp [ms', hL]
    have hD_ms : ∀ μ ∈ ms, (μ.sum fun _ e => e) ≤ D := fun μ hμ =>
      le_trans (poly_deg_mem_le p (Finset.mem_toList.mp hμ)) hp
    have hps := polyScale_ge_512 L D
    have hsucc := polyScale_succ_D L D
    have hvv := hv v
    have hBsum : (ms.map Bstep).sum ≤ 420 * polyScale L D := by
      have hex : 420 * (D + 4) ^ 3 = 400 * (D + 3) ^ 3 + 160 * D + 400 +
          (20 * D ^ 3 + 1440 * D ^ 2 + 9200 * D + 15680) := by ring
      have h1 := list_sum_map_le_const Bstep (420 * (D + 4) ^ 3) ms fun μ hμ => by
        have hd := hD_ms μ hμ
        have hc := Nat.pow_le_pow_left (by omega : (μ.sum fun _ e => e) + 3 ≤ D + 3) 3
        have hdiff : 400 * (D + 3) ^ 3 + 160 * D + 400 ≤ 420 * (D + 4) ^ 3 := by
          rw [hex]; exact Nat.le_add_right _ _
        dsimp only [Bstep]; omega
      have h2 : L ≤ (L + 2) ^ 3 := le_trans (by omega : L ≤ L + 2) (Nat.le_self_pow (by decide : 3 ≠ 0) _)
      have h3 := Nat.mul_le_mul_right (420 * (D + 4) ^ 3) h2
      have eq1 : (L + 2) ^ 3 * (420 * (D + 4) ^ 3) = 420 * polyScale L D := by dsimp [polyScale]; ring
      rw [hL] at h1
      omega
    have hql : q.support.card ≤ L := by
      have : q.support ⊆ ms'.toFinset := fun ν hν => List.mem_toFinset.mpr (hsub ν hν)
      exact le_trans (Finset.card_le_card this) (le_trans (List.toFinset_card_le ms') (by omega))
    have hqdeg : q.totalDegree ≤ D + 1 := by
      have hvx : (MvPolynomial.X v : MvPolynomial (Fin M) R).totalDegree ≤ 1 := by
        simpa [polyDeg] using polyDeg_X_le (R := R) v
      have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin M) R) p
      change (MvPolynomial.X v * p).totalDegree ≤ D + 1
      omega
    have hszp := polyAlg_size_polyScale vmap hv p (le_refl L) hp
    have hszq := le_trans (polyAlg_size_polyScale vmap hv q hql hqdeg)
      (by omega : polyScale L (D + 1) + 1 ≤ 2 * polyScale L D + 1)
    have hszm : (polyOnList R vmap q ms').size ≤ 2 * polyScale L D + 1 := by
      have := polyOnList_size_le vmap hv q ms' (D + 1) hD'
      have hl := list_mul_le_polyScale L (D + 1) 5 4 (by omega) (by omega)
      rw [hL'] at this; omega
    have hsm1 : ((ms.map f₀).map AlgFormula.size).sum ≤ L * (5 * D + 3) := by
      rw [← hL]; exact polyOnList_sum_sizes vmap hv p ms D hD_ms
    have hsm2 : ((ms.map fun μ => (vmap v).mul (f₀ μ)).map AlgFormula.size).sum ≤ L * (5 * D + 8) := by
      rw [List.map_map, ← hL]
      exact list_sum_map_le_const (AlgFormula.size ∘ fun μ => (vmap v).mul (f₀ μ)) (5 * D + 8) ms fun μ hμ => by
        have := monoFormula_size_le vmap hv μ; have := hD_ms μ hμ; dsimp [f₀, AlgFormula.size]; omega
    have hsm3 : ((ms.map fun μ => (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
        (monoFormula R vmap (μ + Finsupp.single v 1))).map AlgFormula.size).sum ≤ L * (5 * D + 8) := by
      rw [List.map_map, ← hL]
      exact list_sum_map_le_const (AlgFormula.size ∘ fun μ =>
        (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul (monoFormula R vmap (μ + Finsupp.single v 1)))
        (5 * D + 8) ms fun μ hμ => by
        have := monoFormula_size_le vmap hv (μ + Finsupp.single v 1)
        have := hD' (μ + Finsupp.single v 1) (List.mem_map.mpr ⟨μ, hμ, rfl⟩)
        dsimp [AlgFormula.size]; omega
    have hmt1 := mul_term_polyScale L D 5 8 (by omega) (by omega)
    have hmt2 := mul_term_polyScale L D 10 17 (by omega) (by omega)
    have hmul1 : 20 * (((ms.map f₀).map AlgFormula.size).sum +
        (ms.length + 1) * ((vmap v).size + 1) + 2) * (ms.length + 2) ≤ 60 * polyScale L D := by
      have h1 : ((ms.map f₀).map AlgFormula.size).sum + (L + 1) * ((vmap v).size + 1) + 2 ≤
          L * (5 * D + 8) + 4 * L + 8 := by
        have hvm : (L + 1) * ((vmap v).size + 1) ≤ (L + 1) * 5 :=
          Nat.mul_le_mul_left (L + 1) (by omega : (vmap v).size + 1 ≤ 5)
        have hex : L * (5 * D + 8) = L * (5 * D + 3) + 5 * L := by ring
        have hex2 : (L + 1) * 5 = 5 * L + 5 := by ring
        rw [hex]; omega
      rw [hL]
      have h2 := le_trans (Nat.mul_le_mul_left (L + 2) h1) hmt1
      rw [Nat.mul_comm (L + 2) _] at h2
      calc 20 * (((ms.map f₀).map AlgFormula.size).sum + (L + 1) * ((vmap v).size + 1) + 2) * (L + 2)
          = 20 * ((((ms.map f₀).map AlgFormula.size).sum + (L + 1) * ((vmap v).size + 1) + 2) * (L + 2)) := by ring
        _ ≤ 20 * (3 * polyScale L D) := Nat.mul_le_mul_left 20 h2
        _ = 60 * polyScale L D := by ring
    have hmul2 : 4 * (ms.length + 2) *
        (((ms.map fun μ => (vmap v).mul (f₀ μ)).map AlgFormula.size).sum +
          ((ms.map fun μ => (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
            (monoFormula R vmap (μ + Finsupp.single v 1))).map AlgFormula.size).sum +
          ms.length + 2) ≤ 12 * polyScale L D := by
      have h1 : ((ms.map fun μ => (vmap v).mul (f₀ μ)).map AlgFormula.size).sum +
          ((ms.map fun μ => (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
            (monoFormula R vmap (μ + Finsupp.single v 1))).map AlgFormula.size).sum + L + 2 ≤
          L * (10 * D + 17) + 4 * L + 8 := by
        have hex : L * (10 * D + 17) = L * (5 * D + 8) + L * (5 * D + 8) + L := by ring
        rw [hex]; omega
      rw [hL]
      have h2 := le_trans (Nat.mul_le_mul_left (L + 2) h1) hmt2
      calc 4 * (L + 2) *
            (((ms.map fun μ => (vmap v).mul (f₀ μ)).map AlgFormula.size).sum +
              ((ms.map fun μ => (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
                (monoFormula R vmap (μ + Finsupp.single v 1))).map AlgFormula.size).sum + L + 2)
          = 4 * ((L + 2) *
            (((ms.map fun μ => (vmap v).mul (f₀ μ)).map AlgFormula.size).sum +
              ((ms.map fun μ => (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
                (monoFormula R vmap (μ + Finsupp.single v 1))).map AlgFormula.size).sum + L + 2)) := by ring
        _ ≤ 4 * (3 * polyScale L D) := Nat.mul_le_mul_left 4 h2
        _ = 12 * polyScale L D := by ring
    have hszm' : (AlgFormula.sumList R (ms.map fun μ =>
        (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
          (monoFormula R vmap (μ + Finsupp.single v 1)))).size ≤ 2 * polyScale L D + 1 := by
      have heq : (AlgFormula.sumList R (ms.map fun μ =>
          (AlgFormula.const (q.coeff (μ + Finsupp.single v 1))).mul
            (monoFormula R vmap (μ + Finsupp.single v 1)))) = polyOnList R vmap q ms' := by
        simp only [polyOnList, ms', List.map_map, Function.comp_def]
      rw [heq]; exact hszm
    have hsz_ms : (polyOnList R vmap p ms).size ≤ polyScale L D + 1 := by
      have h1 := polyOnList_size_le vmap hv p ms D hD_ms
      have hl := list_mul_le_polyScale L D 5 4 (by omega) (by omega)
      rw [hL] at h1; omega
    have h12q : 6000 * polyScale L (D + 1) ≤ 12000 * polyScale L D := by
      have h1 := Nat.mul_le_mul_left 6000 hsucc
      calc 6000 * polyScale L (D + 1) ≤ 6000 * (2 * polyScale L D) := h1
        _ = 12000 * polyScale L D := by ring
    dsimp only [polyAlg, polyOnList, f₀, q] at hszp hszq hszm hszm' hsz_ms hmul1 hmul2 ⊢
    simp only [List.length_map, hL, hL'] at hBsum hps h12q hszp hszq hszm hszm' hsz_ms hmul1 hmul2 ⊢
    have hL_goal : p.support.card = L := rfl
    rw [hL_goal]
    dsimp only [AlgFormula.size] at hBsum hps h12q hszp hszq hszm hszm' hsz_ms hmul1 hmul2 ⊢
    omega)

private noncomputable def afPolyAlgOneEq {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4) :
    AFRes b (polyAlg R vmap (1 : MvPolynomial (Fin M) R)) (.const 1) 11000000 :=
  have hsub : ∀ μ ∈ (1 : MvPolynomial (Fin M) R).support, μ ∈ ([0] : List (Fin M →₀ Nat)) := fun μ hμ =>
    List.mem_singleton.mpr (mem_support_C_eq_zero (c := (1 : R)) (by rw [MvPolynomial.C_1 (R := R)]; exact hμ))
  let r0 := afPolyOnListEq b vmap hv (1 : MvPolynomial (Fin M) R) 0 [0] (List.nodup_singleton _) hsub
    (fun μ hμ => by simp [List.mem_singleton.mp hμ])
  have h0_nil : algCore_monoVars (0 : Fin M →₀ Nat) = [] :=
    List.length_eq_zero_iff.mp (by rw [algCore_monoVars_length]; simp)
  have hpol_eq : polyOnList R vmap (1 : MvPolynomial (Fin M) R) [0] =
      ((AlgFormula.const (1 : R)).mul (.const 1)).add (.const 0) := by
    simp [polyOnList, monoFormula, h0_nil, AlgFormula.prodList, AlgFormula.sumList]
  let r0' := r0.cast rfl hpol_eq
  let r1 := r0'.thenTransP fun b1 _ =>
    (afAddZero b1 ((AlgFormula.const (1 : R)).mul (.const 1))).thenTransP fun b2 _ => afOneMul b2 (.const 1)
  r1.weaken (by
    have hps : polyScale ([0] : List (Fin M →₀ Nat)).length 0 = 1728 := by simp [polyScale]
    have hsz : (polyAlg R vmap (1 : MvPolynomial (Fin M) R)).size ≤ 6 := by
      have := polyAlg_size_le vmap hv (1 : MvPolynomial (Fin M) R) 0 (by simp)
      have hc : (1 : MvPolynomial (Fin M) R).support.card ≤ 1 := by
        simpa [MvPolynomial.C_1, polySize] using polySize_C_le (R := R) (n := M) 1
      have : (1 : MvPolynomial (Fin M) R).support.card * 4 ≤ 4 := by omega
      omega
    rw [hps] at r1 ⊢
    simp only [AlgFormula.size] at *; omega)

private noncomputable def afPolyAlgXEq {R : Type} [CommRing R] {n M : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms)
    (vmap : Fin M → AlgFormula R n) (hv : ∀ i, (vmap i).size ≤ 4) (v : Fin M) :
    AFRes b (polyAlg R vmap (MvPolynomial.X v)) (vmap v) 21000000 :=
  have hsub : ∀ μ ∈ (MvPolynomial.X v : MvPolynomial (Fin M) R).support, μ ∈ [Finsupp.single v 1] :=
    fun μ hμ => List.mem_singleton.mpr (mem_support_X_eq_single hμ)
  let r0 := afPolyOnListEq b vmap hv (MvPolynomial.X v) 1 [Finsupp.single v 1]
    (List.nodup_singleton _) hsub (fun μ hμ => by rw [List.mem_singleton.mp hμ]; simp [Finsupp.sum_single_index])
  have h0_nil : algCore_monoVars (0 : Fin M →₀ Nat) = [] :=
    List.length_eq_zero_iff.mp (by rw [algCore_monoVars_length]; simp)
  have hpol_eq : polyOnList R vmap (MvPolynomial.X v) [Finsupp.single v 1] =
      ((AlgFormula.const (1 : R)).mul (monoFormula R vmap (Finsupp.single v 1))).add (.const 0) := by
    simp [polyOnList, AlgFormula.sumList]
  have hm_eq : monoFormula R vmap (0 + Finsupp.single v 1) = monoFormula R vmap (Finsupp.single v 1) := by
    rw [zero_add]
  let r0' := r0.cast rfl hpol_eq
  let r1 := r0'.thenTransP fun b1 _ =>
    (afAddZero b1 _).thenTransP fun b2 _ =>
      (afOneMul b2 _).thenTransP fun b3 _ =>
        ((afSymmM (monoFormula_mul_var b3 vmap hv v 0 0 (le_refl _))).cast hm_eq
          (by simp [monoFormula, h0_nil, AlgFormula.prodList])).thenTransP
          fun b4 _ => afMulOne b4 (vmap v)
  r1.weaken (by
    have hps : polyScale ([Finsupp.single v 1] : List (Fin M →₀ Nat)).length 1 = 3375 := by simp [polyScale]
    have hms : (monoFormula R vmap (Finsupp.single v 1)).size ≤ 6 := by
      simpa [Finsupp.sum_single_index] using monoFormula_size_le vmap hv (Finsupp.single v 1)
    have hms0 : (monoFormula R vmap (0 + Finsupp.single v 1)).size ≤ 6 := by rw [hm_eq]; exact hms
    have hm0 : (monoFormula R vmap (0 : Fin M →₀ Nat)).size = 1 := by
      simp [monoFormula, h0_nil, AlgFormula.prodList, AlgFormula.size]
    have hp := polyAlg_size_le vmap hv (MvPolynomial.X v) 1 (polyDeg_X_le v)
    have hx : (MvPolynomial.X v : MvPolynomial (Fin M) R).support.card ≤ 1 := by
      simpa [polySize] using polySize_X_le (R := R) v
    have hxp : (MvPolynomial.X v : MvPolynomial (Fin M) R).support.card * (5 * 1 + 4) ≤ 9 := by omega
    have hv1 := hv v
    rw [hps] at r1 ⊢; simp only [AlgFormula.size] at *; omega)

private noncomputable def afPCRClauseAux {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms) : ∀ (c : Clause n),
      AFRes b (clauseToAlgFormula R c) (polyAlg R (pcrVarMap R) (pcrClausePoly R c))
        (12000000 * (c.length + 1) * (c.length + 5) ^ 3)
  | [] =>
      (afSymmM (afPolyAlgOneEq b (pcrVarMap R) (pcrVarMap_size_le R))).cast
        (by simp [clauseToAlgFormula, AlgFormula.prodList]) (by simp [pcrClausePoly]) |>.weaken (by
          have hp := polyAlg_size_le (pcrVarMap R) (pcrVarMap_size_le R)
            (1 : MvPolynomial (Fin (2 * n)) R) 0 (by simp)
          have hc : (1 : MvPolynomial (Fin (2 * n)) R).support.card ≤ 1 := by
            simpa [MvPolynomial.C_1, polySize] using polySize_C_le (R := R) (n := 2 * n) 1
          have h1 : (1 : MvPolynomial (Fin (2 * n)) R).support.card * 4 ≤ 4 := by omega
          simp only [List.length_nil, AlgFormula.size] at *; omega)
  | l :: ls => by
      have hlit_eq : litToAlgFormula R l = pcrVarMap R (pcrVar l.var (!l.sign)) := by
        cases hl : l.sign <;> simp [litToAlgFormula, pcrVarMap, pcrPol_pcrVar, pcrUnvar_pcrVar, hl]
      let r1 := afCongrMulP (afRefl b (litToAlgFormula R l)) (fun b1 _ => afPCRClauseAux b1 ls)
      let r2 := (r1.cast rfl (by rw [hlit_eq])).thenTransP fun b1 _ =>
        afPolyMulVar b1 (pcrVarMap R) (pcrVarMap_size_le R) (pcrVar l.var (!l.sign))
          (pcrClausePoly R ls) ls.length (pcrClausePoly_bounds ls).2
      exact (r2.cast (by simp [clauseToAlgFormula, AlgFormula.prodList])
        (by simp [pcrClausePoly])).weaken (by
        have hc1 := clauseToAlgFormula_size_le R ls
        have hl1 := litToAlgFormula_size_le R l
        obtain ⟨hc_ls, hd_ls⟩ := pcrClausePoly_bounds (R := R) ls
        obtain ⟨hc_cons, hd_cons⟩ := pcrClausePoly_bounds (R := R) (l :: ls)
        have hm1 : (pcrClausePoly R ls).support.card * (5 * ls.length + 4) ≤ 5 * ls.length + 4 := by
          have := Nat.mul_le_mul_right (5 * ls.length + 4) hc_ls; omega
        have hm2 : (pcrClausePoly R (l :: ls)).support.card * (5 * (l :: ls).length + 4) ≤
            5 * (l :: ls).length + 4 := by
          have := Nat.mul_le_mul_right (5 * (l :: ls).length + 4) hc_cons; omega
        have hp1 : (polyAlg R (pcrVarMap R) (pcrClausePoly R ls)).size ≤ 5 * ls.length + 5 :=
          le_trans (polyAlg_size_le (pcrVarMap R) (pcrVarMap_size_le R) _ ls.length hd_ls) (by omega)
        have hp2 : (polyAlg R (pcrVarMap R) (pcrClausePoly R (l :: ls))).size ≤
            5 * (ls.length + 1) + 5 := by
          have hpl := polyAlg_size_le (pcrVarMap R) (pcrVarMap_size_le R) _ (l :: ls).length hd_cons
          simp only [List.length_cons] at hm2 hpl ⊢; omega
        have hp2' : (polyAlg R (pcrVarMap R)
            (MvPolynomial.X (pcrVar l.var (!l.sign)) * pcrClausePoly R ls)).size ≤
            5 * (ls.length + 1) + 5 := by simpa [pcrClausePoly] using hp2
        have hps : polyScale (pcrClausePoly R ls).support.card ls.length ≤ 27 * (ls.length + 4) ^ 3 := by
          have := polyScale_mono hc_ls (le_refl ls.length)
          have h1 : polyScale 1 ls.length = 27 * (ls.length + 4) ^ 3 := by dsimp [polyScale]
          omega
        have h_pow : (ls.length + 4) ^ 3 ≤ (ls.length + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have h_ls_pow : (ls.length + 5) ^ 3 ≤ (ls.length + 1 + 5) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have h_big : 125 ≤ (ls.length + 6) ^ 3 := Nat.pow_le_pow_left (by omega : 5 ≤ ls.length + 6) 3
        have h_lin_pow : ls.length + 6 ≤ (ls.length + 6) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
        have h12_step : 12000000 * (ls.length + 1) * (ls.length + 5) ^ 3 + 12000000 * (ls.length + 6) ^ 3 ≤
            12000000 * (ls.length + 1 + 1) * (ls.length + 1 + 5) ^ 3 := by
          have hge1 : (ls.length + 1) * (ls.length + 5) ^ 3 ≤ (ls.length + 1) * (ls.length + 6) ^ 3 :=
            Nat.mul_le_mul_left _ (by omega : (ls.length + 5) ^ 3 ≤ (ls.length + 6) ^ 3)
          calc 12000000 * (ls.length + 1) * (ls.length + 5) ^ 3 + 12000000 * (ls.length + 6) ^ 3
              = 12000000 * ((ls.length + 1) * (ls.length + 5) ^ 3) + 12000000 * (ls.length + 6) ^ 3 := by ring
            _ ≤ 12000000 * ((ls.length + 1) * (ls.length + 6) ^ 3) + 12000000 * (ls.length + 6) ^ 3 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left 12000000 hge1) _
            _ = 12000000 * (ls.length + 1 + 1) * (ls.length + 1 + 5) ^ 3 := by
                rw [show ls.length + 1 + 5 = ls.length + 6 by omega]; ring
        have h12_paren : 12000000 * ((ls.length + 1 + 1) * (ls.length + 1 + 5) ^ 3) =
            12000000 * (ls.length + 1 + 1) * (ls.length + 1 + 5) ^ 3 := by ring
        have hq_pow : 14000 * polyScale (pcrClausePoly R ls).support.card ls.length ≤ 378000 * (ls.length + 6) ^ 3 := by
          have hle : (ls.length + 4) ^ 3 ≤ (ls.length + 6) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        simp only [List.length_cons, AlgFormula.size] at *
        rw [show ls.length + 1 + 5 = ls.length + 6 by omega] at *
        omega)

private noncomputable def afPCRClauseAxiom {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (b : AlgFregeBuilder R (cnfToAlgAxioms R cnf)) (j : Nat) (hj : j < cnf.length) :
    AFRes b (polyAlg R (pcrVarMap R) (pcrClausePoly R (cnf[j]'hj))) (.const 0)
      (12100000 * (cnf[j].length + 5) ^ 4) :=
  let axs := cnfToAlgAxioms R cnf
  have hj' : j < axs.length := by simpa [axs, cnfToAlgAxioms] using hj
  have hax_eq : axs[j]'hj' = clauseToAlgFormula R (cnf[j]'hj) := by simp [axs, cnfToAlgAxioms]
  let r := (afSymmM (afPCRClauseAux b (cnf[j]'hj))).thenTransP fun b1 _ =>
    (afAxiom b1 j hj').cast hax_eq rfl
  r.weaken (by
    have hcl := clauseToAlgFormula_size_le R cnf[j]
    obtain ⟨hc, hd⟩ := pcrClausePoly_bounds (R := R) (cnf[j]'hj)
    have hm := Nat.mul_le_mul_right (5 * cnf[j].length + 4) hc
    have hp1 : (polyAlg R (pcrVarMap R) (pcrClausePoly R (cnf[j]'hj))).size ≤ 5 * cnf[j].length + 5 :=
      le_trans (polyAlg_size_le (pcrVarMap R) (pcrVarMap_size_le R) _ _ hd) (by omega)
    have h1pow : (cnf[j].length + 1) * (cnf[j].length + 5) ^ 3 ≤ (cnf[j].length + 5) ^ 4 := by
      calc (cnf[j].length + 1) * (cnf[j].length + 5) ^ 3
          ≤ (cnf[j].length + 5) * (cnf[j].length + 5) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (cnf[j].length + 5) ^ 4 := by ring
    have h4 : 625 ≤ (cnf[j].length + 5) ^ 4 := Nat.pow_le_pow_left (by omega : 5 ≤ cnf[j].length + 5) 4
    have h_lin4 : cnf[j].length + 5 ≤ (cnf[j].length + 5) ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
    have h12m : 12000000 * (cnf[j].length + 1) * (cnf[j].length + 5) ^ 3 ≤ 12000000 * (cnf[j].length + 5) ^ 4 := by
      calc 12000000 * (cnf[j].length + 1) * (cnf[j].length + 5) ^ 3
          = 12000000 * ((cnf[j].length + 1) * (cnf[j].length + 5) ^ 3) := by ring
        _ ≤ 12000000 * (cnf[j].length + 5) ^ 4 := Nat.mul_le_mul_left 12000000 h1pow
    have h12_sum : 12000000 * (cnf[j].length + 5) ^ 4 + 100000 * (cnf[j].length + 5) ^ 4 =
        12100000 * (cnf[j].length + 5) ^ 4 := by ring
    have hax_sz : (axs[j]'hj').size ≤ 5 * cnf[j].length + 4 := by rw [hax_eq]; omega
    dsimp only [axs] at hax_sz
    simp only [AlgFormula.size] at *; omega)

private noncomputable def afPCRTwinBoolAxiom {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms) (v : Fin n) :
    AFRes b (polyAlg R (pcrVarMap R) (twinBoolAx R v)) (.const 0) 1000000000 :=
  let xp : MvPolynomial (Fin (2 * n)) R := MvPolynomial.X (pcrVar v true)
  let xn : MvPolynomial (Fin (2 * n)) R := MvPolynomial.X (pcrVar v false)
  have hdxp : xp.totalDegree ≤ 1 := polyDeg_X_le _
  have hdxn : xn.totalDegree ≤ 1 := polyDeg_X_le _
  have hsum_deg : ((1 : R) • xp + (1 : R) • xn).totalDegree ≤ 1 :=
    le_trans (MvPolynomial.totalDegree_add _ _) (max_le (le_trans (MvPolynomial.totalDegree_smul_le _ _) hdxp)
      (le_trans (MvPolynomial.totalDegree_smul_le _ _) hdxn))
  have hsum_card : ((1 : R) • xp + (1 : R) • xn).support.card ≤ 2 := by
    simpa [one_smul, polySize] using (polySize_add_le xp xn).trans
      (Nat.add_le_add (polySize_X_le _) (polySize_X_le _))
  have htw_eq : (1 : R) • ((1 : R) • xp + (1 : R) • xn) + (-1 : R) • 1 = twinBoolAx R v := by
    rw [one_smul, one_smul, one_smul, neg_smul, one_smul, ← sub_eq_add_neg]; rfl
  let r0 := afSymmM (afPolyLincomb b (pcrVarMap R) (pcrVarMap_size_le R) (1 : R) (-1 : R)
    ((1 : R) • xp + (1 : R) • xn) 1 1 hsum_deg (by simp))
  let r1 := (r0.cast (by rw [htw_eq]) rfl).thenTransP fun b1 _ =>
    afCongrAddP
      ((afOneMul b1 _).thenTransP fun b2 _ =>
        (afSymmM (afPolyLincomb b2 (pcrVarMap R) (pcrVarMap_size_le R) (1 : R) 1 xp xn 1 hdxp hdxn)).thenTransP
          fun b3 _ => afCongrAddP
            ((afOneMul b3 _).thenTransP fun b4 _ =>
              (afPolyAlgXEq b4 (pcrVarMap R) (pcrVarMap_size_le R) (pcrVar v true)).cast rfl
                (by simp [pcrVarMap, pcrPol_pcrVar, pcrUnvar_pcrVar]))
            (fun b3 _ => (afOneMul b3 _).thenTransP fun b4 _ =>
              (afPolyAlgXEq b4 (pcrVarMap R) (pcrVarMap_size_le R) (pcrVar v false)).cast rfl
                (by simp [pcrVarMap, pcrPol_pcrVar, pcrUnvar_pcrVar])))
      (fun b1 _ => (afCongrMulP (afRefl b1 (.const (-1 : R)))
        (fun b2 _ => afPolyAlgOneEq b2 (pcrVarMap R) (pcrVarMap_size_le R))).thenTransP
          fun b2 _ => (afConstMul b2 (-1 : R) 1).thenTransP fun b3 _ =>
            ((afSymmM (afConstNeg b3 (1 : R))).cast (by rw [show (-1 * 1 : R) = -1 by ring]) rfl))
  let x := AlgFormula.var (R := R) v
  let r2 := r1.thenTransP fun b1 _ =>
    (afCongrAddP
      ((afCongrAddP (afRefl b1 x) (fun b2 _ => afAddComm b2 (.const 1) x.neg)).thenTransP fun b2 _ =>
        (afSymmM (afAddAssoc b2 x x.neg (.const 1))).thenTransP fun b3 _ =>
          (afCongrAddP (afAddNeg b3 x) (fun b4 _ => afRefl b4 (.const 1))).thenTransP fun b4 _ =>
            afZeroAdd b4 (.const 1))
      (fun b1 _ => afRefl b1 (AlgFormula.const (1 : R)).neg)).thenTransP fun b2 _ =>
        afAddNeg b2 (.const 1)
  r2.weaken (by
    have h1c : (1 : MvPolynomial (Fin (2 * n)) R).support.card ≤ 1 := by
      simpa [MvPolynomial.C_1, polySize] using polySize_C_le (R := R) (n := 2 * n) 1
    have htc : (twinBoolAx R v).support.card ≤ 3 := by
      rw [← htw_eq]; exact le_trans (polySize_add_le _ _) (Nat.add_le_add
        (le_trans (polySize_smul_le _ _) hsum_card) (le_trans (polySize_smul_le _ _) h1c))
    have htd : (twinBoolAx R v).totalDegree ≤ 1 := by
      rw [← htw_eq]; exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_smul_le _ _) hsum_deg)
        (le_trans (MvPolynomial.totalDegree_smul_le _ _) (by simp)))
    have hp1 := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) (twinBoolAx R v) htc htd
    have hps := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R)
      ((1 : R) • xp + (1 : R) • xn) hsum_card hsum_deg
    have hx1 := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) xp
      (by simpa [polySize] using polySize_X_le (pcrVar v true)) hdxp
    have hx2 := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) xn
      (by simpa [polySize] using polySize_X_le (pcrVar v false)) hdxn
    have h1 := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R)
      (1 : MvPolynomial (Fin (2 * n)) R)
      h1c (by simp : (1 : MvPolynomial (Fin (2 * n)) R).totalDegree ≤ 1)
    have hxc1 : xp.support.card ≤ 1 := by simpa [polySize] using polySize_X_le (pcrVar v true)
    have hxc2 : xn.support.card ≤ 1 := by simpa [polySize] using polySize_X_le (pcrVar v false)
    have hs1 : polyScale (((1 : R) • xp + (1 : R) • xn).support.card +
        (1 : MvPolynomial (Fin (2 * n)) R).support.card) 1 ≤ 15625 := by
      have := polyScale_mono (Nat.add_le_add hsum_card h1c) (le_refl 1)
      have eq1 : polyScale (2 + 1) 1 = 15625 := by simp [polyScale]
      omega
    have hs2 : polyScale (xp.support.card + xn.support.card) 1 ≤ 8000 := by
      have := polyScale_mono (Nat.add_le_add hxc1 hxc2) (le_refl 1)
      have eq1 : polyScale (1 + 1) 1 = 8000 := by simp [polyScale]
      omega
    have hs3 : polyScale 3 1 = 15625 := by simp [polyScale]
    have hs4 : polyScale 2 1 = 8000 := by simp [polyScale]
    have hs5 : polyScale 1 1 = 3375 := by simp [polyScale]
    have hp1' := hp1
    rw [← htw_eq] at hp1'
    have hx_sz : x.size = 1 := rfl
    simp only [AlgFormula.size] at *; omega)

private noncomputable def afPCRBoolStep {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgFormula R n)} (b : AlgFregeBuilder R axioms) (v : Fin (2 * n)) :
    AFRes b (polyAlg R (pcrVarMap R) (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) (.const 0) 1000000000 :=
  let xv : MvPolynomial (Fin (2 * n)) R := MvPolynomial.X v
  have hdx : xv.totalDegree ≤ 1 := polyDeg_X_le v
  have hdx2 : (xv * xv).totalDegree ≤ 2 :=
    le_trans (MvPolynomial.totalDegree_mul xv xv) (Nat.add_le_add hdx hdx)
  have hx2_eq : (1 : R) • (xv * xv) + (-1 : R) • xv = xv ^ 2 - xv := by
    rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, pow_two]
  let vm := pcrVarMap R v
  let r0 := (afSymmM (afPolyLincomb b (pcrVarMap R) (pcrVarMap_size_le R) (1 : R) (-1 : R)
    (xv * xv) xv 2 hdx2 (le_trans hdx (by omega)))).cast (by rw [hx2_eq]) rfl
  let r1 := r0.thenTransP fun b1 _ =>
    afCongrAddP
      ((afOneMul b1 _).thenTransP fun b2 _ =>
        (afSymmM (afPolyMulVar b2 (pcrVarMap R) (pcrVarMap_size_le R) v xv 1 hdx)).thenTransP
          fun b3 _ => afCongrMulP (afRefl b3 vm) (fun b4 _ => afPolyAlgXEq b4 (pcrVarMap R) (pcrVarMap_size_le R) v))
      (fun b1 _ => (afCongrMulP (afSymmM (afConstNeg b1 (1 : R)))
        (fun b2 _ => afPolyAlgXEq b2 (pcrVarMap R) (pcrVarMap_size_le R) v)).thenTransP
          fun b2 _ => (afNegMulLeft b2 (.const 1) vm).thenTransP fun b3 _ => afCongrNegM (afOneMul b3 vm))
  let rBool : ∀ (b' : AlgFregeBuilder R axioms), AFRes b' ((vm.mul vm).sub vm) (.const 0) 20000 :=
    fun b' => by
      cases hp : pcrPol v with
      | true =>
          have hvm : vm = .var (pcrUnvar v) := by simp [vm, pcrVarMap, hp]
          rw [hvm]
          exact ((afBool b' (pcrUnvar v)).chain fun b1 _ _ h => afSubEqZeroOfEq b1 h).weaken
            (by simp [AlgFormula.size])
      | false =>
          have hvm : vm = (AlgFormula.var (pcrUnvar v)).oneSub := by simp [vm, pcrVarMap, hp]
          rw [hvm]
          exact ((afBool b' (pcrUnvar v)).chain fun b1 _ _ h =>
            (afIdemOneSub b1 h).chain fun b2 _ _ hid => afSubEqZeroOfEq b2 hid).weaken
            (by simp [AlgFormula.size])
  (r1.thenTransP fun b1 _ => rBool b1).weaken (by
    have hc1 : xv.support.card ≤ 1 := by simpa [polySize] using polySize_X_le v
    have hc2 : (xv * xv).support.card ≤ 1 := by
      have := le_trans (polySize_mul_le xv xv) (Nat.mul_le_mul (polySize_X_le v) (polySize_X_le v))
      simpa [polySize] using this
    have hcd : (xv ^ 2 - xv).support.card ≤ 2 := by
      rw [← hx2_eq]; exact le_trans (polySize_add_le _ _) (Nat.add_le_add
        (le_trans (polySize_smul_le _ _) hc2) (le_trans (polySize_smul_le _ _) hc1))
    have hd3 : (xv ^ 2 - xv).totalDegree ≤ 2 := by
      rw [← hx2_eq]; exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
        (le_trans (MvPolynomial.totalDegree_smul_le _ _) hdx2)
        (le_trans (MvPolynomial.totalDegree_smul_le _ _) (le_trans hdx (by omega))))
    have hpa := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) (xv ^ 2 - xv) hcd hd3
    have hpx2 := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) (xv * xv) hc2 hdx2
    have hpx := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) xv hc1 hdx
    have ho : (polyAlg R (pcrVarMap R) (MvPolynomial.X v)).size ≤ 3376 := hpx
    have hs1 : polyScale ((xv * xv).support.card + xv.support.card) 2 ≤ 13824 := by
      have := polyScale_mono (Nat.add_le_add hc2 hc1) (le_refl 2)
      have eq1 : polyScale (1 + 1) 2 = 13824 := by decide
      omega
    have hs2 : polyScale xv.support.card 1 ≤ 3375 := by
      have := polyScale_mono hc1 (le_refl 1)
      have eq1 : polyScale 1 1 = 3375 := by simp [polyScale]
      omega
    have hs3 : polyScale 2 2 = 13824 := by simp [polyScale]
    have hs4 : polyScale 1 2 = 5832 := by simp [polyScale]
    have hs5 : polyScale 1 1 = 3375 := by simp [polyScale]
    have hvm4 := pcrVarMap_size_le R v
    have hxv_eq : MvPolynomial.X v ^ 2 - MvPolynomial.X v = xv ^ 2 - xv := rfl
    have hmx_eq : MvPolynomial.X v * xv = xv * xv := rfl
    dsimp only [vm] at *
    rw [hxv_eq, hmx_eq, hx2_eq] at *
    simp only [AlgFormula.size] at *
    omega)

private theorem list_mem_map_sum_le {α : Type} (f : α → Nat) {x : α} :
    ∀ {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum
  | [], h => nomatch h
  | a :: as, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · simp
      · have := list_mem_map_sum_le f h'; simp; omega

private structure PCRSimState {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf))
    (prev : List (MvPolynomial (Fin (2 * n)) R)) where
  b : AlgFregeBuilder R (cnfToAlgAxioms R cnf)
  bpref : b0.IsPrefix b
  zeroIdx : Nat
  zeroEq : b.HasEq zeroIdx (.const 0) (.const 0)
  idxs : List Nat
  hlen : idxs.length = prev.length
  hdeg : ∀ p ∈ prev, p.totalDegree ≤ cnfSize cnf + 2 + (prev.map polySize).sum
  hspec : ∀ (k : Nat) (hk : k < prev.length),
    b.HasEq (idxs[k]'(hlen ▸ hk)) (polyAlg R (pcrVarMap R) prev[k]) (.const 0)

private theorem pcLinesAux_append_sum {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    ∀ (prev : List (MvPolynomial (Fin n) R)) (tail : List (PCStep R n)),
      ∃ suff, pcLinesAux axioms prev tail = prev ++ suff ∧
        (prev.map polySize).sum ≤ ((pcLinesAux axioms prev tail).map polySize).sum
  | prev, [] => ⟨[], by simp [pcLinesAux], le_refl _⟩
  | prev, s :: rest => by
      obtain ⟨suff, hs, hle⟩ := pcLinesAux_append_sum axioms (prev ++ [pcEvalStep axioms prev s]) rest
      refine ⟨pcEvalStep axioms prev s :: suff, ?_, ?_⟩
      · simpa [pcLinesAux, List.append_assoc] using hs
      · have h1 : (prev.map polySize).sum ≤ ((prev ++ [pcEvalStep axioms prev s]).map polySize).sum := by simp
        exact le_trans h1 hle

private noncomputable def pcrGetLine {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)}
    {prev : List (MvPolynomial (Fin (2 * n)) R)} (st : PCRSimState cnf b0 prev)
    {S_cap : Nat} (hcard : ∀ p ∈ prev, p.support.card ≤ S_cap) (idx : Nat) :
    { eqIdx : Nat // st.b.HasEq eqIdx (polyAlg R (pcrVarMap R) (prev.getD idx 0)) (.const 0) ∧
      (prev.getD idx 0).support.card ≤ S_cap ∧
      (prev.getD idx 0).totalDegree ≤ cnfSize cnf + 2 + (prev.map polySize).sum } :=
  if h : idx < prev.length then
    ⟨st.idxs[idx]'(st.hlen ▸ h),
      by simpa [List.getD, h] using st.hspec idx h,
      by simpa [List.getD, h] using hcard _ (List.getElem_mem h),
      by simpa [List.getD, h] using st.hdeg _ (List.getElem_mem h)⟩
  else
    ⟨st.zeroIdx,
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none,
           polyOnList_zero_eq]
         exact st.zeroEq,
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]; simp,
      by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]; simp⟩

private noncomputable def pcrStepCompile {R : Type} [CommRing R] {n : Nat} {cnf : CNF n} {S_cap : Nat}
    {b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)}
    (prev : List (MvPolynomial (Fin (2 * n)) R)) (st : PCRSimState cnf b0 prev) (s : PCStep R (2 * n))
    (hs_sum : ((prev ++ [pcEvalStep (pcrAxioms R cnf) prev s]).map polySize).sum ≤ S_cap) :
    { st' : PCRSimState cnf b0 (prev ++ [pcEvalStep (pcrAxioms R cnf) prev s]) //
      st'.b.size + (S_cap - ((prev ++ [pcEvalStep (pcrAxioms R cnf) prev s]).map polySize).sum) *
        (100000 * polyScale (2 * S_cap) (cnfSize cnf + S_cap + 2) +
          12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000) ≤
      st.b.size + (S_cap - (prev.map polySize).sum) *
        (100000 * polyScale (2 * S_cap) (cnfSize cnf + S_cap + 2) +
          12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000) } := by
  let axioms := pcrAxioms R cnf
  let pNext := pcEvalStep axioms prev s
  let D_cap := cnfSize cnf + S_cap + 2
  let StepB := 100000 * polyScale (2 * S_cap) (cnfSize cnf + S_cap + 2) +
    12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000
  have hprev_sum : (prev.map polySize).sum ≤ S_cap := by
    simp only [List.map_append, List.sum_append] at hs_sum; omega
  have hp_card : ∀ p ∈ prev, p.support.card ≤ S_cap := fun p hp =>
    le_trans (list_mem_map_sum_le polySize hp) hprev_sum
  by_cases hp0 : pNext = 0
  · refine ⟨{
        b := st.b, bpref := st.bpref, zeroIdx := st.zeroIdx, zeroEq := st.zeroEq,
        idxs := st.idxs ++ [st.zeroIdx], hlen := by simp [st.hlen],
        hdeg := fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact le_trans (st.hdeg p h1) (by simp)
          · rw [List.mem_singleton.mp h2]
            change (pcEvalStep axioms prev s).totalDegree ≤ _
            rw [show pcEvalStep axioms prev s = 0 from hp0]; simp
        hspec := fun k hk => by
          have hst_len := st.hlen
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hk' : k < prev.length
          · simp only [List.getElem_append_left (by omega : k < st.idxs.length), List.getElem_append_left hk']
            exact st.hspec k hk'
          · have hkeq : k = prev.length := by omega
            subst hkeq
            let idxs' := st.idxs ++ [st.zeroIdx]
            have hidx_eq : idxs'[prev.length]'(by simp [idxs', st.hlen]) = st.zeroIdx := by
              dsimp only [idxs']
              rw [List.getElem_append_right (by simp [st.hlen])]; simp [st.hlen]
            let prev' := prev ++ [pcEvalStep axioms prev s]
            have hpeq : prev'[prev.length]'(by simp [prev']) = 0 := by
              dsimp only [prev']
              rw [List.getElem_append_right (le_refl _)]; simp; exact hp0
            change st.b.HasEq (idxs'[prev.length]'(by simp [idxs', st.hlen]))
              (polyAlg R (pcrVarMap R) (prev'[prev.length]'(by simp [prev']))) (.const 0)
            rw [hidx_eq, hpeq, polyOnList_zero_eq]; exact st.zeroEq }, ?_⟩
    have hps0 : polySize pNext = 0 := by simp [hp0, polySize]
    dsimp only [pNext, axioms] at hps0 ⊢
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    change st.b.size + (S_cap - ((prev.map polySize).sum + polySize (pcEvalStep (pcrAxioms R cnf) prev s))) *
      StepB ≤ _
    rw [hps0, Nat.add_zero]
  · have hpos : 1 ≤ polySize pNext := Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hp0)
    have hrem : (S_cap - ((prev ++ [pNext]).map polySize).sum) + 1 ≤ S_cap - (prev.map polySize).sum := by
      dsimp only [pNext, axioms] at hpos hs_sum ⊢
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hs_sum ⊢; omega
    have hres : { r : AFRes st.b (polyAlg R (pcrVarMap R) pNext) (.const 0) StepB //
        pNext.totalDegree ≤ cnfSize cnf + 2 + ((prev ++ [pNext]).map polySize).sum } := by
      cases hs : s with
      | axiomStep j =>
          have hpn : pNext = axioms.getD j 0 := by
            dsimp only [pNext]; rw [hs, PNP.AlgebraicProofCore.pcEvalStep.eq_def]
          by_cases hj1 : j < cnf.length
          · have hpeq : pNext = pcrClausePoly R (cnf[j]'hj1) := by
              rw [hpn]; dsimp only [axioms, pcrAxioms]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
                List.getElem_append_left (by simp; exact hj1), List.getElem_map]
            have hlt : cnf[j].length + 1 ≤ cnfSize cnf := length_lt_cnfSize (List.getElem_mem hj1)
            have hdeg : pNext.totalDegree ≤ cnfSize cnf + 2 + ((prev ++ [pNext]).map polySize).sum := by
              rw [hpeq]; exact le_trans (pcrClausePoly_bounds (R := R) _).2 (by omega)
            refine ⟨(afPCRClauseAxiom st.b j hj1).cast (by rw [hpeq]) rfl |>.weaken ?_, hdeg⟩
            have hp4 : (cnf[j].length + 5) ^ 4 ≤ (cnfSize cnf + 6) ^ 4 := Nat.pow_le_pow_left (by omega) 4
            have := Nat.mul_le_mul_left 12100000 hp4; dsimp only [StepB]; omega
          · by_cases hj2 : j < axioms.length
            · have hk : j - cnf.length < n := by
                simp only [axioms, pcrAxioms, List.length_append, List.length_map, List.length_finRange] at hj2
                omega
              have hpeq : pNext = twinBoolAx R ⟨j - cnf.length, hk⟩ := by
                have hj2' : j < (cnf.map (pcrClausePoly R) ++ (List.finRange n).map (twinBoolAx R)).length := hj2
                rw [hpn]; dsimp only [axioms, pcrAxioms]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2', Option.getD_some,
                  List.getElem_append_right (by simp; omega : (cnf.map (pcrClausePoly R)).length ≤ j),
                  List.getElem_map, List.getElem_finRange]
                congr 1; ext; simp
              have hdeg : pNext.totalDegree ≤ cnfSize cnf + 2 + ((prev ++ [pNext]).map polySize).sum := by
                have htd : (twinBoolAx R ⟨j - cnf.length, hk⟩).totalDegree ≤ 1 := by
                  rw [twinBoolAx, sub_eq_add_neg, ← neg_one_smul R (1 : MvPolynomial (Fin (2 * n)) R)]
                  have hx1 : (MvPolynomial.X (pcrVar (⟨j - cnf.length, hk⟩ : Fin n) true) :
                      MvPolynomial (Fin (2 * n)) R).totalDegree ≤ 1 := by
                    simpa [polyDeg] using polyDeg_X_le (R := R) _
                  have hx2 : (MvPolynomial.X (pcrVar (⟨j - cnf.length, hk⟩ : Fin n) false) :
                      MvPolynomial (Fin (2 * n)) R).totalDegree ≤ 1 := by
                    simpa [polyDeg] using polyDeg_X_le (R := R) _
                  have hone_deg : ((1 : MvPolynomial (Fin (2 * n)) R).totalDegree) = 0 := by simp
                  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
                    (le_trans (MvPolynomial.totalDegree_add _ _) (max_le hx1 hx2))
                    (le_trans (MvPolynomial.totalDegree_smul_le (-1 : R) (1 : MvPolynomial (Fin (2 * n)) R))
                      (by rw [hone_deg]; exact Nat.zero_le 1)))
                rw [hpeq]; omega
              refine ⟨(afPCRTwinBoolAxiom st.b ⟨j - cnf.length, hk⟩).cast (by rw [hpeq]) rfl |>.weaken ?_, hdeg⟩
              dsimp only [StepB]; omega
            · exact absurd (by simp [hpn, List.getD, Nat.le_of_not_lt hj2]) hp0
      | boolStep v =>
          have hpn : pNext = MvPolynomial.X v ^ 2 - MvPolynomial.X v := by
            dsimp only [pNext]; rw [hs, PNP.AlgebraicProofCore.pcEvalStep.eq_def]
          have hdeg : pNext.totalDegree ≤ cnfSize cnf + 2 + ((prev ++ [pNext]).map polySize).sum := by
            rw [hpn, sub_eq_add_neg, pow_two, ← neg_one_smul R (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) R)]
            have h1 := polyDeg_X_le (R := R) (n := 2 * n) v
            dsimp only [polyDeg] at h1
            have h2 := le_trans (MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) R)
              (MvPolynomial.X v)) (Nat.add_le_add h1 h1)
            have h3 := le_trans (MvPolynomial.totalDegree_add _ _) (max_le h2
              (le_trans (MvPolynomial.totalDegree_smul_le (-1 : R) (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) R))
                (by omega)))
            omega
          refine ⟨(afPCRBoolStep st.b v).cast (by rw [hpn]) rfl |>.weaken ?_, hdeg⟩
          dsimp only [StepB]; omega
      | lincomb a idx₁ c idx₂ =>
          have hpn : pNext = a • prev.getD idx₁ 0 + c • prev.getD idx₂ 0 := by
            dsimp only [pNext]; rw [hs, PNP.AlgebraicProofCore.pcEvalStep.eq_def]
          let p₁ := prev.getD idx₁ 0; let p₂ := prev.getD idx₂ 0
          let g₁ := pcrGetLine st hp_card idx₁; let g₂ := pcrGetLine st hp_card idx₂
          have hp₁_deg : p₁.totalDegree ≤ D_cap := le_trans g₁.2.2.2 (by dsimp only [D_cap]; omega)
          have hp₂_deg : p₂.totalDegree ≤ D_cap := le_trans g₂.2.2.2 (by dsimp only [D_cap]; omega)
          have hdeg : pNext.totalDegree ≤ cnfSize cnf + 2 + ((prev ++ [pNext]).map polySize).sum := by
            have hsum_le : (prev.map polySize).sum ≤ ((prev ++ [pNext]).map polySize).sum := by simp
            have hg1d := g₁.2.2.2; have hg2d := g₂.2.2.2
            rw [hpn] at hsum_le ⊢
            exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le
              (le_trans (MvPolynomial.totalDegree_smul_le a (prev.getD idx₁ 0)) (by omega))
              (le_trans (MvPolynomial.totalDegree_smul_le c (prev.getD idx₂ 0)) (by omega)))
          let rA := afSymmM (afPolyLincomb st.b (pcrVarMap R) (pcrVarMap_size_le R) a c p₁ p₂
            D_cap hp₁_deg hp₂_deg)
          let rB := rA.thenTransP fun b1 hp1 =>
            let r1 := afIdealMul b1 (.const a) (g₁.2.1.mono hp1)
            r1.chain fun b2 hp2 _ hr1 =>
              let r2 := afIdealMul b2 (.const c) ((g₂.2.1.mono hp1).mono hp2)
              r2.chain fun b3 hp3 _ hr2 => afIdealAdd b3 (hr1.mono hp3) hr2
          refine ⟨(rB.cast (by rw [← hpn]) rfl).weaken ?_, hdeg⟩
          let PS := polyScale (2 * S_cap) (cnfSize cnf + S_cap + 2)
          have hPS_ge := polyScale_ge_512 (2 * S_cap) (cnfSize cnf + S_cap + 2)
          have hg1c := g₁.2.2.1; have hg2c := g₂.2.2.1
          have hps_lin : polyScale (p₁.support.card + p₂.support.card) D_cap ≤ PS :=
            polyScale_mono (by dsimp only [p₁, p₂, polySize] at hg1c hg2c ⊢; omega) (by dsimp only [D_cap]; omega)
          have hp1_s : (polyAlg R (pcrVarMap R) p₁).size ≤ PS + 1 :=
            le_trans (polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) p₁
              (by dsimp only [p₁, polySize] at hg1c ⊢; omega : p₁.support.card ≤ 2 * S_cap)
              (by dsimp only [D_cap] at hp₁_deg; omega)) (by omega)
          have hp2_s : (polyAlg R (pcrVarMap R) p₂).size ≤ PS + 1 :=
            le_trans (polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) p₂
              (by dsimp only [p₂, polySize] at hg2c ⊢; omega : p₂.support.card ≤ 2 * S_cap)
              (by dsimp only [D_cap] at hp₂_deg; omega)) (by omega)
          have hN_c : (a • p₁ + c • p₂).support.card ≤ 2 * S_cap := by
            dsimp only [p₁, p₂]
            have h1 := le_trans (polySize_add_le (a • prev.getD idx₁ 0) (c • prev.getD idx₂ 0))
              (Nat.add_le_add (le_trans (polySize_smul_le a (prev.getD idx₁ 0)) hg1c)
                (le_trans (polySize_smul_le c (prev.getD idx₂ 0)) hg2c))
            dsimp only [polySize] at h1
            omega
          have hN_d : (a • p₁ + c • p₂).totalDegree ≤ cnfSize cnf + S_cap + 2 :=
            le_trans (MvPolynomial.totalDegree_add _ _) (max_le
              (le_trans (MvPolynomial.totalDegree_smul_le _ _) (by dsimp only [D_cap] at hp₁_deg; omega))
              (le_trans (MvPolynomial.totalDegree_smul_le _ _) (by dsimp only [D_cap] at hp₂_deg; omega)))
          have hpN_s := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) (a • p₁ + c • p₂) hN_c hN_d
          dsimp only [StepB, PS, p₁, p₂, AlgFormula.size] at *
          omega
      | mulVar idx v =>
          have hpn : pNext = MvPolynomial.X v * prev.getD idx 0 := by
            dsimp only [pNext]; rw [hs, PNP.AlgebraicProofCore.pcEvalStep.eq_def]
          have hidx : idx < prev.length := by
            by_contra hlt
            exact hp0 (by simp [hpn, List.getD, Nat.le_of_not_lt hlt])
          let p₁ := prev[idx]'hidx
          have hp₁_deg : p₁.totalDegree ≤ D_cap :=
            le_trans (st.hdeg p₁ (List.getElem_mem hidx)) (by dsimp only [D_cap]; omega)
          have hp₁_c : p₁.support.card ≤ S_cap := hp_card p₁ (List.getElem_mem hidx)
          have hpeq : pNext = MvPolynomial.X v * p₁ := by
            simpa [p₁, List.getD, hidx] using hpn
          have hdeg : pNext.totalDegree ≤ cnfSize cnf + 2 + ((prev ++ [pNext]).map polySize).sum := by
            have hd1 := st.hdeg p₁ (List.getElem_mem hidx)
            have hx1 := polyDeg_X_le (R := R) v
            dsimp only [polyDeg] at hx1
            have hsum_pos : (prev.map polySize).sum + 1 ≤ ((prev ++ [pNext]).map polySize).sum := by
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
            rw [hpeq] at hsum_pos ⊢
            exact le_trans (MvPolynomial.totalDegree_mul _ _) (le_trans (Nat.add_le_add hx1 hd1) (by omega))
          let rA := afSymmM (afPolyMulVar st.b (pcrVarMap R) (pcrVarMap_size_le R) v p₁ D_cap hp₁_deg)
          let rB := rA.thenTransP fun b1 hp1 =>
            afIdealMul b1 (pcrVarMap R v) ((st.hspec idx hidx).mono hp1)
          refine ⟨(rB.cast (by rw [← hpeq]) rfl).weaken ?_, hdeg⟩
          let PS := polyScale (2 * S_cap) (cnfSize cnf + S_cap + 2)
          have hPS_ge := polyScale_ge_512 (2 * S_cap) (cnfSize cnf + S_cap + 2)
          have hps_mv : polyScale p₁.support.card D_cap ≤ PS :=
            polyScale_mono (by omega) (by dsimp only [D_cap]; omega)
          have hp1_s : (polyAlg R (pcrVarMap R) p₁).size ≤ PS + 1 :=
            le_trans (polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) p₁
              (by omega : p₁.support.card ≤ 2 * S_cap)
              (by dsimp only [D_cap] at hp₁_deg; omega)) (by omega)
          have hq_c : (MvPolynomial.X v * p₁).support.card ≤ 2 * S_cap := by
            have hx1 := polySize_X_le (R := R) v
            dsimp only [polySize] at hx1 ⊢
            have hmul := polySize_mul_le (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) R) p₁
            dsimp only [polySize] at hmul
            have := Nat.mul_le_mul hx1 hp₁_c
            omega
          have hq_d : (MvPolynomial.X v * p₁).totalDegree ≤ cnfSize cnf + S_cap + 2 := by
            have hx1 := polyDeg_X_le (R := R) v
            dsimp only [polyDeg] at hx1
            have hd1 := st.hdeg p₁ (List.getElem_mem hidx)
            have hsum_rem : (prev.map polySize).sum + 1 ≤ S_cap := by
              dsimp only [pNext, axioms] at hpos hs_sum
              simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hs_sum
              omega
            have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial (Fin (2 * n)) R) p₁
            omega
          have hq_s := polyAlg_size_polyScale (pcrVarMap R) (pcrVarMap_size_le R) (MvPolynomial.X v * p₁) hq_c hq_d
          have hv4 := pcrVarMap_size_le R v
          rw [hpeq] at hpos
          dsimp only [StepB, PS, D_cap, AlgFormula.size] at *
          omega
    let rFin := hres.1
    refine ⟨{
        b := rFin.b, bpref := st.bpref.trans rFin.pref,
        zeroIdx := st.zeroIdx, zeroEq := st.zeroEq.mono rFin.pref,
        idxs := st.idxs ++ [rFin.idx], hlen := by simp [st.hlen],
        hdeg := fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact le_trans (st.hdeg p h1) (by simp)
          · rw [List.mem_singleton.mp h2]; exact hres.2
        hspec := fun k hk => by
          have hst_len := st.hlen
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hk' : k < prev.length
          · simp only [List.getElem_append_left (by omega : k < st.idxs.length), List.getElem_append_left hk']
            exact (st.hspec k hk').mono rFin.pref
          · have hkeq : k = prev.length := by omega
            subst hkeq
            let idxs' := st.idxs ++ [rFin.idx]
            have hidx_eq : idxs'[prev.length]'(by simp [idxs', st.hlen]) = rFin.idx := by
              dsimp only [idxs']
              rw [List.getElem_append_right (by simp [st.hlen])]; simp [st.hlen]
            let prev' := prev ++ [pcEvalStep axioms prev s]
            have hpeq : prev'[prev.length]'(by simp [prev']) = pNext := by
              dsimp only [prev']
              rw [List.getElem_append_right (le_refl _)]; simp [pNext]
            change rFin.b.HasEq (idxs'[prev.length]'(by simp [idxs', st.hlen]))
              (polyAlg R (pcrVarMap R) (prev'[prev.length]'(by simp [prev']))) (.const 0)
            rw [hidx_eq, hpeq]; exact rFin.hasEq }, ?_⟩
    have hsb := rFin.size_le
    have hmul_rem : (S_cap - ((prev ++ [pNext]).map polySize).sum) * StepB + StepB ≤
        (S_cap - (prev.map polySize).sum) * StepB := by
      calc (S_cap - ((prev ++ [pNext]).map polySize).sum) * StepB + StepB
          = ((S_cap - ((prev ++ [pNext]).map polySize).sum) + 1) * StepB := by ring
        _ ≤ (S_cap - (prev.map polySize).sum) * StepB := Nat.mul_le_mul_right StepB hrem
    dsimp only [StepB, pNext, axioms] at hsb hmul_rem ⊢; omega

private noncomputable def pcrStepsCompile {R : Type} [CommRing R] {n : Nat} {cnf : CNF n} (S_cap : Nat)
    {b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)} :
    ∀ (prev : List (MvPolynomial (Fin (2 * n)) R)) (st : PCRSimState cnf b0 prev)
      (tail : List (PCStep R (2 * n))),
      ((pcLinesAux (pcrAxioms R cnf) prev tail).map polySize).sum ≤ S_cap →
      { st' : PCRSimState cnf b0 (pcLinesAux (pcrAxioms R cnf) prev tail) //
        st'.b.size + (S_cap - ((pcLinesAux (pcrAxioms R cnf) prev tail).map polySize).sum) *
          (100000 * polyScale (2 * S_cap) (cnfSize cnf + S_cap + 2) +
            12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000) ≤
        st.b.size + (S_cap - (prev.map polySize).sum) *
          (100000 * polyScale (2 * S_cap) (cnfSize cnf + S_cap + 2) +
            12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000) }
  | _, st, [], _ => ⟨st, le_refl _⟩
  | prev, st, s :: rest, htot => by
      dsimp only [pcLinesAux] at htot
      have hmid_le : ((prev ++ [pcEvalStep (pcrAxioms R cnf) prev s]).map polySize).sum ≤ S_cap :=
        le_trans (pcLinesAux_append_sum (pcrAxioms R cnf)
          (prev ++ [pcEvalStep (pcrAxioms R cnf) prev s]) rest).choose_spec.2 htot
      let step1 := pcrStepCompile prev st s hmid_le
      let rest1 := pcrStepsCompile S_cap (prev ++ [pcEvalStep (pcrAxioms R cnf) prev s]) step1.1 rest htot
      exact ⟨rest1.1, le_trans rest1.2 step1.2⟩

private def afFinishProof {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    {B : Nat} (r : AFRes (AlgFregeBuilder.empty R axioms) (.const 1) (.const 0) B) :
    { π : AlgFregeProof R axioms // π.size ≤ B + 20 } :=
  let rRefl := afRefl r.b (.const 0)
  let rFin := afTrans rRefl.b (r.hasEq.mono rRefl.pref) rRefl.hasEq
  ⟨rFin.toProof (by simp [rFin, afTrans, afPushLine]), by
    have h1 := r.size_le; have h2 := rRefl.size_le; have h3 := rFin.size_le
    dsimp only [AFRes.toProof]
    simp only [AlgFregeProof.size, AlgFregeBuilder.size, AlgFregeBuilder.empty,
      List.map_nil, List.sum_nil, AlgFormula.size] at h1 h2 h3 ⊢
    omega⟩

/-- **`PCR` `p`-Simulates in `AlgFrege` (`pcr_p_simulates_in_algFrege`):**
Over every nontrivial commutative ring `R`, `algFregeCNFSystem R` `p`-simulates `pcrCNFSystem R`. -/
theorem pcr_p_simulates_in_algFrege (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (algFregeCNFSystem R) (pcrCNFSystem R) := by
  refine ⟨3000000000, 7, fun {n cnf} π => ?_⟩
  change PCRProof R cnf at π
  let b0 := AlgFregeBuilder.empty R (cnfToAlgAxioms R cnf)
  let rZero := afRefl b0 (.const 0)
  let st0 : PCRSimState cnf rZero.b [] :=
    { b := rZero.b, bpref := AlgFregeBuilder.IsPrefix.refl _,
      zeroIdx := rZero.idx, zeroEq := rZero.hasEq, idxs := [], hlen := rfl,
      hdeg := (fun _ h => nomatch h), hspec := (fun _ hk => nomatch hk) }
  have hsum_le : ((pcLines (pcrAxioms R cnf) π.steps).map polySize).sum ≤ π.size := by
    dsimp only [PCProof.size]; omega
  let comp := pcrStepsCompile π.size [] st0 π.steps hsum_le
  let lines := pcLines (pcrAxioms R cnf) π.steps
  have hlast_one : lines.getLast? = some 1 := π.last_one
  have hne : lines ≠ [] := by intro h; simp [h] at hlast_one
  have hk_lt : lines.length - 1 < lines.length := Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne) one_pos
  have hlast_eq : lines[lines.length - 1]'hk_lt = 1 := by
    rw [← Option.some_inj, ← List.getLast_eq_getElem hne, ← List.getLast?_eq_some_getLast hne]
    exact hlast_one
  have h1eq0 : comp.1.b.HasEq (comp.1.idxs[lines.length - 1]'(comp.1.hlen ▸ hk_lt))
      (polyAlg R (pcrVarMap R) (1 : MvPolynomial (Fin (2 * n)) R)) (.const 0) := by
    have h0 := comp.1.hspec (lines.length - 1) hk_lt
    change comp.1.b.HasEq (comp.1.idxs[lines.length - 1]'(comp.1.hlen ▸ hk_lt))
      (polyAlg R (pcrVarMap R) lines[lines.length - 1]) (.const 0) at h0
    rwa [hlast_eq] at h0
  let r1 := (afSymmM (afPolyAlgOneEq comp.1.b (pcrVarMap R) (pcrVarMap_size_le R))).thenTransP
    fun b1 hp1 => afUseEq b1 (h1eq0.mono hp1)
  have hr1_pref : AFRes b0 (.const 1) (.const 0)
      (rZero.b.size + π.size * (100000 * polyScale (2 * π.size) (cnfSize cnf + π.size + 2) +
        12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000) + 25000000) :=
    { b := r1.b, idx := r1.idx, pref := rZero.pref.trans (comp.1.bpref.trans r1.pref), hasEq := r1.hasEq,
      size_le := by
        have hcomp := comp.2; have h1 := r1.size_le
        have hcomp' : comp.1.b.size ≤ rZero.b.size + π.size *
            (100000 * polyScale (2 * π.size) (cnfSize cnf + π.size + 2) +
              12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000) := by
          dsimp only [st0] at hcomp
          simp only [List.map_nil, List.sum_nil, Nat.sub_zero] at hcomp; omega
        have hsz : (polyAlg R (pcrVarMap R) (1 : MvPolynomial (Fin (2 * n)) R)).size ≤ 6 := by
          have := polyAlg_size_le (pcrVarMap R) (pcrVarMap_size_le R)
            (1 : MvPolynomial (Fin (2 * n)) R) 0 (by simp)
          have hc : (1 : MvPolynomial (Fin (2 * n)) R).support.card ≤ 1 := by
            rw [← MvPolynomial.C_1 (R := R)]; exact polySize_C_le (R := R) 1
          have : (1 : MvPolynomial (Fin (2 * n)) R).support.card * 4 ≤ 4 := by omega
          omega
        dsimp only [b0] at *; simp only [AlgFormula.size] at *; omega }
  let fin := afFinishProof hr1_pref
  refine ⟨fin.1, ?_⟩
  let Z := π.size + cnfSize cnf + n + 2
  have hS1 : 1 ≤ π.size := by dsimp only [PCProof.size]; omega
  have hZ1 : 1 ≤ Z := by omega
  have hz1 : 2 * π.size + 2 ≤ 2 * Z := by omega
  have hz2 : cnfSize cnf + π.size + 6 ≤ 3 * Z := by omega
  have hz3 : cnfSize cnf + 6 ≤ 3 * Z := by omega
  have hps_le : polyScale (2 * π.size) (cnfSize cnf + π.size + 2) ≤ 216 * Z ^ 6 := by
    have h1 : (2 * π.size + 2) ^ 3 ≤ 8 * Z ^ 3 := by
      have := Nat.pow_le_pow_left hz1 3; rw [Nat.mul_pow] at this; exact this
    have h2 : (cnfSize cnf + π.size + 2 + 4) ^ 3 ≤ 27 * Z ^ 3 := by
      have := Nat.pow_le_pow_left (by omega : cnfSize cnf + π.size + 2 + 4 ≤ 3 * Z) 3
      rw [Nat.mul_pow] at this; exact this
    calc polyScale (2 * π.size) (cnfSize cnf + π.size + 2)
        ≤ (8 * Z ^ 3) * (27 * Z ^ 3) := Nat.mul_le_mul h1 h2
      _ = 216 * Z ^ 6 := by ring
  have h4c : (cnfSize cnf + 6) ^ 4 ≤ 81 * Z ^ 4 := by
    have := Nat.pow_le_pow_left hz3 4; rw [Nat.mul_pow] at this; exact this
  have hZ46 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by omega)
  have h1Z6 : 1 ≤ Z ^ 6 := Nat.one_le_pow _ _ hZ1
  have h1Z7 : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ hZ1
  have hStep : 100000 * polyScale (2 * π.size) (cnfSize cnf + π.size + 2) +
      12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000 ≤ 2100000000 * Z ^ 6 := by
    have : 100000 * polyScale (2 * π.size) (cnfSize cnf + π.size + 2) ≤ 21600000 * Z ^ 6 := by omega
    have : 12100000 * (cnfSize cnf + 6) ^ 4 ≤ 980100000 * Z ^ 6 := by
      have := Nat.mul_le_mul_left 12100000 (le_trans h4c (Nat.mul_le_mul_left 81 hZ46)); omega
    omega
  have hprod : π.size * (100000 * polyScale (2 * π.size) (cnfSize cnf + π.size + 2) +
      12100000 * (cnfSize cnf + 6) ^ 4 + 1000000000) ≤ 2100000000 * Z ^ 7 := by
    calc π.size * _ ≤ Z * (2100000000 * Z ^ 6) := Nat.mul_le_mul (by omega) hStep
      _ = 2100000000 * Z ^ 7 := by ring
  have hrz : rZero.b.size ≤ 5 := by
    have hle : rZero.b.size ≤ b0.size + (2 * 1 + 1) := rZero.size_le
    have h0 : b0.size = 0 := by simp [b0, AlgFregeBuilder.size, AlgFregeBuilder.empty]
    omega
  have hfin := fin.2
  change fin.1.size ≤ 3000000000 * Z ^ 7
  omega

private def phpPCLineToAlgCore {R : Type} [CommRing R] {n : Nat}
    (l : PNP.PolynomialCalculusPHP.PCLine R n) : PCStep R n :=
  match l.rule with
  | .zeroStep => .lincomb 0 0 0 0
  | .axiomStep idx => .axiomStep idx
  | .boolStep v => .boolStep v
  | .linCombStep a c i j => .lincomb a i c j
  | .mulVarStep v i => .mulVar i v

private theorem phpLinesAux_eq {R : Type} [CommRing R] {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (SparsePoly R n)) (acc : List (MvPolynomial (Fin n) R))
      (ls : List (PNP.PolynomialCalculusPHP.PCLine R n)),
      acc = prev.map PNP.PolynomialCalculusPHP.sparsePolyToMvPoly →
      PNP.PolynomialCalculusPHP.PCValid (cnfToPolySystem R cnf) prev ls →
      pcLinesAux (cnf.map (clausePoly R)) acc (ls.map phpPCLineToAlgCore) =
        (prev ++ ls.map PNP.PolynomialCalculusPHP.PCLine.poly).map
          PNP.PolynomialCalculusPHP.sparsePolyToMvPoly
  | prev, acc, [], hacc, _ => by simp [pcLinesAux, hacc]
  | prev, acc, l :: ls, hacc, ⟨hvl, hrest⟩ => by
      have heval : pcEvalStep (cnf.map (clausePoly R)) acc (phpPCLineToAlgCore l) =
          PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly := by
        cases hrule : l.rule with
        | zeroStep =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hvl
            rw [hrule] at hvl
            rw [phpPCLineToAlgCore, hrule]; dsimp only
            rw [PNP.AlgebraicProofCore.pcEvalStep.eq_def]
            simp [hvl]
        | axiomStep idx =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hvl
            rw [hrule] at hvl
            obtain ⟨hidx, hpoly⟩ := hvl
            have hidx' : idx < cnf.length := by simpa [cnfToPolySystem] using hidx
            rw [phpPCLineToAlgCore, hrule]; dsimp only
            rw [hpoly, PNP.AlgebraicProofCore.pcEvalStep.eq_def]; dsimp only
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; exact hidx'), Option.getD_some, List.getElem_map]
            simp only [cnfToPolySystem, List.getElem_map]
            exact (evalHom_clauseToCircuit_mv (R := R) cnf[idx]).symm
        | boolStep v =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hvl
            rw [hrule] at hvl
            rw [phpPCLineToAlgCore, hrule]; dsimp only
            rw [hvl, PNP.AlgebraicProofCore.pcEvalStep.eq_def]; dsimp only
            rw [PNP.PolynomialCalculusPHP.toMvPoly_boolAxiomCircuit]
        | linCombStep a c i j =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hvl
            rw [hrule] at hvl
            obtain ⟨hi, hj, hpoly⟩ := hvl
            rw [phpPCLineToAlgCore, hrule]; dsimp only
            rw [hpoly, PNP.AlgebraicProofCore.pcEvalStep.eq_def, hacc]; dsimp only
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; exact hi),
              List.getElem?_eq_getElem (by simp; exact hj),
              Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map]
            simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        | mulVarStep v i =>
            dsimp only [PNP.PolynomialCalculusPHP.PCLine.Valid] at hvl
            rw [hrule] at hvl
            obtain ⟨hi, hpoly⟩ := hvl
            rw [phpPCLineToAlgCore, hrule]; dsimp only
            rw [hpoly, PNP.AlgebraicProofCore.pcEvalStep.eq_def, hacc]; dsimp only
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; exact hi),
              Option.getD_some, List.getElem_map]
      simp only [List.map_cons, pcLinesAux]
      rw [heval]
      have ih := phpLinesAux_eq cnf (prev ++ [l.poly])
        (acc ++ [PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly]) ls
        (by simp [hacc]) hrest
      simpa [List.append_assoc] using ih

private def phpPCToAlgCorePC {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R cnf)) :
    { π' : PCProof R (cnf.map (clausePoly R)) // π'.size ≤ 2 * π.size } :=
  have hlines := phpLinesAux_eq cnf [] [] π.lines rfl π.valid
  let π' : PCProof R (cnf.map (clausePoly R)) :=
    { steps := π.lines.map phpPCLineToAlgCore
      last_one := by
        change (pcLinesAux (cnf.map (clausePoly R)) [] (π.lines.map phpPCLineToAlgCore)).getLast? = some 1
        rw [hlines, List.nil_append, List.getLast?_eq_some_getLast (by simp [π.nonempty])]
        rw [List.getLast_map, List.getLast_map]
        exact congrArg some π.derives_one }
  ⟨π', by
    have hmc := π.monomialCount_le_size
    have h1 : 1 ≤ π.size := by dsimp only [PNP.PolynomialCalculusPHP.PCProof.size]; omega
    dsimp only [PCProof.size, pcLines]
    rw [hlines, List.nil_append, List.map_map, List.map_map]
    change (π.lines.map (fun l => (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly).support.card)).sum + 1 ≤
      2 * π.size
    change (π.lines.map (fun l => (PNP.PolynomialCalculusPHP.sparsePolyToMvPoly l.poly).support.card)).sum ≤
      π.size at hmc
    omega⟩

private theorem pSimulates_comp {S₁ S₂ S₃ : CNFProofSystem}
    (h12 : PSimulates S₁ S₂) (h23 : PSimulates S₂ S₃) : PSimulates S₁ S₃ := by
  obtain ⟨c₁, k₁, f₁⟩ := h12
  obtain ⟨c₂, k₂, f₂⟩ := h23
  let k₂' := max k₂ 1
  refine ⟨c₁ * (c₂ + 1) ^ k₁, k₁ * k₂', ?_⟩
  intro n cnf π
  obtain ⟨π2, hπ2⟩ := f₂ π
  obtain ⟨π1, hπ1⟩ := f₁ π2
  refine ⟨π1, le_trans hπ1 ?_⟩
  let Z := S₃.size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hpow : Z ^ k₂ ≤ Z ^ k₂' := Nat.pow_le_pow_right hZ1 (le_max_left _ _)
  have h1pow : Z ≤ Z ^ k₂' := Nat.le_self_pow (by dsimp only [k₂']; omega) Z
  have hsum : S₂.size π2 + cnfSize cnf + n + 2 ≤ (c₂ + 1) * Z ^ k₂' := by
    have hcn : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    have h2' : S₂.size π2 ≤ c₂ * Z ^ k₂' := le_trans hπ2 (Nat.mul_le_mul_left c₂ hpow)
    calc S₂.size π2 + cnfSize cnf + n + 2 ≤ c₂ * Z ^ k₂' + Z := by omega
      _ ≤ c₂ * Z ^ k₂' + Z ^ k₂' := Nat.add_le_add_left h1pow _
      _ = (c₂ + 1) * Z ^ k₂' := by ring
  calc c₁ * (S₂.size π2 + cnfSize cnf + n + 2) ^ k₁
      ≤ c₁ * ((c₂ + 1) * Z ^ k₂') ^ k₁ := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hsum k₁)
    _ = c₁ * (c₂ + 1) ^ k₁ * Z ^ (k₁ * k₂') := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring

/-- **`PC` `p`-Simulates in `AlgFrege` (`pc_p_simulates_in_algFrege`):**
Over every nontrivial commutative ring `R`, `algFregeCNFSystem R` `p`-simulates both
`PNP.AlgebraicProofCore.pcCNFSystem R` and `PNP.PolynomialCalculusPHP.pcCNFSystem R`. -/
theorem pc_p_simulates_in_algFrege (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (algFregeCNFSystem R) (PNP.AlgebraicProofCore.pcCNFSystem R) ∧
    PSimulates (algFregeCNFSystem R) (PNP.PolynomialCalculusPHP.pcCNFSystem R) := by
  have hAlg : PSimulates (algFregeCNFSystem R) (PNP.AlgebraicProofCore.pcCNFSystem R) :=
    pSimulates_comp (pcr_p_simulates_in_algFrege R) (PNP.AlgebraicProofSimulations.pcr_p_simulates_pc R)
  refine ⟨hAlg, pSimulates_comp hAlg ⟨2, 1, ?_⟩⟩
  intro n cnf π
  obtain ⟨π', hπ'⟩ := phpPCToAlgCorePC (R := R) π
  refine ⟨π', ?_⟩
  change π'.size ≤ 2 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [pow_one]; omega

end PCRAndPCSimulation

/-! ## Section 6: Polynomial-Size Simulation of `DAG`-Frege in `AlgFrege` (`dagFrege_p_simulates_in_algFrege`) -/

section DAGFregeSimulation

private theorem bForm_one_le_bSize (φ : BForm) : 1 ≤ φ.bSize := by
  cases φ <;> (simp [BForm.bSize]; try omega)

/-- Falsity-encoded translation of a propositional `BForm` into `AlgFormula R n`
(`0` = `true`, `1` = `false`), matching `litToAlgFormula`. -/
def bFormToAlg (R : Type) [Zero R] [One R] (n : Nat) : BForm → AlgFormula R n
  | .var v => if h : v < n then (AlgFormula.var ⟨v, h⟩).oneSub else .const 1
  | .bot => .const 1
  | .top => .const 0
  | .neg φ => (bFormToAlg R n φ).oneSub
  | .or φ ψ => (bFormToAlg R n φ).mul (bFormToAlg R n ψ)
  | .and φ ψ => ((bFormToAlg R n φ).oneSub.mul (bFormToAlg R n ψ).oneSub).oneSub
  | .imp φ ψ => (bFormToAlg R n φ).oneSub.mul (bFormToAlg R n ψ)

/-- Linear size bound `(bFormToAlg R n φ).size ≤ 10 * φ.bSize`. -/
theorem bFormToAlg_size_le (R : Type) [Zero R] [One R] (n : Nat) (φ : BForm) :
    (bFormToAlg R n φ).size ≤ 10 * φ.bSize := by
  induction φ with
  | var v => dsimp only [bFormToAlg, BForm.bSize]; split_ifs <;> simp [AlgFormula.size]
  | bot | top => simp [bFormToAlg, BForm.bSize, AlgFormula.size]
  | neg φ ih => simp only [bFormToAlg, BForm.bSize, AlgFormula.size_oneSub]; omega
  | or φ ψ ihφ ihψ =>
      have h1 := bForm_one_le_bSize φ; have h2 := bForm_one_le_bSize ψ
      simp only [bFormToAlg, BForm.bSize, AlgFormula.size]; omega
  | and φ ψ ihφ ihψ | imp φ ψ ihφ ihψ =>
      simp only [bFormToAlg, BForm.bSize, AlgFormula.size]; omega

/-- Derive Boolean idempotence `(bFormToAlg R n φ) * (bFormToAlg R n φ) = bFormToAlg R n φ` in
quadratic `AlgFrege` size `≤ 200000 * φ.bSize * φ.bSize`. -/
private def afBFormIdem {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ φ : BForm,
      AFRes b ((bFormToAlg R n φ).mul (bFormToAlg R n φ)) (bFormToAlg R n φ)
        (200000 * φ.bSize * φ.bSize)
  | .var v =>
      if h : v < n then
        ((afBool b ⟨v, h⟩).chain fun b1 _ _ hv => afIdemOneSub b1 hv).cast
          (by simp [bFormToAlg, h]) (by simp [bFormToAlg, h]) |>.weaken (by
            simp [BForm.bSize, AlgFormula.size])
      else
        (afOneMul b (.const 1)).cast (by simp [bFormToAlg, h]) (by simp [bFormToAlg, h]) |>.weaken (by
          simp [BForm.bSize, AlgFormula.size])
  | .bot =>
      (afOneMul b (.const 1)).cast (by simp [bFormToAlg]) (by simp [bFormToAlg]) |>.weaken (by
        simp [BForm.bSize, AlgFormula.size])
  | .top =>
      (afZeroMul b (.const 0)).cast (by simp [bFormToAlg]) (by simp [bFormToAlg]) |>.weaken (by
        simp [BForm.bSize, AlgFormula.size])
  | .neg φ =>
      ((afBFormIdem b φ).chain fun b1 _ _ hφ => afIdemOneSub b1 hφ).cast
        (by simp [bFormToAlg]) (by simp [bFormToAlg]) |>.weaken (by
          have h1 := bFormToAlg_size_le R n φ
          have hex : 200000 * (φ.bSize + 1) * (φ.bSize + 1) =
              200000 * φ.bSize * φ.bSize + 400000 * φ.bSize + 200000 := by ring
          simp only [BForm.bSize] at *
          omega)
  | .or φ ψ =>
      ((afBFormIdem b φ).chain fun b1 _ _ hφ =>
        (afBFormIdem b1 ψ).chain fun b2 p2 _ hψ =>
          afIdemMulPair b2 (hφ.mono p2) hψ).cast
        (by simp [bFormToAlg]) (by simp [bFormToAlg]) |>.weaken (by
          have h1 := bFormToAlg_size_le R n φ; have h2 := bFormToAlg_size_le R n ψ
          have hp1 := bForm_one_le_bSize φ; have hp2 := bForm_one_le_bSize ψ
          have hm : 1 ≤ φ.bSize * ψ.bSize := Nat.mul_le_mul hp1 hp2
          have hex : 200000 * (φ.bSize + ψ.bSize + 1) * (φ.bSize + ψ.bSize + 1) =
              200000 * φ.bSize * φ.bSize + 200000 * ψ.bSize * ψ.bSize +
                400000 * (φ.bSize * ψ.bSize) + 400000 * φ.bSize + 400000 * ψ.bSize + 200000 := by ring
          simp only [BForm.bSize] at *
          omega)
  | .imp φ ψ =>
      ((afBFormIdem b φ).chain fun b1 _ _ hφ =>
        (afIdemOneSub b1 hφ).chain fun b2 _ _ hφ1 =>
          (afBFormIdem b2 ψ).chain fun b3 p3 _ hψ =>
            afIdemMulPair b3 (hφ1.mono p3) hψ).cast
        (by simp [bFormToAlg]) (by simp [bFormToAlg]) |>.weaken (by
          have h1 := bFormToAlg_size_le R n φ; have h2 := bFormToAlg_size_le R n ψ
          have hp1 := bForm_one_le_bSize φ; have hp2 := bForm_one_le_bSize ψ
          have hm : 1 ≤ φ.bSize * ψ.bSize := Nat.mul_le_mul hp1 hp2
          have hex : 200000 * (φ.bSize + ψ.bSize + 1) * (φ.bSize + ψ.bSize + 1) =
              200000 * φ.bSize * φ.bSize + 200000 * ψ.bSize * ψ.bSize +
                400000 * (φ.bSize * ψ.bSize) + 400000 * φ.bSize + 400000 * ψ.bSize + 200000 := by ring
          simp only [BForm.bSize, AlgFormula.size_oneSub] at *
          omega)
  | .and φ ψ =>
      ((afBFormIdem b φ).chain fun b1 _ _ hφ =>
        (afIdemOneSub b1 hφ).chain fun b2 _ _ hφ1 =>
          (afBFormIdem b2 ψ).chain fun b3 p3 _ hψ =>
            (afIdemOneSub b3 hψ).chain fun b4 p4 _ hψ1 =>
              (afIdemMulPair b4 ((hφ1.mono p3).mono p4) hψ1).chain fun b5 _ _ hp =>
                afIdemOneSub b5 hp).cast
        (by simp [bFormToAlg]) (by simp [bFormToAlg]) |>.weaken (by
          have h1 := bFormToAlg_size_le R n φ; have h2 := bFormToAlg_size_le R n ψ
          have hp1 := bForm_one_le_bSize φ; have hp2 := bForm_one_le_bSize ψ
          have hm : 1 ≤ φ.bSize * ψ.bSize := Nat.mul_le_mul hp1 hp2
          have hex : 200000 * (φ.bSize + ψ.bSize + 1) * (φ.bSize + ψ.bSize + 1) =
              200000 * φ.bSize * φ.bSize + 200000 * ψ.bSize * ψ.bSize +
                400000 * (φ.bSize * ψ.bSize) + 400000 * φ.bSize + 400000 * ψ.bSize + 200000 := by ring
          simp only [BForm.bSize, AlgFormula.size] at *
          omega)

private def t3OneSub {R : Type} [One R] (f : Term3 R) : Term3 R := .add (.const 1) (.neg f)
private def t3Or {R : Type} (f g : Term3 R) : Term3 R := .mul f g
private def t3And {R : Type} [One R] (f g : Term3 R) : Term3 R := t3OneSub (.mul (t3OneSub f) (t3OneSub g))
private def t3Imp {R : Type} [One R] (f g : Term3 R) : Term3 R := .mul (t3OneSub f) g

private def axTerm3 (R : Type) [Zero R] [One R] : FregeAxiom → Term3 R
  | .axK _ _ => t3Imp (.var 0) (t3Imp (.var 1) (.var 0))
  | .axS _ _ _ =>
      t3Imp (t3Imp (.var 0) (t3Imp (.var 1) (.var 2)))
        (t3Imp (t3Imp (.var 0) (.var 1)) (t3Imp (.var 0) (.var 2)))
  | .axTop => .const 0
  | .axBotE _ => t3Imp (.const 1) (.var 0)
  | .axNegI _ => t3Imp (t3Imp (.var 0) (.const 1)) (t3OneSub (.var 0))
  | .axNegE _ => t3Imp (t3OneSub (.var 0)) (t3Imp (.var 0) (.const 1))
  | .axDNE _ => t3Imp (t3OneSub (t3OneSub (.var 0))) (.var 0)
  | .axAndI _ _ => t3Imp (.var 0) (t3Imp (.var 1) (t3And (.var 0) (.var 1)))
  | .axAndEL _ _ => t3Imp (t3And (.var 0) (.var 1)) (.var 0)
  | .axAndER _ _ => t3Imp (t3And (.var 0) (.var 1)) (.var 1)
  | .axOrIL _ _ => t3Imp (.var 0) (t3Or (.var 0) (.var 1))
  | .axOrIR _ _ => t3Imp (.var 1) (t3Or (.var 0) (.var 1))
  | .axOrE _ _ _ =>
      t3Imp (t3Imp (.var 0) (.var 2))
        (t3Imp (t3Imp (.var 1) (.var 2)) (t3Imp (t3Or (.var 0) (.var 1)) (.var 2)))

private def axArgs : FregeAxiom → Fin 3 → BForm
  | .axK φ ψ => ![φ, ψ, .top]
  | .axS φ ψ χ => ![φ, ψ, χ]
  | .axTop => ![.top, .top, .top]
  | .axBotE φ | .axNegI φ | .axNegE φ | .axDNE φ => ![φ, .top, .top]
  | .axAndI φ ψ | .axAndEL φ ψ | .axAndER φ ψ | .axOrIL φ ψ | .axOrIR φ ψ => ![φ, ψ, .top]
  | .axOrE φ ψ χ => ![φ, ψ, χ]

private theorem axTerm3_subst_eq (R : Type) [Zero R] [One R] (n : Nat) (a : FregeAxiom) :
    (axTerm3 R a).subst (fun j => bFormToAlg R n (axArgs a j)) = bFormToAlg R n a.formula := by
  cases a <;> rfl

private theorem axTerm3_evalBool {R : Type} [CommRing R] (a : FregeAxiom) (b0 b1 b2 : Bool) :
    (axTerm3 R a).evalBool ![b0, b1, b2] = 0 := by
  cases a <;> cases b0 <;> cases b1 <;> cases b2 <;>
    (simp [axTerm3, Term3.evalBool, t3OneSub, t3Or, t3And, t3Imp]; try ring)

private theorem axTerm3_size_le (R : Type) [Zero R] [One R] (a : FregeAxiom) :
    (axTerm3 R a).size ≤ 50 := by
  cases a <;> simp [axTerm3, Term3.size, t3Imp, t3And, t3Or, t3OneSub]

private theorem axArgs_bSize_le (a : FregeAxiom) (j : Fin 3) :
    (axArgs a j).bSize ≤ a.formula.bSize := by
  (cases a <;> fin_cases j) <;> (simp [axArgs, FregeAxiom.formula, BForm.bSize]; try omega)

private def afFregeAxiom {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (a : FregeAxiom) :
    AFRes b (bFormToAlg R n a.formula) (.const 0) (30000000000 * a.formula.bSize * a.formula.bSize) :=
  let xs : Fin 3 → AlgFormula R n := fun j => bFormToAlg R n (axArgs a j)
  let r := (afBFormIdem b (axArgs a 0)).chain fun b1 _ _ h0 =>
    (afBFormIdem b1 (axArgs a 1)).chain fun b2 p2 _ h1 =>
      (afBFormIdem b2 (axArgs a 2)).chain fun b3 p3 _ h2 =>
        afProveTerm3Zero b3 xs ((h0.mono p2).mono p3) (h1.mono p3) h2 (axTerm3 R a)
          (axTerm3_evalBool a)
  (r.cast (axTerm3_subst_eq R n a) rfl).weaken (by
    have hs0 := bFormToAlg_size_le R n (axArgs a 0)
    have hs1 := bFormToAlg_size_le R n (axArgs a 1)
    have hs2 := bFormToAlg_size_le R n (axArgs a 2)
    have ha0 := axArgs_bSize_le a 0; have ha1 := axArgs_bSize_le a 1; have ha2 := axArgs_bSize_le a 2
    let A := a.formula.bSize
    have h1a : 1 ≤ A := bForm_one_le_bSize a.formula
    have hsq : A ≤ A * A := Nat.le_mul_of_pos_right _ h1a
    have hts : (axTerm3 R a).size ≤ 50 := axTerm3_size_le R a
    have hW : (xs 0).size + (xs 1).size + (xs 2).size + 12 ≤ 42 * A := by
      dsimp only [xs]; omega
    have hterm : 206000 * ((axTerm3 R a).size * (axTerm3 R a).size + 1) *
        ((xs 0).size + (xs 1).size + (xs 2).size + 12) ≤ 25000000000 * (A * A) := by
      calc 206000 * ((axTerm3 R a).size * (axTerm3 R a).size + 1) *
            ((xs 0).size + (xs 1).size + (xs 2).size + 12)
          ≤ 206000 * (50 * 50 + 1) * (42 * A) := by
            gcongr
        _ = 21638652000 * A := by ring
        _ ≤ 25000000000 * (A * A) := by gcongr; decide
    have hq0 : 200000 * (axArgs a 0).bSize * (axArgs a 0).bSize ≤ 200000 * (A * A) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha0 ha0)
    have hq1 : 200000 * (axArgs a 1).bSize * (axArgs a 1).bSize ≤ 200000 * (A * A) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha1 ha1)
    have hq2 : 200000 * (axArgs a 2).bSize * (axArgs a 2).bSize ≤ 200000 * (A * A) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha2 ha2)
    calc 200000 * (axArgs a 0).bSize * (axArgs a 0).bSize +
          (200000 * (axArgs a 1).bSize * (axArgs a 1).bSize +
            (200000 * (axArgs a 2).bSize * (axArgs a 2).bSize +
              206000 * ((axTerm3 R a).size * (axTerm3 R a).size + 1) *
                ((xs 0).size + (xs 1).size + (xs 2).size + 12)))
        ≤ 200000 * (A * A) + (200000 * (A * A) + (200000 * (A * A) + 25000000000 * (A * A))) := by
          gcongr
      _ = 25000600000 * (A * A) := by ring
      _ ≤ 30000000000 * A * A := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))

private def afMP {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {iImp iAnt : Nat} {φ ψ : BForm}
    (hImp : b.HasEq iImp (bFormToAlg R n (.imp φ ψ)) (.const 0))
    (hAnt : b.HasEq iAnt (bFormToAlg R n φ) (.const 0)) :
    AFRes b (bFormToAlg R n ψ) (.const 0) (2000 * (φ.bSize + ψ.bSize) + 300) :=
  let A := bFormToAlg R n φ
  let B := bFormToAlg R n ψ
  let r1 := afSymmM (afOneMul b B)
  let r2 := r1.thenTransP fun b1 _ =>
    let rSum := (afSymmM (afAddZero b1 (.const 1))).thenTransP fun b2 _ =>
      afCongrAddP (afRefl b2 (.const 1)) (fun b3 _ => afSymmM (afNegAddSelf b3 A))
    let rAssoc := rSum.thenTransP fun b2 _ => afSymmM (afAddAssoc b2 (.const 1) A.neg A)
    afCongrMulP rAssoc (fun b2 _ => afRefl b2 B)
  let r3 := r2.thenTransP fun b1 _ => afRightDistrib b1 A.oneSub A B
  let r4 := r3.thenTransP fun b1 hp1 =>
    (afIdealMulRight b1 (hAnt.mono hp1) B).chain fun b2 p2 _ hAB =>
      afIdealAdd b2 ((hImp.mono hp1).mono p2) hAB
  r4.weaken (by
    have hA := bFormToAlg_size_le R n φ; have hB := bFormToAlg_size_le R n ψ
    dsimp only [A, B] at *; simp only [AlgFormula.size] at *; omega)

private def afExtractAndProj {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (isRight : Bool) {iAnd : Nat} {φ ψ : BForm}
    (hAnd : b.HasEq iAnd (bFormToAlg R n (.and φ ψ)) (.const 0)) :
    AFRes b (bFormToAlg R n (if isRight then ψ else φ)) (.const 0)
      (10000000000 * (φ.bSize + ψ.bSize + 1) ^ 2) :=
  let A := bFormToAlg R n φ; let B := bFormToAlg R n ψ
  let P := if isRight then B else A
  let pv : Term3 R := if isRight then .var 1 else .var 0
  let t : Term3 R := .add pv (.neg (.mul pv (t3And (.var 0) (.var 1))))
  let xs : Fin 3 → AlgFormula R n := fun j => match j with | 0 => A | 1 => B | 2 => .const 0
  have ht_ev : ∀ b0 b1 b2 : Bool, t.evalBool ![b0, b1, b2] = 0 := by
    intro b0 b1 b2; cases isRight <;> cases b0 <;> cases b1 <;> cases b2 <;>
      (simp [t, pv, Term3.evalBool, t3And, t3OneSub]; try ring)
  have hsub1 : t.subst xs = P.sub (P.mul (bFormToAlg R n (.and φ ψ))) := by
    cases isRight <;> rfl
  have hsub2 : P = bFormToAlg R n (if isRight then ψ else φ) := by cases isRight <;> rfl
  let r0 := (afBFormIdem b φ).chain fun b1 _ _ hφ =>
    (afBFormIdem b1 ψ).chain fun b2 p2 _ hψ =>
      (afZeroMul b2 (.const 0)).chain fun b3 p3 _ hz =>
        (afProveTerm3Zero b3 xs ((hφ.mono p2).mono p3) (hψ.mono p3) hz t ht_ev).cast hsub1 rfl
  let r1 := r0.chain fun b1 hp1 _ hsub0 =>
    (afEqOfSubEqZero b1 hsub0).thenTransP fun b2 hp2 =>
      afIdealMul b2 P ((hAnd.mono hp1).mono hp2)
  (r1.cast hsub2 rfl).weaken (by
    have hA := bFormToAlg_size_le R n φ; have hB := bFormToAlg_size_le R n ψ
    have ht_sz : t.size ≤ 19 := by cases isRight <;> simp [t, pv, Term3.size, t3And, t3OneSub]
    have hp1 := bForm_one_le_bSize φ; have hp2 := bForm_one_le_bSize ψ
    let S := φ.bSize + ψ.bSize + 1
    let S2 := S ^ 2
    have hS1 : φ.bSize ≤ S := by omega
    have hS2 : ψ.bSize ≤ S := by omega
    have hsq1 : φ.bSize * φ.bSize ≤ S2 := by dsimp only [S2]; rw [sq]; exact Nat.mul_le_mul hS1 hS1
    have hsq2 : ψ.bSize * ψ.bSize ≤ S2 := by dsimp only [S2]; rw [sq]; exact Nat.mul_le_mul hS2 hS2
    have hlin : S ≤ S2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
    have h1S2 : 1 ≤ S2 := Nat.one_le_pow 2 S (by omega)
    have hW : (xs 0).size + (xs 1).size + (xs 2).size + 12 ≤ 22 * S := by
      dsimp only [xs, A, B, AlgFormula.size]; omega
    have ht_bd : 206000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12) ≤
        2000000000 * S2 := by
      calc 206000 * (t.size * t.size + 1) * ((xs 0).size + (xs 1).size + (xs 2).size + 12)
          ≤ 206000 * (19 * 19 + 1) * (22 * S) := by gcongr
        _ = 1640584000 * S := by ring
        _ ≤ 2000000000 * S2 := by gcongr; decide
    have hP_bd : P.size ≤ 10 * S := by dsimp only [P, A, B]; split_ifs <;> omega
    have hAnd_sz : (bFormToAlg R n (.and φ ψ)).size ≤ 20 * S := by
      simp only [bFormToAlg, AlgFormula.size]; omega
    have hMul_sz : (P.mul (bFormToAlg R n (.and φ ψ))).size ≤ 30 * S + 1 := by
      simp only [AlgFormula.size]; omega
    have hTail : 80 * (P.size + (P.mul (bFormToAlg R n (.and φ ψ))).size) + 150 +
        (P.size + (bFormToAlg R n (.and φ ψ)).size + 3) + P.size +
        (AlgFormula.const (0 : R) : AlgFormula R n).size + 1 ≤ 5000 * S2 := by
      have hc : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
      have h1 : 80 * (P.size + (P.mul (bFormToAlg R n (.and φ ψ))).size) + 150 +
          (P.size + (bFormToAlg R n (.and φ ψ)).size + 3) + P.size + 1 + 1 ≤ 3500 * S + 300 := by omega
      calc _ = 80 * (P.size + (P.mul (bFormToAlg R n (.and φ ψ))).size) + 150 +
            (P.size + (bFormToAlg R n (.and φ ψ)).size + 3) + P.size + 1 + 1 := by rw [hc]
        _ ≤ 3500 * S + 300 := h1
        _ ≤ 3500 * S2 + 300 * S2 := Nat.add_le_add (Nat.mul_le_mul_left 3500 hlin) (Nat.le_mul_of_pos_right 300 h1S2)
        _ = 3800 * S2 := by ring
        _ ≤ 5000 * S2 := Nat.mul_le_mul_right S2 (by decide)
    have hm1 : 200000 * φ.bSize * φ.bSize ≤ 200000 * S2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200000 hsq1
    have hm2 : 200000 * ψ.bSize * ψ.bSize ≤ 200000 * S2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200000 hsq2
    have hzm : 300 * (AlgFormula.const (0 : R) : AlgFormula R n).size + 1000 ≤ 1300 * S2 := by
      have hc : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
      rw [hc]; exact Nat.le_trans (by decide : 300 * 1 + 1000 ≤ 1300 * 1) (Nat.mul_le_mul_left 1300 h1S2)
    have hAdd1 := Nat.add_le_add hm1 (Nat.add_le_add hm2 (Nat.add_le_add hzm ht_bd))
    have hAdd2 := Nat.add_le_add hAdd1 hTail
    calc _ ≤ 200000 * S2 + (200000 * S2 + (1300 * S2 + 2000000000 * S2)) + 5000 * S2 := hAdd2
      _ = 2000406300 * S2 := by ring
      _ ≤ 10000000000 * (φ.bSize + ψ.bSize + 1) ^ 2 := by
          dsimp only [S2, S]; exact Nat.mul_le_mul_right _ (by decide))

private def afOneSubZero {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {i : Nat} {f : AlgFormula R n}
    (hf : b.HasEq i f (.const 0)) :
    AFRes b f.oneSub (.const 1) (20 * f.size + 100) :=
  let r1 := afCongrAddP (afRefl b (.const 1)) (fun b1 hp1 =>
    (afCongrNegM (afUseEq b1 (hf.mono hp1))).thenTransP fun b2 _ =>
      (afConstNeg b2 (0 : R)).cast rfl (by rw [neg_zero]))
  (r1.thenTransP fun b1 _ => afAddZero b1 (.const 1)).weaken (by
    simp only [AlgFormula.size] at *; omega)

private def afCombineAnd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) {iA iB : Nat} {φ ψ : BForm}
    (hA : b.HasEq iA (bFormToAlg R n φ) (.const 0))
    (hB : b.HasEq iB (bFormToAlg R n ψ) (.const 0)) :
    AFRes b (bFormToAlg R n (.and φ ψ)) (.const 0) (1000 * (φ.bSize + ψ.bSize + 1)) :=
  let rMul := afCongrMulP (afOneSubZero b hA) (fun b1 hp1 => afOneSubZero b1 (hB.mono hp1))
  let r1 := rMul.thenTransP fun b1 _ => afOneMul b1 (.const 1)
  let r2 := r1.chain fun b1 _ _ h1 =>
    afCongrAddP (afRefl b1 (.const 1)) (fun b2 hp2 => afCongrNegM (afUseEq b2 (h1.mono hp2)))
  let r3 := r2.thenTransP fun b1 _ => afAddNeg b1 (.const 1)
  r3.weaken (by
    have h1 := bFormToAlg_size_le R n φ; have h2 := bFormToAlg_size_le R n ψ
    simp only [AlgFormula.size] at *
    omega)

private def afProdListAppend {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ (xs ys : List (AlgFormula R n)),
      AFRes b ((AlgFormula.prodList R xs).mul (AlgFormula.prodList R ys))
        (AlgFormula.prodList R (xs ++ ys))
        (40 * (xs.length + 1) * ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum +
          xs.length + ys.length + 3) + 20)
  | [], ys => (afOneMul b (AlgFormula.prodList R ys)).weaken (by
      have hsy := AlgFormula.size_prodList ys
      simp only [List.length_nil, List.map_nil, List.sum_nil] at *
      omega)
  | x :: xs, ys =>
      let r1 := afMulAssoc b x (AlgFormula.prodList R xs) (AlgFormula.prodList R ys)
      let r2 := r1.thenTransP fun b1 _ =>
        afCongrMulP (afRefl b1 x) (fun b2 _ => afProdListAppend b2 xs ys)
      r2.weaken (by
        have hsx := AlgFormula.size_prodList xs
        have hsy := AlgFormula.size_prodList ys
        have hsxy := AlgFormula.size_prodList (xs ++ ys)
        have hex : 40 * (xs.length + 1 + 1) * (x.size + (xs.map AlgFormula.size).sum +
            (ys.map AlgFormula.size).sum + (xs.length + 1) + ys.length + 3) =
            40 * (xs.length + 1) * ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum +
              xs.length + ys.length + 3) +
              40 * ((xs.map AlgFormula.size).sum + (ys.map AlgFormula.size).sum +
                xs.length + ys.length + 3) +
              40 * (xs.length + 2) * (x.size + 1) := by ring
        have hlen_x : xs.length ≤ (xs.map AlgFormula.size).sum := by
          clear * -; induction xs with
          | nil => simp
          | cons a _ ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]; have := AlgFormula.one_le_size a; omega
        have hlen_y : ys.length ≤ (ys.map AlgFormula.size).sum := by
          clear * -; induction ys with
          | nil => simp
          | cons a _ ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]; have := AlgFormula.one_le_size a; omega
        have hmul_x : 12 * x.size ≤ 40 * (xs.length + 2) * (x.size + 1) := by
          have h1 : 12 * x.size ≤ 12 * (x.size + 1) := by omega
          have h2 : 12 * (x.size + 1) ≤ (40 * (xs.length + 2)) * (x.size + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        simp only [List.length_cons, List.map_cons, List.sum_cons,
          AlgFormula.size, List.length_append, List.map_append, List.sum_append] at *
        rw [hex]; omega)

private theorem balOr_bSize_le_aux : ∀ (L : List BForm), L ≠ [] →
    (balOr L).bSize + 1 ≤ 4 * (L.map BForm.bSize).sum
  | [], h => absurd rfl h
  | [φ], _ => by have := bForm_one_le_bSize φ; simp only [balOr, List.map_singleton, List.sum_singleton]; omega
  | φ :: ψ :: rest, _ => by
      let L := φ :: ψ :: rest
      have hlen1 : (L.take (L.length / 2)).length < L.length := by
        rw [List.length_take]; dsimp only [L]; simp; try omega
      have hlen2 : (L.drop (L.length / 2)).length < L.length := by
        rw [List.length_drop]; dsimp only [L]; simp; try omega
      have hne1 : L.take (L.length / 2) ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_take] at this
        dsimp only [L] at this; simp at this; try omega
      have hne2 : L.drop (L.length / 2) ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_drop] at this
        dsimp only [L] at this; simp at this; try omega
      have ih1 := balOr_bSize_le_aux (L.take (L.length / 2)) hne1
      have ih2 := balOr_bSize_le_aux (L.drop (L.length / 2)) hne2
      have hsplit : (L.take (L.length / 2) ++ L.drop (L.length / 2)) = L := List.take_append_drop _ _
      have hsum : ((L.take (L.length / 2)).map BForm.bSize).sum +
          ((L.drop (L.length / 2)).map BForm.bSize).sum = (L.map BForm.bSize).sum := by
        rw [← List.sum_append, ← List.map_append, hsplit]
      rw [balOr.eq_def]; dsimp only [BForm.bSize]
      change (balOr (L.take (L.length / 2))).bSize + (balOr (L.drop (L.length / 2))).bSize + 1 + 1 ≤
        4 * (L.map BForm.bSize).sum; omega
termination_by L => L.length

private theorem balOr_bSize_le (L : List BForm) : (balOr L).bSize ≤ 4 * (L.map BForm.bSize).sum + 1 := by
  cases L with | nil => simp [balOr, BForm.bSize] | cons φ rest =>
    have := balOr_bSize_le_aux (φ :: rest) (List.cons_ne_nil _ _); omega

private theorem list_length_le_bSize_sum (xs : List BForm) : xs.length ≤ (xs.map BForm.bSize).sum := by
  induction xs with | nil => simp | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]; have := bForm_one_le_bSize x; omega

private theorem list_bFormToAlg_size_sum (R : Type) [Zero R] [One R] (n : Nat) (xs : List BForm) :
    ((xs.map (bFormToAlg R n)).map AlgFormula.size).sum ≤ 10 * (xs.map BForm.bSize).sum := by
  induction xs with | nil => simp | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]; have := bFormToAlg_size_le R n x; omega

private def afBalOrEq {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (L : List BForm) :
    AFRes b (bFormToAlg R n (balOr L)) (AlgFormula.prodList R (L.map (bFormToAlg R n)))
      (100000 * ((L.map BForm.bSize).sum + 1) ^ 2) :=
  match hL : L with
  | [] => ((afRefl b (.const 1)).cast (by simp [balOr, bFormToAlg])
      (by simp [AlgFormula.prodList])).weaken (by simp [AlgFormula.size])
  | [φ] => ((afSymmM (afMulOne b (bFormToAlg R n φ))).cast (by simp [balOr])
      (by simp [AlgFormula.prodList])).weaken (by
        have h1 := bFormToAlg_size_le R n φ; have hp := bForm_one_le_bSize φ
        have hex : (φ.bSize + 1) ^ 2 = φ.bSize * φ.bSize + 2 * φ.bSize + 1 := by ring
        simp only [List.map_singleton, List.sum_singleton, AlgFormula.size]
        rw [hex]; omega)
  | φ :: ψ :: rest =>
      let L0 := φ :: ψ :: rest
      let L1 := L0.take (L0.length / 2); let L2 := L0.drop (L0.length / 2)
      have hlen1 : L1.length < L.length := by
        rw [hL]; dsimp only [L1]; rw [List.length_take]; dsimp only [L0]; simp; omega
      have hlen2 : L2.length < L.length := by
        rw [hL]; dsimp only [L2]; rw [List.length_drop]; dsimp only [L0]; simp; omega
      let r1 := afCongrMulP (afBalOrEq b L1) (fun b1 _ => afBalOrEq b1 L2)
      let r2 := r1.thenTransP fun b1 _ =>
        afProdListAppend b1 (L1.map (bFormToAlg R n)) (L2.map (bFormToAlg R n))
      have hsplit : L1 ++ L2 = L0 := List.take_append_drop _ _
      have hEq1 : bFormToAlg R n (balOr L0) =
          (bFormToAlg R n (balOr L1)).mul (bFormToAlg R n (balOr L2)) := by
        rw [balOr.eq_def]; rfl
      have hEq2 : AlgFormula.prodList R (L1.map (bFormToAlg R n) ++ L2.map (bFormToAlg R n)) =
          AlgFormula.prodList R (L0.map (bFormToAlg R n)) := by
        rw [← List.map_append, hsplit]
      (r2.cast hEq1.symm hEq2).weaken (by
        have hne1 : L1 ≠ [] := by
          intro h; have := congrArg List.length h; dsimp only [L1] at this
          rw [List.length_take] at this; dsimp only [L0] at this; simp at this; try omega
        have hne2 : L2 ≠ [] := by
          intro h; have := congrArg List.length h; dsimp only [L2] at this
          rw [List.length_drop] at this; dsimp only [L0] at this; simp at this; try omega
        let S1 := (L1.map BForm.bSize).sum; let S2 := (L2.map BForm.bSize).sum
        let S := (L0.map BForm.bSize).sum
        have hS_eq : S1 + S2 = S := by
          dsimp only [S1, S2, S]; rw [← List.sum_append, ← List.map_append, hsplit]
        have hS1_ge := list_length_le_bSize_sum L1
        have hS2_ge := list_length_le_bSize_sum L2
        have h1L : 1 ≤ L1.length := List.length_pos_iff_ne_nil.mpr hne1
        have h2L : 1 ≤ L2.length := List.length_pos_iff_ne_nil.mpr hne2
        have hL12 : L1.length ≤ L2.length := by
          dsimp only [L1, L2]; rw [List.length_take, List.length_drop]; omega
        have hL1_S2 : L1.length ≤ S2 := le_trans hL12 hS2_ge
        have ha1 := list_bFormToAlg_size_sum R n L1
        have ha2 := list_bFormToAlg_size_sum R n L2
        have hb1 := balOr_bSize_le L1; have hb2 := balOr_bSize_le L2
        have h_b1 : (bFormToAlg R n (balOr L1)).size ≤ 40 * S1 + 10 :=
          le_trans (bFormToAlg_size_le R n (balOr L1)) (by omega)
        have h_b2 : (bFormToAlg R n (balOr L2)).size ≤ 40 * S2 + 10 :=
          le_trans (bFormToAlg_size_le R n (balOr L2)) (by omega)
        have hp1 := AlgFormula.size_prodList (L1.map (bFormToAlg R n))
        have hp2 := AlgFormula.size_prodList (L2.map (bFormToAlg R n))
        have hp12 := AlgFormula.size_prodList (L1.map (bFormToAlg R n) ++ L2.map (bFormToAlg R n))
        have hS1_pos : 1 ≤ S1 := by dsimp only [S1] at *; omega
        have hS2_pos : 1 ≤ S2 := by dsimp only [S2] at *; omega
        have hS12_pos : 1 ≤ S1 * S2 := Nat.mul_pos hS1_pos hS2_pos
        have h2_lin : S ≤ 2 * (S1 * S2) := by rw [← hS_eq]; nlinarith
        have hsq : (S + 1) ^ 2 = (S1 + 1) ^ 2 + (S2 + 1) ^ 2 + 2 * (S1 * S2) - 1 := by
          rw [← hS_eq]
          have hex : (S1 + S2 + 1) ^ 2 + 1 = (S1 + 1) ^ 2 + (S2 + 1) ^ 2 + 2 * (S1 * S2) := by ring
          omega
        have hmul_S : (L1.length + 1) * (11 * S + 15) ≤ 44 * (S1 * S2) + 22 * S + 30 := by
          have hS_plus : L1.length * S ≤ 2 * (S1 * S2) := by
            by_cases hcmp : S1 ≤ S2
            · calc L1.length * S ≤ S1 * (S2 + S2) := Nat.mul_le_mul hS1_ge (by omega)
                _ = 2 * (S1 * S2) := by ring
            · calc L1.length * S ≤ S2 * (S1 + S1) := Nat.mul_le_mul hL1_S2 (by omega)
                _ = 2 * (S1 * S2) := by ring
          calc (L1.length + 1) * (11 * S + 15)
              = 11 * (L1.length * S) + 15 * L1.length + 11 * S + 15 := by ring
            _ ≤ 11 * (2 * (S1 * S2)) + 15 * S1 + 11 * S + 15 := by omega
            _ ≤ 22 * (S1 * S2) + 26 * S + 15 := by omega
            _ ≤ 44 * (S1 * S2) + 22 * S + 30 := by omega
        have hmul_app : 40 * ((L1.map (bFormToAlg R n)).length + 1) *
            (((L1.map (bFormToAlg R n)).map AlgFormula.size).sum +
              ((L2.map (bFormToAlg R n)).map AlgFormula.size).sum +
              (L1.map (bFormToAlg R n)).length + (L2.map (bFormToAlg R n)).length + 3) ≤
            40 * (44 * (S1 * S2) + 22 * S + 30) := by
          rw [List.length_map, List.length_map]
          have hinner : ((L1.map (bFormToAlg R n)).map AlgFormula.size).sum +
              ((L2.map (bFormToAlg R n)).map AlgFormula.size).sum + L1.length + L2.length + 3 ≤
              11 * S + 15 := by omega
          calc 40 * (L1.length + 1) * _
              ≤ 40 * (L1.length + 1) * (11 * S + 15) := Nat.mul_le_mul_left _ hinner
            _ = 40 * ((L1.length + 1) * (11 * S + 15)) := by ring
            _ ≤ 40 * (44 * (S1 * S2) + 22 * S + 30) := Nat.mul_le_mul_left 40 hmul_S
        have h100k : 100000 * ((S + 1) ^ 2) + 100000 =
            100000 * ((S1 + 1) ^ 2) + 100000 * ((S2 + 1) ^ 2) + 200000 * (S1 * S2) := by
          rw [← hS_eq]; ring
        have hS0_eq : (L0.map BForm.bSize).sum = ((φ :: ψ :: rest).map BForm.bSize).sum := rfl
        dsimp only [S1, S2, S] at h100k h2_lin hmul_app hS0_eq h_b1 h_b2
        rw [hS0_eq] at h100k h2_lin
        simp only [List.length_map, List.length_append, List.map_append, List.sum_append,
          AlgFormula.size] at hmul_app hp1 hp2 hp12 ⊢
        omega)
termination_by L.length

private theorem clause_litToBForm_bSize_sum {n : Nat} (C : Clause n) :
    ((C.map litToBForm).map BForm.bSize).sum ≤ 2 * C.length := by
  induction C with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
      have ha : (litToBForm a).bSize ≤ 2 := by rcases a with ⟨v, (_ | _)⟩ <;> simp [litToBForm, BForm.bSize]
      omega

private theorem clause_litToAlg_size_sum (R : Type) [Zero R] [One R] {n : Nat} (C : Clause n) :
    (((C.map litToBForm).map (bFormToAlg R n)).map AlgFormula.size).sum ≤ 7 * C.length := by
  induction C with
  | nil => simp
  | cons a as ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
      have ha : (bFormToAlg R n (litToBForm a)).size ≤ 7 := by
        cases hsg : a.sign <;> simp [litToBForm, bFormToAlg, hsg, a.var.isLt, AlgFormula.size]
      omega

private def afClauseLitProd {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) : ∀ (C : Clause n),
      AFRes b (AlgFormula.prodList R ((C.map litToBForm).map (bFormToAlg R n)))
        (clauseToAlgFormula R C) (6020 * (C.length + 1) ^ 2)
  | [] => ((afRefl b (.const 1)).cast (by simp [AlgFormula.prodList])
      (by simp [clauseToAlgFormula, AlgFormula.prodList])).weaken (by simp [AlgFormula.size])
  | l :: ls => by
      have hhead : AFRes b (bFormToAlg R n (litToBForm l)) (litToAlgFormula R l) 5100 := by
        cases hsg : l.sign with
        | true =>
            exact ((afRefl b ((AlgFormula.var l.var).oneSub)).cast
              (by simp [litToBForm, bFormToAlg, hsg, l.var.isLt])
              (by simp [litToAlgFormula, hsg])).weaken (by simp only [AlgFormula.size]; omega)
        | false =>
            exact ((afOneSubOneSub b (AlgFormula.var l.var)).cast
              (by simp [litToBForm, bFormToAlg, hsg, l.var.isLt])
              (by simp [litToAlgFormula, hsg])).weaken (by simp only [AlgFormula.size]; omega)
      let r := afCongrMulP hhead (fun b1 _ => afClauseLitProd b1 ls)
      refine (r.cast (by simp [AlgFormula.prodList]) (by simp [clauseToAlgFormula, AlgFormula.prodList])).weaken ?_
      have hs1 := AlgFormula.size_prodList ((ls.map litToBForm).map (bFormToAlg R n))
      have hs2 := clauseToAlgFormula_size_le R ls; have hsum := clause_litToAlg_size_sum R ls
      have hhead_sz : (bFormToAlg R n (litToBForm l)).size ≤ 7 := by
        cases hsg : l.sign <;> simp [litToBForm, bFormToAlg, hsg, l.var.isLt, AlgFormula.size]
      have hlit_sz := litToAlgFormula_size_le R l
      have hex : 6020 * (ls.length + 1 + 1) ^ 2 = 6020 * (ls.length + 1) ^ 2 + 12040 * ls.length + 18060 := by ring
      simp only [List.length_cons, List.length_map] at hs1 ⊢; rw [hex]; omega

private def afClauseToBalBFormZero {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (b : AlgFregeBuilder R (cnfToAlgAxioms R cnf)) (idx : Nat) (hidx : idx < cnf.length) :
    AFRes b (bFormToAlg R n (clauseToBalBForm (cnf[idx]'hidx))) (.const 0)
      (900000 * (cnf[idx].length + 1) ^ 2) :=
  let C := cnf[idx]'hidx
  let axs := cnfToAlgAxioms R cnf
  let r1 := afBalOrEq b (C.map litToBForm)
  let r2 := r1.thenTransP fun b1 _ => afClauseLitProd b1 C
  have hax_eq : axs[idx]'(by simp [axs, cnfToAlgAxioms, hidx]) = clauseToAlgFormula R C := by
    simp [axs, cnfToAlgAxioms, C]
  let r3 := r2.thenTransP fun b1 _ =>
    (afAxiom b1 idx (by simp [cnfToAlgAxioms, hidx])).cast hax_eq rfl
  r3.weaken (by
    have hsum := clause_litToBForm_bSize_sum C
    have hbal : (bFormToAlg R n (clauseToBalBForm C)).size ≤ 80 * C.length + 10 :=
      le_trans (bFormToAlg_size_le R n (clauseToBalBForm C)) (by
        have := balOr_bSize_le (C.map litToBForm); dsimp only [clauseToBalBForm]; omega)
    have hcl := clauseToAlgFormula_size_le R C
    have hax_sz : (axs[idx]'(by simp [axs, cnfToAlgAxioms, hidx])).size ≤ 5 * C.length + 1 := by
      rw [hax_eq]; exact hcl
    have hsq1 : (2 * C.length + 1) ^ 2 ≤ 4 * (C.length + 1) ^ 2 := by
      calc (2 * C.length + 1) ^ 2 ≤ (2 * (C.length + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * (C.length + 1) ^ 2 := by ring
    have h100k : 100000 * (((C.map litToBForm).map BForm.bSize).sum + 1) ^ 2 ≤ 400000 * (C.length + 1) ^ 2 := by
      have hpow := Nat.pow_le_pow_left (by omega : ((C.map litToBForm).map BForm.bSize).sum + 1 ≤ 2 * C.length + 1) 2
      calc _ ≤ 100000 * (2 * C.length + 1) ^ 2 := Nat.mul_le_mul_left 100000 hpow
        _ ≤ 100000 * (4 * (C.length + 1) ^ 2) := Nat.mul_le_mul_left 100000 hsq1
        _ = 400000 * (C.length + 1) ^ 2 := by ring
    have hlin' : 300 * (C.length + 1) ≤ 300 * (C.length + 1) ^ 2 :=
      Nat.mul_le_mul_left 300 (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have hbal' : (bFormToAlg R n (balOr (C.map litToBForm))).size ≤ 80 * C.length + 10 := hbal
    have hc0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
    have hP_sz : (AlgFormula.prodList R ((C.map litToBForm).map (bFormToAlg R n))).size ≤ 8 * C.length + 1 := by
      rw [AlgFormula.size_prodList, List.length_map, List.length_map]; have := clause_litToAlg_size_sum R C; omega
    have hoh : (bFormToAlg R n (balOr (C.map litToBForm))).size +
        (AlgFormula.prodList R ((C.map litToBForm).map (bFormToAlg R n))).size + (clauseToAlgFormula R C).size + 1 +
        ((axs[idx]'(by simp [axs, cnfToAlgAxioms, hidx])).size + 2 + ((bFormToAlg R n (balOr (C.map litToBForm))).size +
          (clauseToAlgFormula R C).size + (AlgFormula.const (0 : R) : AlgFormula R n).size + 1)) ≤
        300 * (C.length + 1) ^ 2 := by
      dsimp only [axs] at hax_sz ⊢; rw [hc0]; omega
    dsimp only [C, axs] at h100k hoh ⊢
    have h406 : 400000 * (cnf[idx].length + 1) ^ 2 + 6020 * (cnf[idx].length + 1) ^ 2 +
        300 * (cnf[idx].length + 1) ^ 2 = 406320 * (cnf[idx].length + 1) ^ 2 := by ring
    exact le_trans (by omega : _ ≤ 406320 * (cnf[idx].length + 1) ^ 2) (Nat.mul_le_mul_right _ (by decide)))

private theorem forestForm_pushTree_bSize_le (t : BalTree) (F : BalForest) :
    (forestForm (forestPushTree t F)).bSize ≤ t.toForm.bSize + (forestForm F).bSize + 1 := by
  induction F generalizing t with
  | nil => simp [forestPushTree, forestForm, BForm.bSize]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree, forestForm, BForm.bSize]
      | some u =>
          dsimp only [forestPushTree, forestForm, BalTree.toForm]
          have h1 := ih (.node u t); simp only [BalTree.toForm, BForm.bSize] at h1 ⊢; omega

private theorem forestPushTree_length_le (t : BalTree) (F : BalForest) :
    (forestPushTree t F).length ≤ F.length + 1 := by
  induction F generalizing t with
  | nil => simp [forestPushTree]
  | cons slot rest ih =>
      cases slot with
      | none => simp [forestPushTree]
      | some u => dsimp only [forestPushTree, List.length_cons]; have := ih (.node u t); omega

private def afForestPushTree {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (t : BalTree) : ∀ (F : BalForest) {it iF : Nat},
      b.HasEq it (bFormToAlg R n t.toForm) (.const 0) →
      b.HasEq iF (bFormToAlg R n (forestForm F)) (.const 0) →
      AFRes b (bFormToAlg R n (forestForm (forestPushTree t F))) (.const 0)
        (40000000000 * (F.length + 1) * (t.toForm.bSize + (forestForm F).bSize + 2) ^ 2)
  | [], _, _, ht, hF =>
      ((afCombineAnd b ht hF).cast rfl rfl).weaken (by
        simp only [List.length_nil, Nat.zero_add, Nat.mul_one, forestForm, BForm.bSize]
        have h1 := Nat.le_self_pow (by decide : 2 ≠ 0) (t.toForm.bSize + 1 + 2); omega)
  | none :: rest, _, _, ht, hF =>
      ((afCombineAnd b ht hF).cast rfl rfl).weaken (by
        simp only [List.length_cons, forestForm]
        have h1 := Nat.le_self_pow (by decide : 2 ≠ 0) (t.toForm.bSize + (forestForm rest).bSize + 2)
        have h2 : (t.toForm.bSize + (forestForm rest).bSize + 2) ^ 2 ≤
            (rest.length + 1 + 1) * (t.toForm.bSize + (forestForm rest).bSize + 2) ^ 2 :=
          Nat.le_mul_of_pos_left _ (by omega)
        nlinarith)
  | some u :: rest, _, _, ht, hF =>
      ((afExtractAndProj b false hF).chain fun b1 p1 _ hL =>
        (afExtractAndProj b1 true (hF.mono p1)).chain fun b2 p2 _ hR =>
          (afCombineAnd b2 (hL.mono p2) (ht.mono (p1.trans p2))).chain fun b3 p3 _ hN =>
            afForestPushTree b3 (.node u t) rest hN (hR.mono p3)).weaken (by
        let S := t.toForm.bSize + (forestForm (some u :: rest)).bSize + 2
        have hS_eq : (BalTree.node u t).toForm.bSize + (forestForm rest).bSize + 2 = S := by
          simp only [BalTree.toForm, forestForm, BForm.bSize, S]; omega
        have hSub : u.toForm.bSize + (forestForm rest).bSize + 1 ≤ S := by
          simp only [forestForm, BForm.bSize, S]; omega
        have hSubN : u.toForm.bSize + t.toForm.bSize + 1 ≤ S := by
          simp only [forestForm, BForm.bSize, S]; omega
        have hN : 1000 * (u.toForm.bSize + t.toForm.bSize + 1) ≤ 1000 * S ^ 2 :=
          Nat.mul_le_mul_left 1000 (le_trans hSubN (Nat.le_self_pow (by decide : 2 ≠ 0) S))
        have h10b : 10000000000 * (u.toForm.bSize + (forestForm rest).bSize + 1) ^ 2 ≤
            10000000000 * S ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSub 2)
        rw [hS_eq]
        calc _ ≤ 10000000000 * S ^ 2 + (10000000000 * S ^ 2 +
              (1000 * S ^ 2 + 40000000000 * (rest.length + 1) * S ^ 2)) :=
                Nat.add_le_add h10b (Nat.add_le_add h10b (Nat.add_le_add hN (le_refl _)))
          _ = 20000001000 * S ^ 2 + 40000000000 * (rest.length + 1) * S ^ 2 := by ring
          _ ≤ 40000000000 * S ^ 2 + 40000000000 * (rest.length + 1) * S ^ 2 :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide)) _
          _ = 40000000000 * ((some u :: rest).length + 1) * S ^ 2 := by rw [List.length_cons]; ring)

private def afBalAndAux {R : Type} [CommRing R] {n : Nat} {axioms : List (AlgFormula R n)}
    (b : AlgFregeBuilder R axioms) (F : BalForest) : ∀ (L : List BForm) {iF : Nat},
      b.HasEq iF (bFormToAlg R n (forestForm F)) (.const 0) →
      (∀ k (hk : k < L.length), Σ' ik, b.HasEq ik (bFormToAlg R n L[k]) (.const 0)) →
      ∀ (S_cap F_cap : Nat), F.length ≤ F_cap →
      (forestForm F).bSize + (L.map BForm.bSize).sum + L.length ≤ S_cap →
      AFRes b (bFormToAlg R n (forestForm (L.foldl (fun acc x => forestPush x acc) F))) (.const 0)
        (40000000000 * L.length * (F_cap + L.length + 1) * (S_cap + 2) ^ 2 + 1)
  | [], _, hF, _, _, _, _, _ => (afUseEq b hF).weaken (by simp; try omega)
  | x :: xs, _, hF, hL, S_cap, F_cap, hF_len, hS_cap =>
      let hx := hL 0 (by simp)
      let F' := forestPush x F
      ((afForestPushTree b (.leaf x) F hx.2 hF).chain fun b1 p1 _ hF1 =>
        afBalAndAux b1 F' xs hF1
          (fun k hk =>
            ⟨(hL (k + 1) (by simp at hk ⊢; omega)).1,
              (hL (k + 1) (by simp at hk ⊢; omega)).2.mono p1⟩)
          S_cap (F_cap + 1)
          (by have hl := forestPushTree_length_le (.leaf x) F; dsimp only [F', forestPush]; omega)
          (by
            have hb := forestForm_pushTree_bSize_le (.leaf x) F
            dsimp only [F', forestPush, BalTree.toForm] at hb ⊢
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hS_cap; omega)).weaken (by
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hS_cap
        have hF_bd : x.bSize + (forestForm F).bSize + 2 ≤ S_cap + 2 := by omega
        have hsq : (x.bSize + (forestForm F).bSize + 2) ^ 2 ≤ (S_cap + 2) ^ 2 :=
          Nat.pow_le_pow_left hF_bd 2
        have hmul1 : (F.length + 1) * (x.bSize + (forestForm F).bSize + 2) ^ 2 ≤
            (F_cap + xs.length + 2) * (S_cap + 2) ^ 2 := Nat.mul_le_mul (by omega) hsq
        let K1 := 40000000000 * xs.length * ((F_cap + 1) + xs.length + 1) * (S_cap + 2) ^ 2 + 1
        let K2 := 40000000000 * (F_cap + xs.length + 2) * (S_cap + 2) ^ 2
        have h40 : 40000000000 * (F.length + 1) * (x.bSize + (forestForm F).bSize + 2) ^ 2 ≤ K2 := by
          calc _ = 40000000000 * ((F.length + 1) * (x.bSize + (forestForm F).bSize + 2) ^ 2) := by ring
            _ ≤ 40000000000 * ((F_cap + xs.length + 2) * (S_cap + 2) ^ 2) := Nat.mul_le_mul_left _ hmul1
            _ = K2 := by dsimp only [K2]; ring
        have hex : 40000000000 * (x :: xs).length * (F_cap + (x :: xs).length + 1) *
            (S_cap + 2) ^ 2 + 1 = K2 + K1 := by
          dsimp only [K1, K2]; rw [List.length_cons]; ring
        dsimp only [BalTree.toForm]
        calc _ ≤ K2 + K1 := Nat.add_le_add_right h40 K1
          _ = _ := hex.symm)

private structure ClauseSimState (R : Type) [CommRing R] (n : Nat) (cnf : CNF n)
    (b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)) (k : Nat) where
  b : AlgFregeBuilder R (cnfToAlgAxioms R cnf)
  pref : b0.IsPrefix b
  size_le : b.size ≤ b0.size + 900000 * k * (cnfSize cnf + 1) ^ 2
  hclause : ∀ j, j < k → (hjc : j < cnf.length) →
    Σ' idx, b.HasEq idx (bFormToAlg R n (clauseToBalBForm (cnf[j]'hjc))) (.const 0)

private def afCompileClauses {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (b : AlgFregeBuilder R (cnfToAlgAxioms R cnf)) (k : Nat) (hk : k ≤ cnf.length) :
    ClauseSimState R n cnf b k :=
  Nat.rec (motive := fun m => m ≤ cnf.length → ClauseSimState R n cnf b m)
    (fun _ => ⟨b, AlgFregeBuilder.IsPrefix.refl b, by simp, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩)
    (fun m recFn hk1 =>
      let rec0 := recFn (by omega)
      let r1 := afClauseToBalBFormZero rec0.b m (by omega)
      { b := r1.b, pref := rec0.pref.trans r1.pref,
        size_le := by
          have hsz := rec0.size_le; have hs1 := r1.size_le
          have hcl : cnf[m].length + 1 ≤ cnfSize cnf := length_lt_cnfSize (List.getElem_mem (by omega))
          have hpow : (cnf[m].length + 1) ^ 2 ≤ (cnfSize cnf + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hm1 : 900000 * (cnf[m].length + 1) ^ 2 ≤ 900000 * (cnfSize cnf + 1) ^ 2 :=
            Nat.mul_le_mul_left _ hpow
          have hex : 900000 * (m + 1) * (cnfSize cnf + 1) ^ 2 =
              900000 * m * (cnfSize cnf + 1) ^ 2 + 900000 * (cnfSize cnf + 1) ^ 2 := by ring
          rw [Nat.succ_eq_add_one]; omega,
        hclause := fun j hj hjc =>
          if hjk : j < m then
            let p := rec0.hclause j hjk hjc
            ⟨p.1, p.2.mono r1.pref⟩
          else by
            have hjeq : j = m := by omega
            subst hjeq; exact ⟨r1.idx, r1.hasEq⟩ })
    k hk

private structure DAGSimState (R : Type) [CommRing R] (n : Nat) (cnf : CNF n)
    (b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)) (prev : List BForm) where
  b : AlgFregeBuilder R (cnfToAlgAxioms R cnf)
  bpref : b0.IsPrefix b
  idxs : List Nat
  hlen : idxs.length = prev.length
  hspec : ∀ (k : Nat) (hk : k < prev.length),
    b.HasEq (idxs[k]'(hlen ▸ hk)) (bFormToAlg R n (prev[k]'hk)) (.const 0)

private def DAGSimState.castEq {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)} {L1 L2 : List BForm}
    (h : L1 = L2) (st : DAGSimState R n cnf b0 L1) : DAGSimState R n cnf b0 L2 :=
  h ▸ st

private theorem DAGSimState.castEq_b {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)} {L1 L2 : List BForm}
    (h : L1 = L2) (st : DAGSimState R n cnf b0 L1) : (st.castEq h).b = st.b := by
  subst h; rfl

private def dagStepsCompile {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    {b0 : AlgFregeBuilder R (cnfToAlgAxioms R cnf)} (S_cap : Nat) :
    ∀ (prev : List BForm) (st : DAGSimState R n cnf b0 prev) (steps : List DAGStep),
      (∀ k (hk : k < steps.length), steps[k].isValid (prev ++ (steps.take k).map DAGStep.formula) = true) →
      (∀ f ∈ prev, f.bSize ≤ S_cap) →
      (∀ s ∈ steps, s.formula.bSize ≤ S_cap) →
      { st' : DAGSimState R n cnf b0 (prev ++ steps.map DAGStep.formula) //
        st'.b.size ≤ st.b.size + steps.length * (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) }
  | prev, st, [], _, _, _ => ⟨st.castEq (by simp), by rw [DAGSimState.castEq_b]; simp⟩
  | prev, st, s :: ss, hv, hprev_sz, hss_sz =>
      have hs_val : s.isValid prev = true := by
        have h0 := hv 0 (by simp)
        simpa [List.take, List.map, List.append_nil] using h0
      have hs_sz : s.formula.bSize ≤ S_cap := hss_sz s List.mem_cons_self
      let stepRes : AFRes st.b (bFormToAlg R n s.formula) (.const 0)
          (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) :=
        match s, hs_val, hs_sz with
        | .ax a, _, hs_a =>
            (afFregeAxiom st.b a).weaken (by
              have hsq : a.formula.bSize * a.formula.bSize ≤ S_cap * S_cap := Nat.mul_le_mul hs_a hs_a
              have h30 : 30000000000 * a.formula.bSize * a.formula.bSize ≤
                  30000000000 * S_cap * S_cap := by
                rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hsq
              omega)
        | .mp i j concl, hs_mp, hs_c =>
            match hi_opt : prev[i]?, hj_opt : prev[j]? with
            | some (.imp ant c), some g =>
                if hEq : ant = g ∧ c = concl then
                  have hi : i < prev.length := by
                    by_contra hlt; rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hi_opt
                    cases hi_opt
                  have hj : j < prev.length := by
                    by_contra hlt; rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hj_opt
                    cases hj_opt
                  have hi_eq : prev[i]'hi = .imp ant concl := by
                    rw [List.getElem?_eq_getElem hi] at hi_opt
                    rw [← hEq.2]; exact Option.some.inj hi_opt
                  have hj_eq : prev[j]'hj = ant := by
                    rw [List.getElem?_eq_getElem hj] at hj_opt
                    rw [hEq.1]; exact Option.some.inj hj_opt
                  have hant_sz : ant.bSize ≤ S_cap := hprev_sz ant (hj_eq ▸ List.getElem_mem hj)
                  have hc_sz : concl.bSize ≤ S_cap := hs_c
                  (afMP st.b (hi_eq ▸ st.hspec i hi) (hj_eq ▸ st.hspec j hj)).weaken (by omega)
                else False.elim (by simp [DAGStep.isValid, hi_opt, hj_opt, hEq] at hs_mp)
            | none, _ | some (.var _), _ | some .bot, _ | some .top, _
            | some (.neg _), _ | some (.and _ _), _ | some (.or _ _), _
            | some (.imp _ _), none =>
                False.elim (by simp [DAGStep.isValid, hi_opt, hj_opt] at hs_mp)
      let st1 : DAGSimState R n cnf b0 (prev ++ [s.formula]) :=
        { b := stepRes.b, bpref := st.bpref.trans stepRes.pref,
          idxs := st.idxs ++ [stepRes.idx], hlen := by simp [st.hlen],
          hspec := fun k hk => by
            simp only [List.length_append, List.length_singleton] at hk
            by_cases hk' : k < prev.length
            · have hk_idx : k < st.idxs.length := by rw [st.hlen]; exact hk'
              simpa [List.getElem_append_left hk_idx, List.getElem_append_left hk'] using
                (st.hspec k hk').mono stepRes.pref
            · have hkeq : k = prev.length := by omega
              subst hkeq
              let idxs' := st.idxs ++ [stepRes.idx]; let prev' := prev ++ [s.formula]
              have h1 : idxs'[prev.length]'(by simp [idxs', st.hlen]) = stepRes.idx := by
                dsimp only [idxs']; rw [List.getElem_append_right (by simp [st.hlen])]; simp [st.hlen]
              have h2 : prev'[prev.length]'(by simp [prev']) = s.formula := by
                dsimp only [prev']; rw [List.getElem_append_right (le_refl _)]; simp
              change stepRes.b.HasEq (idxs'[prev.length]'(by simp [idxs', st.hlen]))
                (bFormToAlg R n (prev'[prev.length]'(by simp [prev']))) (.const 0)
              rw [h1, h2]; exact stepRes.hasEq }
      let rec1 := dagStepsCompile S_cap (prev ++ [s.formula]) st1 ss
        (fun k hk => by
          have hkv := hv (k + 1) (by simp at hk ⊢; omega)
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using hkv)
        (fun f hf => by
          rcases List.mem_append.mp hf with h1 | h2
          · exact hprev_sz f h1
          · rw [List.mem_singleton.mp h2]; exact hs_sz)
        (fun t ht => hss_sz t (List.mem_cons_of_mem s ht))
      ⟨rec1.1.castEq (by simp [List.append_assoc]), by
        have h1 : st1.b.size ≤ st.b.size + (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) :=
          stepRes.size_le
        have h2 : rec1.1.b.size ≤ st1.b.size + ss.length * (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) :=
          rec1.2
        rw [DAGSimState.castEq_b]
        calc rec1.1.b.size
            ≤ st1.b.size + ss.length * (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) := h2
          _ ≤ st.b.size + (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) +
                ss.length * (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) := Nat.add_le_add_right h1 _
          _ = st.b.size + (s :: ss).length * (30000000000 * S_cap * S_cap + 4000 * S_cap + 300) := by
              rw [List.length_cons, Nat.succ_mul]; ring⟩

private theorem cnf_clauseToBalBForm_sum {n : Nat} (cnf : CNF n) :
    ((cnf.map clauseToBalBForm).map BForm.bSize).sum ≤ 9 * cnfSize cnf := by
  induction cnf with
  | nil => simp [cnfSize]
  | cons C cs ih =>
      have hbo := balOr_bSize_le (C.map litToBForm)
      have hlit := clause_litToBForm_bSize_sum C
      simp only [List.map_cons, List.sum_cons, cnfSize, clauseToBalBForm] at ih ⊢
      omega

private theorem cnf_length_le_cnfSize {n : Nat} (cnf : CNF n) : cnf.length ≤ cnfSize cnf := by
  induction cnf with
  | nil => simp [cnfSize]
  | cons C cs ih => simp only [List.length_cons, cnfSize]; omega

/-- **`DAG`-Frege `p`-Simulates in `AlgFrege` (`dagFrege_p_simulates_in_algFrege`):**
Over every nontrivial commutative ring `R`, `algFregeCNFSystem R` `p`-simulates `dagFregeCNFSystem`. -/
theorem dagFrege_p_simulates_in_algFrege (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (algFregeCNFSystem R) dagFregeCNFSystem := by
  refine ⟨9000000000000, 5, fun {n cnf} π => ?_⟩
  change DAGFregeProof (.neg (cnfToBalBForm cnf)) at π
  let b0 := AlgFregeBuilder.empty R (cnfToAlgAxioms R cnf)
  let st0 : DAGSimState R n cnf b0 [] :=
    { b := b0, bpref := AlgFregeBuilder.IsPrefix.refl _, idxs := [], hlen := rfl,
      hspec := fun _ hk => nomatch hk }
  have hmax : ∀ s ∈ π.steps, s.formula.bSize ≤ π.dagSize := fun s hs =>
    list_mem_map_sum_le BForm.bSize (List.mem_map.mpr ⟨s, hs, rfl⟩)
  let comp := dagStepsCompile π.dagSize [] st0 π.steps
    (fun k hk => by simpa using π.valid k hk) (fun _ h => nomatch h) hmax
  have hne : π.steps ≠ [] := π.nonempty
  let forms := π.steps.map DAGStep.formula
  have hk_lt : π.steps.length - 1 < forms.length := by
    dsimp only [forms]
    simp [Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne) one_pos]
  have hlast_form : forms[π.steps.length - 1]'hk_lt = .neg (cnfToBalBForm cnf) := by
    dsimp only [forms]
    rw [List.getElem_map, ← List.getLast_eq_getElem hne]; exact π.concl_eq
  have hneg_zero : comp.1.b.HasEq (comp.1.idxs[π.steps.length - 1]'(comp.1.hlen ▸ hk_lt))
      (bFormToAlg R n (.neg (cnfToBalBForm cnf))) (.const 0) := by
    have h := comp.1.hspec (π.steps.length - 1) hk_lt
    dsimp only [forms] at hlast_form
    simpa [hlast_form] using h
  let clComp := afCompileClauses comp.1.b cnf.length (le_refl _)
  let rTop := afRefl clComp.b (.const 0)
  let L := cnf.map clauseToBalBForm
  have hL_eq : ∀ k (hk : k < L.length), Σ' ik, rTop.b.HasEq ik (bFormToAlg R n L[k]) (.const 0) :=
    fun k hk => by
      have hk' : k < cnf.length := by simpa [L] using hk
      let p := clComp.hclause k hk' hk'
      exact ⟨p.1, by simpa [L, List.getElem_map] using p.2.mono rTop.pref⟩
  have hsumL := cnf_clauseToBalBForm_sum cnf
  have hcnf_len := cnf_length_le_cnfSize cnf
  let rBal := afBalAndAux rTop.b [] L rTop.hasEq hL_eq (10 * cnfSize cnf + 2) cnf.length
    (by simp) (by
      have hlenL : L.length = cnf.length := by dsimp only [L]; exact List.length_map _
      have hsumL' : (L.map BForm.bSize).sum ≤ 9 * cnfSize cnf := hsumL
      simp only [forestForm, BForm.bSize]; omega)
  let rOne := (afSymmM (afOneSubZero rBal.b rBal.hasEq)).thenTransP fun b1 hp1 =>
    afUseEq b1 ((hneg_zero.mono (clComp.pref.trans rTop.pref)).mono (rBal.pref.trans hp1))
  let Z := π.dagSize + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hlen_pi : π.steps.length ≤ π.dagSize := by
    have aux : ∀ xs : List DAGStep, xs.length ≤ (xs.map fun s => s.formula.bSize).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := bForm_one_le_bSize x.formula; omega
    simpa [DAGFregeProof.dagSize, DAGFregeProof.lines, Function.comp_def] using aux π.steps
  have hbal_sz : (cnfToBalBForm cnf).bSize ≤ 10 * Z := by
    have aux : ∀ (l : List BForm) (F : BalForest),
        (forestForm (l.foldl (fun acc x => forestPush x acc) F)).bSize ≤
          (forestForm F).bSize + (l.map BForm.bSize).sum + l.length := by
      intro l; induction l with
      | nil => intro F; simp
      | cons x xs ih =>
          intro F; simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
          have h1 := ih (forestPush x F)
          have h2 : (forestForm (forestPush x F)).bSize ≤ x.bSize + (forestForm F).bSize + 1 :=
            forestForm_pushTree_bSize_le (.leaf x) F
          omega
    have hb := aux (cnf.map clauseToBalBForm) []
    simp only [forestForm, BForm.bSize] at hb
    dsimp only [cnfToBalBForm, balAnd, balAndForest] at *; simp only [List.length_map] at hb ⊢; omega
  have hbf_alg : (bFormToAlg R n (cnfToBalBForm cnf)).size ≤ 100 * Z :=
    le_trans (bFormToAlg_size_le R n (cnfToBalBForm cnf)) (by omega)
  let B_fin := comp.1.b.size + 900000 * cnf.length * (cnfSize cnf + 1) ^ 2 +
    40000000000 * L.length * (cnf.length + L.length + 1) * (10 * cnfSize cnf + 4) ^ 2 + 5000 * Z + 200
  let finRes : AFRes b0 (.const 1) (.const 0) B_fin :=
    { b := rOne.b, idx := rOne.idx,
      pref := comp.1.bpref.trans (clComp.pref.trans (rTop.pref.trans (rBal.pref.trans rOne.pref))),
      hasEq := rOne.hasEq,
      size_le := by
        have hcomp := comp.2; have hcl := clComp.size_le; have hrtop := rTop.size_le
        have hrbal := rBal.size_le; have hrone := rOne.size_le
        have hst0 : st0.b.size = 0 := by simp [st0, b0, AlgFregeBuilder.size, AlgFregeBuilder.empty]
        have h0 : b0.size = 0 := by simp [b0, AlgFregeBuilder.size, AlgFregeBuilder.empty]
        have hbal_eq : (bFormToAlg R n (forestForm (L.foldl (fun acc x => forestPush x acc) []))).size =
            (bFormToAlg R n (cnfToBalBForm cnf)).size := rfl
        have hsub_one : (bFormToAlg R n (forestForm (L.foldl (fun acc x => forestPush x acc) []))).oneSub.size =
            (bFormToAlg R n (cnfToBalBForm cnf)).size + 3 := by rw [AlgFormula.size_oneSub, hbal_eq]
        have hc0 : (AlgFormula.const (0 : R) : AlgFormula R n).size = 1 := rfl
        have hc1 : (AlgFormula.const (1 : R) : AlgFormula R n).size = 1 := rfl
        have hrone_bd : rOne.b.size ≤ rBal.b.size + (5000 * Z + 189) := by
          have hr1 : 20 * (bFormToAlg R n (forestForm (L.foldl (fun acc x => forestPush x acc) []))).size + 100 +
              (AlgFormula.const (1 : R) : AlgFormula R n).size +
              (bFormToAlg R n (forestForm (L.foldl (fun acc x => forestPush x acc) []))).oneSub.size + 1 + 0 +
              (AlgFormula.const (1 : R) : AlgFormula R n).size +
              (AlgFormula.const (0 : R) : AlgFormula R n).size + 1 ≤ 5000 * Z + 189 := by
            rw [hbal_eq, hsub_one, hc0, hc1]; omega
          exact le_trans hrone (Nat.add_le_add_left hr1 rBal.b.size)
        have hrbal_bd : rBal.b.size ≤ rTop.b.size +
            (40000000000 * L.length * (cnf.length + L.length + 1) * (10 * cnfSize cnf + 4) ^ 2 + 1) :=
          le_trans hrbal (le_of_eq (by ring))
        have htop_bd : rTop.b.size ≤ clComp.b.size + 10 :=
          le_trans hrtop (Nat.add_le_add_left (by rw [hc0]; decide) clComp.b.size)
        have hstep1 : rTop.b.size ≤
            comp.1.b.size + 900000 * cnf.length * (cnfSize cnf + 1) ^ 2 + 10 :=
          le_trans htop_bd (Nat.add_le_add_right hcl 10)
        have hstep2 : rBal.b.size ≤ comp.1.b.size + 900000 * cnf.length * (cnfSize cnf + 1) ^ 2 + 10 +
            (40000000000 * L.length * (cnf.length + L.length + 1) * (10 * cnfSize cnf + 4) ^ 2 + 1) :=
          le_trans hrbal_bd (Nat.add_le_add_right hstep1 _)
        have hstep3 := le_trans hrone_bd (Nat.add_le_add_right hstep2 (5000 * Z + 189))
        exact le_trans hstep3 (le_trans (le_of_eq (by dsimp only [B_fin]; ring)) (Nat.le_add_left B_fin b0.size)) }
  let fin := afFinishProof finRes; refine ⟨fin.1, ?_⟩
  have hcomp_bd : comp.1.b.size ≤ 31000000000 * Z ^ 3 := by
    have h1 : π.dagSize ≤ Z := by dsimp only [Z]; omega
    have h2 : π.dagSize * π.dagSize ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
    have h3 : 30000000000 * π.dagSize * π.dagSize + 4000 * π.dagSize + 300 ≤ 31000000000 * Z ^ 2 := by
      have hlin : Z ≤ Z ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) Z
      have h1Z2 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ1; rw [Nat.mul_assoc]; nlinarith
    have hst0 : st0.b.size = 0 := by simp [st0, b0, AlgFregeBuilder.size, AlgFregeBuilder.empty]
    have hcomp : comp.1.b.size ≤ π.steps.length *
        (30000000000 * π.dagSize * π.dagSize + 4000 * π.dagSize + 300) := by have := comp.2; omega
    calc comp.1.b.size ≤ Z * (31000000000 * Z ^ 2) := le_trans hcomp (Nat.mul_le_mul (by omega) h3)
      _ = 31000000000 * Z ^ 3 := by ring
  have hcl_bd : 900000 * cnf.length * (cnfSize cnf + 1) ^ 2 ≤ 900000 * Z ^ 3 := by
    have h1 : cnfSize cnf + 1 ≤ Z := by dsimp only [Z]; omega
    calc _ ≤ 900000 * Z * Z ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 900000 (by omega)) (Nat.pow_le_pow_left h1 2)
      _ = 900000 * Z ^ 3 := by ring
  have hbal_bd : 40000000000 * L.length * (cnf.length + L.length + 1) * (10 * cnfSize cnf + 4) ^ 2 ≤
      8000000000000 * Z ^ 4 := by
    have hLlen : L.length = cnf.length := List.length_map _; have hL_bd : L.length ≤ Z := by dsimp only [Z]; omega
    have h1 : cnf.length + L.length + 1 ≤ 2 * Z := by dsimp only [Z]; omega
    have hsq : (10 * cnfSize cnf + 4) ^ 2 ≤ 100 * Z ^ 2 :=
      le_trans (Nat.pow_le_pow_left (by show 10 * cnfSize cnf + 4 ≤ 10 * Z; dsimp only [Z]; omega) 2)
        (le_of_eq (by ring))
    calc _ ≤ 40000000000 * Z * (2 * Z) * (100 * Z ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hL_bd) h1) hsq
      _ = 8000000000000 * Z ^ 4 := by ring
  have hZ35 := Nat.pow_le_pow_right hZ1 (by omega : 3 ≤ 5); have hZ45 := Nat.pow_le_pow_right hZ1 (by omega : 4 ≤ 5)
  have hZ15 : Z ≤ Z ^ 5 := Nat.le_self_pow (by decide : 5 ≠ 0) Z; have h1Z5 := Nat.one_le_pow 5 Z hZ1
  have hfin : fin.1.size ≤ B_fin + 20 := fin.2; dsimp only [B_fin] at hfin
  calc fin.1.size ≤ 31000000000 * Z ^ 5 + 900000 * Z ^ 5 + 8000000000000 * Z ^ 5 + 5000 * Z ^ 5 +
        220 * Z ^ 5 := by nlinarith [hcomp_bd, hcl_bd, hbal_bd, hZ35, hZ45, hZ15, h1Z5]
    _ = 8031000905220 * Z ^ 5 := by ring
    _ ≤ 9000000000000 * (π.dagSize + cnfSize cnf + n + 2) ^ 5 := Nat.mul_le_mul_right _ (by decide)
end DAGFregeSimulation
end PNP.AlgebraicEquationalFrege
