/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IdealProofSystemCore
import PNP.IdealProofSystemAndValiant
import PNP.MonicShiftAndMultiplicityElimCore
import PNP.MultivariateHenselFactorLifting

/-!
# Kaltofen's Theorem: Closure of Valiant's `VP` Under Multivariate Factoring

This module combines monic shifting and characteristic-zero multiplicity elimination
(`PNP.MonicShiftAndMultiplicityElimCore`) with constructive multivariate Hensel lifting
(`PNP.MultivariateHenselFactorLifting`) to formalize **Kaltofen's factoring closure theorem**
(*STOC 1986* / *SICOMP 1989*), together with high-multiplicity power-root extensions
(Bürgisser *2000*; Chou–Kumar–Solomon *FOCS 2018*), for algebraic circuits and Valiant's
complexity class `VP` over fields of characteristic zero.

## Main Results

1. **Irreducible Factor Circuit (`kaltofen_irreducible_factor_circuit`)**:
   Given an algebraic circuit `C_f` computing a nonzero polynomial `f` over `[Field F] [CharZero F]`
   and an irreducible divisor `g ∣ f`, constructs an explicit algebraic circuit `C_g` computing
   `g` with `C_g.formalDegree ≤ g.totalDegree` and `C_g.size` bounded polynomially in
   `(n, C_f.formalDegree, C_f.size, g.totalDegree)`.
2. **Arbitrary-Degree Factor Circuit (`kaltofen_factor_circuit`)**:
   Extending from irreducible factors via unique factorization induction on `g.totalDegree`,
   constructs an explicit circuit `C_g` for any divisor `g ∣ f` (`f ≠ 0`), including high-power
   divisors `g ^ e ∣ f` (`kaltofen_factor_circuit_of_pow_dvd`).
3. **Asymptotic Closure of Valiant's `VP` (`kaltofen_inVP_of_dvd_zeroPreserving`,
   `kaltofen_inVP_of_pow_inVP`, `kaltofen_inVP_pow_const_iff`)**:
   Any polynomial family dividing a `VP` family cleanly (matching variable arities and vanishing
   where the parent vanishes) belongs to `VP`, and for any `e ≥ 1` a family `P` lies in `VP` if
   and only if `P ^ e` lies in `VP` (including `permanentFamily`).
-/

namespace PNP.KaltofenVPFactorClosureTheorem

open PNP.IdealProofSystem
open PNP.MonicShiftAndMultiplicityElimCore
open PNP.MultivariateHenselFactorLifting
open scoped Polynomial

section CircuitCombinators

/-- Constant-output `n`-variate algebraic circuit returning `c : R`. -/
def constCircuit {R : Type} (n : Nat) (c : R) : AlgCircuit R n where
  gates := [.const c]
  out := 0

/-- Specification of `constCircuit`: exact polynomial, zero formal degree, size `2`,
and `WellFormed = true`. -/
theorem constCircuit_spec {R : Type} [CommRing R] (n : Nat) (c : R) :
    (constCircuit n c).toMvPoly = MvPolynomial.C c ∧
      (constCircuit n c).formalDegree = 0 ∧
      (constCircuit n c).size = 2 ∧
      (constCircuit n c).numGates = 1 ∧
      (constCircuit n c).WellFormed = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Rename all input variables appearing in a single gate along `f : Fin n → Fin m`. -/
def renameGate {R : Type} {n m : Nat} (f : Fin n → Fin m) : AlgGate R n → AlgGate R m
  | .const c => .const c
  | .var v => .var (f v)
  | .add i j => .add i j
  | .mul i j => .mul i j

/-- Rename all input variables appearing in an `AlgCircuit R n` along `f : Fin n → Fin m`. -/
def renameCircuitVars {R : Type} {n m : Nat} (f : Fin n → Fin m) (C : AlgCircuit R n) :
    AlgCircuit R m where
  gates := C.gates.map (renameGate f)
  out := C.out

private theorem evalAlgGates_renameGate {R S : Type} [Zero S] [Add S] [Mul S] {n m : Nat}
    (constMap : R → S) (x : Fin m → S) (f : Fin n → Fin m) :
    ∀ (gs : List (AlgGate R n)) (vals : List S),
      evalAlgGates constMap x vals (gs.map (renameGate f)) =
        evalAlgGates constMap (fun v => x (f v)) vals gs
  | [], _ => rfl
  | g :: gs, vals => by
    have hg : evalAlgGate constMap x vals (renameGate f g) =
        evalAlgGate constMap (fun v => x (f v)) vals g := by
      cases g <;> rfl
    simp only [List.map_cons, evalAlgGates, hg]
    exact evalAlgGates_renameGate constMap x f gs _

private theorem evalGateDegs_renameGate {R : Type} {n m : Nat} (f : Fin n → Fin m) :
    ∀ (gs : List (AlgGate R n)) (degs : List Nat),
      evalGateDegs degs (gs.map (renameGate f)) = evalGateDegs degs gs
  | [], _ => rfl
  | g :: gs, degs => by
    have hg : evalGateDeg degs (renameGate f g) = evalGateDeg degs g := by
      cases g <;> rfl
    simp only [List.map_cons, evalGateDegs, hg]
    exact evalGateDegs_renameGate f gs _

/-- `renameCircuitVars` preserves `size`, `numGates`, and `formalDegree`, and renames the
represented `MvPolynomial` via `MvPolynomial.rename f`. -/
theorem renameCircuitVars_spec {R : Type} [CommRing R] {n m : Nat}
    (f : Fin n → Fin m) (C : AlgCircuit R n) :
    (renameCircuitVars f C).toMvPoly = MvPolynomial.rename f C.toMvPoly ∧
      (renameCircuitVars f C).formalDegree = C.formalDegree ∧
      (renameCircuitVars f C).size = C.size ∧
      (renameCircuitVars f C).numGates = C.numGates := by
  have hpoly : (renameCircuitVars f C).toMvPoly = MvPolynomial.rename f C.toMvPoly := by
    have hmap : (MvPolynomial.rename f : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin m) R).toRingHom =
        MvPolynomial.eval₂Hom MvPolynomial.C (fun v => MvPolynomial.X (f v)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      · intro i
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
          MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    calc (renameCircuitVars f C).toMvPoly
        = (evalAlgGates MvPolynomial.C MvPolynomial.X [] (C.gates.map (renameGate f))).getD C.out 0 := rfl
      _ = (evalAlgGates MvPolynomial.C (fun v => MvPolynomial.X (f v)) [] C.gates).getD C.out 0 := by
          rw [evalAlgGates_renameGate]
      _ = C.evalHom MvPolynomial.C (fun v => MvPolynomial.X (f v)) := rfl
      _ = (MvPolynomial.eval₂Hom MvPolynomial.C (fun v => MvPolynomial.X (f v))) C.toMvPoly := by
          rw [AlgCircuit.eval₂Hom_toMvPoly]
      _ = MvPolynomial.rename f C.toMvPoly := by
          rw [← hmap]; rfl
  have hdeg : (renameCircuitVars f C).formalDegree = C.formalDegree := by
    unfold renameCircuitVars AlgCircuit.formalDegree
    dsimp only
    rw [evalGateDegs_renameGate]
  have hsize : (renameCircuitVars f C).size = C.size := by
    simp only [renameCircuitVars, AlgCircuit.size, List.length_map]
  have hgates : (renameCircuitVars f C).numGates = C.numGates := by
    simp only [renameCircuitVars, AlgCircuit.numGates, List.length_map]
  exact ⟨hpoly, hdeg, hsize, hgates⟩

/-- Sequentially emit variable wires `0, 1, ..., k - 1` into `b : AlgBuilder R n`. -/
def emitPrefixVars {R : Type} {n : Nat} (b : AlgBuilder R n) :
    (k : Nat) → k ≤ n → AlgBuilder R n × (Nat → Nat)
  | 0, _ => (b, fun _ => 0)
  | k + 1, hk =>
    let prev := emitPrefixVars b k (Nat.le_of_succ_le hk)
    let step := prev.1.emitVar ⟨k, hk⟩
    (step.1, fun i => if i = k then step.2 else prev.2 i)

/-- Specification of `emitPrefixVars`: preserves prefix and seeding, extends gate count by `k`,
and seeds wires `0..k-1` with exact coordinates and formal degree `1`. -/
theorem emitPrefixVars_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (b : AlgBuilder R n) :
    ∀ (k : Nat) (hk : k ≤ n) (_hb : b.Seeded) (ι : R →+* S) (x : Fin n → S),
      let res := emitPrefixVars b k hk
      b.IsPrefix res.1 ∧
        res.1.gates.length = b.gates.length + k ∧
        ∀ i (hi : i < k),
          res.2 i < res.1.gates.length ∧
            res.1.evalWire ι x (res.2 i) = x ⟨i, lt_of_lt_of_le hi hk⟩ ∧
            res.1.wireDeg (res.2 i) = 1
  | 0, hk, _hb, _ι, _x => by
    refine ⟨AlgBuilder.IsPrefix.refl b, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    simp only [emitPrefixVars, Nat.add_zero]
  | k + 1, hk, hb, ι, x => by
    have ih := emitPrefixVars_spec b k (Nat.le_of_succ_le hk) hb ι x
    set prev := emitPrefixVars b k (Nat.le_of_succ_le hk)
    obtain ⟨hpref_prev, hlen_prev, hwires_prev⟩ := ih
    obtain ⟨hpref_step, hlen_step, hlt_step, heval_step, hdeg_step⟩ :=
      prev.1.emitVar_spec ⟨k, hk⟩ ι x
    refine ⟨hpref_prev.trans hpref_step, ?_, ?_⟩
    · simp only [emitPrefixVars]
      change (prev.1.emitVar ⟨k, hk⟩).1.gates.length = b.gates.length + (k + 1)
      omega
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simpa only [emitPrefixVars, ↓reduceIte] using ⟨hlt_step, heval_step, hdeg_step⟩
      · have hik_lt : i < k := by omega
        obtain ⟨hlt_i, heval_i, hdeg_i⟩ := hwires_prev i hik_lt
        have heval_stay : (prev.1.emitVar ⟨k, hk⟩).1.evalWire ι x (prev.2 i) =
            prev.1.evalWire ι x (prev.2 i) := hpref_step.evalWire_eq hlt_i ι x
        have hdeg_stay : (prev.1.emitVar ⟨k, hk⟩).1.wireDeg (prev.2 i) =
            prev.1.wireDeg (prev.2 i) := hpref_step.wireDeg_eq hlt_i
        have hlt_new : prev.2 i < (prev.1.emitVar ⟨k, hk⟩).1.gates.length := by omega
        simp only [emitPrefixVars, hik, ↓reduceIte]
        change prev.2 i < (prev.1.emitVar ⟨k, hk⟩).1.gates.length ∧
            (prev.1.emitVar ⟨k, hk⟩).1.evalWire ι x (prev.2 i) =
              x ⟨i, lt_of_lt_of_le hi hk⟩ ∧
            (prev.1.emitVar ⟨k, hk⟩).1.wireDeg (prev.2 i) = 1
        refine ⟨hlt_new, ?_, ?_⟩
        · simpa only [heval_stay] using heval_i
        · simpa only [hdeg_stay] using hdeg_i

/-- Multiply two `n`-variate circuits `C₁` and `C₂` inside a fresh `AlgBuilder R n`. -/
def mulCircuits {R : Type} [CommRing R] {n : Nat} (C₁ C₂ : AlgCircuit R n) : AlgCircuit R n :=
  let b0 := AlgBuilder.init R n
  let sVars := emitPrefixVars b0 n (le_refl n)
  let varWires : Fin n → Nat := fun v => sVars.2 v.val
  let s1 := sVars.1.embedCircuit C₁ varWires
  let s2 := s1.1.embedCircuit C₂ varWires
  let s3 := s2.1.emitMul s1.2 s2.2
  s3.1.toCircuit s3.2

/-- Specification of `mulCircuits`: computes `C₁.toMvPoly * C₂.toMvPoly`, preserves degree sum,
and has size `C₁.size + C₂.size + n + 3`. -/
theorem mulCircuits_spec {R : Type} [CommRing R] {n : Nat} (C₁ C₂ : AlgCircuit R n) :
    (mulCircuits C₁ C₂).toMvPoly = C₁.toMvPoly * C₂.toMvPoly ∧
      (mulCircuits C₁ C₂).formalDegree ≤ C₁.formalDegree + C₂.formalDegree ∧
      (mulCircuits C₁ C₂).size = C₁.size + C₂.size + n + 3 := by
  let ι : R →+* MvPolynomial (Fin n) R := MvPolynomial.C
  let x : Fin n → MvPolynomial (Fin n) R := MvPolynomial.X
  let b0 := AlgBuilder.init R n
  let sVars := emitPrefixVars b0 n (le_refl n)
  let varWires : Fin n → Nat := fun v => sVars.2 v.val
  let s1 := sVars.1.embedCircuit C₁ varWires
  let s2 := s1.1.embedCircuit C₂ varWires
  let s3 := s2.1.emitMul s1.2 s2.2
  have hdef : mulCircuits C₁ C₂ = s3.1.toCircuit s3.2 := rfl
  rw [hdef]
  obtain ⟨hb0_seed, hb0_len⟩ := AlgBuilder.init_seeded R n
  obtain ⟨hpref_v, hlen_v, hwires_v⟩ := emitPrefixVars_spec b0 n (le_refl n) hb0_seed ι x
  have hvars1 : ∀ v : Fin n, varWires v < sVars.1.gates.length := fun v =>
    (hwires_v v.val v.isLt).1
  have hb1_seed : sVars.1.Seeded := hb0_seed.mono hpref_v
  obtain ⟨hpref_1, hlen_1, hlt_1, heval_1, hdeg_1⟩ :=
    sVars.1.embedCircuit_spec hb1_seed C₁ varWires hvars1 ι x
  have hvars2 : ∀ v : Fin n, varWires v < s1.1.gates.length := fun v => by
    have hlt := hvars1 v
    have hlen1' : s1.1.gates.length = sVars.1.gates.length + C₁.numGates := hlen_1
    omega
  have hb2_seed : s1.1.Seeded := hb1_seed.mono hpref_1
  obtain ⟨hpref_2, hlen_2, hlt_2, heval_2, hdeg_2⟩ :=
    s1.1.embedCircuit_spec hb2_seed C₂ varWires hvars2 ι x
  obtain ⟨hpref_3, hlen_3, _hlt_3, heval_3, hdeg_3⟩ :=
    s2.1.emitMul_spec s1.2 s2.2 ι x
  have hvar_eval : (fun v : Fin n => sVars.1.evalWire ι x (varWires v)) = x := by
    funext v
    exact (hwires_v v.val v.isLt).2.1
  have hvar_deg1 : ∀ v : Fin n, sVars.1.wireDeg (varWires v) ≤ 1 := fun v =>
    le_of_eq (hwires_v v.val v.isLt).2.2
  have hvar_eval_s1 : (fun v : Fin n => s1.1.evalWire ι x (varWires v)) = x := by
    funext v
    rw [hpref_1.evalWire_eq (hvars1 v) ι x]
    exact (hwires_v v.val v.isLt).2.1
  have hvar_deg_s1 : ∀ v : Fin n, s1.1.wireDeg (varWires v) ≤ 1 := fun v => by
    rw [hpref_1.wireDeg_eq (hvars1 v)]
    exact le_of_eq (hwires_v v.val v.isLt).2.2
  have hpoly : (s3.1.toCircuit s3.2).toMvPoly = C₁.toMvPoly * C₂.toMvPoly := by
    change (s3.1.toCircuit s3.2).evalHom ι x = C₁.toMvPoly * C₂.toMvPoly
    rw [AlgBuilder.evalHom_toCircuit, heval_3, hpref_2.evalWire_eq hlt_1 ι x, heval_1, heval_2,
      hvar_eval, hvar_eval_s1]
    rfl
  have hdeg : (s3.1.toCircuit s3.2).formalDegree ≤ C₁.formalDegree + C₂.formalDegree := by
    calc (s3.1.toCircuit s3.2).formalDegree
        = s3.1.wireDeg s3.2 := AlgBuilder.formalDegree_toCircuit _ _
      _ = s2.1.wireDeg s1.2 + s2.1.wireDeg s2.2 := hdeg_3
      _ = s1.1.wireDeg s1.2 + s2.1.wireDeg s2.2 := by rw [hpref_2.wireDeg_eq hlt_1]
      _ ≤ C₁.formalDegree * 1 + C₂.formalDegree * 1 :=
          Nat.add_le_add (hdeg_1 1 hvar_deg1) (hdeg_2 1 hvar_deg_s1)
      _ = C₁.formalDegree + C₂.formalDegree := by omega
  have hsize : (s3.1.toCircuit s3.2).size = C₁.size + C₂.size + n + 3 := by
    change s3.1.gates.length + 1 = C₁.numGates + 1 + (C₂.numGates + 1) + n + 3
    have hb0' : b0.gates.length = 3 := hb0_len
    have hv' : sVars.1.gates.length = b0.gates.length + n := hlen_v
    have h1' : s1.1.gates.length = sVars.1.gates.length + C₁.numGates := hlen_1
    have h2' : s2.1.gates.length = s1.1.gates.length + C₂.numGates := hlen_2
    have h3' : s3.1.gates.length = s2.1.gates.length + 1 := hlen_3
    omega
  exact ⟨hpoly, hdeg, hsize⟩

/-- Repeatedly multiply a wire `wC` `e` times into accumulator `acc` starting from wire `1`. -/
def emitPowLoop {R : Type} {n : Nat} (wC : Nat) :
    Nat → AlgBuilder R n → Nat → AlgBuilder R n × Nat
  | 0, b, acc => (b, acc)
  | e + 1, b, acc =>
    let step := b.emitMul acc wC
    emitPowLoop wC e step.1 step.2

private theorem emitPowLoop_spec {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (wC : Nat) (ι : R →+* S) (x : Fin n → S) :
    ∀ (e : Nat) (b : AlgBuilder R n) (acc : Nat)
      (_hwC : wC < b.gates.length) (_hacc : acc < b.gates.length),
      let res := emitPowLoop wC e b acc
      b.IsPrefix res.1 ∧
        res.1.gates.length = b.gates.length + e ∧
        res.2 < res.1.gates.length ∧
        res.1.evalWire ι x res.2 = b.evalWire ι x acc * (b.evalWire ι x wC) ^ e ∧
        res.1.wireDeg res.2 ≤ b.wireDeg acc + e * b.wireDeg wC
  | 0, b, acc, _hwC, hacc => by
    refine ⟨AlgBuilder.IsPrefix.refl b, ?_, hacc, ?_, ?_⟩
    · simp only [emitPowLoop, Nat.add_zero]
    · simp only [emitPowLoop, pow_zero, mul_one]
    · simp only [emitPowLoop, Nat.zero_mul, Nat.add_zero, le_refl]
  | e + 1, b, acc, hwC, hacc => by
    let step := b.emitMul acc wC
    obtain ⟨hpref_s, hlen_s, hlt_s, heval_s, hdeg_s⟩ := b.emitMul_spec acc wC ι x
    have hwC_s : wC < step.1.gates.length := by
      have hlen' : step.1.gates.length = b.gates.length + 1 := hlen_s
      omega
    have ih := emitPowLoop_spec wC ι x e step.1 step.2 hwC_s hlt_s
    let res := emitPowLoop wC e step.1 step.2
    obtain ⟨hpref_r, hlen_r, hlt_r, heval_r, hdeg_r⟩ := ih
    have hloop : emitPowLoop wC (e + 1) b acc = res := rfl
    refine ⟨hpref_s.trans hpref_r, ?_, hlt_r, ?_, ?_⟩
    · rw [hloop]
      have hl1 : step.1.gates.length = b.gates.length + 1 := hlen_s
      have hl2 : res.1.gates.length = step.1.gates.length + e := hlen_r
      omega
    · have hwC_eq : step.1.evalWire ι x wC = b.evalWire ι x wC := hpref_s.evalWire_eq hwC ι x
      rw [hloop, heval_r, heval_s, hwC_eq, pow_succ', mul_assoc]
    · have hdeg_wC : step.1.wireDeg wC = b.wireDeg wC := hpref_s.wireDeg_eq hwC
      rw [hloop]
      calc res.1.wireDeg res.2
          ≤ step.1.wireDeg step.2 + e * step.1.wireDeg wC := hdeg_r
        _ = (b.wireDeg acc + b.wireDeg wC) + e * b.wireDeg wC := by rw [hdeg_s, hdeg_wC]
        _ = b.wireDeg acc + (e + 1) * b.wireDeg wC := by ring

/-- Build an algebraic circuit computing `C ^ e` by embedding `C` once and multiplying `e` times. -/
def powCircuit {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n) (e : Nat) :
    AlgCircuit R n :=
  let b0 := AlgBuilder.init R n
  let sVars := emitPrefixVars b0 n (le_refl n)
  let varWires : Fin n → Nat := fun v => sVars.2 v.val
  let s1 := sVars.1.embedCircuit C varWires
  let sPow := emitPowLoop s1.2 e s1.1 1
  sPow.1.toCircuit sPow.2

/-- Specification of `powCircuit`: computes `C.toMvPoly ^ e` with `formalDegree ≤ e * C.formalDegree`
and `size = C.size + n + e + 3`. -/
theorem powCircuit_spec {R : Type} [CommRing R] {n : Nat} (C : AlgCircuit R n) (e : Nat) :
    (powCircuit C e).toMvPoly = C.toMvPoly ^ e ∧
      (powCircuit C e).formalDegree ≤ e * C.formalDegree ∧
      (powCircuit C e).size = C.size + n + e + 3 := by
  let ι : R →+* MvPolynomial (Fin n) R := MvPolynomial.C
  let x : Fin n → MvPolynomial (Fin n) R := MvPolynomial.X
  let b0 := AlgBuilder.init R n
  let sVars := emitPrefixVars b0 n (le_refl n)
  let varWires : Fin n → Nat := fun v => sVars.2 v.val
  let s1 := sVars.1.embedCircuit C varWires
  let sPow := emitPowLoop s1.2 e s1.1 1
  have hdef : powCircuit C e = sPow.1.toCircuit sPow.2 := rfl
  rw [hdef]
  obtain ⟨hb0_seed, hb0_len⟩ := AlgBuilder.init_seeded R n
  obtain ⟨hpref_v, hlen_v, hwires_v⟩ := emitPrefixVars_spec b0 n (le_refl n) hb0_seed ι x
  have hvars1 : ∀ v : Fin n, varWires v < sVars.1.gates.length := fun v =>
    (hwires_v v.val v.isLt).1
  have hb1_seed : sVars.1.Seeded := hb0_seed.mono hpref_v
  obtain ⟨hpref_1, hlen_1, hlt_1, heval_1, hdeg_1⟩ :=
    sVars.1.embedCircuit_spec hb1_seed C varWires hvars1 ι x
  have hb2_seed : s1.1.Seeded := hb1_seed.mono hpref_1
  have hb0' : b0.gates.length = 3 := hb0_len
  have hv' : sVars.1.gates.length = b0.gates.length + n := hlen_v
  have h1' : s1.1.gates.length = sVars.1.gates.length + C.numGates := hlen_1
  have h1_lt : 1 < s1.1.gates.length := by omega
  obtain ⟨_hpref_p, hlen_p, _hlt_p, heval_p, hdeg_p⟩ :=
    emitPowLoop_spec s1.2 ι x e s1.1 1 hlt_1 h1_lt
  have hbase := hb2_seed.base_wires ι x
  have hvar_eval : (fun v : Fin n => sVars.1.evalWire ι x (varWires v)) = x := by
    funext v
    exact (hwires_v v.val v.isLt).2.1
  have hvar_deg : ∀ v : Fin n, sVars.1.wireDeg (varWires v) ≤ 1 := fun v =>
    le_of_eq (hwires_v v.val v.isLt).2.2
  have hpoly : (sPow.1.toCircuit sPow.2).toMvPoly = C.toMvPoly ^ e := by
    change (sPow.1.toCircuit sPow.2).evalHom ι x = C.toMvPoly ^ e
    rw [AlgBuilder.evalHom_toCircuit, heval_p, hbase.2.2.1, one_mul, heval_1, hvar_eval]
    rfl
  have hdeg : (sPow.1.toCircuit sPow.2).formalDegree ≤ e * C.formalDegree := by
    rw [AlgBuilder.formalDegree_toCircuit]
    have hdeg_C : s1.1.wireDeg s1.2 ≤ C.formalDegree * 1 := hdeg_1 1 hvar_deg
    have hdeg_one : s1.1.wireDeg 1 = 0 := hbase.2.2.2.2.2.1
    calc sPow.1.wireDeg sPow.2
        ≤ s1.1.wireDeg 1 + e * s1.1.wireDeg s1.2 := hdeg_p
      _ ≤ 0 + e * C.formalDegree := by
          rw [hdeg_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left e (by omega)) 0
      _ = e * C.formalDegree := Nat.zero_add _
  have hsize : (sPow.1.toCircuit sPow.2).size = C.size + n + e + 3 := by
    change sPow.1.gates.length + 1 = C.numGates + 1 + n + e + 3
    have hp' : sPow.1.gates.length = s1.1.gates.length + e := hlen_p
    omega
  exact ⟨hpoly, hdeg, hsize⟩

end CircuitCombinators

section FactoringSizeBounds

/-- Upper bound on `C_red.numGates` produced by `monic_shift_and_multiplicity_elim` in terms of
`(n, D, s)`. -/
def kaltofenRedGateBound (n D s : Nat) : Nat :=
  (D + 1) * (s + 5 * n + 3 * D + 14) + 5 * n + 14

/-- Monotonicity of `kaltofenRedGateBound` in all three arguments. -/
theorem kaltofenRedGateBound_mono {n₁ n₂ D₁ D₂ s₁ s₂ : Nat}
    (hn : n₁ ≤ n₂) (hD : D₁ ≤ D₂) (hs : s₁ ≤ s₂) :
    kaltofenRedGateBound n₁ D₁ s₁ ≤ kaltofenRedGateBound n₂ D₂ s₂ := by
  unfold kaltofenRedGateBound
  gcongr

/-- Monotonicity of `henselStepGateCost` in `(D, d_g, d_h)`. -/
theorem henselStepGateCost_mono {D₁ D₂ dg₁ dg₂ dh₁ dh₂ : Nat}
    (hD : D₁ ≤ D₂) (hdg : dg₁ ≤ dg₂) (hdh : dh₁ ≤ dh₂) :
    henselStepGateCost D₁ dg₁ dh₁ ≤ henselStepGateCost D₂ dg₂ dh₂ := by
  unfold henselStepGateCost
  dsimp only
  gcongr

/-- Monotonicity of `henselFactorGateBound` in all five arguments. -/
theorem henselFactorGateBound_mono {ℓ₁ ℓ₂ D₁ D₂ dg₁ dg₂ dh₁ dh₂ nr₁ nr₂ : Nat}
    (hℓ : ℓ₁ ≤ ℓ₂) (hD : D₁ ≤ D₂) (hdg : dg₁ ≤ dg₂) (hdh : dh₁ ≤ dh₂) (hnr : nr₁ ≤ nr₂) :
    henselFactorGateBound ℓ₁ D₁ dg₁ dh₁ nr₁ ≤ henselFactorGateBound ℓ₂ D₂ dg₂ dh₂ nr₂ := by
  unfold henselFactorGateBound
  dsimp only
  have hstep := henselStepGateCost_mono hD hdg hdh
  gcongr

/-- Closed-form polynomial upper bound on the circuit size of an irreducible factor constructed
by Kaltofen's algorithm in terms of `(n, C_f.formalDegree, C_f.size, g.totalDegree)`. -/
def kaltofenIrredSizeBound (n D s d_g : Nat) : Nat :=
  henselFactorGateBound n d_g d_g D (kaltofenRedGateBound n D s) + 8 * n + 15

/-- Monotonicity of `kaltofenIrredSizeBound` in all four arguments. -/
theorem kaltofenIrredSizeBound_mono {n₁ n₂ D₁ D₂ s₁ s₂ dg₁ dg₂ : Nat}
    (hn : n₁ ≤ n₂) (hD : D₁ ≤ D₂) (hs : s₁ ≤ s₂) (hdg : dg₁ ≤ dg₂) :
    kaltofenIrredSizeBound n₁ D₁ s₁ dg₁ ≤ kaltofenIrredSizeBound n₂ D₂ s₂ dg₂ := by
  unfold kaltofenIrredSizeBound
  have hred := kaltofenRedGateBound_mono hn hD hs
  have hhen := henselFactorGateBound_mono hn hdg hdg hD hred
  gcongr

/-- Closed-form polynomial upper bound on the circuit size of an arbitrary divisor `g ∣ f`
of degree `d_g = g.totalDegree` constructed via irreducible factorization + multiplication. -/
def kaltofenFactorSizeBound (n D s d_g : Nat) : Nat :=
  d_g * (kaltofenIrredSizeBound n D s d_g + n + 3) + 2

/-- Monotonicity of `kaltofenFactorSizeBound` in all four arguments. -/
theorem kaltofenFactorSizeBound_mono {n₁ n₂ D₁ D₂ s₁ s₂ dg₁ dg₂ : Nat}
    (hn : n₁ ≤ n₂) (hD : D₁ ≤ D₂) (hs : s₁ ≤ s₂) (hdg : dg₁ ≤ dg₂) :
    kaltofenFactorSizeBound n₁ D₁ s₁ dg₁ ≤ kaltofenFactorSizeBound n₂ D₂ s₂ dg₂ := by
  unfold kaltofenFactorSizeBound
  have hir := kaltofenIrredSizeBound_mono hn hD hs hdg
  gcongr

private theorem kaltofenRedGateBound_poly_le (M : Nat) :
    kaltofenRedGateBound M M M ≤ 16 * (M + 2) ^ 2 := by
  unfold kaltofenRedGateBound
  set B := M + 2
  have h1 : M + 1 ≤ B := by omega
  have h2 : M + 5 * M + 3 * M + 14 ≤ 9 * B := by omega
  have h3 : 5 * M + 14 ≤ 7 * B := by omega
  have hB1 : 1 ≤ B := by omega
  have h7B : 7 * B ≤ 7 * B ^ 2 := by
    calc 7 * B = 7 * (B * 1) := by ring
      _ ≤ 7 * (B * B) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left B hB1)
      _ = 7 * B ^ 2 := by ring
  calc (M + 1) * (M + 5 * M + 3 * M + 14) + 5 * M + 14
      = (M + 1) * (M + 5 * M + 3 * M + 14) + (5 * M + 14) := by omega
    _ ≤ B * (9 * B) + 7 * B := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
    _ ≤ B * (9 * B) + 7 * B ^ 2 := Nat.add_le_add_left h7B _
    _ = 16 * B ^ 2 := by ring

private theorem henselStepGateCost_poly_le (M : Nat) :
    henselStepGateCost M M M ≤ 20 * (M + 2) ^ 4 := by
  unfold henselStepGateCost
  dsimp only
  set B := M + 2
  have hB1 : 1 ≤ B := by omega
  have h1 : M + M + 1 ≤ 2 * B := by omega
  have h2 : M + 1 ≤ B := by omega
  have hB_sq : (M + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left h2 2
  have hB_le_sq : B ≤ B ^ 2 := by
    calc B = B * 1 := (mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B hB1
      _ = B ^ 2 := by ring
  have hB2_le_4 : B ^ 2 ≤ B ^ 4 := by
    have h1_le_sq : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB1
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ h1_le_sq
      _ = B ^ 4 := by ring
  have hB3_le_4 : B ^ 3 ≤ B ^ 4 := by
    calc B ^ 3 = B ^ 3 * 1 := (mul_one _).symm
      _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hB1
      _ = B ^ 4 := by ring
  have h3 : 2 * (M + 1) ^ 2 + (M + 1) ≤ 3 * B ^ 2 := by omega
  have h4 : 2 * M + 3 ≤ 2 * B := by omega
  have h5 : M + M + 2 ≤ 2 * B := by omega
  have ht1 : (M + M + 1) * ((M + 1) * (2 * (M + 1) ^ 2 + (M + 1))) ≤ 6 * B ^ 4 := by
    calc (M + M + 1) * ((M + 1) * (2 * (M + 1) ^ 2 + (M + 1)))
        ≤ (2 * B) * (B * (3 * B ^ 2)) := by gcongr
      _ = 6 * B ^ 4 := by ring
  have ht2 : (M + M + 1) * (2 * (M + 1)) ≤ 4 * B ^ 4 := by
    calc (M + M + 1) * (2 * (M + 1))
        ≤ (2 * B) * (2 * B) := by gcongr
      _ = 4 * B ^ 2 := by ring
      _ ≤ 4 * B ^ 4 := Nat.mul_le_mul_left 4 hB2_le_4
  have hinner : (M + M + 1) * (2 * M + 3) + (M + 1) ≤ 5 * B ^ 2 := by
    calc (M + M + 1) * (2 * M + 3) + (M + 1)
        ≤ (2 * B) * (2 * B) + B := by gcongr
      _ = 4 * B ^ 2 + B := by ring
      _ ≤ 4 * B ^ 2 + B ^ 2 := Nat.add_le_add_left hB_le_sq _
      _ = 5 * B ^ 2 := by ring
  have ht3 : (M + M + 2) * ((M + M + 1) * (2 * M + 3) + (M + 1)) ≤ 10 * B ^ 4 := by
    calc (M + M + 2) * ((M + M + 1) * (2 * M + 3) + (M + 1))
        ≤ (2 * B) * (5 * B ^ 2) := by gcongr
      _ = 10 * B ^ 3 := by ring
      _ ≤ 10 * B ^ 4 := Nat.mul_le_mul_left 10 hB3_le_4
  omega

private theorem henselFactorGateBound_poly_le (M : Nat) :
    henselFactorGateBound M M M M (kaltofenRedGateBound M M M) ≤ 110 * (M + 2) ^ 5 := by
  have hhm := henselFactorGateBound_mono (le_refl M) (le_refl M) (le_refl M) (le_refl M)
    (kaltofenRedGateBound_poly_le M)
  refine le_trans hhm ?_
  unfold henselFactorGateBound
  dsimp only
  set B := M + 2
  have hB1 : 1 ≤ B := by omega
  have h1_le_B2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB1
  have h1_le_B4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB1
  have hB_le_B5 : B ≤ B ^ 5 := by
    calc B = B * 1 := (mul_one _).symm
      _ ≤ B * B ^ 4 := Nat.mul_le_mul_left B h1_le_B4
      _ = B ^ 5 := by ring
  have hB2_le_B5 : B ^ 2 ≤ B ^ 5 := by
    have h1_le_B3 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB1
    calc B ^ 2 = B ^ 2 * 1 := (mul_one _).symm
      _ ≤ B ^ 2 * B ^ 3 := Nat.mul_le_mul_left _ h1_le_B3
      _ = B ^ 5 := by ring
  have hB3_le_B5 : B ^ 3 ≤ B ^ 5 := by
    calc B ^ 3 = B ^ 3 * 1 := (mul_one _).symm
      _ ≤ B ^ 3 * B ^ 2 := Nat.mul_le_mul_left _ h1_le_B2
      _ = B ^ 5 := by ring
  have hm1 : M + 1 ≤ B := by omega
  have hm1_sq : (M + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hm1 2
  have hp1 : 3 + M ≤ 2 * B ^ 5 := by omega
  have hp2 : (M + M + 1) * (1 + 16 * B ^ 2 * (2 * (M + 1) ^ 2)) ≤ 66 * B ^ 5 := by
    have hi : 1 + 16 * B ^ 2 * (2 * (M + 1) ^ 2) ≤ 33 * B ^ 4 := by
      have h32 : 16 * B ^ 2 * (2 * (M + 1) ^ 2) ≤ 32 * B ^ 4 := by
        calc 16 * B ^ 2 * (2 * (M + 1) ^ 2)
            ≤ 16 * B ^ 2 * (2 * B ^ 2) := by gcongr
          _ = 32 * B ^ 4 := by ring
      omega
    calc (M + M + 1) * (1 + 16 * B ^ 2 * (2 * (M + 1) ^ 2))
        ≤ (2 * B) * (33 * B ^ 4) := by gcongr; omega
      _ = 66 * B ^ 5 := by ring
  have hp3 : (M + M + 1) ^ 2 * (2 * M + 3) ≤ 8 * B ^ 5 := by
    have hpow2 : (M + M + 1) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (M + M + 1) ^ 2 * (2 * M + 3)
        ≤ (2 * B) ^ 2 * (2 * B) := by gcongr; omega
      _ = 8 * B ^ 3 := by ring
      _ ≤ 8 * B ^ 5 := Nat.mul_le_mul_left 8 hB3_le_B5
  have hp4 : M + 1 + (M + 1) ≤ 2 * B ^ 5 := by omega
  have hp5 : M * henselStepGateCost M M M ≤ 20 * B ^ 5 := by
    calc M * henselStepGateCost M M M
        ≤ B * (20 * B ^ 4) := Nat.mul_le_mul (by omega) (henselStepGateCost_poly_le M)
      _ = 20 * B ^ 5 := by ring
  have hp6 : M * (M + 4) + 2 ≤ 4 * B ^ 5 := by
    have hprod : M * (M + 4) ≤ B * (2 * B) := Nat.mul_le_mul (by omega) (by omega)
    have hsq : M * (M + 4) + 2 ≤ 4 * B ^ 2 := by
      calc M * (M + 4) + 2 ≤ B * (2 * B) + 2 := Nat.add_le_add_right hprod 2
        _ = 2 * B ^ 2 + 2 := by ring
        _ ≤ 2 * B ^ 2 + 2 * B ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_left 2 h1_le_B2) _
        _ = 4 * B ^ 2 := by ring
    exact le_trans hsq (Nat.mul_le_mul_left 4 hB2_le_B5)
  omega

/-- Explicit degree-6 polynomial master bound: whenever `d_g ≤ D`, letting `M = max n (max D s)`,
we have `kaltofenFactorSizeBound n D s d_g ≤ 125 * (M + 2) ^ 6`. -/
theorem kaltofenFactorSizeBound_poly_le (n D s d_g : Nat) (hdg : d_g ≤ D) :
    let M := max n (max D s)
    kaltofenFactorSizeBound n D s d_g ≤ 125 * (M + 2) ^ 6 := by
  dsimp only
  set M := max n (max D s)
  set B := M + 2
  have hnM : n ≤ M := le_max_left _ _
  have hDM : D ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hsM : s ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdgM : d_g ≤ M := le_trans hdg hDM
  have hB1 : 1 ≤ B := by omega
  have h1_le_B4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB1
  have h1_le_B6 : 1 ≤ B ^ 6 := Nat.one_le_pow 6 B hB1
  have hB_le_B5 : B ≤ B ^ 5 := by
    calc B = B * 1 := (mul_one _).symm
      _ ≤ B * B ^ 4 := Nat.mul_le_mul_left B h1_le_B4
      _ = B ^ 5 := by ring
  have hirred : kaltofenIrredSizeBound M M M M ≤ 120 * B ^ 5 := by
    unfold kaltofenIrredSizeBound
    have hhen : henselFactorGateBound M M M M (kaltofenRedGateBound M M M) ≤ 110 * B ^ 5 :=
      henselFactorGateBound_poly_le M
    have hx : 8 * M + 15 ≤ 10 * B := by omega
    omega
  have hfinal : kaltofenFactorSizeBound M M M M ≤ 125 * B ^ 6 := by
    unfold kaltofenFactorSizeBound
    have hlin : kaltofenIrredSizeBound M M M M + M + 3 ≤ 122 * B ^ 5 := by
      have hx : M + 3 ≤ 2 * B := by omega
      omega
    calc M * (kaltofenIrredSizeBound M M M M + M + 3) + 2
        ≤ B * (122 * B ^ 5) + 2 := Nat.add_le_add_right (Nat.mul_le_mul (by omega) hlin) 2
      _ = 122 * B ^ 6 + 2 := by ring
      _ ≤ 125 * B ^ 6 := by omega
  exact le_trans (kaltofenFactorSizeBound_mono hnM hDM hsM hdgM) hfinal

end FactoringSizeBounds

section ConstructiveFactoring

private theorem finZero_totalDegree_eq_zero {R : Type} [CommSemiring R]
    (g : MvPolynomial (Fin 0) R) : g.totalDegree = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff]
  intro m _ i
  exact i.elim0

private theorem isUnit_mvPoly_totalDegree_eq_zero {F : Type} [Field F] {n : Nat}
    {g : MvPolynomial (Fin n) F} (hg : IsUnit g) : g.totalDegree = 0 := by
  obtain ⟨u, hu⟩ := hg
  have hmul : g * (u⁻¹ : (MvPolynomial (Fin n) F)ˣ) = 1 := by
    rw [← hu, Units.mul_inv]
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hu_ne : ((u⁻¹ : (MvPolynomial (Fin n) F)ˣ) : MvPolynomial (Fin n) F) ≠ 0 :=
    u⁻¹.ne_zero
  have hdeg := totalDegree_mul_eq_of_ne_zero hg_ne hu_ne
  rw [hmul, MvPolynomial.totalDegree_one] at hdeg
  omega

/-- **Kaltofen Irreducible Factor Circuit Construction (`kaltofen_irreducible_factor_circuit`):**
Given an algebraic circuit `C_f : AlgCircuit F n` over `[Field F] [CharZero F]` computing a
nonzero multivariate polynomial `f` and any irreducible divisor `g ∣ f`, constructs an explicit
circuit `C_g : AlgCircuit F n` computing `g` with `C_g.formalDegree ≤ g.totalDegree` and
`C_g.size ≤ kaltofenIrredSizeBound n C_f.formalDegree C_f.size g.totalDegree`. -/
theorem kaltofen_irreducible_factor_circuit
    {F : Type} [Field F] [CharZero F] [DecidableEq F] {n : Nat}
    (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) (hg_irr : Irreducible g) (hdvd : g ∣ f) :
    ∃ C_g : AlgCircuit F n,
      C_g.toMvPoly = g ∧
      C_g.formalDegree ≤ g.totalDegree ∧
      C_g.size ≤ kaltofenIrredSizeBound n C_f.formalDegree C_f.size g.totalDegree := by
  cases n with
  | zero =>
    exfalso
    have hg0 : g.totalDegree = 0 := finZero_totalDegree_eq_zero g
    have hg_const := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg0
    set c0 : F := g.coeff 0
    have hcoeff_ne : c0 ≠ 0 := by
      intro hc
      apply hg_irr.ne_zero
      rw [hg_const, hc, MvPolynomial.C_0]
    have hunit : IsUnit g := by
      refine ⟨⟨g, MvPolynomial.C c0⁻¹, ?_, ?_⟩, rfl⟩
      · conv_lhs => rw [hg_const]
        rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hcoeff_ne, MvPolynomial.C_1]
      · conv_lhs => rw [hg_const]
        rw [← MvPolynomial.C_mul, inv_mul_cancel₀ hcoeff_ne, MvPolynomial.C_1]
    exact hg_irr.not_isUnit hunit
  | succ ℓ =>
    obtain ⟨a, b, c_g, g_t, h_t, f_t, C_red,
      hcg, hg_t_eq, hft, hgt_deg, hft_deg, _hg_deg_pos, hg_mon, hg_natDeg,
      hh_mon, hf_mon, _hf_natDeg, hcop, hCred_mv, hCred_gates, _hCred_deg⟩ :=
      monic_shift_and_multiplicity_elim C_f hCf hf hg_irr hdvd
    obtain ⟨C_gt, hCgt_mv, hCgt_deg, hCgt_gates⟩ :=
      hensel_monic_factor_circuit C_red hCred_mv hft hg_mon hh_mon hcop
    let C_g := unpreprocessFactorCircuit a b c_g C_gt
    obtain ⟨hCg_mv, hCg_gates, hCg_deg⟩ :=
      unpreprocessFactorCircuit_spec a b hcg g C_gt (hCgt_mv.trans hg_t_eq)
    have hft_ne : f_t ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hf_mon
      have hlc : (0 : MvPolynomial (Fin ℓ) F) = 1 := by simpa using hf_mon.leadingCoeff
      exact zero_ne_one hlc
    have hgt_ne : g_t ≠ 0 := fun h0 => hft_ne (by rw [hft, h0, zero_mul])
    have hht_ne : h_t ≠ 0 := fun h0 => hft_ne (by rw [hft, h0, mul_zero])
    have hft_total := totalDegree_mul_eq_of_ne_zero hgt_ne hht_ne
    have hf_deg_le : f.totalDegree ≤ C_f.formalDegree := by
      rw [← hCf]; exact C_f.totalDegree_toMvPoly_le
    have hht_deg_le : h_t.totalDegree ≤ C_f.formalDegree := by
      calc h_t.totalDegree
          ≤ g_t.totalDegree + h_t.totalDegree := Nat.le_add_left _ _
        _ = (g_t * h_t).totalDegree := hft_total.symm
        _ = f_t.totalDegree := by rw [hft]
        _ ≤ f.totalDegree := hft_deg
        _ ≤ C_f.formalDegree := hf_deg_le
    have hdh_le : (MvPolynomial.finSuccEquiv F ℓ h_t).natDegree ≤ C_f.formalDegree :=
      le_trans (finSuccEquiv_natDegree_le_totalDegree h_t) hht_deg_le
    have hred_le : C_red.numGates ≤ kaltofenRedGateBound (ℓ + 1) C_f.formalDegree C_f.size := by
      have hCf_gates : C_f.numGates ≤ C_f.size := by
        simp only [AlgCircuit.numGates, AlgCircuit.size]; omega
      calc C_red.numGates
          ≤ (C_f.formalDegree + 1) * (C_f.numGates + 5 * ℓ + 3 * C_f.formalDegree + 14) +
              5 * ℓ + 14 := hCred_gates
        _ ≤ (C_f.formalDegree + 1) * (C_f.size + 5 * (ℓ + 1) + 3 * C_f.formalDegree + 14) +
              5 * (ℓ + 1) + 14 := by gcongr <;> omega
    have hCgt_gates_bound :
        C_gt.numGates ≤
          henselFactorGateBound (ℓ + 1) g.totalDegree g.totalDegree C_f.formalDegree
            (kaltofenRedGateBound (ℓ + 1) C_f.formalDegree C_f.size) := by
      refine le_trans hCgt_gates ?_
      rw [hgt_deg, hg_natDeg]
      exact henselFactorGateBound_mono (Nat.le_succ ℓ) (le_refl _) (le_refl _) hdh_le hred_le
    refine ⟨C_g, hCg_mv, ?_, ?_⟩
    · exact le_trans hCg_deg (le_trans hCgt_deg (le_of_eq hgt_deg))
    · change C_g.numGates + 1 ≤ kaltofenIrredSizeBound (ℓ + 1) C_f.formalDegree C_f.size g.totalDegree
      rw [hCg_gates]
      unfold kaltofenIrredSizeBound
      omega

private theorem kaltofen_factor_circuit_aux
    {F : Type} [Field F] [CharZero F] [DecidableEq F] {n : Nat}
    (C_f : AlgCircuit F n) {f : MvPolynomial (Fin n) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) :
    ∀ k : Nat, ∀ g : MvPolynomial (Fin n) F, g.totalDegree = k → g ∣ f →
      ∃ C_g : AlgCircuit F n,
        C_g.toMvPoly = g ∧
        C_g.formalDegree ≤ g.totalDegree ∧
        C_g.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hgk hdvd
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hdvd
      exact hf hdvd
    by_cases hunit : IsUnit g
    · have hg0 : g.totalDegree = 0 := isUnit_mvPoly_totalDegree_eq_zero hunit
      have hg_const := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hg0
      obtain ⟨hmv, hdeg, hsize, _, _⟩ := constCircuit_spec n (g.coeff 0)
      refine ⟨constCircuit n (g.coeff 0), hmv.trans hg_const.symm, by omega, ?_⟩
      unfold kaltofenFactorSizeBound
      omega
    · obtain ⟨p, hp_irr, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hg_ne
      obtain ⟨g', hg_eq⟩ := hpdvd
      have hp_ne : p ≠ 0 := hp_irr.ne_zero
      have hg'_ne : g' ≠ 0 := fun h0 => hg_ne (by rw [hg_eq, h0, mul_zero])
      have hp_dvd_f : p ∣ f := dvd_trans ⟨g', hg_eq⟩ hdvd
      have hg'_dvd_f : g' ∣ f := dvd_trans ⟨p, by rw [hg_eq, mul_comm]⟩ hdvd
      have hp_deg_pos : 1 ≤ p.totalDegree := one_le_totalDegree_of_irreducible hp_irr
      have htot : g.totalDegree = p.totalDegree + g'.totalDegree := by
        rw [hg_eq]
        exact totalDegree_mul_eq_of_ne_zero hp_ne hg'_ne
      have hg'_lt : g'.totalDegree < k := by omega
      obtain ⟨C_p, hCp_mv, hCp_deg, hCp_size⟩ :=
        kaltofen_irreducible_factor_circuit C_f hCf hf hp_irr hp_dvd_f
      obtain ⟨C_g', hCg'_mv, hCg'_deg, hCg'_size⟩ :=
        ih g'.totalDegree hg'_lt g' rfl hg'_dvd_f
      let C_g := mulCircuits C_p C_g'
      obtain ⟨hCg_mv, hCg_deg, hCg_size⟩ := mulCircuits_spec C_p C_g'
      have hp_le_g : p.totalDegree ≤ g.totalDegree := by omega
      have hg'_le_g : g'.totalDegree ≤ g.totalDegree := by omega
      have hCp_size_le :
          C_p.size ≤ kaltofenIrredSizeBound n C_f.formalDegree C_f.size g.totalDegree :=
        le_trans hCp_size (kaltofenIrredSizeBound_mono (le_refl n) (le_refl _) (le_refl _) hp_le_g)
      have hCg'_size_le :
          C_g'.size ≤
            g'.totalDegree * (kaltofenIrredSizeBound n C_f.formalDegree C_f.size g.totalDegree + n + 3) + 2 := by
        have hm := kaltofenIrredSizeBound_mono (le_refl n) (le_refl C_f.formalDegree)
          (le_refl C_f.size) hg'_le_g
        calc C_g'.size
            ≤ g'.totalDegree * (kaltofenIrredSizeBound n C_f.formalDegree C_f.size g'.totalDegree + n + 3) +
                2 := hCg'_size
          _ ≤ g'.totalDegree * (kaltofenIrredSizeBound n C_f.formalDegree C_f.size g.totalDegree + n + 3) +
                2 := by gcongr
      refine ⟨C_g, ?_, ?_, ?_⟩
      · rw [hCg_mv, hCp_mv, hCg'_mv, hg_eq]
      · dsimp only [C_g]; omega
      · set B := kaltofenIrredSizeBound n C_f.formalDegree C_f.size g.totalDegree + n + 3
        calc C_g.size
            = C_p.size + C_g'.size + n + 3 := hCg_size
          _ ≤ kaltofenIrredSizeBound n C_f.formalDegree C_f.size g.totalDegree +
                (g'.totalDegree * B + 2) + n + 3 := by gcongr
          _ = (g'.totalDegree + 1) * B + 2 := by ring
          _ ≤ (g'.totalDegree + p.totalDegree) * B + 2 := by gcongr
          _ = g.totalDegree * B + 2 := by rw [Nat.add_comm g'.totalDegree p.totalDegree, ← htot]

/-- **Kaltofen Arbitrary-Degree Factor Circuit Theorem (`kaltofen_factor_circuit`):**
For any circuit `C_f` computing a nonzero multivariate polynomial `f` over `[Field F] [CharZero F]`
and any arbitrary-degree divisor `g ∣ f`, constructs an explicit algebraic circuit `C_g` computing
`g` with `C_g.formalDegree ≤ g.totalDegree` and
`C_g.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree`. -/
theorem kaltofen_factor_circuit
    {F : Type} [Field F] [CharZero F] [DecidableEq F] {n : Nat}
    (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) (hdvd : g ∣ f) :
    ∃ C_g : AlgCircuit F n,
      C_g.toMvPoly = g ∧
      C_g.formalDegree ≤ g.totalDegree ∧
      C_g.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size g.totalDegree :=
  kaltofen_factor_circuit_aux C_f hCf hf g.totalDegree g rfl hdvd

private theorem totalDegree_pow_eq_mul_of_ne_zero {F : Type} [Field F] {n : Nat}
    {g : MvPolynomial (Fin n) F} (hg_ne : g ≠ 0) :
    ∀ e : Nat, 1 ≤ e → (g ^ e).totalDegree = e * g.totalDegree
  | 0, he => absurd he (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have hgm_ne : g ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hg_ne
    have ih := totalDegree_pow_eq_mul_of_ne_zero hg_ne (m + 1) (by omega)
    rw [pow_succ', totalDegree_mul_eq_of_ne_zero hg_ne hgm_ne, ih]
    ring

/-- **Kaltofen Factoring Under Arbitrary Multiplicity (`kaltofen_factor_circuit_of_pow_dvd`):**
If `g ^ e ∣ f` with `1 ≤ e` and `f ≠ 0`, then `g` is computed by an explicit circuit `C_g` whose
`formalDegree ≤ C_f.formalDegree / e` and `size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size
(C_f.formalDegree / e)`. -/
theorem kaltofen_factor_circuit_of_pow_dvd
    {F : Type} [Field F] [CharZero F] [DecidableEq F] {n e : Nat}
    (he : 1 ≤ e) (C_f : AlgCircuit F n) {f g : MvPolynomial (Fin n) F}
    (hCf : C_f.toMvPoly = f) (hf : f ≠ 0) (hdvd : g ^ e ∣ f) :
    ∃ C_g : AlgCircuit F n,
      C_g.toMvPoly = g ∧
      C_g.formalDegree ≤ g.totalDegree ∧
      e * g.totalDegree ≤ C_f.formalDegree ∧
      C_g.formalDegree ≤ C_f.formalDegree / e ∧
      C_g.size ≤ kaltofenFactorSizeBound n C_f.formalDegree C_f.size (C_f.formalDegree / e) := by
  have hg_dvd : g ∣ f := dvd_trans (dvd_pow_self g (by omega : e ≠ 0)) hdvd
  obtain ⟨C_g, hCg_mv, hCg_deg, hCg_size⟩ := kaltofen_factor_circuit C_f hCf hf hg_dvd
  have hg_ne : g ≠ 0 := fun h0 => hf (by rw [h0, zero_dvd_iff] at hg_dvd; exact hg_dvd)
  obtain ⟨q, hfq⟩ := hdvd
  have hge_ne : g ^ e ≠ 0 := pow_ne_zero e hg_ne
  have hq_ne : q ≠ 0 := fun h0 => hf (by rw [hfq, h0, mul_zero])
  have hmul_deg := totalDegree_mul_eq_of_ne_zero hge_ne hq_ne
  have hpow_deg : (g ^ e).totalDegree = e * g.totalDegree :=
    totalDegree_pow_eq_mul_of_ne_zero hg_ne e he
  have hf_deg_le : f.totalDegree ≤ C_f.formalDegree := by
    rw [← hCf]; exact C_f.totalDegree_toMvPoly_le
  have he_deg : e * g.totalDegree ≤ C_f.formalDegree := by
    calc e * g.totalDegree
        = (g ^ e).totalDegree := hpow_deg.symm
      _ ≤ (g ^ e).totalDegree + q.totalDegree := Nat.le_add_right _ _
      _ = (g ^ e * q).totalDegree := hmul_deg.symm
      _ = f.totalDegree := by rw [← hfq]
      _ ≤ C_f.formalDegree := hf_deg_le
  have hdiv_deg : g.totalDegree ≤ C_f.formalDegree / e := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < e)]
    simpa [Nat.mul_comm] using he_deg
  have hsize_div := kaltofenFactorSizeBound_mono (le_refl n) (le_refl C_f.formalDegree)
    (le_refl C_f.size) hdiv_deg
  exact ⟨C_g, hCg_mv, hCg_deg, he_deg, le_trans hCg_deg hdiv_deg, le_trans hCg_size hsize_div⟩

end ConstructiveFactoring

section ValiantVPClosure

/-- Canonical `MvPolynomial (Fin (P.numVars n)) R` represented by a `PolyFamily R` at index `n`. -/
noncomputable def familyPoly {R : Type} [CommRing R] (P : PolyFamily R) (n : Nat) :
    MvPolynomial (Fin (P.numVars n)) R :=
  P.evalHom MvPolynomial.C n MvPolynomial.X

/-- Pointwise power family `fun n => (P n) ^ (e n)` for any exponent schedule `e : Nat → Nat`. -/
def powFamily {R : Type} [CommRing R] (P : PolyFamily R) (e : Nat → Nat) : PolyFamily R where
  numVars := P.numVars
  evalHom := fun ι n x => (P.evalHom ι n x) ^ e n
  map_evalHom := fun ι φ n x => by rw [map_pow, P.map_evalHom]

/-- `familyPoly` agrees with the canonical `MvPolynomial` of `powFamily P e`. -/
@[simp] theorem powFamily_poly {R : Type} [CommRing R] (P : PolyFamily R) (e : Nat → Nat)
    (n : Nat) : familyPoly (powFamily P e) n = (familyPoly P n) ^ e n := rfl

private theorem isPolyBounded_add {f g : Nat → Nat}
    (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n + g n) := by
  obtain ⟨cf, kf, hbf⟩ := hf
  obtain ⟨cg, kg, hbg⟩ := hg
  refine ⟨cf + cg, max kf kg, fun n => ?_⟩
  have h1 : f n ≤ cf * (n + 2) ^ max kf kg :=
    le_trans (hbf n) (Nat.mul_le_mul_left cf (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have h2 : g n ≤ cg * (n + 2) ^ max kf kg :=
    le_trans (hbg n) (Nat.mul_le_mul_left cg (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  calc f n + g n ≤ cf * (n + 2) ^ max kf kg + cg * (n + 2) ^ max kf kg := Nat.add_le_add h1 h2
    _ = (cf + cg) * (n + 2) ^ max kf kg := by ring

private theorem isPolyBounded_mul {f g : Nat → Nat}
    (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n * g n) := by
  obtain ⟨cf, kf, hbf⟩ := hf
  obtain ⟨cg, kg, hbg⟩ := hg
  refine ⟨cf * cg, kf + kg, fun n => ?_⟩
  calc f n * g n
      ≤ (cf * (n + 2) ^ kf) * (cg * (n + 2) ^ kg) := Nat.mul_le_mul (hbf n) (hbg n)
    _ = (cf * cg) * ((n + 2) ^ kf * (n + 2) ^ kg) := by ring
    _ = (cf * cg) * (n + 2) ^ (kf + kg) := by rw [← pow_add]

private theorem isPolyBounded_max {f g : Nat → Nat}
    (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => max (f n) (g n)) := by
  obtain ⟨cf, kf, hbf⟩ := hf
  obtain ⟨cg, kg, hbg⟩ := hg
  refine ⟨cf + cg, max kf kg, fun n => ?_⟩
  have h1 : f n ≤ (cf + cg) * (n + 2) ^ max kf kg := by
    have hpow : (n + 2) ^ kf ≤ (n + 2) ^ max kf kg :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    calc f n ≤ cf * (n + 2) ^ kf := hbf n
      _ ≤ cf * (n + 2) ^ max kf kg := Nat.mul_le_mul_left cf hpow
      _ ≤ (cf + cg) * (n + 2) ^ max kf kg := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h2 : g n ≤ (cf + cg) * (n + 2) ^ max kf kg := by
    have hpow : (n + 2) ^ kg ≤ (n + 2) ^ max kf kg :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc g n ≤ cg * (n + 2) ^ kg := hbg n
      _ ≤ cg * (n + 2) ^ max kf kg := Nat.mul_le_mul_left cg hpow
      _ ≤ (cf + cg) * (n + 2) ^ max kf kg := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  exact max_le h1 h2

private theorem isPolyBounded_pow6 {f : Nat → Nat} (hf : IsPolyBounded f) :
    IsPolyBounded (fun n => 125 * (f n + 2) ^ 6) := by
  obtain ⟨c, k, hb⟩ := hf
  refine ⟨125 * (c + 2) ^ 6, 6 * k, fun n => ?_⟩
  have h1_le : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have h2_le : 2 ≤ 2 * (n + 2) ^ k := by omega
  have hbase : f n + 2 ≤ (c + 2) * (n + 2) ^ k := by
    calc f n + 2
        ≤ c * (n + 2) ^ k + 2 := Nat.add_le_add_right (hb n) 2
      _ ≤ c * (n + 2) ^ k + 2 * (n + 2) ^ k := Nat.add_le_add_left h2_le _
      _ = (c + 2) * (n + 2) ^ k := by ring
  calc 125 * (f n + 2) ^ 6
      ≤ 125 * ((c + 2) * (n + 2) ^ k) ^ 6 := by gcongr
    _ = 125 * ((c + 2) ^ 6 * ((n + 2) ^ k) ^ 6) := by rw [mul_pow]
    _ = 125 * (c + 2) ^ 6 * (n + 2) ^ (k * 6) := by rw [← pow_mul]; ring
    _ = 125 * (c + 2) ^ 6 * (n + 2) ^ (6 * k) := by rw [Nat.mul_comm k 6]

/-- **Closure of Valiant's `VP` Under Multivariate Factoring (`kaltofen_inVP_of_dvd_zeroPreserving`):**
Over `[Field F] [CharZero F]`, if `P ∈ InVP F` and `Q` is a polynomial family of matching arity
whose nonzero instances divide `P` at all indices where `P` is nonzero (and vanish where `P`
vanishes), then `Q ∈ InVP F`. -/
theorem kaltofen_inVP_of_dvd_zeroPreserving
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {P Q : PolyFamily F}
    (hP : InVP F P)
    (hvars : ∀ n : Nat, Q.numVars n = P.numVars n)
    (hdvd : ∀ n : Nat, familyPoly P n ≠ 0 →
      MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly Q n) ∣ familyPoly P n)
    (hzero : ∀ n : Nat, familyPoly P n = 0 → familyPoly Q n = 0) :
    InVP F Q := by
  obtain ⟨hvP, C_P, cs, ks, cd, kd, hCsize, hCdeg, hCcomp⟩ := hP
  have hvQ : IsPolyBounded Q.numVars := by
    obtain ⟨cv, kv, hbv⟩ := hvP
    exact ⟨cv, kv, fun n => by rw [hvars n]; exact hbv n⟩
  have hcirc_exists : ∀ n : Nat, ∃ C_n : AlgCircuit F (Q.numVars n),
      C_n.ComputesAt Q n ∧
      C_n.formalDegree ≤ cd * (n + 2) ^ kd ∧
      C_n.size ≤ 125 * (max (P.numVars n) (max (C_P n).formalDegree (C_P n).size) + 2) ^ 6 := by
    intro n
    by_cases hPz : familyPoly P n = 0
    · obtain ⟨hmv, hdeg, hsize, _, _⟩ := constCircuit_spec (Q.numVars n) (0 : F)
      refine ⟨constCircuit (Q.numVars n) 0, ?_, by omega, ?_⟩
      · rw [computesAt_iff_toMvPoly_eq, hmv, MvPolynomial.C_0]
        change (0 : MvPolynomial (Fin (Q.numVars n)) F) = familyPoly Q n
        exact (hzero n hPz).symm
      · have hB_pos : 1 ≤ (max (P.numVars n) (max (C_P n).formalDegree (C_P n).size) + 2) ^ 6 :=
          Nat.one_le_pow _ _ (by omega)
        omega
    · set g_n : MvPolynomial (Fin (P.numVars n)) F :=
        MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly Q n)
      have hCP_mv : (C_P n).toMvPoly = familyPoly P n :=
        (computesAt_iff_toMvPoly_eq P n (C_P n)).mp (hCcomp n)
      obtain ⟨C_raw, hCraw_mv, hCraw_deg, hCraw_size⟩ :=
        kaltofen_factor_circuit (C_P n) hCP_mv hPz (hdvd n hPz)
      let C_n := renameCircuitVars (Fin.cast (hvars n).symm) C_raw
      obtain ⟨hCn_mv, hCn_deg, hCn_size, _⟩ :=
        renameCircuitVars_spec (Fin.cast (hvars n).symm) C_raw
      obtain ⟨q_n, hPq⟩ := hdvd n hPz
      have hg_ne : g_n ≠ 0 := by
        intro h0
        dsimp only [g_n] at h0
        rw [h0, zero_mul] at hPq
        exact hPz hPq
      have hq_ne : q_n ≠ 0 := fun h0 => hPz (by rw [hPq, h0, mul_zero])
      have hg_deg_le : g_n.totalDegree ≤ (C_P n).formalDegree := by
        calc g_n.totalDegree
            ≤ g_n.totalDegree + q_n.totalDegree := Nat.le_add_right _ _
          _ = (g_n * q_n).totalDegree := (totalDegree_mul_eq_of_ne_zero hg_ne hq_ne).symm
          _ = (familyPoly P n).totalDegree := by rw [← hPq]
          _ ≤ (C_P n).formalDegree := by rw [← hCP_mv]; exact (C_P n).totalDegree_toMvPoly_le
      have hQ_mv : C_n.toMvPoly = familyPoly Q n := by
        rw [hCn_mv, hCraw_mv, MvPolynomial.rename_rename]
        have hcomp : Fin.cast (hvars n).symm ∘ Fin.cast (hvars n) = id := by
          funext v; rfl
        rw [hcomp, MvPolynomial.rename_id]
        rfl
      refine ⟨C_n, (computesAt_iff_toMvPoly_eq Q n C_n).mpr hQ_mv, ?_, ?_⟩
      · exact le_trans (le_of_eq hCn_deg) (le_trans hCraw_deg (le_trans hg_deg_le (hCdeg n)))
      · rw [hCn_size]
        exact le_trans hCraw_size
          (kaltofenFactorSizeBound_poly_le (P.numVars n) (C_P n).formalDegree (C_P n).size
            g_n.totalDegree hg_deg_le)
  choose C_Q hCQ_comp hCQ_deg hCQ_size using hcirc_exists
  have hM_poly : IsPolyBounded
      (fun n => 125 * (max (P.numVars n) (max (C_P n).formalDegree (C_P n).size) + 2) ^ 6) :=
    isPolyBounded_pow6 (isPolyBounded_max hvP (isPolyBounded_max ⟨cd, kd, hCdeg⟩ ⟨cs, ks, hCsize⟩))
  obtain ⟨cs', ks', hbs'⟩ := hM_poly
  exact ⟨hvQ, C_Q, cs', ks', cd, kd, fun n => le_trans (hCQ_size n) (hbs' n), hCQ_deg, hCQ_comp⟩

/-- **Closure of `VP` Under Factors of Nowhere-Vanishing Families (`kaltofen_inVP_of_dvd_of_nonzero`):**
Specializes `kaltofen_inVP_of_dvd_zeroPreserving` when `familyPoly P n ≠ 0` holds for every index `n`. -/
theorem kaltofen_inVP_of_dvd_of_nonzero
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {P Q : PolyFamily F}
    (hP : InVP F P)
    (hvars : ∀ n : Nat, Q.numVars n = P.numVars n)
    (hne : ∀ n : Nat, familyPoly P n ≠ 0)
    (hdvd : ∀ n : Nat, MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly Q n) ∣ familyPoly P n) :
    InVP F Q :=
  kaltofen_inVP_of_dvd_zeroPreserving hP hvars (fun n _ => hdvd n) (fun n h0 => absurd h0 (hne n))

/-- **Closure of `VP` Under High-Multiplicity Power Divisors (`kaltofen_inVP_of_pow_dvd`):**
If `Q ^ (e n) ∣ P` with `1 ≤ e n` at all nonzero instances of `P ∈ InVP F` (and `Q` vanishes
where `P` vanishes), then `Q ∈ InVP F` (Chou–Kumar–Solomon / Bürgisser high-multiplicity closure). -/
theorem kaltofen_inVP_of_pow_dvd
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {P Q : PolyFamily F} {e : Nat → Nat}
    (he : ∀ n : Nat, 1 ≤ e n)
    (hP : InVP F P)
    (hvars : ∀ n : Nat, Q.numVars n = P.numVars n)
    (hdvd : ∀ n : Nat, familyPoly P n ≠ 0 →
      (MvPolynomial.rename (Fin.cast (hvars n)) (familyPoly Q n)) ^ e n ∣ familyPoly P n)
    (hzero : ∀ n : Nat, familyPoly P n = 0 → familyPoly Q n = 0) :
    InVP F Q :=
  kaltofen_inVP_of_dvd_zeroPreserving hP hvars
    (fun n hne => dvd_trans (dvd_pow_self _ (by have := he n; omega : e n ≠ 0)) (hdvd n hne))
    hzero

private theorem mvPoly_eq_zero_of_pow_eq_zero {F : Type} [Field F] {n : Nat}
    {p : MvPolynomial (Fin n) F} : ∀ k : Nat, p ^ k = 0 → p = 0
  | 0, h0 => absurd h0 one_ne_zero
  | k + 1, h0 => by
    rw [pow_succ'] at h0
    rcases mul_eq_zero.mp h0 with hp | hpk
    · exact hp
    · exact mvPoly_eq_zero_of_pow_eq_zero k hpk

/-- **Closure of `VP` Under Arbitrarily Growing Power Roots (`kaltofen_inVP_of_pow_inVP`):**
For *any* exponent sequence `e : Nat → Nat` with `1 ≤ e n` (not necessarily polynomially bounded),
if `P ^ (e n) ∈ InVP F`, then `P ∈ InVP F`. -/
theorem kaltofen_inVP_of_pow_inVP
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {P : PolyFamily F} {e : Nat → Nat}
    (he : ∀ n : Nat, 1 ≤ e n)
    (hPow : InVP F (powFamily P e)) :
    InVP F P := by
  refine kaltofen_inVP_of_pow_dvd (e := e) he hPow (fun _ => rfl) ?_ ?_
  · intro n _
    change MvPolynomial.rename id (familyPoly P n) ^ e n ∣ (familyPoly P n) ^ e n
    simp only [MvPolynomial.rename_id, AlgHom.id_apply, dvd_refl]
  · intro n hpow0
    rw [powFamily_poly] at hpow0
    exact mvPoly_eq_zero_of_pow_eq_zero (e n) hpow0

/-- **Closure of `VP` Under Polynomially Bounded Powers (`kaltofen_inVP_to_pow_inVP`):**
If `P ∈ InVP F` and `IsPolyBounded e`, then `powFamily P e ∈ InVP F`. -/
theorem kaltofen_inVP_to_pow_inVP
    {F : Type} [CommRing F]
    {P : PolyFamily F} {e : Nat → Nat}
    (he : IsPolyBounded e)
    (hP : InVP F P) :
    InVP F (powFamily P e) := by
  obtain ⟨hv, C_P, cs, ks, cd, kd, hCsize, hCdeg, hCcomp⟩ := hP
  have hsize_bound : IsPolyBounded (fun n => (C_P n).size + P.numVars n + e n + 3) :=
    isPolyBounded_add
      (isPolyBounded_add (isPolyBounded_add ⟨cs, ks, hCsize⟩ hv) he)
      ⟨3, 0, fun n => by simp⟩
  have hdeg_bound : IsPolyBounded (fun n => e n * (C_P n).formalDegree) :=
    isPolyBounded_mul he ⟨cd, kd, hCdeg⟩
  obtain ⟨cs', ks', hbs'⟩ := hsize_bound
  obtain ⟨cd', kd', hbd'⟩ := hdeg_bound
  let C_pow : (n : Nat) → AlgCircuit F ((powFamily P e).numVars n) := fun n => powCircuit (C_P n) (e n)
  refine ⟨hv, C_pow, cs', ks', cd', kd', ?_, ?_, ?_⟩
  · intro n
    have hspec : (powCircuit (C_P n) (e n)).size = (C_P n).size + P.numVars n + e n + 3 :=
      (powCircuit_spec (C_P n) (e n)).2.2
    have hbd : (C_P n).size + P.numVars n + e n + 3 ≤ cs' * (n + 2) ^ ks' := hbs' n
    change (powCircuit (C_P n) (e n)).size ≤ cs' * (n + 2) ^ ks'
    omega
  · intro n
    exact le_trans (powCircuit_spec (C_P n) (e n)).2.1 (hbd' n)
  · intro n
    rw [computesAt_iff_toMvPoly_eq]
    have hpow := (powCircuit_spec (C_P n) (e n)).1
    have hCP_mv : (C_P n).toMvPoly = familyPoly P n :=
      (computesAt_iff_toMvPoly_eq P n (C_P n)).mp (hCcomp n)
    change (powCircuit (C_P n) (e n)).toMvPoly = familyPoly (powFamily P e) n
    rw [hpow, hCP_mv, powFamily_poly]

/-- **Exact Equivalence of `VP` Membership Under Positive Constant Powers
(`kaltofen_inVP_pow_const_iff`):** Over `[Field F] [CharZero F]`, for any `e ≥ 1`,
`powFamily P (fun _ => e) ∈ InVP F ↔ P ∈ InVP F`. -/
theorem kaltofen_inVP_pow_const_iff
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (P : PolyFamily F) {e : Nat} (he : 1 ≤ e) :
    InVP F (powFamily P (fun _ => e)) ↔ InVP F P :=
  ⟨kaltofen_inVP_of_pow_inVP (fun _ => he),
   kaltofen_inVP_to_pow_inVP ⟨e, 0, fun _ => by simp⟩⟩

/-- **Permanent Power Closure Equivalences (`permanent_pow_inVP_iff_permanent_inVP`):**
For every `e ≥ 1`, `(permanentFamily F) ^ e ∈ InVP F ↔ permanentFamily F ∈ InVP F` over any
`[Field F] [CharZero F]`. -/
theorem permanent_pow_inVP_iff_permanent_inVP
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {e : Nat} (he : 1 ≤ e) :
    InVP F (powFamily (permanentFamily F) (fun _ => e)) ↔ InVP F (permanentFamily F) :=
  kaltofen_inVP_pow_const_iff (permanentFamily F) he

end ValiantVPClosure

end PNP.KaltofenVPFactorClosureTheorem
