/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HazardDerivativeMonotoneBridge

/-!
# `k`-Bit Hazard-Free `MUX_k` / `MAJ_3` Circuit Compiler (IKLLMS '19)

This module formalizes the constructive `k`-bit uncertainty compilers of Ikenmeyer, Komarath,
Lenzen, Lysikov, Mokhov, and Sreenivasaiah (*STOC '18*, `doi:10.1145/3188745.3188912`;
*J. ACM* 66(4), 2019, `doi:10.1145/3320123`):

1. **`MAJ_3` Basis Synthesis (`Maj3Circuit`):**
   - Defines three-input majority circuits `Maj3Circuit n` and compiles every well-formed
     `Maj3Circuit n` of size `s` into a well-formed `DeMorganCircuit n` of size `5 * s`
     preserving Boolean `eval` and Kleene `evalK3` identically (`k3Maj3`).
   - Compiles any well-formed `DeMorganCircuit` (or `InterpCircuit` via dual-rail conversion) into
     `Maj3Circuit` of size `≤ 2 * C.size`.

2. **Known-Position `MUX_k` / `MAJ_3` Compiler (`compileMuxOverList`, `compileKnownPosMuxK`):**
   - Recursively eliminates uncertainty on any variable list `vs : List (Fin n)` via cofactor
     substitution (`substVarDeMorgan`) and `appendMux1` (`4`-gate `k3Mux1`), achieving exact
     size `2 ^ vs.length * D.size + 4 * (2 ^ vs.length - 1)`.
   - Proves `compileMuxOverList_evalK3_of_covered`: whenever every `.unk` coordinate of `x` lies
     in `vs` (allowing duplicates), evaluation yields `hazardExt D.eval x` identically.
   - Specializes to `compileKnownPosMuxK` (`InterpCircuit (k + m) → DeMorganCircuit (k + m)` of
     size `2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1)`) and its `MAJ_3`-basis version
     `compileKnownPosMaj3`.

3. **Arbitrary-Position `k`-Bit Hazard-Free Compiler (`compileKBitHazardFree`):**
   - Constructs `compileKBitHazardFree k C` as the outer `OR` over `I ∈ [n]^k` of the inner `AND`
     over `J ∈ [n]^k` of `compileMuxOverList C (I ++ J)` (returning `C` when `k = 0 ∨ n = 0`).
   - Proves well-formedness, exact Boolean equivalence, complete `k`-bit hazard elimination
     (`∀ x, unkCount x ≤ k → evalK3 x = hazardExt C.eval x`), and polynomial size blowup
     (`≤ n ^ (2 * k) * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ (2 * k) + n ^ k` when `0 < k, 0 < n`),
     lifting also to `InterpCircuit n`, plus a concrete `1`-bit hazard elimination witness on
     `MUX_1`.
-/

set_option autoImplicit false

namespace PNP.KBitHazardFreeMuxCompiler

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (InterpCircuit)
open PNP.HazardFreeCircuitCore
open PNP.HazardDerivativeMonotoneBridge
  (interpCircuitToDualDeMorgan interpCircuitToDualDeMorgan_spec muxFn)

/-! ## Section 1: `MAJ_3` Basis Synthesis and De Morgan Compilation -/

/-- Input or internal gate wire reference inside a `MAJ_3`-basis circuit `Maj3Circuit n`. -/
inductive Maj3Wire (n : Nat) where
  | const (b : Bool)
  | lit (v : Fin n) (sign : Bool)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Three-input majority gate over `Maj3Wire n`. -/
structure Maj3Gate (n : Nat) where
  a : Maj3Wire n
  b : Maj3Wire n
  c : Maj3Wire n
  deriving DecidableEq, Repr

/-- Boolean DAG circuit built solely from `MAJ_3` gates over `n` input variables and literals. -/
structure Maj3Circuit (n : Nat) where
  gates : List (Maj3Gate n)
  output : Maj3Wire n
  deriving DecidableEq, Repr

/-- Gate count (`C.gates.length`) of a `Maj3Circuit`. -/
def Maj3Circuit.size {n : Nat} (C : Maj3Circuit n) : Nat := C.gates.length

/-- Boolean evaluation of a `Maj3Wire n`. -/
def Maj3Wire.eval {n : Nat} (z : Assignment n) (vals : List Bool) : Maj3Wire n → Bool
  | .const b => b
  | .lit v sign => z v == sign
  | .gate idx => vals.getD idx false

/-- Kleene three-valued evaluation of a `Maj3Wire n`. -/
def Maj3Wire.evalK3 {n : Nat} (x : Fin n → K3) (vals : List K3) : Maj3Wire n → K3
  | .const b => K3.ofBool b
  | .lit v sign => if sign then x v else (x v).not
  | .gate idx => vals.getD idx .zero

/-- Boolean majority evaluation of a `Maj3Gate n`. -/
def Maj3Gate.eval {n : Nat} (z : Assignment n) (vals : List Bool) (g : Maj3Gate n) : Bool :=
  let va := g.a.eval z vals
  let vb := g.b.eval z vals
  let vc := g.c.eval z vals
  (va && vb) || (vb && vc) || (va && vc)

/-- Kleene three-valued evaluation `k3Maj3` of a `Maj3Gate n`. -/
def Maj3Gate.evalK3 {n : Nat} (x : Fin n → K3) (vals : List K3) (g : Maj3Gate n) : K3 :=
  k3Maj3 (g.a.evalK3 x vals) (g.b.evalK3 x vals) (g.c.evalK3 x vals)

/-- Sequentially evaluate a list of `Maj3Gate n` on Boolean assignment `z`. -/
def evalMaj3Gates {n : Nat} (z : Assignment n) (gs : List (Maj3Gate n)) (acc : List Bool) : List Bool :=
  gs.foldl (fun vals g => vals ++ [g.eval z vals]) acc

/-- Sequentially evaluate a list of `Maj3Gate n` on Kleene input `x`. -/
def evalMaj3GatesK3 {n : Nat} (x : Fin n → K3) (gs : List (Maj3Gate n)) (acc : List K3) : List K3 :=
  gs.foldl (fun vals g => vals ++ [g.evalK3 x vals]) acc

/-- Boolean evaluation of a `Maj3Circuit n`. -/
def Maj3Circuit.eval {n : Nat} (C : Maj3Circuit n) (z : Assignment n) : Bool :=
  C.output.eval z (evalMaj3Gates z C.gates [])

/-- Kleene evaluation of a `Maj3Circuit n`. -/
def Maj3Circuit.evalK3 {n : Nat} (C : Maj3Circuit n) (x : Fin n → K3) : K3 :=
  C.output.evalK3 x (evalMaj3GatesK3 x C.gates [])

/-- Acyclicity check for `Maj3Wire n`. -/
def Maj3Wire.valid {n : Nat} (bound : Nat) : Maj3Wire n → Bool
  | .const _ => true
  | .lit _ _ => true
  | .gate idx => decide (idx < bound)

/-- Acyclicity check for `Maj3Gate n`. -/
def Maj3Gate.valid {n : Nat} (bound : Nat) (g : Maj3Gate n) : Bool :=
  g.a.valid bound && g.b.valid bound && g.c.valid bound

/-- Acyclicity well-formedness of `Maj3Circuit n`. -/
def Maj3Circuit.WellFormed {n : Nat} (C : Maj3Circuit n) : Prop :=
  C.output.valid C.gates.length = true ∧ ∀ i (hi : i < C.gates.length), C.gates[i].valid i = true

private theorem list_getD_append_cons {α : Type} (xs : List α) (y d : α) (i : Nat) :
    (xs ++ [y]).getD i d = if i = xs.length then y else xs.getD i d := by
  by_cases heq : i = xs.length
  · subst heq; simp [List.getD_eq_getElem?_getD]
  · by_cases hlt : i < xs.length
    · simp [heq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have hge : (xs ++ [y]).length ≤ i := by rw [List.length_append, List.length_singleton]; omega
      simp [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
        List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

private theorem k3Maj3_ofBool (a b c : Bool) :
    k3Maj3 (K3.ofBool a) (K3.ofBool b) (K3.ofBool c) =
      K3.ofBool ((a && b) || (b && c) || (a && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- On Boolean lifts `K3.ofBool ∘ a`, `Maj3Circuit.evalK3` agrees with `K3.ofBool ∘ eval`. -/
theorem Maj3Circuit.evalK3_ofBool {n : Nat} (C : Maj3Circuit n) (a : Assignment n) :
    C.evalK3 (fun i => K3.ofBool (a i)) = K3.ofBool (C.eval a) := by
  have hw : ∀ (w : Maj3Wire n) (vB : List Bool) (vK : List K3), vK = vB.map K3.ofBool →
      w.evalK3 (fun i => K3.ofBool (a i)) vK = K3.ofBool (w.eval a vB) := by
    intro w vB vK hv; subst hv; rcases w with b | ⟨v, s⟩ | idx
    · rfl
    · cases s <;> cases ha : a v <;> simp [Maj3Wire.evalK3, Maj3Wire.eval, ha, K3.not, K3.ofBool]
    · by_cases h : idx < vB.length
      · simp [Maj3Wire.evalK3, Maj3Wire.eval, List.getD_eq_getElem?_getD, h]
      · have hgetK : (vB.map K3.ofBool).getD idx .zero = .zero := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
        have hgetB : vB.getD idx false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl
        dsimp only [Maj3Wire.evalK3, Maj3Wire.eval]
        rw [hgetK, hgetB]; rfl
  have hg : ∀ (gs : List (Maj3Gate n)) (vB : List Bool),
      evalMaj3GatesK3 (fun i => K3.ofBool (a i)) gs (vB.map K3.ofBool) =
        (evalMaj3Gates a gs vB).map K3.ofBool := by
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro vB; simp only [evalMaj3GatesK3, evalMaj3Gates, List.foldl_cons]
        have hstep : g.evalK3 (fun i => K3.ofBool (a i)) (vB.map K3.ofBool) =
            K3.ofBool (g.eval a vB) := by
          dsimp only [Maj3Gate.evalK3, Maj3Gate.eval]
          rw [hw g.a _ _ rfl, hw g.b _ _ rfl, hw g.c _ _ rfl, k3Maj3_ofBool]
        rw [hstep, show vB.map K3.ofBool ++ [K3.ofBool (g.eval a vB)] =
          (vB ++ [g.eval a vB]).map K3.ofBool by simp]; exact ih _
  dsimp only [Maj3Circuit.evalK3, Maj3Circuit.eval]
  rw [← List.map_nil (f := K3.ofBool), hg, hw _ _ _ rfl]

private def maj3WireToDeMorgan {n : Nat} : Maj3Wire n → DeMorganWire n
  | .const b => .const b
  | .lit v s => .lit v s
  | .gate idx => .gate (5 * idx + 4)

private def maj3GateToDeMorgan5 {n : Nat} (base : Nat) (g : Maj3Gate n) : List (DeMorganGate n) :=
  let wa := maj3WireToDeMorgan g.a
  let wb := maj3WireToDeMorgan g.b
  let wc := maj3WireToDeMorgan g.c
  [ .and wa wb
  , .and wb wc
  , .and wa wc
  , .or (.gate base) (.gate (base + 1))
  , .or (.gate (base + 3)) (.gate (base + 2))
  ]

private def maj3GatesToDeMorganAux {n : Nat} : Nat → List (Maj3Gate n) → List (DeMorganGate n)
  | _, [] => []
  | base, g :: gs => maj3GateToDeMorgan5 base g ++ maj3GatesToDeMorganAux (base + 5) gs

/-- Compile a `Maj3Circuit n` into a `DeMorganCircuit n` of size `5 * C.size`, expanding each
`MAJ_3(a, b, c)` gate into `(a ∧ b) ∨ (b ∧ c) ∨ (a ∧ c)` while preserving `eval` and `evalK3`. -/
def Maj3Circuit.toDeMorganCircuit {n : Nat} (C : Maj3Circuit n) : DeMorganCircuit n where
  gates := maj3GatesToDeMorganAux 0 C.gates
  output := maj3WireToDeMorgan C.output

private theorem k3Maj3_eq_dm (a b c : K3) :
    K3.or (K3.or (K3.and a b) (K3.and b c)) (K3.and a c) = k3Maj3 a b c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Exact specification of `Maj3Circuit.toDeMorganCircuit`: preserves well-formedness, gives
size `5 * C.size`, and preserves both Boolean `eval` and Kleene `evalK3` on well-formed
circuits. -/
theorem maj3Circuit_toDeMorganCircuit_spec {n : Nat} (C : Maj3Circuit n) :
    (C.WellFormed → C.toDeMorganCircuit.WellFormed) ∧
    C.toDeMorganCircuit.size = 5 * C.size ∧
    (C.WellFormed → ∀ z : Assignment n, C.toDeMorganCircuit.eval z = C.eval z) ∧
    (C.WellFormed → ∀ x : Fin n → K3, C.toDeMorganCircuit.evalK3 x = C.evalK3 x) := by
  have hlenA : ∀ b (gs : List (Maj3Gate n)), (maj3GatesToDeMorganAux b gs).length = 5 * gs.length :=
    fun b gs => by induction gs generalizing b with
      | nil => rfl
      | cons g gs ih => simp only [maj3GatesToDeMorganAux, maj3GateToDeMorgan5, List.length_append,
          List.length_cons, List.length_nil, ih]; omega
  let dflt : DeMorganGate n := .and (.const false) (.const false)
  have hgetA : ∀ (b : Nat) (gs : List (Maj3Gate n)) (j : Nat) (hj : j < 5 * gs.length),
      (maj3GatesToDeMorganAux b gs).getD j dflt =
        (maj3GateToDeMorgan5 (b + 5 * (j / 5)) (gs[j / 5]'(by omega))).getD (j % 5) dflt := by
    intro b gs; induction gs generalizing b with
    | nil => intro j hj; simp at hj
    | cons g gs ih =>
        intro j hj
        by_cases h5 : j < 5
        · have hj0 : j / 5 = 0 := Nat.div_eq_of_lt h5
          have hjm : j % 5 = j := Nat.mod_eq_of_lt h5
          have hlt5 : j < (maj3GateToDeMorgan5 b g).length := by simpa [maj3GateToDeMorgan5] using h5
          simp only [maj3GatesToDeMorganAux, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hlt5, hj0, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero, hjm]
        · have hge5 : 5 ≤ j := Nat.le_of_not_lt h5
          have hj5 : j - 5 < 5 * gs.length := by simp at hj; omega
          have hsub : j / 5 = (j - 5) / 5 + 1 := by omega
          have hmod : j % 5 = (j - 5) % 5 := by omega
          have h5l : (maj3GateToDeMorgan5 b g).length = 5 := rfl
          have hge5' : (maj3GateToDeMorgan5 b g).length ≤ j := h5l ▸ hge5
          have hrec := ih (b + 5) (j - 5) hj5
          rw [List.getD_eq_getElem?_getD] at hrec ⊢
          rw [maj3GatesToDeMorganAux, List.getElem?_append_right hge5', h5l]
          rw [← List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          simpa [hsub, hmod, show b + 5 * ((j - 5) / 5 + 1) = (b + 5) + 5 * ((j - 5) / 5) by omega] using hrec
  have hwVal : ∀ b (w : Maj3Wire n), w.valid b = true → (maj3WireToDeMorgan w).valid (5 * b) = true := by
    intro b w hw; rcases w with _ | _ | idx
    · rfl
    · rfl
    · have h := of_decide_eq_true hw
      dsimp only [maj3WireToDeMorgan, DeMorganWire.valid]
      exact decide_eq_true (by omega)
  have hwf : C.WellFormed → C.toDeMorganCircuit.WellFormed := fun ⟨ho, hg⟩ => by
    refine ⟨by simpa [Maj3Circuit.toDeMorganCircuit, hlenA] using hwVal C.gates.length C.output ho,
      fun j hj => ?_⟩
    have hj' : j < 5 * C.gates.length := by simpa [Maj3Circuit.toDeMorganCircuit, hlenA] using hj
    let dm := maj3GatesToDeMorganAux 0 C.gates
    have hjdm : j < dm.length := by simpa [Maj3Circuit.toDeMorganCircuit] using hj
    have heq := hgetA 0 C.gates j hj'
    have hdm : dm[j] = dm.getD j dflt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjdm]
    change dm[j].valid j = true; rw [hdm, heq]
    let q := j / 5
    have hq : q < C.gates.length := by omega
    have hgd := hg q hq
    simp only [Maj3Gate.valid, Bool.and_eq_true] at hgd
    have hva := hwVal q C.gates[q].a hgd.1.1
    have hvb := hwVal q C.gates[q].b hgd.1.2
    have hvc := hwVal q C.gates[q].c hgd.2
    rcases (by omega : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4) with
      h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> simp only [maj3GateToDeMorgan5, List.getD_cons_zero,
        List.getD_cons_succ, DeMorganGate.valid, Bool.and_eq_true]
    · exact ⟨DeMorganWire.valid_mono (by omega) hva, DeMorganWire.valid_mono (by omega) hvb⟩
    · exact ⟨DeMorganWire.valid_mono (by omega) hvb, DeMorganWire.valid_mono (by omega) hvc⟩
    · exact ⟨DeMorganWire.valid_mono (by omega) hva, DeMorganWire.valid_mono (by omega) hvc⟩
    · simp [DeMorganWire.valid]; omega
    · simp [DeMorganWire.valid]; omega
  have hevK : ∀ (x : Fin n → K3) (gs : List (Maj3Gate n)) (vD vM : List K3),
      (∀ i (hi : i < gs.length), gs[i].valid (vM.length + i) = true) →
      vD.length = 5 * vM.length →
      (∀ i < vM.length, vD.getD (5 * i + 4) .zero = vM.getD i .zero) →
      (evalDeMorganGatesK3 x (maj3GatesToDeMorganAux (5 * vM.length) gs) vD).length =
        5 * (evalMaj3GatesK3 x gs vM).length ∧
      ∀ i < (evalMaj3GatesK3 x gs vM).length,
        (evalDeMorganGatesK3 x (maj3GatesToDeMorganAux (5 * vM.length) gs) vD).getD (5 * i + 4) .zero =
          (evalMaj3GatesK3 x gs vM).getD i .zero := by
    intro x gs; induction gs with
    | nil => intro vD vM _ hl hv; exact ⟨hl, hv⟩
    | cons g gs ih =>
        intro vD vM hgs hl hv
        have hg0 := hgs 0 (by simp)
        dsimp only [List.getElem_cons_zero] at hg0
        have hgs' : ∀ i (hi : i < gs.length),
            gs[i].valid ((vM ++ [g.evalK3 x vM]).length + i) = true := fun i hi => by
          have h1 := hgs (i + 1) (by simp; omega)
          rw [show (vM ++ [g.evalK3 x vM]).length + i = vM.length + (i + 1) by simp; omega]
          exact h1
        have hwSafe : ∀ (extra : List K3) (w : Maj3Wire n), w.valid vM.length = true →
            (maj3WireToDeMorgan w).evalK3 x (vD ++ extra) = w.evalK3 x vM := fun extra w hw => by
          rcases w with _ | _ | idx
          · rfl
          · rfl
          · have hlt : idx < vM.length := of_decide_eq_true hw
            have hltD : 5 * idx + 4 < vD.length := by omega
            simp only [maj3WireToDeMorgan, DeMorganWire.evalK3, Maj3Wire.evalK3,
              List.getD_eq_getElem?_getD, List.getElem?_append_left hltD]
            simpa [List.getD_eq_getElem?_getD] using hv idx hlt
        simp only [Maj3Gate.valid, Bool.and_eq_true, Nat.add_zero] at hg0
        let va := g.a.evalK3 x vM; let vb := g.b.evalK3 x vM; let vc := g.c.evalK3 x vM
        let r0 := K3.and va vb; let r1 := K3.and vb vc; let r2 := K3.and va vc
        let r3 := K3.or r0 r1; let r4 := K3.or r3 r2
        have hr4 : r4 = g.evalK3 x vM := k3Maj3_eq_dm va vb vc
        have hw0 : ∀ w : Maj3Wire n, w.valid vM.length = true →
            (maj3WireToDeMorgan w).evalK3 x vD = w.evalK3 x vM := fun w hw => by
          simpa using hwSafe [] w hw
        have hstep5 : evalDeMorganGatesK3 x (maj3GateToDeMorgan5 (5 * vM.length) g) vD =
            vD ++ [r0, r1, r2, r3, r4] := by
          dsimp only [maj3GateToDeMorgan5, evalDeMorganGatesK3, List.foldl_cons, List.foldl_nil]
          have h0' : (DeMorganGate.and (maj3WireToDeMorgan g.a) (maj3WireToDeMorgan g.b)).evalK3 x vD =
              r0 := by
            dsimp only [DeMorganGate.evalK3]; rw [hw0 g.a hg0.1.1, hw0 g.b hg0.1.2]
          rw [h0']
          have h1' : (DeMorganGate.and (maj3WireToDeMorgan g.b) (maj3WireToDeMorgan g.c)).evalK3
              x (vD ++ [r0]) = r1 := by
            dsimp only [DeMorganGate.evalK3]; rw [hwSafe [r0] g.b hg0.1.2, hwSafe [r0] g.c hg0.2]
          rw [h1']
          have h2' : (DeMorganGate.and (maj3WireToDeMorgan g.a) (maj3WireToDeMorgan g.c)).evalK3
              x (vD ++ [r0] ++ [r1]) = r2 := by
            rw [List.append_assoc]; dsimp only [DeMorganGate.evalK3]
            rw [hwSafe ([r0] ++ [r1]) g.a hg0.1.1, hwSafe ([r0] ++ [r1]) g.c hg0.2]
          rw [h2']
          have hgetGate : ∀ (extra : List K3) (off : Nat),
              (vD ++ extra).getD (5 * vM.length + off) .zero = extra.getD off .zero := by
            intro extra off
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              show 5 * vM.length + off - vD.length = off by omega]
            rfl
          have h3' : (DeMorganGate.or (.gate (5 * vM.length)) (.gate (5 * vM.length + 1))).evalK3
              x (vD ++ [r0] ++ [r1] ++ [r2]) = r3 := by
            rw [List.append_assoc, List.append_assoc]
            have hg0' : (vD ++ ([r0] ++ ([r1] ++ [r2]))).getD (5 * vM.length) .zero = r0 :=
              hgetGate ([r0] ++ ([r1] ++ [r2])) 0
            have hg1' : (vD ++ ([r0] ++ ([r1] ++ [r2]))).getD (5 * vM.length + 1) .zero = r1 :=
              hgetGate ([r0] ++ ([r1] ++ [r2])) 1
            dsimp only [DeMorganGate.evalK3, DeMorganWire.evalK3]
            rw [hg0', hg1']
          rw [h3']
          have h4' : (DeMorganGate.or (.gate (5 * vM.length + 3)) (.gate (5 * vM.length + 2))).evalK3
              x (vD ++ [r0] ++ [r1] ++ [r2] ++ [r3]) = r4 := by
            rw [List.append_assoc, List.append_assoc, List.append_assoc]
            have hg3' : (vD ++ ([r0] ++ ([r1] ++ ([r2] ++ [r3])))).getD (5 * vM.length + 3) .zero =
                r3 := hgetGate ([r0] ++ ([r1] ++ ([r2] ++ [r3]))) 3
            have hg2' : (vD ++ ([r0] ++ ([r1] ++ ([r2] ++ [r3])))).getD (5 * vM.length + 2) .zero =
                r2 := hgetGate ([r0] ++ ([r1] ++ ([r2] ++ [r3]))) 2
            dsimp only [DeMorganGate.evalK3, DeMorganWire.evalK3]
            rw [hg3', hg2']
          rw [h4']
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hcons : evalDeMorganGatesK3 x (maj3GatesToDeMorganAux (5 * vM.length) (g :: gs)) vD =
            evalDeMorganGatesK3 x (maj3GatesToDeMorganAux (5 * (vM ++ [g.evalK3 x vM]).length) gs)
              (vD ++ [r0, r1, r2, r3, r4]) := by
          dsimp only [maj3GatesToDeMorganAux]
          rw [evalDeMorganGatesK3_append, hstep5, List.length_append, List.length_singleton,
            Nat.mul_add, Nat.mul_one]
        rw [hcons]; dsimp only [evalMaj3GatesK3, List.foldl_cons]
        refine ih _ _ hgs' (by simp [hl]; omega) fun i hi => ?_
        have hi' : i < vM.length + 1 := by simpa using hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
        · have hltD : 5 * i + 4 < vD.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltD, ← List.getD_eq_getElem?_getD,
            hv i hlt, list_getD_append_cons]; simp [Nat.ne_of_lt hlt]
        · subst heq
          have h4 : 5 * vM.length + 4 = vD.length + 4 := by omega
          rw [h4, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          rw [list_getD_append_cons]; simp [hr4]
  have hlenM : ∀ x (gs : List (Maj3Gate n)) acc,
      (evalMaj3GatesK3 x gs acc).length = acc.length + gs.length := fun x gs => by
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc
        change (evalMaj3GatesK3 x gs (acc ++ [g.evalK3 x acc])).length = acc.length + (g :: gs).length
        rw [ih]; simp; omega
  have hevK_out : C.WellFormed → ∀ x, C.toDeMorganCircuit.evalK3 x = C.evalK3 x := fun hWF x => by
    obtain ⟨_, hv⟩ := hevK x C.gates [] [] (fun i hi => by simpa using hWF.2 i hi)
      rfl (fun _ h => by cases h)
    dsimp only [DeMorganCircuit.evalK3, Maj3Circuit.evalK3, Maj3Circuit.toDeMorganCircuit]
    have hho := hWF.1
    revert hho
    cases C.output <;> intro hho
    · rfl
    · rfl
    · simp only [maj3WireToDeMorgan, DeMorganWire.evalK3, Maj3Wire.evalK3]
      have hlt : _ < C.gates.length := of_decide_eq_true hho
      have hlen' : (evalMaj3GatesK3 x C.gates []).length = C.gates.length := by
        rw [hlenM]; simp
      exact hv _ (hlen'.symm ▸ hlt)
  refine ⟨hwf, by simp [Maj3Circuit.toDeMorganCircuit, DeMorganCircuit.size, Maj3Circuit.size, hlenA],
    fun hWF z => K3.ofBool_injective ?_, hevK_out⟩
  have h1 := hevK_out hWF (fun i => K3.ofBool (z i))
  have hsp := (deMorganCircuit_toInterpCircuit_spec C.toDeMorganCircuit).2.2
  rw [← hsp.2, interpCircuitEvalK3_ofBool, hsp.1] at h1
  rw [h1, Maj3Circuit.evalK3_ofBool]

private def dmWireToMaj3 {n : Nat} : DeMorganWire n → Maj3Wire n
  | .const b => .const b | .lit v s => .lit v s | .gate i => .gate i

private def dmGateToMaj3 {n : Nat} : DeMorganGate n → Maj3Gate n
  | .and l r => ⟨dmWireToMaj3 l, dmWireToMaj3 r, .const false⟩
  | .or l r => ⟨dmWireToMaj3 l, dmWireToMaj3 r, .const true⟩

/-- Embed a `DeMorganCircuit n` into a `Maj3Circuit n` of exact equal gate count (`AND` uses
third input `false`, `OR` uses third input `true`). -/
def deMorganToMaj3Circuit {n : Nat} (C : DeMorganCircuit n) : Maj3Circuit n where
  gates := C.gates.map dmGateToMaj3
  output := dmWireToMaj3 C.output

/-- Exact specification of `deMorganToMaj3Circuit`: preserves well-formedness, size, `evalK3`,
and `eval`. -/
theorem deMorganToMaj3Circuit_spec {n : Nat} (C : DeMorganCircuit n) :
    (C.WellFormed → (deMorganToMaj3Circuit C).WellFormed) ∧
    (deMorganToMaj3Circuit C).size = C.size ∧
    (∀ x : Fin n → K3, (deMorganToMaj3Circuit C).evalK3 x = C.evalK3 x) ∧
    (∀ z : Assignment n, (deMorganToMaj3Circuit C).eval z = C.eval z) := by
  have hwVal : ∀ b (w : DeMorganWire n), (dmWireToMaj3 w).valid b = w.valid b := fun b w => by
    cases w <;> rfl
  have hwK3 : ∀ x vals (w : DeMorganWire n), (dmWireToMaj3 w).evalK3 x vals = w.evalK3 x vals :=
    fun x vals w => by cases w <;> rfl
  have hgK3 : ∀ x (gs : List (DeMorganGate n)) acc,
      evalMaj3GatesK3 x (gs.map dmGateToMaj3) acc = evalDeMorganGatesK3 x gs acc := by
    intro x gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc; simp only [List.map_cons, evalMaj3GatesK3, evalDeMorganGatesK3, List.foldl_cons]
        have hs : (dmGateToMaj3 g).evalK3 x acc = g.evalK3 x acc := by
          cases g with
          | and l r =>
              simp only [dmGateToMaj3, Maj3Gate.evalK3, DeMorganGate.evalK3, hwK3]
              cases l.evalK3 x acc <;> cases r.evalK3 x acc <;> rfl
          | or l r =>
              simp only [dmGateToMaj3, Maj3Gate.evalK3, DeMorganGate.evalK3, hwK3]
              cases l.evalK3 x acc <;> cases r.evalK3 x acc <;> rfl
        rw [hs]; exact ih _
  have hwf : C.WellFormed → (deMorganToMaj3Circuit C).WellFormed := fun ⟨ho, hg⟩ => by
    refine ⟨by simpa [deMorganToMaj3Circuit, hwVal] using ho, fun i hi => ?_⟩
    have hi' : i < C.gates.length := by simpa [deMorganToMaj3Circuit] using hi
    have hgi := hg i hi'; simp only [deMorganToMaj3Circuit, List.getElem_map]
    cases h : C.gates[i]
    · simp only [dmGateToMaj3, Maj3Gate.valid]
      rw [hwVal, hwVal, show (Maj3Wire.const false).valid i = true from rfl, Bool.and_true]
      rw [h] at hgi; exact hgi
    · simp only [dmGateToMaj3, Maj3Gate.valid]
      rw [hwVal, hwVal, show (Maj3Wire.const true).valid i = true from rfl, Bool.and_true]
      rw [h] at hgi; exact hgi
  have hk3 : ∀ x, (deMorganToMaj3Circuit C).evalK3 x = C.evalK3 x := fun x => by
    simp only [Maj3Circuit.evalK3, DeMorganCircuit.evalK3, deMorganToMaj3Circuit, hgK3, hwK3]
  refine ⟨hwf, by simp [deMorganToMaj3Circuit, Maj3Circuit.size, DeMorganCircuit.size], hk3, fun z => ?_⟩
  exact K3.ofBool_injective (by
    rw [← (deMorganToMaj3Circuit C).evalK3_ofBool z, hk3]
    have hsp := (deMorganCircuit_toInterpCircuit_spec C).2.2
    rw [← hsp.2, interpCircuitEvalK3_ofBool, hsp.1])

/-! ## Section 2: Known-Position `MUX_k` / `MAJ_3` Compiler (`O(2^k · C.size)`) -/

/-- Substitute variable `v : Fin n` with constant Boolean `b` in a `DeMorganWire n`. -/
def substVarWire {n : Nat} (v : Fin n) (b : Bool) : DeMorganWire n → DeMorganWire n
  | .const c => .const c
  | .lit u s => if u == v then .const (b == s) else .lit u s
  | .gate idx => .gate idx

/-- Substitute variable `v : Fin n` with constant Boolean `b` in a `DeMorganGate n`. -/
def substVarGate {n : Nat} (v : Fin n) (b : Bool) : DeMorganGate n → DeMorganGate n
  | .and l r => .and (substVarWire v b l) (substVarWire v b r)
  | .or l r => .or (substVarWire v b l) (substVarWire v b r)

/-- Substitute variable `v : Fin n` with constant Boolean `b` across a `DeMorganCircuit n`. -/
def substVarDeMorgan {n : Nat} (D : DeMorganCircuit n) (v : Fin n) (b : Bool) : DeMorganCircuit n where
  gates := D.gates.map (substVarGate v b)
  output := substVarWire v b D.output

/-- Predicate asserting literal `.lit v _` never occurs inside a `DeMorganWire n`. -/
def noLitVarWire {n : Nat} (v : Fin n) : DeMorganWire n → Prop
  | .const _ => True
  | .lit u _ => u ≠ v
  | .gate _ => True

/-- Predicate asserting literal `.lit v _` never occurs inside a `DeMorganGate n`. -/
def noLitVarGate {n : Nat} (v : Fin n) : DeMorganGate n → Prop
  | .and l r => noLitVarWire v l ∧ noLitVarWire v r
  | .or l r => noLitVarWire v l ∧ noLitVarWire v r

/-- Predicate asserting variable `v : Fin n` never appears in any literal of `D : DeMorganCircuit n`. -/
def noLitVarCircuit {n : Nat} (v : Fin n) (D : DeMorganCircuit n) : Prop :=
  noLitVarWire v D.output ∧ ∀ g ∈ D.gates, noLitVarGate v g

/-- Properties of `substVarDeMorgan D v b`: preserves size and `WellFormed`, eliminates all
occurrences of `v`, and evaluates identically to updating `x v := K3.ofBool b`. -/
theorem substVarDeMorgan_spec {n : Nat} (D : DeMorganCircuit n) (v : Fin n) (b : Bool) :
    (substVarDeMorgan D v b).size = D.size ∧
    (D.WellFormed → (substVarDeMorgan D v b).WellFormed) ∧
    noLitVarCircuit v (substVarDeMorgan D v b) ∧
    ∀ x : Fin n → K3, (substVarDeMorgan D v b).evalK3 x = D.evalK3 (Function.update x v (K3.ofBool b)) := by
  have hwVal : ∀ bound (w : DeMorganWire n), (substVarWire v b w).valid bound = w.valid bound := by
    intro bound w; rcases w with _ | ⟨u, _⟩ | _ <;> [rfl; (dsimp [substVarWire]; split_ifs <;> rfl); rfl]
  have hwNo : ∀ w : DeMorganWire n, noLitVarWire v (substVarWire v b w) := by
    rintro (_ | ⟨u, _⟩ | _)
    · trivial
    · dsimp only [substVarWire]; split_ifs with h
      · trivial
      · intro heq; subst heq; simp at h
    · trivial
  have hwK3 : ∀ x vals (w : DeMorganWire n),
      (substVarWire v b w).evalK3 x vals = w.evalK3 (Function.update x v (K3.ofBool b)) vals := by
    intro x vals w; rcases w with c | ⟨u, s⟩ | idx
    · rfl
    · dsimp only [substVarWire]
      by_cases huv : u = v
      · subst huv; simp [DeMorganWire.evalK3, Function.update]
        cases b <;> cases s <;> rfl
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp [hbeq, DeMorganWire.evalK3, Function.update, huv]
    · rfl
  have hgK3 : ∀ (x : Fin n → K3) (gs : List (DeMorganGate n)) (acc : List K3),
      evalDeMorganGatesK3 x (gs.map (substVarGate v b)) acc =
        evalDeMorganGatesK3 (Function.update x v (K3.ofBool b)) gs acc := by
    intro x gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro acc; simp only [List.map_cons, evalDeMorganGatesK3, List.foldl_cons]
        have hs : (substVarGate v b g).evalK3 x acc =
            g.evalK3 (Function.update x v (K3.ofBool b)) acc := by
          cases g <;> simp [substVarGate, DeMorganGate.evalK3, hwK3]
        rw [hs]; exact ih _
  refine ⟨by simp [substVarDeMorgan, DeMorganCircuit.size], fun ⟨ho, hg⟩ => ?_,
    ⟨hwNo D.output, fun g hg => ?_⟩, fun x => ?_⟩
  · refine ⟨by simpa [substVarDeMorgan, hwVal] using ho, fun i hi => ?_⟩
    have hi' : i < D.gates.length := by simpa [substVarDeMorgan] using hi
    have hgi := hg i hi'; simp only [substVarDeMorgan, List.getElem_map]
    cases h : D.gates[i] <;> simp [h, substVarGate, DeMorganGate.valid, hwVal] at hgi ⊢ <;> exact hgi
  · obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg; cases g₀ <;> exact ⟨hwNo _, hwNo _⟩
  · simp only [DeMorganCircuit.evalK3, substVarDeMorgan, hgK3, hwK3]

private theorem noLitVar_evalK3_update {n : Nat} {D : DeMorganCircuit n} {v : Fin n}
    (hNo : noLitVarCircuit v D) (x : Fin n → K3) (s : K3) :
    D.evalK3 (Function.update x v s) = D.evalK3 x := by
  have hw : ∀ (w : DeMorganWire n) vals, noLitVarWire v w →
      w.evalK3 (Function.update x v s) vals = w.evalK3 x vals := by
    intro w vals hw; rcases w with _ | ⟨u, _⟩ | _
    · rfl
    · have hne : u ≠ v := hw; simp [DeMorganWire.evalK3, Function.update, hne]
    · rfl
  have hg : ∀ (gs : List (DeMorganGate n)) acc, (∀ g ∈ gs, noLitVarGate v g) →
      evalDeMorganGatesK3 (Function.update x v s) gs acc = evalDeMorganGatesK3 x gs acc := by
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
        intro acc hgs; simp only [evalDeMorganGatesK3, List.foldl_cons]
        have hg0 := hgs g List.mem_cons_self
        have hs : g.evalK3 (Function.update x v s) acc = g.evalK3 x acc := by
          cases g <;> simp [DeMorganGate.evalK3, hw _ _ hg0.1, hw _ _ hg0.2]
        rw [hs]; exact ih _ (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
  dsimp only [DeMorganCircuit.evalK3]; rw [hg _ _ hNo.2, hw _ _ hNo.1]

private theorem noLitVar_substVar_eq {n : Nat} {D : DeMorganCircuit n} {v : Fin n}
    (hNo : noLitVarCircuit v D) (b : Bool) : substVarDeMorgan D v b = D := by
  have hw : ∀ w : DeMorganWire n, noLitVarWire v w → substVarWire v b w = w := by
    intro w hw; rcases w with _ | ⟨u, _⟩ | _
    · rfl
    · have hne : (u == v) = false := beq_false_of_ne hw; simp [substVarWire, hne]
    · rfl
  have hg : ∀ g : DeMorganGate n, noLitVarGate v g → substVarGate v b g = g := fun g hg => by
    cases g <;> simp [substVarGate, hw _ hg.1, hw _ hg.2]
  have hm : ∀ gs : List (DeMorganGate n), (∀ g ∈ gs, noLitVarGate v g) →
      gs.map (substVarGate v b) = gs := fun gs hgs => by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, hg g (hgs g List.mem_cons_self),
          ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))]
  rcases D with ⟨gs, out⟩
  simp only [substVarDeMorgan, hm gs hNo.2, hw out hNo.1]

/-- Shift internal gate wire indices in a `DeMorganWire n` by `off`. -/
def shiftDeMorganWire {n : Nat} (off : Nat) : DeMorganWire n → DeMorganWire n
  | .const b => .const b
  | .lit v s => .lit v s
  | .gate idx => .gate (off + idx)

/-- Shift internal gate wire indices in a `DeMorganGate n` by `off`. -/
def shiftDeMorganGate {n : Nat} (off : Nat) : DeMorganGate n → DeMorganGate n
  | .and l r => .and (shiftDeMorganWire off l) (shiftDeMorganWire off r)
  | .or l r => .or (shiftDeMorganWire off l) (shiftDeMorganWire off r)

/-- Append subcircuit `D : DeMorganCircuit n` onto existing gate list `gs`, returning the
extended gate list and shifted output wire. -/
def appendDeMorganCircuit {n : Nat} (gs : List (DeMorganGate n)) (D : DeMorganCircuit n) :
    List (DeMorganGate n) × DeMorganWire n :=
  (gs ++ D.gates.map (shiftDeMorganGate gs.length), shiftDeMorganWire gs.length D.output)

/-- Specification of `appendDeMorganCircuit gs D`: exact gate-count sum, `WellFormed`
preservation, and exact `evalK3` preservation. -/
theorem appendDeMorganCircuit_spec {n : Nat} (gs : List (DeMorganGate n)) (D : DeMorganCircuit n) :
    let res := appendDeMorganCircuit gs D
    res.1.length = gs.length + D.size ∧
    (∃ ext, res.1 = gs ++ ext) ∧
    (D.WellFormed → (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      res.2.valid res.1.length = true ∧ ∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    ∀ x : Fin n → K3, res.2.evalK3 x (evalDeMorganGatesK3 x res.1 []) = D.evalK3 x := by
  have hwVal : ∀ off b (w : DeMorganWire n), w.valid b = true →
      (shiftDeMorganWire off w).valid (off + b) = true := by
    intro off b w hw; rcases w with _ | _ | idx
    · rfl
    · rfl
    · have h := of_decide_eq_true hw
      dsimp only [shiftDeMorganWire, DeMorganWire.valid]
      exact decide_eq_true (by omega)
  have hwf : D.WellFormed → (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      (appendDeMorganCircuit gs D).2.valid (appendDeMorganCircuit gs D).1.length = true ∧
      ∀ i (hi : i < (appendDeMorganCircuit gs D).1.length),
        (appendDeMorganCircuit gs D).1[i].valid i = true := by
    rintro ⟨ho, hg⟩ hgs
    refine ⟨by
        simpa [appendDeMorganCircuit, List.length_append, List.length_map] using
          hwVal gs.length D.gates.length D.output ho,
      fun i hi => ?_⟩
    by_cases hlt : i < gs.length
    · simp only [appendDeMorganCircuit, List.getElem_append_left hlt]; exact hgs i hlt
    · have hge : gs.length ≤ i := Nat.le_of_not_lt hlt
      have him : i - gs.length < D.gates.length := by simp [appendDeMorganCircuit] at hi; omega
      simp only [appendDeMorganCircuit, List.getElem_append_right hge, List.getElem_map]
      have hgi := hg (i - gs.length) him
      have hadd : gs.length + (i - gs.length) = i := by omega
      cases hd : D.gates[i - gs.length] <;>
        simp [hd, shiftDeMorganGate, DeMorganGate.valid] at hgi ⊢
      · exact ⟨hadd ▸ hwVal gs.length _ _ hgi.1, hadd ▸ hwVal gs.length _ _ hgi.2⟩
      · exact ⟨hadd ▸ hwVal gs.length _ _ hgi.1, hadd ▸ hwVal gs.length _ _ hgi.2⟩
  have hevShift : ∀ (x : Fin n → K3) (ds : List (DeMorganGate n)) (base accD : List K3),
      evalDeMorganGatesK3 x (ds.map (shiftDeMorganGate base.length)) (base ++ accD) =
        base ++ evalDeMorganGatesK3 x ds accD := by
    intro x ds; induction ds with
    | nil => intro _ _; rfl
    | cons d ds ih =>
        intro base accD
        simp only [List.map_cons, evalDeMorganGatesK3, List.foldl_cons]
        have hw : ∀ w : DeMorganWire n,
            (shiftDeMorganWire base.length w).evalK3 x (base ++ accD) = w.evalK3 x accD := fun w => by
          rcases w with _ | _ | idx
          · rfl
          · rfl
          · simp [shiftDeMorganWire, DeMorganWire.evalK3, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_add_right _ _)]
        have hd : (shiftDeMorganGate base.length d).evalK3 x (base ++ accD) = d.evalK3 x accD := by
          cases d <;> simp [shiftDeMorganGate, DeMorganGate.evalK3, hw]
        rw [hd, List.append_assoc]; exact ih base (accD ++ [d.evalK3 x accD])
  refine ⟨by simp [appendDeMorganCircuit, DeMorganCircuit.size],
    ⟨D.gates.map (shiftDeMorganGate gs.length), rfl⟩, hwf, fun x => ?_⟩
  dsimp only [appendDeMorganCircuit, DeMorganCircuit.evalK3]
  rw [evalDeMorganGatesK3_append]
  have hlen : (evalDeMorganGatesK3 x gs []).length = gs.length := by
    rw [evalDeMorganGatesK3_length, List.length_nil, Nat.zero_add]
  have hs := hevShift x D.gates (evalDeMorganGatesK3 x gs []) []
  rw [hlen, List.append_nil] at hs
  rw [hs]
  rcases D.output with _ | _ | idx
  · rfl
  · rfl
  · rw [← hlen]
    simp [shiftDeMorganWire, DeMorganWire.evalK3, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _)]

/-- Public specification of `DeMorganCircuit.appendMux1`: appends `4` gates computing
`k3Mux1 (x v) d₀ d₁`. -/
theorem appendMux1_evalK3_spec {n : Nat} (gs : List (DeMorganGate n)) (v : Fin n)
    (d₀ d₁ : DeMorganWire n) (hd0 : d₀.valid gs.length = true) (hd1 : d₁.valid gs.length = true)
    (hgs : ∀ i (hi : i < gs.length), gs[i].valid i = true) :
    let res := DeMorganCircuit.appendMux1 gs v d₀ d₁
    res.1.length = gs.length + 4 ∧
    res.2.valid res.1.length = true ∧
    (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
    ∀ x : Fin n → K3, res.2.evalK3 x (evalDeMorganGatesK3 x res.1 []) =
      k3Mux1 (x v) (d₀.evalK3 x (evalDeMorganGatesK3 x gs []))
        (d₁.evalK3 x (evalDeMorganGatesK3 x gs [])) := by
  dsimp only [DeMorganCircuit.appendMux1]; let k := gs.length
  let g0 : DeMorganGate n := .or (.lit v false) d₁
  let g1 : DeMorganGate n := .and d₀ (.gate k)
  let g2 : DeMorganGate n := .and (.lit v true) d₁
  let g3 : DeMorganGate n := .or (.gate (k + 1)) (.gate (k + 2))
  let gs4 := gs ++ [g0, g1, g2, g3]
  have hwf : ∀ i (hi : i < gs4.length), gs4[i].valid i = true := fun i hi => by
    have hi' : i < k + 4 := by simpa [gs4] using hi
    by_cases hlt : i < k
    · dsimp only [gs4]; rw [List.getElem_append_left hlt]; exact hgs i hlt
    · rcases (by omega : i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3) with rfl | rfl | rfl | rfl
      · simp [gs4, k, g0, DeMorganGate.valid, DeMorganWire.valid]; exact hd1
      · have h0 := DeMorganWire.valid_mono (Nat.le_succ gs.length) hd0
        have hg1 : gs4[gs.length + 1] = g1 := by simp [gs4, k]
        rw [hg1]; dsimp only [g1, DeMorganGate.valid]; rw [h0]; simp [DeMorganWire.valid]
      · have h1 := DeMorganWire.valid_mono (by omega : gs.length ≤ gs.length + 2) hd1
        have hg2 : gs4[gs.length + 2] = g2 := by simp [gs4, k]
        rw [hg2]; dsimp only [g2, DeMorganGate.valid]; rw [h1]; simp [DeMorganWire.valid]
      · simp [gs4, g3, k, DeMorganGate.valid, DeMorganWire.valid]
  refine ⟨by simp, by simp [DeMorganWire.valid], hwf, fun x => ?_⟩
  have hsp : gs ++ [g0, g1, g2, g3] = (((gs ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3] := by simp [List.append_assoc]
  rw [hsp]; change (evalDeMorganGatesK3 x _ []).getD (k + 3) .zero = _
  have hl2 : (((gs ++ [g0]) ++ [g1]) ++ [g2]).length = k + 3 := by simp [k]
  rw [← hl2, evalDeMorganGatesK3_snoc_getD]; dsimp only [g3, DeMorganGate.evalK3]
  have hv2 : (@DeMorganWire.gate n (k + 2)).evalK3 x
      (evalDeMorganGatesK3 x (((gs ++ [g0]) ++ [g1]) ++ [g2]) []) =
      K3.and (x v) (d₁.evalK3 x (evalDeMorganGatesK3 x gs [])) := by
    change (evalDeMorganGatesK3 x (((gs ++ [g0]) ++ [g1]) ++ [g2]) []).getD (k + 2) .zero = _
    have hl1 : ((gs ++ [g0]) ++ [g1]).length = k + 2 := by simp [k]
    rw [← hl1, evalDeMorganGatesK3_snoc_getD]; dsimp only [g2, DeMorganGate.evalK3]
    rw [show (gs ++ [g0]) ++ [g1] = gs ++ [g0, g1] from by simp,
      DeMorganWire.evalK3_append _ gs _ hd1]; rfl
  have hv1 : (@DeMorganWire.gate n (k + 1)).evalK3 x
      (evalDeMorganGatesK3 x (((gs ++ [g0]) ++ [g1]) ++ [g2]) []) =
      K3.and (d₀.evalK3 x (evalDeMorganGatesK3 x gs []))
        (K3.or (x v).not (d₁.evalK3 x (evalDeMorganGatesK3 x gs []))) := by
    have hpre : (@DeMorganWire.gate n (k + 1)).valid ((gs ++ [g0]) ++ [g1]).length = true := by
      simp [DeMorganWire.valid, k]
    rw [DeMorganWire.evalK3_append _ ((gs ++ [g0]) ++ [g1]) [g2] hpre]
    change (evalDeMorganGatesK3 x ((gs ++ [g0]) ++ [g1]) []).getD (k + 1) .zero = _
    have hl0 : (gs ++ [g0]).length = k + 1 := by simp [k]
    rw [← hl0, evalDeMorganGatesK3_snoc_getD]; dsimp only [g1, DeMorganGate.evalK3]
    rw [DeMorganWire.evalK3_append _ gs [g0] hd0]
    have hv0 : (@DeMorganWire.gate n k).evalK3 x (evalDeMorganGatesK3 x (gs ++ [g0]) []) =
        K3.or (x v).not (d₁.evalK3 x (evalDeMorganGatesK3 x gs [])) := by
      change (evalDeMorganGatesK3 x (gs ++ [g0]) []).getD k .zero = _
      rw [show k = gs.length from rfl, evalDeMorganGatesK3_snoc_getD]; rfl
    rw [hv0]
  rw [hv1, hv2]; rfl

/-- Recursive `MUX_k` compiler eliminating uncertainty on every coordinate in `vs : List (Fin n)`
via cofactor substitution and `appendMux1` (`4`-gate `k3Mux1`). -/
def compileMuxOverList {n : Nat} (D : DeMorganCircuit n) : List (Fin n) → DeMorganCircuit n
  | [] => D
  | v :: vs =>
      let D₀ := compileMuxOverList (substVarDeMorgan D v false) vs
      let D₁ := compileMuxOverList (substVarDeMorgan D v true) vs
      let r1 := appendDeMorganCircuit D₀.gates D₁
      let r2 := DeMorganCircuit.appendMux1 r1.1 v D₀.output r1.2
      { gates := r2.1, output := r2.2 }

/-- Structural size, well-formedness, and one-step `k3Mux1` recurrence of `compileMuxOverList`. -/
theorem compileMuxOverList_step_spec {n : Nat} : ∀ (vs : List (Fin n)) (D : DeMorganCircuit n),
    (compileMuxOverList D vs).size = 2 ^ vs.length * D.size + 4 * (2 ^ vs.length - 1) ∧
    (D.WellFormed → (compileMuxOverList D vs).WellFormed) ∧
    (D.WellFormed → ∀ v vs', vs = v :: vs' → ∀ x : Fin n → K3,
      (compileMuxOverList D vs).evalK3 x =
        k3Mux1 (x v) ((compileMuxOverList (substVarDeMorgan D v false) vs').evalK3 x)
          ((compileMuxOverList (substVarDeMorgan D v true) vs').evalK3 x)) := by
  intro vs; induction vs with
  | nil => intro D; exact ⟨by simp [compileMuxOverList], id, fun _ _ _ h => by cases h⟩
  | cons v vs ih =>
      intro D
      have hs0 := substVarDeMorgan_spec D v false
      have hs1 := substVarDeMorgan_spec D v true
      obtain ⟨sz0, wf0, _⟩ := ih (substVarDeMorgan D v false)
      obtain ⟨sz1, wf1, _⟩ := ih (substVarDeMorgan D v true)
      let D₀ := compileMuxOverList (substVarDeMorgan D v false) vs
      let D₁ := compileMuxOverList (substVarDeMorgan D v true) vs
      obtain ⟨l1, ⟨e1, he1⟩, hw1, hev1⟩ := appendDeMorganCircuit_spec D₀.gates D₁
      have hpow : 1 ≤ 2 ^ vs.length := Nat.one_le_two_pow
      have hmul : 4 * (2 ^ (vs.length + 1) - 1) =
          4 * (2 ^ vs.length - 1) + 4 * (2 ^ vs.length - 1) + 4 := by
        rw [Nat.pow_succ]; omega
      have hsz : (compileMuxOverList D (v :: vs)).size =
          2 ^ (v :: vs).length * D.size + 4 * (2 ^ (v :: vs).length - 1) := by
        dsimp only [compileMuxOverList]
        let r1 := appendDeMorganCircuit D₀.gates D₁
        let r2 := DeMorganCircuit.appendMux1 r1.1 v D₀.output r1.2
        have hl2 : r2.1.length = r1.1.length + 4 := by simp [r2, DeMorganCircuit.appendMux1]
        change r2.1.length = _; rw [hl2, l1]
        change D₀.size + D₁.size + 4 = _
        dsimp only [D₀, D₁]
        rw [sz0, sz1, hs0.1, hs1.1, List.length_cons, hmul, Nat.pow_succ]; ring
      have hwf : D.WellFormed → (compileMuxOverList D (v :: vs)).WellFormed := fun hWF => by
        have hWF0 := wf0 (hs0.2.1 hWF); have hWF1 := wf1 (hs1.2.1 hWF)
        obtain ⟨h1out, h1g⟩ := hw1 hWF1 hWF0.2
        have hd0' : D₀.output.valid (appendDeMorganCircuit D₀.gates D₁).1.length = true :=
          DeMorganWire.valid_mono (l1 ▸ Nat.le_add_right _ _) hWF0.1
        obtain ⟨_, h2out, h2g, _⟩ := appendMux1_evalK3_spec _ v D₀.output _ hd0' h1out h1g
        exact ⟨h2out, h2g⟩
      have hstep : D.WellFormed → ∀ v' vs', v :: vs = v' :: vs' → ∀ x,
          (compileMuxOverList D (v :: vs)).evalK3 x =
            k3Mux1 (x v') ((compileMuxOverList (substVarDeMorgan D v' false) vs').evalK3 x)
              ((compileMuxOverList (substVarDeMorgan D v' true) vs').evalK3 x) := by
        intro hWF v' vs' heq x; injection heq with hv hvs; subst hv; subst hvs
        have hWF0 := wf0 (hs0.2.1 hWF); have hWF1 := wf1 (hs1.2.1 hWF)
        obtain ⟨h1out, h1g⟩ := hw1 hWF1 hWF0.2
        have hd0' : D₀.output.valid (appendDeMorganCircuit D₀.gates D₁).1.length = true :=
          DeMorganWire.valid_mono (l1 ▸ Nat.le_add_right _ _) hWF0.1
        obtain ⟨_, _, _, hk⟩ := appendMux1_evalK3_spec _ v D₀.output _ hd0' h1out h1g
        dsimp only [compileMuxOverList, DeMorganCircuit.evalK3]
        rw [hk x, hev1 x, he1, DeMorganWire.evalK3_append x D₀.gates e1 hWF0.1]; rfl
      exact ⟨hsz, hwf, hstep⟩

private theorem compileMuxOverList_indep_of_noLitVar {n : Nat} {v : Fin n} :
    ∀ (vs : List (Fin n)) (D : DeMorganCircuit n), D.WellFormed → noLitVarCircuit v D →
      ∀ (x : Fin n → K3) (s : K3),
        (compileMuxOverList D vs).evalK3 (Function.update x v s) =
          (compileMuxOverList D vs).evalK3 x
  | [], D, _, hNo, x, s => noLitVar_evalK3_update hNo x s
  | w :: vs, D, hWF, hNo, x, s => by
      have step := (compileMuxOverList_step_spec (w :: vs) D).2.2 hWF w vs rfl
      rw [step (Function.update x v s), step x]
      have hsF := substVarDeMorgan_spec D w false
      have hsT := substVarDeMorgan_spec D w true
      have keepNo : ∀ b, noLitVarCircuit v (substVarDeMorgan D w b) := fun b => by
        have hw : ∀ wire : DeMorganWire n, noLitVarWire v wire →
            noLitVarWire v (substVarWire w b wire) := fun wire hwire => by
          rcases wire with _ | ⟨u, _⟩ | _
          · trivial
          · dsimp only [substVarWire]; split_ifs
            · trivial
            · exact hwire
          · trivial
        have hg : ∀ gate : DeMorganGate n, noLitVarGate v gate →
            noLitVarGate v (substVarGate w b gate) := fun gate hgate => by
          cases gate <;> exact ⟨hw _ hgate.1, hw _ hgate.2⟩
        refine ⟨hw _ hNo.1, fun g hg' => ?_⟩
        obtain ⟨g₀, hg0, rfl⟩ := List.mem_map.mp hg'
        exact hg g₀ (hNo.2 g₀ hg0)
      have ih0 := compileMuxOverList_indep_of_noLitVar vs (substVarDeMorgan D w false)
        (hsF.2.1 hWF) (keepNo false) x s
      have ih1 := compileMuxOverList_indep_of_noLitVar vs (substVarDeMorgan D w true)
        (hsT.2.1 hWF) (keepNo true) x s
      rw [ih0, ih1]
      by_cases hwv : w = v
      · subst hwv
        rw [noLitVar_substVar_eq hNo false, noLitVar_substVar_eq hNo true]
        have hm_same : ∀ u d : K3, k3Mux1 u d d = d := fun u d => by cases u <;> cases d <;> rfl
        rw [hm_same, hm_same]
      · simp [Function.update, hwv]

/-- **Core Covering Theorem (`compileMuxOverList_evalK3_of_covered`):**
Whenever every uncertain coordinate `i` (`x i = .unk`) appears in `vs` (even if `vs` contains
duplicates or definite coordinates), `(compileMuxOverList D vs).evalK3 x = hazardExt D.eval x`. -/
theorem compileMuxOverList_evalK3_of_covered {n : Nat} :
    ∀ (vs : List (Fin n)) (D : DeMorganCircuit n), D.WellFormed →
      ∀ x : Fin n → K3, (∀ i : Fin n, i ∉ vs → x i ≠ .unk) →
        (compileMuxOverList D vs).evalK3 x = hazardExt D.eval x
  | [], D, _, x, hno => by
      have hdef : ∀ i : Fin n, ∃ b : Bool, x i = K3.ofBool b := fun i => by
        have hne := hno i (by simp)
        cases hx : x i with
        | zero => exact ⟨false, rfl⟩
        | unk => exact False.elim (hne hx)
        | one => exact ⟨true, rfl⟩
      let a : Assignment n := fun i => Classical.choose (hdef i)
      have hx : x = fun i => K3.ofBool (a i) := funext fun i => Classical.choose_spec (hdef i)
      rw [hx]
      have hsp := (deMorganCircuit_toInterpCircuit_spec D).2.2
      rw [compileMuxOverList, ← hsp.2, interpCircuitEvalK3_ofBool, hsp.1, hazardExt_ofBool]
  | v :: vs, D, hWF, x, hcov => by
      have hstep := (compileMuxOverList_step_spec (v :: vs) D).2.2 hWF v vs rfl x
      have hsF := substVarDeMorgan_spec D v false
      have hsT := substVarDeMorgan_spec D v true
      let D₀ := substVarDeMorgan D v false
      let D₁ := substVarDeMorgan D v true
      let xF := Function.update x v .zero
      let xT := Function.update x v .one
      have hcovF : ∀ i : Fin n, i ∉ vs → xF i ≠ .unk := fun i hi => by
        by_cases hiv : i = v
        · subst hiv; simp [xF]
        · simp only [xF, Function.update, hiv]
          exact hcov i (fun hm => (List.mem_cons.mp hm).elim hiv hi)
      have hcovT : ∀ i : Fin n, i ∉ vs → xT i ≠ .unk := fun i hi => by
        by_cases hiv : i = v
        · subst hiv; simp [xT]
        · simp only [xT, Function.update, hiv]
          exact hcov i (fun hm => (List.mem_cons.mp hm).elim hiv hi)
      have h0 : (compileMuxOverList D₀ vs).evalK3 x = hazardExt D₀.eval xF := by
        rw [← compileMuxOverList_indep_of_noLitVar vs D₀ (hsF.2.1 hWF) hsF.2.2.1 x .zero]
        exact compileMuxOverList_evalK3_of_covered vs D₀ (hsF.2.1 hWF) xF hcovF
      have h1 : (compileMuxOverList D₁ vs).evalK3 x = hazardExt D₁.eval xT := by
        rw [← compileMuxOverList_indep_of_noLitVar vs D₁ (hsT.2.1 hWF) hsT.2.2.1 x .one]
        exact compileMuxOverList_evalK3_of_covered vs D₁ (hsT.2.1 hWF) xT hcovT
      rw [hstep, h0, h1]
      have hsubEval : ∀ (b : Bool) (a : Assignment n),
          (substVarDeMorgan D v b).eval a = D.eval (Function.update a v b) := fun b a => by
        apply K3.ofBool_injective
        have hsp1 := (deMorganCircuit_toInterpCircuit_spec (substVarDeMorgan D v b)).2.2
        have hsp2 := (deMorganCircuit_toInterpCircuit_spec D).2.2
        rw [← hsp1.1, ← interpCircuitEvalK3_ofBool, hsp1.2, (substVarDeMorgan_spec D v b).2.2.2]
        rw [← hsp2.1, ← interpCircuitEvalK3_ofBool, hsp2.2]
        congr 1; funext i; by_cases hiv : i = v <;> simp [Function.update, hiv]
      have hm1 : ∀ (u d0 d1 : K3), k3Mux1 u d0 d1 = .one ↔
          (u.resolves false = true → d0 = .one) ∧ (u.resolves true = true → d1 = .one) :=
        fun u d0 d1 => by cases u <;> cases d0 <;> cases d1 <;> decide
      have hm0 : ∀ (u d0 d1 : K3), k3Mux1 u d0 d1 = .zero ↔
          (u.resolves false = true → d0 = .zero) ∧ (u.resolves true = true → d1 = .zero) :=
        fun u d0 d1 => by cases u <;> cases d0 <;> cases d1 <;> decide
      have k3eq : ∀ u w : K3, (u = .one ↔ w = .one) → (u = .zero ↔ w = .zero) → u = w := fun u w => by
        cases u <;> cases w <;> simp
      have hlift : ∀ (b : Bool) (a : Assignment n),
          (x v).resolves b = true → ResolvesVec (if b then xT else xF) a →
          ResolvesVec x (Function.update a v b) ∧ (if b then D₁ else D₀).eval a = D.eval (Function.update a v b) := by
        intro b a hxv ha
        refine ⟨fun i => ?_, by cases b <;> exact hsubEval _ a⟩
        by_cases hiv : i = v
        · subst hiv; simp [Function.update, hxv]
        · have hi := ha i
          cases b <;> simpa [xF, xT, Function.update, hiv] using hi
      have hdrop : ∀ (a : Assignment n), ResolvesVec x a →
          ResolvesVec (if a v then xT else xF) a ∧
          (if a v then D₁ else D₀).eval a = D.eval a ∧
          (x v).resolves (a v) = true := by
        intro a ha
        have hfix : Function.update a v (a v) = a := funext fun i => by
          by_cases hiv : i = v <;> simp [Function.update, hiv]
        refine ⟨fun i => ?_, ?_, ha v⟩
        · by_cases hiv : i = v
          · subst hiv; cases a i <;> simp [xF, xT, K3.resolves]
          · cases a v <;> simpa [xF, xT, Function.update, hiv] using ha i
        · cases hav : a v
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hsubEval false a, ← hav, hfix]
          · simp only [↓reduceIte]; rw [hsubEval true a, ← hav, hfix]
      refine k3eq _ _ ?_ ?_
      · rw [hm1, hazardExt_eq_one_iff, hazardExt_eq_one_iff, hazardExt_eq_one_iff]
        refine ⟨fun ⟨hF, hT⟩ a ha => ?_, fun hall => ⟨fun hxv a ha => ?_, fun hxv a ha => ?_⟩⟩
        · obtain ⟨ha', hev', hxv⟩ := hdrop a ha
          rw [← hev']
          cases hav : a v
          · exact hF (hav ▸ hxv) a (by simpa [hav] using ha')
          · exact hT (hav ▸ hxv) a (by simpa [hav] using ha')
        · obtain ⟨ha', hev'⟩ := hlift false a hxv ha
          simp only [Bool.false_eq_true, ↓reduceIte] at hev'; rw [hev']; exact hall _ ha'
        · obtain ⟨ha', hev'⟩ := hlift true a hxv ha
          simp only [↓reduceIte] at hev'; rw [hev']; exact hall _ ha'
      · rw [hm0, hazardExt_eq_zero_iff, hazardExt_eq_zero_iff, hazardExt_eq_zero_iff]
        refine ⟨fun ⟨hF, hT⟩ a ha => ?_, fun hall => ⟨fun hxv a ha => ?_, fun hxv a ha => ?_⟩⟩
        · obtain ⟨ha', hev', hxv⟩ := hdrop a ha
          rw [← hev']
          cases hav : a v
          · exact hF (hav ▸ hxv) a (by simpa [hav] using ha')
          · exact hT (hav ▸ hxv) a (by simpa [hav] using ha')
        · obtain ⟨ha', hev'⟩ := hlift false a hxv ha
          simp only [Bool.false_eq_true, ↓reduceIte] at hev'; rw [hev']; exact hall _ ha'
        · obtain ⟨ha', hev'⟩ := hlift true a hxv ha
          simp only [↓reduceIte] at hev'; rw [hev']; exact hall _ ha'

/-- Compile an arbitrary `InterpCircuit (k + m)` with `k` designated uncertain control bits
`0..k-1` and `m` definite data bits `k..k+m-1` into a `DeMorganCircuit (k + m)` of size
`2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1)` (`compileKnownPosMuxK`). -/
def compileKnownPosMuxK {k m : Nat} (C : InterpCircuit (k + m)) : DeMorganCircuit (k + m) :=
  compileMuxOverList (interpCircuitToDualDeMorgan C)
    ((List.finRange k).map fun j => ⟨j.val, by omega⟩)

/-- **Known-Position `MUX_k` Compiler Theorem (`compileKnownPosMuxK_spec`):**
For any well-formed `C : InterpCircuit (k + m)`, `compileKnownPosMuxK C` is well-formed,
has size `2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1)`, agrees on all Boolean inputs, and computes
`hazardExt C.eval x` on every ternary input whose last `m` coordinates are definite (*IKLLMS '19*). -/
theorem compileKnownPosMuxK_spec {k m : Nat} (C : InterpCircuit (k + m)) (hWF : C.WellFormed) :
    (compileKnownPosMuxK C).WellFormed ∧
    (compileKnownPosMuxK C).size = 2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1) ∧
    (∀ a : Assignment (k + m), (compileKnownPosMuxK C).eval a = C.eval a) ∧
    (∀ x : Fin (k + m) → K3, (∀ j : Fin m, x ⟨k + j.val, by omega⟩ ≠ .unk) →
      (compileKnownPosMuxK C).evalK3 x = hazardExt C.eval x) := by
  have hs := interpCircuitToDualDeMorgan_spec C
  let D := interpCircuitToDualDeMorgan C
  have hDwf : D.WellFormed := hs.1 hWF
  let vs : List (Fin (k + m)) := (List.finRange k).map fun j => ⟨j.val, by omega⟩
  have hlen : vs.length = k := by simp [vs]
  obtain ⟨hsz, hwf, _⟩ := compileMuxOverList_step_spec vs D
  have hK3 : ∀ x : Fin (k + m) → K3, (∀ j : Fin m, x ⟨k + j.val, by omega⟩ ≠ .unk) →
      (compileKnownPosMuxK C).evalK3 x = hazardExt C.eval x := by
    intro x hdef
    have hcov : ∀ i : Fin (k + m), i ∉ vs → x i ≠ .unk := fun i hi => by
      by_cases hlt : i.val < k
      · exact False.elim (hi (List.mem_map.mpr ⟨⟨i.val, hlt⟩, List.mem_finRange _, Fin.ext rfl⟩))
      · have hge : k ≤ i.val := Nat.le_of_not_lt hlt
        have heq : (⟨k + (i.val - k), by have := i.isLt; omega⟩ : Fin (k + m)) = i :=
          Fin.ext (Nat.add_sub_cancel' hge)
        simpa [heq] using hdef ⟨i.val - k, by omega⟩
    rw [compileKnownPosMuxK, compileMuxOverList_evalK3_of_covered vs D hDwf x hcov]
    congr 1; funext a; rw [hs.2.2.1 hWF a]
  refine ⟨hwf hDwf, by dsimp [compileKnownPosMuxK]; rw [hsz, hlen, hs.2.1], fun a => ?_, hK3⟩
  apply K3.ofBool_injective
  have hsp := (deMorganCircuit_toInterpCircuit_spec (compileKnownPosMuxK C)).2.2
  rw [← hsp.1, ← interpCircuitEvalK3_ofBool, hsp.2]
  rw [hK3 (fun i => K3.ofBool (a i)) (fun _ => by cases a _ <;> decide), hazardExt_ofBool]

/-- `MAJ_3`-basis version of the known-position `MUX_k` compiler (`compileKnownPosMaj3`),
converting `compileKnownPosMuxK C` into `Maj3Circuit (k + m)` of identical gate count
`2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1)`. -/
def compileKnownPosMaj3 {k m : Nat} (C : InterpCircuit (k + m)) : Maj3Circuit (k + m) :=
  deMorganToMaj3Circuit (compileKnownPosMuxK C)

/-- Exact specification of `compileKnownPosMaj3` in the `MAJ_3` basis. -/
theorem compileKnownPosMaj3_spec {k m : Nat} (C : InterpCircuit (k + m)) (hWF : C.WellFormed) :
    (compileKnownPosMaj3 C).WellFormed ∧
    (compileKnownPosMaj3 C).size = 2 ^ k * (2 * C.size) + 4 * (2 ^ k - 1) ∧
    (∀ a : Assignment (k + m), (compileKnownPosMaj3 C).eval a = C.eval a) ∧
    (∀ x : Fin (k + m) → K3, (∀ j : Fin m, x ⟨k + j.val, by omega⟩ ≠ .unk) →
      (compileKnownPosMaj3 C).evalK3 x = hazardExt C.eval x) := by
  obtain ⟨hwf, hsz, hev, hk3⟩ := compileKnownPosMuxK_spec C hWF
  have hm := deMorganToMaj3Circuit_spec (compileKnownPosMuxK C)
  exact ⟨hm.1 hwf, hm.2.1.trans hsz, fun a => (hm.2.2.2 a).trans (hev a),
    fun x hx => (hm.2.2.1 x).trans (hk3 x hx)⟩

/-! ## Section 3: Arbitrary-Position `k`-Bit Hazard-Free Compiler (`IKLLMS '19`) -/

private def combineDeMorganAux {n : Nat} (isAnd : Bool) (gs : List (DeMorganGate n))
    (accW : DeMorganWire n) : List (DeMorganCircuit n) → List (DeMorganGate n) × DeMorganWire n
  | [] => (gs, accW)
  | D :: Ds =>
      let r := appendDeMorganCircuit gs D
      let g := if isAnd then DeMorganGate.and accW r.2 else DeMorganGate.or accW r.2
      combineDeMorganAux isAnd (r.1 ++ [g]) (.gate r.1.length) Ds

/-- Combine a list of `DeMorganCircuit n` via conjunction (`isAnd = true`) or disjunction
(`isAnd = false`), adding at most `Cs.length` binary gates. -/
def combineDeMorganOp {n : Nat} (isAnd : Bool) : List (DeMorganCircuit n) → DeMorganCircuit n
  | [] => { gates := [], output := .const isAnd }
  | D :: Ds =>
      let res := combineDeMorganAux isAnd D.gates D.output Ds
      { gates := res.1, output := res.2 }

private theorem combineDeMorganAux_spec {n : Nat} (isAnd : Bool) :
    ∀ (Ds : List (DeMorganCircuit n)) (gs : List (DeMorganGate n)) (accW : DeMorganWire n),
      (∀ i (hi : i < gs.length), gs[i].valid i = true) →
      accW.valid gs.length = true →
      (∀ D ∈ Ds, D.WellFormed) →
      let res := combineDeMorganAux isAnd gs accW Ds
      res.1.length = gs.length + (Ds.map DeMorganCircuit.size).sum + Ds.length ∧
      res.2.valid res.1.length = true ∧
      (∀ i (hi : i < res.1.length), res.1[i].valid i = true) ∧
      ∀ x : Fin n → K3, res.2.evalK3 x (evalDeMorganGatesK3 x res.1 []) =
        Ds.foldl (fun acc D => if isAnd then K3.and acc (D.evalK3 x) else K3.or acc (D.evalK3 x))
          (accW.evalK3 x (evalDeMorganGatesK3 x gs [])) := by
  intro Ds; induction Ds with
  | nil => intro gs accW hgs hacc _ ; exact ⟨by simp [combineDeMorganAux], hacc, hgs, fun _ => rfl⟩
  | cons D Ds ih =>
      intro gs accW hgs hacc hDs
      have hD : D.WellFormed := hDs D List.mem_cons_self
      obtain ⟨hl1, ⟨e1, he1⟩, hw1, hr1k⟩ := appendDeMorganCircuit_spec gs D
      obtain ⟨hr1out, hr1g⟩ := hw1 hD hgs
      let r := appendDeMorganCircuit gs D
      let g : DeMorganGate n := if isAnd then .and accW r.2 else .or accW r.2
      have hacc' : accW.valid r.1.length = true := DeMorganWire.valid_mono (by rw [hl1]; omega) hacc
      let rg := r.1 ++ [g]
      have hgValid : ∀ i (hi : i < rg.length), rg[i].valid i = true := fun i hi => by
        have hi' : i < r.1.length + 1 := by simpa [rg] using hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
        · simp only [rg, List.getElem_append_left hlt]; exact hr1g i hlt
        · subst heq; simp only [rg, List.getElem_append_right (le_refl _)]
          cases isAnd <;> simp [g, r, DeMorganGate.valid, hacc', hr1out]
      have hwValid : (@DeMorganWire.gate n r.1.length).valid (r.1 ++ [g]).length = true := by
        simp [DeMorganWire.valid]
      obtain ⟨hl2, hw2, hwf2, hev2⟩ := ih (r.1 ++ [g]) (.gate r.1.length) hgValid hwValid
        (fun D' hD' => hDs D' (List.mem_cons_of_mem _ hD'))
      refine ⟨?_, hw2, hwf2, fun x => ?_⟩
      · dsimp only [combineDeMorganAux]; rw [hl2, List.length_append, List.length_singleton, hl1]
        simp [List.map_cons, List.sum_cons, List.length_cons]; omega
      · dsimp only [combineDeMorganAux, List.foldl_cons]; rw [hev2 x]
        have hstep : (@DeMorganWire.gate n r.1.length).evalK3 x
            (evalDeMorganGatesK3 x (r.1 ++ [g]) []) =
            if isAnd then K3.and (accW.evalK3 x (evalDeMorganGatesK3 x gs [])) (D.evalK3 x)
            else K3.or (accW.evalK3 x (evalDeMorganGatesK3 x gs [])) (D.evalK3 x) := by
          change (evalDeMorganGatesK3 x (r.1 ++ [g]) []).getD r.1.length .zero = _
          rw [evalDeMorganGatesK3_snoc_getD]
          have hacc_app : accW.evalK3 x (evalDeMorganGatesK3 x r.1 []) =
              accW.evalK3 x (evalDeMorganGatesK3 x gs []) := by
            rw [he1, DeMorganWire.evalK3_append x gs e1 hacc]
          cases isAnd <;> simp [g, r, DeMorganGate.evalK3, hacc_app, hr1k x]
        rw [hstep]

/-- Exact specification of `combineDeMorganOp isAnd Cs`. -/
theorem combineDeMorganOp_spec {n : Nat} (isAnd : Bool) (Cs : List (DeMorganCircuit n))
    (hCs : ∀ D ∈ Cs, D.WellFormed) :
    (combineDeMorganOp isAnd Cs).WellFormed ∧
    (combineDeMorganOp isAnd Cs).size ≤ (Cs.map DeMorganCircuit.size).sum + Cs.length ∧
    ∀ x : Fin n → K3, (combineDeMorganOp isAnd Cs).evalK3 x =
      Cs.foldl (fun acc D => if isAnd then K3.and acc (D.evalK3 x) else K3.or acc (D.evalK3 x))
        (K3.ofBool isAnd) := by
  cases Cs with
  | nil => exact ⟨⟨rfl, fun _ h => by cases h⟩, le_refl 0, fun _ => rfl⟩
  | cons D Ds =>
      have hD : D.WellFormed := hCs D List.mem_cons_self
      obtain ⟨hl, hw, hwf, hev⟩ := combineDeMorganAux_spec isAnd Ds D.gates D.output hD.2 hD.1
        (fun D' hD' => hCs D' (List.mem_cons_of_mem _ hD'))
      refine ⟨⟨hw, hwf⟩, ?_, fun x => ?_⟩
      · dsimp only [combineDeMorganOp, DeMorganCircuit.size]
        rw [hl]; simp [DeMorganCircuit.size, Nat.add_assoc]
      · change (combineDeMorganAux isAnd D.gates D.output Ds).2.evalK3 x
            (evalDeMorganGatesK3 x (combineDeMorganAux isAnd D.gates D.output Ds).1 []) = _
        rw [hev x, List.foldl_cons]
        have heqD : D.output.evalK3 x (evalDeMorganGatesK3 x D.gates []) = D.evalK3 x := rfl
        have heq1 : (if isAnd then K3.and (K3.ofBool isAnd) (D.evalK3 x)
            else K3.or (K3.ofBool isAnd) (D.evalK3 x)) = D.evalK3 x := by
          cases isAnd <;> cases D.evalK3 x <;> rfl
        rw [heqD, heq1]

/-- Enumerate all length-`k` lists of variable indices from `Fin n`. -/
def allFinLists (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap fun v => (allFinLists n k).map (v :: ·)

/-- Properties of `allFinLists n k`: length `n ^ k`, uniform element length `k`, non-emptiness
for `0 < n`, and universal covering for any `S` with `S.length ≤ k`. -/
theorem allFinLists_spec (n : Nat) : ∀ k : Nat,
    (allFinLists n k).length = n ^ k ∧
    (∀ L ∈ allFinLists n k, L.length = k) ∧
    (0 < n → allFinLists n k ≠ []) ∧
    (0 < n → ∀ S : List (Fin n), S.length ≤ k → ∃ L ∈ allFinLists n k, ∀ v ∈ S, v ∈ L) := by
  intro k; induction k with
  | zero =>
      refine ⟨by simp [allFinLists], fun L hL => by simp [allFinLists] at hL; rw [hL]; rfl,
        fun _ => by simp [allFinLists], fun _ S hS =>
          ⟨[], by simp [allFinLists], fun v hv => by
            cases S with
            | nil => cases hv
            | cons _ _ => simp at hS⟩⟩
  | succ k ih =>
      obtain ⟨hlen, hlenEl, hne, hcov⟩ := ih
      have hl : (allFinLists n (k + 1)).length = n ^ (k + 1) := by
        have hfl : ∀ (xs : List (Fin n)) (ys : List (List (Fin n))),
            (xs.flatMap fun v => ys.map (v :: ·)).length = xs.length * ys.length := fun xs ys => by
          induction xs with
          | nil => simp
          | cons _ _ ihx => simp [List.flatMap_cons, ihx, Nat.succ_mul]; omega
        dsimp only [allFinLists]; rw [hfl, List.length_finRange, hlen, Nat.pow_succ, Nat.mul_comm]
      have hel : ∀ L ∈ allFinLists n (k + 1), L.length = k + 1 := fun L hL => by
        obtain ⟨v, _, hLm⟩ := List.mem_flatMap.mp hL
        obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hLm
        simp [hlenEl L' hL']
      have hne' : 0 < n → allFinLists n (k + 1) ≠ [] := fun hn h => by
        have h0 := congrArg List.length h
        rw [hl, List.length_nil] at h0
        have := Nat.one_le_pow (k + 1) n hn; omega
      have hcov' : 0 < n → ∀ S : List (Fin n), S.length ≤ k + 1 →
          ∃ L ∈ allFinLists n (k + 1), ∀ v ∈ S, v ∈ L := fun hn S hS => by
        cases S with
        | nil =>
            obtain ⟨L₀, hL₀, _⟩ := hcov hn [] (Nat.zero_le _)
            exact ⟨⟨0, hn⟩ :: L₀, List.mem_flatMap.mpr ⟨⟨0, hn⟩, List.mem_finRange _,
              List.mem_map.mpr ⟨L₀, hL₀, rfl⟩⟩, fun _ h => by cases h⟩
        | cons v S' =>
            obtain ⟨L₀, hL₀, hS'⟩ := hcov hn S' (by simp at hS; omega)
            exact ⟨v :: L₀, List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
              List.mem_map.mpr ⟨L₀, hL₀, rfl⟩⟩, fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hS' u hu')⟩
      exact ⟨hl, hel, hne', hcov'⟩

/-- **IKLLMS '19 `k`-Bit Hazard-Free Compiler (`compileKBitHazardFree k C`):**
Given uncertainty budget `k` and circuit `C : DeMorganCircuit n`, returns
`⋁_{I ∈ [n]^k} ⋀_{J ∈ [n]^k} compileMuxOverList C (I ++ J)` (or `C` when `k = 0 ∨ n = 0`),
eliminating all hazards up to `k` uncertain bits simultaneously. -/
def compileKBitHazardFree {n : Nat} (k : Nat) (C : DeMorganCircuit n) : DeMorganCircuit n :=
  if k = 0 ∨ n = 0 then C
  else
    let tuples := allFinLists n k
    combineDeMorganOp false (tuples.map fun I =>
      combineDeMorganOp true (tuples.map fun J => compileMuxOverList C (I ++ J)))

/-- **Main Theorem (`compileKBitHazardFree_spec`):**
For every well-formed `C : DeMorganCircuit n` and uncertainty budget `k : Nat`,
`compileKBitHazardFree k C` is well-formed, computes the exact Boolean function `C.eval`, has
zero hazards on all ternary inputs with `unkCount x ≤ k` (`evalK3 x = hazardExt C.eval x`), and
satisfies the bounded blowup
`size ≤ n ^ (2 * k) * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ (2 * k) + n ^ k` (for `0 < k, 0 < n`). -/
theorem compileKBitHazardFree_spec {n : Nat} (k : Nat) (C : DeMorganCircuit n) (hWF : C.WellFormed) :
    (compileKBitHazardFree k C).WellFormed ∧
    (∀ a : Assignment n, (compileKBitHazardFree k C).eval a = C.eval a) ∧
    (∀ x : Fin n → K3, unkCount x ≤ k → (compileKBitHazardFree k C).evalK3 x = hazardExt C.eval x) ∧
    (compileKBitHazardFree k C).size ≤
      if k = 0 ∨ n = 0 then C.size
      else n ^ (2 * k) * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ (2 * k) + n ^ k := by
  by_cases hkn : k = 0 ∨ n = 0
  · refine ⟨by simp [compileKBitHazardFree, hkn, hWF],
      fun a => by simp [compileKBitHazardFree, hkn], fun x hx => ?_,
      by simp [compileKBitHazardFree, hkn]⟩
    have hno : ∀ i : Fin n, x i ≠ .unk := fun i hxu => by
      rcases hkn with rfl | rfl
      · have hm : i ∈ (List.finRange n).filter (fun j => decide (x j = .unk)) :=
          List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hxu⟩
        have hpos : 0 < unkCount x := List.length_pos_iff.mpr (List.ne_nil_of_mem hm)
        omega
      · exact Fin.elim0 i
    have := compileMuxOverList_evalK3_of_covered [] C hWF x (fun i _ => hno i)
    simpa [compileKBitHazardFree, hkn, compileMuxOverList] using this
  · push Not at hkn; obtain ⟨hk0, hn0⟩ := hkn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨htlen, htel, _, htcov⟩ := allFinLists_spec n k
    let tuples := allFinLists n k
    let inner : List (Fin n) → DeMorganCircuit n := fun I =>
      combineDeMorganOp true (tuples.map fun J => compileMuxOverList C (I ++ J))
    have hmuxWF : ∀ I J : List (Fin n), (compileMuxOverList C (I ++ J)).WellFormed :=
      fun I J => (compileMuxOverList_step_spec (I ++ J) C).2.1 hWF
    have hmuxSz : ∀ I ∈ tuples, ∀ J ∈ tuples,
        (compileMuxOverList C (I ++ J)).size ≤ 4 ^ k * C.size + 4 * 4 ^ k := fun I hI J hJ => by
      rw [(compileMuxOverList_step_spec (I ++ J) C).1, List.length_append, htel I hI, htel J hJ,
        show k + k = 2 * k by omega, Nat.pow_mul, show (2 : Nat) ^ 2 = 4 by decide]
      omega
    have hinnerWF : ∀ I, (inner I).WellFormed := fun I =>
      (combineDeMorganOp_spec true _ fun D hD => by
        obtain ⟨J, _, rfl⟩ := List.mem_map.mp hD; exact hmuxWF I J).1
    have houterSpec := combineDeMorganOp_spec false (tuples.map inner) fun D hD => by
      obtain ⟨I, _, rfl⟩ := List.mem_map.mp hD; exact hinnerWF I
    have heqCompile : compileKBitHazardFree k C = combineDeMorganOp false (tuples.map inner) := by
      simp [compileKBitHazardFree, hk0, hn0, inner, tuples]
    have hk3_spec : ∀ x : Fin n → K3, unkCount x ≤ k →
        (compileKBitHazardFree k C).evalK3 x = hazardExt C.eval x := by
      intro x hx
      let U := (List.finRange n).filter fun i => decide (x i = .unk)
      have hUlen : U.length ≤ k := hx
      obtain ⟨L₀, hL₀, hL₀cov⟩ := htcov hnpos U hUlen
      have hcovL₀ : ∀ v : Fin n, x v = .unk → v ∈ L₀ := fun v hv =>
        hL₀cov v (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hv⟩)
      have hevInner : ∀ (y : Fin n → K3) (I : List (Fin n)), (inner I).evalK3 y =
          (tuples.map fun J => (compileMuxOverList C (I ++ J)).evalK3 y).foldl K3.and .one :=
        fun y I => by
          have hi := (combineDeMorganOp_spec true (tuples.map fun J => compileMuxOverList C (I ++ J))
            fun D hD => by obtain ⟨J, _, rfl⟩ := List.mem_map.mp hD; exact hmuxWF I J).2.2 y
          dsimp only [inner]; rw [hi, List.foldl_map]; rw [List.foldl_map]; rfl
      have hevOuter : ∀ y : Fin n → K3, (compileKBitHazardFree k C).evalK3 y =
          (tuples.map fun I => (inner I).evalK3 y).foldl K3.or .zero := fun y => by
        rw [heqCompile, houterSpec.2.2 y, List.foldl_map, List.foldl_map]; rfl
      have hfoldAnd_one : ∀ (ls : List K3), (∀ v ∈ ls, v = .one) → ls.foldl K3.and .one = .one := by
        intro ls hls; induction ls with
        | nil => rfl
        | cons v vs ih =>
            have hv := hls v List.mem_cons_self
            rw [List.foldl_cons, hv]; exact ih fun u hu => hls u (List.mem_cons_of_mem _ hu)
      have hAnd0Tail : ∀ ws : List K3, ws.foldl K3.and .zero = .zero := fun ws => by
        induction ws with
        | nil => rfl
        | cons w ws ihw =>
            rw [List.foldl_cons, show K3.and .zero w = .zero from by cases w <;> rfl]; exact ihw
      have hOr1Tail : ∀ ws : List K3, ws.foldl K3.or .one = .one := fun ws => by
        induction ws with
        | nil => rfl
        | cons w ws ihw =>
            rw [List.foldl_cons, show K3.or .one w = .one from by cases w <;> rfl]; exact ihw
      have hfoldAnd_zero : ∀ (ls : List K3) (acc : K3), (∃ v ∈ ls, v = .zero) →
          ls.foldl K3.and acc = .zero := by
        intro ls; induction ls with
        | nil => intro _ ⟨_, hm, _⟩; cases hm
        | cons v vs ih =>
            rintro acc ⟨w, hw, hwe⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · simp only [List.foldl_cons, hwe, show K3.and acc .zero = .zero from by cases acc <;> rfl]
              exact hAnd0Tail vs
            · rw [List.foldl_cons]; exact ih _ ⟨w, hw', hwe⟩
      have hfoldOr_one : ∀ (ls : List K3) (acc : K3), (∃ v ∈ ls, v = .one) →
          ls.foldl K3.or acc = .one := by
        intro ls; induction ls with
        | nil => intro _ ⟨_, hm, _⟩; cases hm
        | cons v vs ih =>
            rintro acc ⟨w, hw, hwe⟩
            rcases List.mem_cons.mp hw with rfl | hw'
            · simp only [List.foldl_cons, hwe, show K3.or acc .one = .one from by cases acc <;> rfl]
              exact hOr1Tail vs
            · rw [List.foldl_cons]; exact ih _ ⟨w, hw', hwe⟩
      have hfoldOr_zero : ∀ (ls : List K3), (∀ v ∈ ls, v = .zero) → ls.foldl K3.or .zero = .zero := by
        intro ls hls; induction ls with
        | nil => rfl
        | cons v vs ih =>
            have hv := hls v List.mem_cons_self; rw [List.foldl_cons, hv]
            exact ih fun u hu => hls u (List.mem_cons_of_mem _ hu)
      cases hh : hazardExt C.eval x with
      | one =>
          rw [hevOuter x]; apply hfoldOr_one
          refine ⟨(inner L₀).evalK3 x, List.mem_map.mpr ⟨L₀, hL₀, rfl⟩, ?_⟩
          rw [hevInner x]; apply hfoldAnd_one
          intro u hu; obtain ⟨J, _, rfl⟩ := List.mem_map.mp hu
          rw [compileMuxOverList_evalK3_of_covered (L₀ ++ J) C hWF x (fun v hv hxu =>
            hv (List.mem_append_left J (hcovL₀ v hxu))), hh]
      | zero =>
          rw [hevOuter x]; apply hfoldOr_zero
          intro u hu; obtain ⟨I, _, rfl⟩ := List.mem_map.mp hu
          rw [hevInner x]; apply hfoldAnd_zero
          refine ⟨(compileMuxOverList C (I ++ L₀)).evalK3 x, List.mem_map.mpr ⟨L₀, hL₀, rfl⟩, ?_⟩
          rw [compileMuxOverList_evalK3_of_covered (I ++ L₀) C hWF x (fun v hv hxu =>
            hv (List.mem_append_right I (hcovL₀ v hxu))), hh]
      | unk =>
          have hbe : ∀ a : Assignment n, (compileKBitHazardFree k C).eval a = C.eval a := fun a => by
            apply K3.ofBool_injective
            have hsp := (deMorganCircuit_toInterpCircuit_spec (compileKBitHazardFree k C)).2.2
            rw [← hsp.1, ← interpCircuitEvalK3_ofBool, hsp.2]
            -- Evaluate directly via non-empty `tuples` fold since every leaf evaluates to `K3.ofBool (C.eval a)`.
            let xA : Fin n → K3 := fun i => K3.ofBool (a i)
            have hleafA : ∀ L : List (Fin n), (compileMuxOverList C L).evalK3 xA = K3.ofBool (C.eval a) :=
              fun L => by
                rw [compileMuxOverList_evalK3_of_covered L C hWF xA
                  (fun i _ => by cases ha : a i <;> simp [xA, ha, K3.ofBool]), hazardExt_ofBool]
            have hneT : tuples ≠ [] := (allFinLists_spec n k).2.2.1 hnpos
            cases hca : C.eval a
            · have hin0 : ∀ I : List (Fin n), (inner I).evalK3 xA = .zero := fun I => by
                rw [hevInner xA]; apply hfoldAnd_zero
                obtain ⟨J₀, hJ₀⟩ := List.exists_mem_of_ne_nil tuples hneT
                exact ⟨(compileMuxOverList C (I ++ J₀)).evalK3 xA, List.mem_map.mpr ⟨J₀, hJ₀, rfl⟩,
                  by rw [hleafA, hca]; rfl⟩
              rw [hevOuter xA]; exact hfoldOr_zero _ fun u hu => by
                obtain ⟨I, _, rfl⟩ := List.mem_map.mp hu; exact hin0 I
            · have hin1 : ∀ I : List (Fin n), (inner I).evalK3 xA = .one := fun I => by
                rw [hevInner xA]; apply hfoldAnd_one
                intro u hu; obtain ⟨J, _, rfl⟩ := List.mem_map.mp hu
                rw [hleafA, hca]; rfl
              rw [hevOuter xA]; apply hfoldOr_one
              obtain ⟨I₀, hI₀⟩ := List.exists_mem_of_ne_nil tuples hneT
              exact ⟨(inner I₀).evalK3 xA, List.mem_map.mpr ⟨I₀, hI₀, rfl⟩, hin1 I₀⟩
          have hsp := (deMorganCircuit_toInterpCircuit_spec (compileKBitHazardFree k C)).2.2
          have hs := interpCircuitEvalK3_sound (compileKBitHazardFree k C).toInterpCircuit x
          have hfn : (compileKBitHazardFree k C).toInterpCircuit.eval = C.eval :=
            funext fun a => (hsp.1 a).trans (hbe a)
          rw [hsp.2, hfn, hh] at hs
          rcases hs with h | h <;> exact h
    have hbool : ∀ a : Assignment n, (compileKBitHazardFree k C).eval a = C.eval a := fun a => by
      apply K3.ofBool_injective
      have hsp := (deMorganCircuit_toInterpCircuit_spec (compileKBitHazardFree k C)).2.2
      rw [← hsp.1, ← interpCircuitEvalK3_ofBool, hsp.2]
      have hz : unkCount (fun i => K3.ofBool (a i)) ≤ k := by
        have : (List.finRange n).filter (fun i => decide (K3.ofBool (a i) = .unk)) = [] :=
          List.filter_eq_nil_iff.mpr fun i _ => by cases a i <;> simp [K3.ofBool]
        simp [unkCount, this]
      rw [hk3_spec _ hz, hazardExt_ofBool]
    have hsz : (compileKBitHazardFree k C).size ≤
        n ^ (2 * k) * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ (2 * k) + n ^ k := by
      have hsum_le : ∀ {α : Type} (xs : List α) (f : α → Nat) (M : Nat),
          (∀ y ∈ xs, f y ≤ M) → (xs.map f).sum ≤ xs.length * M := fun xs f M hM => by
        induction xs with
        | nil => simp
        | cons y ys ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hM y List.mem_cons_self
            have h2 := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
            rw [Nat.succ_mul]; omega
      have hinnerSz : ∀ I ∈ tuples, (inner I).size ≤ n ^ k * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ k :=
        fun I hI => by
          have hi := (combineDeMorganOp_spec true (tuples.map fun J => compileMuxOverList C (I ++ J))
            fun D hD => by obtain ⟨J, _, rfl⟩ := List.mem_map.mp hD; exact hmuxWF I J).2.1
          have hsub := hsum_le (tuples.map fun J => compileMuxOverList C (I ++ J))
            DeMorganCircuit.size (4 ^ k * C.size + 4 * 4 ^ k) fun D hD => by
              obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hD; exact hmuxSz I hI J hJ
          dsimp only [inner, tuples] at hi hsub ⊢
          simp only [List.length_map, htlen] at hi hsub
          omega
      have houterSz := hsum_le (tuples.map inner) DeMorganCircuit.size
        (n ^ k * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ k) fun D hD => by
          obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hD; exact hinnerSz I hI
      have h2k : n ^ k * n ^ k = n ^ (2 * k) := by rw [← Nat.pow_add, show k + k = 2 * k by omega]
      have hlenT : (tuples.map inner).length = n ^ k := by
        dsimp only [tuples]; rw [List.length_map, htlen]
      calc (compileKBitHazardFree k C).size
          = (combineDeMorganOp false (tuples.map inner)).size := by rw [heqCompile]
        _ ≤ ((tuples.map inner).map DeMorganCircuit.size).sum + (tuples.map inner).length :=
              houterSpec.2.1
        _ ≤ (tuples.map inner).length * (n ^ k * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ k) +
              (tuples.map inner).length := Nat.add_le_add_right houterSz _
        _ = n ^ k * (n ^ k * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ k) + n ^ k := by rw [hlenT]
        _ = (n ^ k * n ^ k) * (4 ^ k * C.size + 4 * 4 ^ k) + (n ^ k * n ^ k) + n ^ k := by ring
        _ = n ^ (2 * k) * (4 ^ k * C.size + 4 * 4 ^ k) + n ^ (2 * k) + n ^ k := by rw [h2k]
    refine ⟨heqCompile ▸ houterSpec.1, hbool, hk3_spec, ?_⟩
    simp only [hk0, hn0, or_self, ↓reduceIte]; exact hsz

/-- Lift `compileKBitHazardFree` to arbitrary `InterpCircuit n` via dual-rail conversion. -/
def compileInterpKBitHazardFree {n : Nat} (k : Nat) (C : InterpCircuit n) : DeMorganCircuit n :=
  compileKBitHazardFree k (interpCircuitToDualDeMorgan C)

/-- Exact `k`-bit hazard elimination theorem for arbitrary `InterpCircuit n` (`O(n^{2k} · 4^k · C.size)`). -/
theorem compileInterpKBitHazardFree_spec {n : Nat} (k : Nat) (C : InterpCircuit n)
    (hWF : C.WellFormed) :
    (compileInterpKBitHazardFree k C).WellFormed ∧
    (∀ a : Assignment n, (compileInterpKBitHazardFree k C).eval a = C.eval a) ∧
    (∀ x : Fin n → K3, unkCount x ≤ k →
      (compileInterpKBitHazardFree k C).evalK3 x = hazardExt C.eval x) := by
  have hs := interpCircuitToDualDeMorgan_spec C
  obtain ⟨hwf, hev, hk3, _⟩ := compileKBitHazardFree_spec k (interpCircuitToDualDeMorgan C) (hs.1 hWF)
  refine ⟨hwf, fun a => (hev a).trans (hs.2.2.1 hWF a), fun x hx => (hk3 x hx).trans ?_⟩
  congr 1; funext a; exact hs.2.2.1 hWF a

/-- Non-hazard-free `3`-gate De Morgan `MUX_1` implementation `(¬a ∧ d₀) ∨ (a ∧ d₁)` (omitting
the consensus term `d₀ ∧ d₁`, so it has a 1-bit static hazard at `(.unk, .one, .one)`). -/
def rawMux1DeMorganCircuit : DeMorganCircuit 3 where
  gates :=
    [ .and (.lit ⟨0, by decide⟩ false) (.lit ⟨1, by decide⟩ true)
    , .and (.lit ⟨0, by decide⟩ true) (.lit ⟨2, by decide⟩ true)
    , .or (.gate 0) (.gate 1)
    ]
  output := .gate 2

/-- Kernel-checked `1`-bit hazard witness: `rawMux1DeMorganCircuit` computes `muxFn 1` on all
Boolean inputs yet suffers a static 1-hazard at `(.unk, .one, .one)`, whereas
`compileKBitHazardFree 1 rawMux1DeMorganCircuit` eliminates ALL `1`-bit hazards completely. -/
theorem kBitCompiler_oneBit_demo_witness :
    rawMux1DeMorganCircuit.WellFormed ∧
    (∀ a : Assignment 3, rawMux1DeMorganCircuit.eval a = muxFn 1 a) ∧
    (let u0 : Fin 3 → K3 := fun i => match i.val with | 0 => .unk | _ => .one
     unkCount u0 = 1 ∧ rawMux1DeMorganCircuit.evalK3 u0 = .unk ∧ hazardExt (muxFn 1) u0 = .one) ∧
    (compileKBitHazardFree 1 rawMux1DeMorganCircuit).WellFormed ∧
    (∀ x : Fin 3 → K3, unkCount x ≤ 1 →
      (compileKBitHazardFree 1 rawMux1DeMorganCircuit).evalK3 x = hazardExt (muxFn 1) x) := by
  have hwf : rawMux1DeMorganCircuit.WellFormed := by
    refine ⟨rfl, fun i hi => ?_⟩
    dsimp [rawMux1DeMorganCircuit] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
  let vecB (b0 b1 b2 : Bool) : Assignment 3 := fun i => match i.val with | 0 => b0 | 1 => b1 | _ => b2
  have hevRaw : ∀ a : Assignment 3, rawMux1DeMorganCircuit.eval a = muxFn 1 a := fun a => by
    have ha : a = vecB (a 0) (a 1) (a 2) := funext fun ⟨k, hk⟩ => by
      cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k => cases k with
        | zero => rfl | succ _ => omega
    rw [ha]; cases a 0 <;> cases a 1 <;> cases a 2 <;> decide
  have hu0 : (let u0 : Fin 3 → K3 := fun i => match i.val with | 0 => .unk | _ => .one
      unkCount u0 = 1 ∧ rawMux1DeMorganCircuit.evalK3 u0 = .unk ∧ hazardExt (muxFn 1) u0 = .one) := by
    decide
  obtain ⟨hwfC, _, hk3C, _⟩ := compileKBitHazardFree_spec 1 rawMux1DeMorganCircuit hwf
  refine ⟨hwf, hevRaw, hu0, hwfC, fun x hx => ?_⟩
  rw [hk3C x hx]; congr 1; funext a; exact hevRaw a

end PNP.KBitHazardFreeMuxCompiler
