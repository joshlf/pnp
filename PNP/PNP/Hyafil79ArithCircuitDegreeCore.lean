/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Straight-Line Arithmetic Circuits, Syntactic Formal Degree, and Affine Subcircuits

This module establishes the algebraic circuit model and degree-depth infrastructure for
Laurent Hyafil's parallel polynomial evaluation theorem (*SIAM J. Comput.* 8(2):120–123, 1979;
*STOC '78*, pp. 193–195):

1. **Logarithmic Arithmetic Helpers (`Section 1`):**
   - Defines computable ceiling binary logarithm `ceilLog2` and proves halving, monotonicity,
     and `Nat.log 2` recurrence identities.
2. **Straight-Line Arithmetic DAG Circuits (`Section 2`):**
   - Defines `ArithGate R n` (`const`, `var`, `neg`, `add`, `sub`, `mul`) and `ArithCircuit R n`
     over an arbitrary commutative ring `[CommRing R]` with decidable acyclicity `WellFormed`.
3. **Algebraic Semantics, Formal Degree, and Parallel Depth (`Section 3`):**
   - Defines universal `R`-algebra evaluation `wireEvalHom`, formal `MvPolynomial` semantics
     `wirePoly` / `toMvPoly`, ring evaluation `eval`, formal syntactic degree `wireDeg` /
     `formalDegree`, and parallel circuit depth `wirePDepth` / `pdepth`.
   - Proves syntactic degree bounds semantic `MvPolynomial.totalDegree`, parallel depth bounds
     formal degree exponentially (`wireDeg gates v ≤ 2 ^ wirePDepth gates v`, yielding
     `totalDegree ≤ 2 ^ pdepth`), downward closure of low-degree subcircuits (`V_{≤ k}`), and
     the absence of high-degree-times-high-degree multiplications below degree `2 * k + 1`.
4. **Arithmetic Formulas, Balanced Summation, and Circuit Compilation (`Section 4`):**
   - Defines tree-structured `ArithFormula R n`, balanced binary summation `balancedAdd`, and
     exact linear-size formula-to-circuit compilation `ArithFormula.toCircuit`.
5. **Constant and Degree-1 Affine Linear Balancing (`Section 5`):**
   - Proves exact affine linear decomposition for every gate of formal degree `≤ 1` and
     compiles it to a balanced formula of depth `≤ 1 + ceilLog2 (S + 1)` and size `≤ 4 * (S + 1)`.
-/

namespace PNP.Hyafil79

open scoped BigOperators

/-! ## Section 1: Ceiling Binary Logarithm and Elementary Bounds -/

/-- Ceiling binary logarithm `⌈log₂ n⌉`: returns `0` for `n ≤ 1`, and the least `k` with
`n ≤ 2 ^ k` for `n ≥ 1`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1

/-- `ceilLog2 0 = 0`. -/
@[simp] theorem ceilLog2_zero : ceilLog2 0 = 0 := by
  simp [ceilLog2]

/-- `ceilLog2 1 = 0`. -/
@[simp] theorem ceilLog2_one : ceilLog2 1 = 0 := by
  simp [ceilLog2]

/-- For every `n : Nat`, `n ≤ 2 ^ ceilLog2 n`. -/
theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split_ifs with h
  · simpa using h
  · have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n - 1)
    omega

/-- Monotonicity of `ceilLog2`. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split_ifs with ha hb hb
  · exact Nat.le_refl 0
  · exact Nat.zero_le _
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right (Nat.sub_le_sub_right h 1))

/-- If `n ≤ 2 ^ k`, then `ceilLog2 n ≤ k`. -/
theorem ceilLog2_le_of_le_pow {n k : Nat} (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  unfold ceilLog2
  split_ifs with hn
  · exact Nat.zero_le _
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h; omega
      · exact hk
    have hlt : n - 1 < 2 ^ k := by omega
    have hlog : Nat.log 2 (n - 1) < k := Nat.log_lt_of_lt_pow (by omega) hlt
    omega

/-- Balanced binary tree splitting bound: if `2 ≤ m`, then
`ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m`. -/
theorem ceilLog2_half_add_one_le {m : Nat} (hm : 2 ≤ m) :
    ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m := by
  have h1 : 1 ≤ ceilLog2 m := by
    have hlt : 1 < 2 ^ ceilLog2 m := lt_of_lt_of_le (by omega) (le_pow_ceilLog2 m)
    by_contra hc
    have h0 : ceilLog2 m = 0 := by omega
    rw [h0] at hlt
    omega
  have hpow := le_pow_ceilLog2 m
  have hpow2 : 2 ^ ceilLog2 m = 2 * 2 ^ (ceilLog2 m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h1]
  have hhalf : (m + 1) / 2 ≤ 2 ^ (ceilLog2 m - 1) := by omega
  have hc := ceilLog2_le_of_le_pow hhalf
  omega

/-- Subadditivity of `ceilLog2` under multiplication: `ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b`. -/
theorem ceilLog2_mul_le (a b : Nat) : ceilLog2 (a * b) ≤ ceilLog2 a + ceilLog2 b := by
  refine ceilLog2_le_of_le_pow ?_
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (le_pow_ceilLog2 a) (le_pow_ceilLog2 b)

/-- Power bound for `ceilLog2`: `ceilLog2 (a ^ k) ≤ k * ceilLog2 a`. -/
theorem ceilLog2_pow_le (a k : Nat) : ceilLog2 (a ^ k) ≤ k * ceilLog2 a := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ, Nat.succ_mul]
      exact (ceilLog2_mul_le (a ^ k) a).trans (Nat.add_le_add_right ih _)

/-- Floor binary logarithm recurrence: for `2 ≤ d`, `Nat.log 2 d = Nat.log 2 (d / 2) + 1`. -/
theorem nat_log2_eq_div_two_succ {d : Nat} (hd : 2 ≤ d) :
    Nat.log 2 d = Nat.log 2 (d / 2) + 1 := by
  exact Nat.log_of_one_lt_of_le (by omega) hd

/-- `Nat.log 2 n ≤ ceilLog2 n` for all `n : Nat`. -/
theorem nat_log2_le_ceilLog2 (n : Nat) : Nat.log 2 n ≤ ceilLog2 n := by
  cases n with
  | zero => simp
  | succ m =>
      cases m with
      | zero => simp
      | succ k =>
          have hpow : 2 ^ Nat.log 2 (k + 2) ≤ k + 2 := Nat.pow_log_le_self 2 (by omega)
          have hle : 2 ^ Nat.log 2 (k + 2) ≤ 2 ^ ceilLog2 (k + 2) :=
            hpow.trans (le_pow_ceilLog2 (k + 2))
          exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

/-- `Nat.log 2 n ≤ n` for all `n : Nat`. -/
theorem nat_log2_le_self (n : Nat) : Nat.log 2 n ≤ n := by
  cases n with
  | zero => simp
  | succ m =>
      have hpow : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) := Nat.lt_two_pow_self
      omega

/-! ## Section 2: Straight-Line Arithmetic DAG Circuits -/

/-- Single gate in a straight-line arithmetic DAG circuit over ring `R` and `n` variables `Fin n`.
Wire indices refer to strictly earlier gates in the topological list. -/
inductive ArithGate (R : Type) (n : Nat) where
  | const (c : R)
  | var (i : Fin n)
  | neg (u : Nat)
  | add (u v : Nat)
  | sub (u v : Nat)
  | mul (u v : Nat)
  deriving DecidableEq, Repr

/-- Shift every wire reference inside an `ArithGate` upward by `off`. -/
def ArithGate.shift {R : Type} {n : Nat} (off : Nat) : ArithGate R n → ArithGate R n
  | .const c => .const c
  | .var i => .var i
  | .neg u => .neg (u + off)
  | .add u v => .add (u + off) (v + off)
  | .sub u v => .sub (u + off) (v + off)
  | .mul u v => .mul (u + off) (v + off)

/-- Local acyclicity predicate checking that all wire indices referenced by a gate are `< bound`. -/
def ArithGate.valid {R : Type} {n : Nat} (bound : Nat) : ArithGate R n → Bool
  | .const _ => true
  | .var _ => true
  | .neg u => decide (u < bound)
  | .add u v => decide (u < bound) && decide (v < bound)
  | .sub u v => decide (u < bound) && decide (v < bound)
  | .mul u v => decide (u < bound) && decide (v < bound)

/-- Shifting a valid gate by `off` preserves validity at bound `bound + off`. -/
theorem ArithGate.valid_shift {R : Type} {n : Nat} {bound off : Nat} {g : ArithGate R n}
    (hg : g.valid bound = true) : (g.shift off).valid (bound + off) = true := by
  cases g <;> simp_all [ArithGate.valid, ArithGate.shift]

/-- Sequential acyclicity predicate checking that gate `k + i` references only wires `< k + i`. -/
def arithGatesValid {R : Type} {n : Nat} : Nat → List (ArithGate R n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && arithGatesValid (idx + 1) gs

/-- Pointwise characterization of `arithGatesValid`. -/
theorem arithGatesValid_iff {R : Type} {n : Nat} :
    ∀ (k : Nat) (gs : List (ArithGate R n)),
      arithGatesValid k gs = true ↔
        ∀ (i : Nat) (hi : i < gs.length), (gs[i]).valid (k + i) = true
  | k, [] => by simp [arithGatesValid]
  | k, g :: gs => by
      simp only [arithGatesValid, Bool.and_eq_true, arithGatesValid_iff (k + 1) gs]
      constructor
      · rintro ⟨hg, hgs⟩ i hi
        cases i with
        | zero => simpa using hg
        | succ j =>
            have hj : j < gs.length := by simpa using hi
            have h := hgs j hj
            have hidx : k + (j + 1) = k + 1 + j := by omega
            simpa [hidx] using h
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · have h0 := h 0 (by simp)
          simpa using h0
        · have h1 := h (j + 1) (by simpa using hj)
          have hidx : k + 1 + j = k + (j + 1) := by omega
          simpa [hidx] using h1

/-- Append preservation for `arithGatesValid`. -/
theorem arithGatesValid_append {R : Type} {n : Nat} (k : Nat)
    (gs hs : List (ArithGate R n)) :
    arithGatesValid k (gs ++ hs) =
      (arithGatesValid k gs && arithGatesValid (k + gs.length) hs) := by
  induction gs generalizing k with
  | nil => simp [arithGatesValid]
  | cons g gs ih =>
      simp only [List.cons_append, arithGatesValid, ih (k + 1), List.length_cons, Bool.and_assoc]
      have hidx : k + 1 + gs.length = k + (gs.length + 1) := by omega
      rw [hidx]

/-- Straight-line arithmetic DAG circuit over ring `R` and `n` input variables `Fin n`,
with designated output wire index `out`. -/
structure ArithCircuit (R : Type) (n : Nat) where
  gates : List (ArithGate R n)
  out : Nat
  deriving DecidableEq, Repr

/-- Number of gates (`gates.length`) in an `ArithCircuit`. -/
def ArithCircuit.size {R : Type} {n : Nat} (C : ArithCircuit R n) : Nat :=
  C.gates.length

/-- Decidable well-formedness predicate: every gate references strictly earlier wires and
`C.out < C.gates.length`. -/
def ArithCircuit.WellFormed {R : Type} {n : Nat} (C : ArithCircuit R n) : Bool :=
  arithGatesValid 0 C.gates && decide (C.out < C.gates.length)

/-- Extract gate validity and output range from `C.WellFormed = true`. -/
theorem ArithCircuit.wellFormed_iff {R : Type} {n : Nat} (C : ArithCircuit R n) :
    C.WellFormed = true ↔
      (∀ (i : Nat) (hi : i < C.gates.length), (C.gates[i]).valid i = true) ∧
      C.out < C.gates.length := by
  unfold ArithCircuit.WellFormed
  rw [Bool.and_eq_true, decide_eq_true_eq, arithGatesValid_iff]
  simp

/-! ## Section 3: Algebraic Semantics, Formal Syntactic Degree, and Parallel Depth -/

/-- Universal `R`-algebra evaluation of wire `v` in a gate list `gates` along ring homomorphism
`ι : R →+* S` and variable assignment `x : Fin n → S`. Out-of-bounds or non-topological
references evaluate safely to `0`. -/
def wireEvalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (gates : List (ArithGate R n)) : Nat → S
  | v =>
      match gates[v]? with
      | none => 0
      | some (.const c) => ι c
      | some (.var i) => x i
      | some (.neg u) => if _ : u < v then -(wireEvalHom ι x gates u) else 0
      | some (.add u w) =>
          (if _ : u < v then wireEvalHom ι x gates u else 0) +
          (if _ : w < v then wireEvalHom ι x gates w else 0)
      | some (.sub u w) =>
          (if _ : u < v then wireEvalHom ι x gates u else 0) -
          (if _ : w < v then wireEvalHom ι x gates w else 0)
      | some (.mul u w) =>
          (if _ : u < v then wireEvalHom ι x gates u else 0) *
          (if _ : w < v then wireEvalHom ι x gates w else 0)

/-- Formal multivariate polynomial semantics `MvPolynomial (Fin n) R` of wire `v`. -/
noncomputable def wirePoly {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (v : Nat) : MvPolynomial (Fin n) R :=
  wireEvalHom MvPolynomial.C MvPolynomial.X gates v

/-- Pointwise ring evaluation of wire `v` at `x : Fin n → R`. -/
def wireEval {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (x : Fin n → R) (v : Nat) : R :=
  wireEvalHom (RingHom.id R) x gates v

/-- Universal `R`-algebra evaluation of the output wire of `C : ArithCircuit R n`. -/
def ArithCircuit.evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (C : ArithCircuit R n) (x : Fin n → S) : S :=
  wireEvalHom ι x C.gates C.out

/-- Formal multivariate polynomial computed by `C : ArithCircuit R n`. -/
noncomputable def ArithCircuit.toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) : MvPolynomial (Fin n) R :=
  wirePoly C.gates C.out

/-- Pointwise evaluation `R^n → R` of `C : ArithCircuit R n`. -/
def ArithCircuit.eval {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (x : Fin n → R) : R :=
  wireEval C.gates x C.out

/-- Ring homomorphisms commute with `wireEvalHom`. -/
theorem map_wireEvalHom {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {n : Nat}
    (ι : R →+* S) (φ : S →+* T) (x : Fin n → S) (gates : List (ArithGate R n)) :
    ∀ v : Nat, φ (wireEvalHom ι x gates v) = wireEvalHom (φ.comp ι) (fun i => φ (x i)) gates v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      conv_lhs => rw [wireEvalHom]
      conv_rhs => rw [wireEvalHom]
      cases hg : gates[v]? with
      | none => simp
      | some g =>
          cases g with
          | const c => simp
          | var i => simp
          | neg u =>
              dsimp only
              split_ifs with hu
              · rw [map_neg, ih u hu]
              · simp
          | add u w =>
              dsimp only
              rw [map_add]
              congr 1
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp
          | sub u w =>
              dsimp only
              rw [map_sub]
              congr 1
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp
          | mul u w =>
              dsimp only
              rw [map_mul]
              congr 1
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp

/-- Evaluating `wirePoly gates v` via `MvPolynomial.eval₂Hom ι x` equals `wireEvalHom ι x gates v`. -/
theorem eval₂Hom_wirePoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (gates : List (ArithGate R n)) (v : Nat) :
    MvPolynomial.eval₂Hom ι x (wirePoly gates v) = wireEvalHom ι x gates v := by
  unfold wirePoly
  rw [map_wireEvalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) MvPolynomial.X gates v]
  have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by
    ext r
    simp
  have hx : (fun i => MvPolynomial.eval₂Hom ι x (MvPolynomial.X i)) = x := by
    funext i
    simp
  rw [hc, hx]

/-- Evaluating `C.toMvPoly` at `x : Fin n → R` equals `C.eval x`. -/
theorem ArithCircuit.eval_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (x : Fin n → R) :
    MvPolynomial.eval x C.toMvPoly = C.eval x :=
  eval₂Hom_wirePoly (RingHom.id R) x C.gates C.out

/-- Appending additional gates does not alter `wireEvalHom` on any prefix wire `v < gs.length`. -/
theorem wireEvalHom_append_left {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (gs hs : List (ArithGate R n)) :
    ∀ v : Nat, v < gs.length → wireEvalHom ι x (gs ++ hs) v = wireEvalHom ι x gs v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      conv_lhs => rw [wireEvalHom]
      conv_rhs => rw [wireEvalHom]
      rw [List.getElem?_append_left hv]
      cases hg : gs[v]? with
      | none => rfl
      | some g =>
          cases g with
          | const c => rfl
          | var i => rfl
          | neg u =>
              dsimp only
              split_ifs with hu
              · rw [ih u hu (lt_trans hu hv)]
              · rfl
          | add u w =>
              dsimp only
              congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl
          | sub u w =>
              dsimp only
              congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl
          | mul u w =>
              dsimp only
              congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl

/-- Appending gates preserves `wirePoly` on prefix wires. -/
theorem wirePoly_append_left {R : Type} [CommRing R] {n : Nat}
    (gs hs : List (ArithGate R n)) {v : Nat} (hv : v < gs.length) :
    wirePoly (gs ++ hs) v = wirePoly gs v :=
  wireEvalHom_append_left MvPolynomial.C MvPolynomial.X gs hs v hv

/-- Formal syntactic degree of wire `v`: constants have degree `0`, variables have degree `1`,
negation preserves degree, addition/subtraction take `max`, and multiplication adds degrees. -/
def wireDeg {R : Type} {n : Nat} (gates : List (ArithGate R n)) : Nat → Nat
  | v =>
      match gates[v]? with
      | none => 0
      | some (.const _) => 0
      | some (.var _) => 1
      | some (.neg u) => if _ : u < v then wireDeg gates u else 0
      | some (.add u w) =>
          max (if _ : u < v then wireDeg gates u else 0)
              (if _ : w < v then wireDeg gates w else 0)
      | some (.sub u w) =>
          max (if _ : u < v then wireDeg gates u else 0)
              (if _ : w < v then wireDeg gates w else 0)
      | some (.mul u w) =>
          (if _ : u < v then wireDeg gates u else 0) +
          (if _ : w < v then wireDeg gates w else 0)

/-- Formal syntactic degree of wire `v` inside circuit `C`. -/
def ArithCircuit.fdeg {R : Type} {n : Nat} (C : ArithCircuit R n) (v : Nat) : Nat :=
  wireDeg C.gates v

/-- Formal syntactic degree of the output wire of `C`. -/
def ArithCircuit.formalDegree {R : Type} {n : Nat} (C : ArithCircuit R n) : Nat :=
  wireDeg C.gates C.out

/-- Appending gates preserves `wireDeg` on prefix wires. -/
theorem wireDeg_append_left {R : Type} {n : Nat} (gs hs : List (ArithGate R n)) :
    ∀ v : Nat, v < gs.length → wireDeg (gs ++ hs) v = wireDeg gs v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      conv_lhs => rw [wireDeg]
      conv_rhs => rw [wireDeg]
      rw [List.getElem?_append_left hv]
      cases hg : gs[v]? with
      | none => rfl
      | some g =>
          cases g with
          | const _ => rfl
          | var _ => rfl
          | neg u =>
              dsimp only
              split_ifs with hu
              · exact ih u hu (lt_trans hu hv)
              · rfl
          | add u w =>
              dsimp only
              congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl
          | sub u w =>
              dsimp only
              congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl
          | mul u w =>
              dsimp only
              congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl

/-- Parallel circuit depth of wire `v`: inputs and constants have depth `0`, unary negation adds `1`,
and binary gates (`add`, `sub`, `mul`) add `1` to the maximum of their input depths. -/
def wirePDepth {R : Type} {n : Nat} (gates : List (ArithGate R n)) : Nat → Nat
  | v =>
      match gates[v]? with
      | none => 0
      | some (.const _) => 0
      | some (.var _) => 0
      | some (.neg u) => 1 + (if _ : u < v then wirePDepth gates u else 0)
      | some (.add u w) =>
          1 + max (if _ : u < v then wirePDepth gates u else 0)
                  (if _ : w < v then wirePDepth gates w else 0)
      | some (.sub u w) =>
          1 + max (if _ : u < v then wirePDepth gates u else 0)
                  (if _ : w < v then wirePDepth gates w else 0)
      | some (.mul u w) =>
          1 + max (if _ : u < v then wirePDepth gates u else 0)
                  (if _ : w < v then wirePDepth gates w else 0)

/-- Parallel depth of the output wire of `C : ArithCircuit R n`. -/
def ArithCircuit.pdepth {R : Type} {n : Nat} (C : ArithCircuit R n) : Nat :=
  wirePDepth C.gates C.out

/-- Appending gates preserves `wirePDepth` on prefix wires. -/
theorem wirePDepth_append_left {R : Type} {n : Nat} (gs hs : List (ArithGate R n)) :
    ∀ v : Nat, v < gs.length → wirePDepth (gs ++ hs) v = wirePDepth gs v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      conv_lhs => rw [wirePDepth]
      conv_rhs => rw [wirePDepth]
      rw [List.getElem?_append_left hv]
      cases hg : gs[v]? with
      | none => rfl
      | some g =>
          cases g with
          | const _ => rfl
          | var _ => rfl
          | neg u =>
              dsimp only
              congr 1
              split_ifs with hu
              · exact ih u hu (lt_trans hu hv)
              · rfl
          | add u w =>
              dsimp only
              congr 1; congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl
          | sub u w =>
              dsimp only
              congr 1; congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl
          | mul u w =>
              dsimp only
              congr 1; congr 1
              · split_ifs with hu
                · exact ih u hu (lt_trans hu hv)
                · rfl
              · split_ifs with hw
                · exact ih w hw (lt_trans hw hv)
                · rfl

private theorem mvPoly_totalDegree_X_le {R : Type} [CommRing R] {n : Nat} (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)).trans ?_
  simp

private theorem mvPoly_totalDegree_neg_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) : (-p).totalDegree ≤ p.totalDegree := by
  have h : -p = MvPolynomial.C (-1 : R) * p := by simp
  rw [h]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, Nat.zero_add]

private theorem mvPoly_totalDegree_sub_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (le_refl _) (mvPoly_totalDegree_neg_le q))

/-- Syntactic formal degree upper-bounds semantic polynomial `totalDegree` at every wire. -/
theorem wirePoly_totalDegree_le_wireDeg {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) :
    ∀ v : Nat, (wirePoly gates v).totalDegree ≤ wireDeg gates v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      unfold wirePoly
      conv_lhs => rw [wireEvalHom]
      conv_rhs => rw [wireDeg]
      cases hg : gates[v]? with
      | none => simp
      | some g =>
          cases g with
          | const c => simp
          | var i => exact mvPoly_totalDegree_X_le i
          | neg u =>
              dsimp only
              split_ifs with hu
              · exact (mvPoly_totalDegree_neg_le _).trans (ih u hu)
              · simp
          | add u w =>
              dsimp only
              refine (MvPolynomial.totalDegree_add _ _).trans (max_le_max ?_ ?_)
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp
          | sub u w =>
              dsimp only
              refine (mvPoly_totalDegree_sub_le _ _).trans (max_le_max ?_ ?_)
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp
          | mul u w =>
              dsimp only
              refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp

/-- Circuit-level degree soundness: `C.toMvPoly.totalDegree ≤ C.formalDegree`. -/
theorem ArithCircuit.toMvPoly_totalDegree_le_formalDegree {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) : C.toMvPoly.totalDegree ≤ C.formalDegree :=
  wirePoly_totalDegree_le_wireDeg C.gates C.out

/-- Parallel depth of wire `v` in a well-formed gate list never exceeds its topological index `v`. -/
theorem wirePDepth_le_idx {R : Type} {n : Nat} (gates : List (ArithGate R n))
    (hwf : arithGatesValid 0 gates = true) :
    ∀ v : Nat, v < gates.length → wirePDepth gates v ≤ v := by
  have hval := (arithGatesValid_iff 0 gates).mp hwf
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      have hgv : (gates[v]).valid v = true := by simpa using hval v hv
      conv_lhs => rw [wirePDepth]
      rw [List.getElem?_eq_getElem hv]
      cases hg : gates[v] with
      | const _ => exact Nat.zero_le v
      | var _ => exact Nat.zero_le v
      | neg u =>
          rw [hg] at hgv
          have hu : u < v := by simpa [ArithGate.valid] using hgv
          dsimp only
          simp only [hu, ↓reduceDIte]
          have := ih u hu (lt_trans hu hv)
          omega
      | add u w =>
          rw [hg] at hgv
          have huw : u < v ∧ w < v := by simpa [ArithGate.valid] using hgv
          dsimp only
          simp only [huw.1, huw.2, ↓reduceDIte]
          have := ih u huw.1 (lt_trans huw.1 hv)
          have := ih w huw.2 (lt_trans huw.2 hv)
          omega
      | sub u w =>
          rw [hg] at hgv
          have huw : u < v ∧ w < v := by simpa [ArithGate.valid] using hgv
          dsimp only
          simp only [huw.1, huw.2, ↓reduceDIte]
          have := ih u huw.1 (lt_trans huw.1 hv)
          have := ih w huw.2 (lt_trans huw.2 hv)
          omega
      | mul u w =>
          rw [hg] at hgv
          have huw : u < v ∧ w < v := by simpa [ArithGate.valid] using hgv
          dsimp only
          simp only [huw.1, huw.2, ↓reduceDIte]
          have := ih u huw.1 (lt_trans huw.1 hv)
          have := ih w huw.2 (lt_trans huw.2 hv)
          omega

/-- Formal syntactic degree grows at most doubly-exponentially in parallel depth:
`wireDeg gates v ≤ 2 ^ wirePDepth gates v`. -/
theorem wireDeg_le_two_pow_wirePDepth {R : Type} {n : Nat} (gates : List (ArithGate R n)) :
    ∀ v : Nat, wireDeg gates v ≤ 2 ^ wirePDepth gates v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      conv_lhs => rw [wireDeg]
      conv_rhs => rw [wirePDepth]
      cases hg : gates[v]? with
      | none => simp
      | some g =>
          cases g with
          | const _ => simp
          | var _ => simp
          | neg u =>
              dsimp only
              rw [Nat.add_comm 1, Nat.pow_succ]
              split_ifs with hu
              · have h1 := ih u hu
                have hpos : 1 ≤ 2 ^ wirePDepth gates u := Nat.one_le_two_pow
                omega
              · simp
          | add u w =>
              dsimp only
              rw [Nat.add_comm 1, Nat.pow_succ]
              have hle : ∀ a b c d : Nat, a ≤ 2 ^ c → b ≤ 2 ^ d →
                  max a b ≤ 2 ^ max c d * 2 := by
                intro a b c d ha hb
                have h1 : 2 ^ c ≤ 2 ^ max c d := Nat.pow_le_pow_right (by omega) (le_max_left c d)
                have h2 : 2 ^ d ≤ 2 ^ max c d := Nat.pow_le_pow_right (by omega) (le_max_right c d)
                omega
              refine hle _ _ _ _ ?_ ?_
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp
          | sub u w =>
              dsimp only
              rw [Nat.add_comm 1, Nat.pow_succ]
              have hle : ∀ a b c d : Nat, a ≤ 2 ^ c → b ≤ 2 ^ d →
                  max a b ≤ 2 ^ max c d * 2 := by
                intro a b c d ha hb
                have h1 : 2 ^ c ≤ 2 ^ max c d := Nat.pow_le_pow_right (by omega) (le_max_left c d)
                have h2 : 2 ^ d ≤ 2 ^ max c d := Nat.pow_le_pow_right (by omega) (le_max_right c d)
                omega
              refine hle _ _ _ _ ?_ ?_
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp
          | mul u w =>
              dsimp only
              rw [Nat.add_comm 1, Nat.pow_succ]
              have hle : ∀ a b c d : Nat, a ≤ 2 ^ c → b ≤ 2 ^ d →
                  a + b ≤ 2 ^ max c d * 2 := by
                intro a b c d ha hb
                have h1 : 2 ^ c ≤ 2 ^ max c d := Nat.pow_le_pow_right (by omega) (le_max_left c d)
                have h2 : 2 ^ d ≤ 2 ^ max c d := Nat.pow_le_pow_right (by omega) (le_max_right c d)
                omega
              refine hle _ _ _ _ ?_ ?_
              · split_ifs with hu
                · exact ih u hu
                · simp
              · split_ifs with hw
                · exact ih w hw
                · simp

/-- Semantic degree upper bound in terms of parallel depth:
`C.toMvPoly.totalDegree ≤ 2 ^ C.pdepth`. -/
theorem ArithCircuit.totalDegree_le_two_pow_pdepth {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) : C.toMvPoly.totalDegree ≤ 2 ^ C.pdepth :=
  (C.toMvPoly_totalDegree_le_formalDegree).trans (wireDeg_le_two_pow_wirePDepth C.gates C.out)

/-- Every wire of formal syntactic degree `0` computes a constant polynomial equal to its evaluation
at the all-zero input vector. -/
theorem wirePoly_eq_C_of_wireDeg_zero {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) :
    ∀ v : Nat, wireDeg gates v = 0 →
      wirePoly gates v = MvPolynomial.C (wireEval gates (fun _ => 0) v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hdeg
      unfold wirePoly wireEval
      conv_lhs => rw [wireEvalHom]
      conv_rhs => rw [wireEvalHom]
      rw [wireDeg] at hdeg
      cases hg : gates[v]? with
      | none => simp
      | some g =>
          rw [hg] at hdeg
          cases g with
          | const c => simp
          | var i => simp at hdeg
          | neg u =>
              dsimp only at hdeg ⊢
              split_ifs with hu
              · simp only [hu, ↓reduceDIte] at hdeg
                rw [map_neg]
                exact congrArg Neg.neg (ih u hu hdeg)
              · simp
          | add u w =>
              dsimp only at hdeg ⊢
              rw [map_add]
              have hdu : (if _ : u < v then wireDeg gates u else 0) = 0 := by omega
              have hdw : (if _ : w < v then wireDeg gates w else 0) = 0 := by omega
              congr 1
              · split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdu
                  exact ih u hu hdu
                · simp
              · split_ifs with hw
                · simp only [hw, ↓reduceDIte] at hdw
                  exact ih w hw hdw
                · simp
          | sub u w =>
              dsimp only at hdeg ⊢
              rw [map_sub]
              have hdu : (if _ : u < v then wireDeg gates u else 0) = 0 := by omega
              have hdw : (if _ : w < v then wireDeg gates w else 0) = 0 := by omega
              congr 1
              · split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdu
                  exact ih u hu hdu
                · simp
              · split_ifs with hw
                · simp only [hw, ↓reduceDIte] at hdw
                  exact ih w hw hdw
                · simp
          | mul u w =>
              dsimp only at hdeg ⊢
              rw [map_mul]
              have hdu : (if _ : u < v then wireDeg gates u else 0) = 0 := by omega
              have hdw : (if _ : w < v then wireDeg gates w else 0) = 0 := by omega
              congr 1
              · split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdu
                  exact ih u hu hdu
                · simp
              · split_ifs with hw
                · simp only [hw, ↓reduceDIte] at hdw
                  exact ih w hw hdw
                · simp

/-- Downward closure of the low-degree subcircuit `V_{≤ k}` for `neg` gates. -/
theorem wireDeg_neg_input_le {R : Type} {n : Nat} {gates : List (ArithGate R n)} {v u k : Nat}
    (hg : gates[v]? = some (.neg u)) (hu : u < v) (hle : wireDeg gates v ≤ k) :
    wireDeg gates u ≤ k := by
  rw [wireDeg, hg] at hle
  simpa [hu] using hle

/-- Downward closure of `V_{≤ k}` for `add` gates. -/
theorem wireDeg_add_inputs_le {R : Type} {n : Nat} {gates : List (ArithGate R n)} {v u w k : Nat}
    (hg : gates[v]? = some (.add u w)) (hu : u < v) (hw : w < v) (hle : wireDeg gates v ≤ k) :
    wireDeg gates u ≤ k ∧ wireDeg gates w ≤ k := by
  rw [wireDeg, hg] at hle
  simp only [hu, hw, ↓reduceDIte] at hle
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Downward closure of `V_{≤ k}` for `sub` gates. -/
theorem wireDeg_sub_inputs_le {R : Type} {n : Nat} {gates : List (ArithGate R n)} {v u w k : Nat}
    (hg : gates[v]? = some (.sub u w)) (hu : u < v) (hw : w < v) (hle : wireDeg gates v ≤ k) :
    wireDeg gates u ≤ k ∧ wireDeg gates w ≤ k := by
  rw [wireDeg, hg] at hle
  simp only [hu, hw, ↓reduceDIte] at hle
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Downward closure of `V_{≤ k}` for `mul` gates. -/
theorem wireDeg_mul_inputs_le {R : Type} {n : Nat} {gates : List (ArithGate R n)} {v u w k : Nat}
    (hg : gates[v]? = some (.mul u w)) (hu : u < v) (hw : w < v) (hle : wireDeg gates v ≤ k) :
    wireDeg gates u ≤ k ∧ wireDeg gates w ≤ k := by
  rw [wireDeg, hg] at hle
  simp only [hu, hw, ↓reduceDIte] at hle
  omega

/-- Key Hyafil linearity dichotomy: no multiplication gate of formal degree `≤ 2 * k + 1` can have
both inputs of formal degree `> k`. -/
theorem mul_not_both_gt_half {R : Type} {n : Nat} {gates : List (ArithGate R n)} {v u w k : Nat}
    (hg : gates[v]? = some (.mul u w)) (hu : u < v) (hw : w < v)
    (hle : wireDeg gates v ≤ 2 * k + 1) :
    wireDeg gates u ≤ k ∨ wireDeg gates w ≤ k := by
  rw [wireDeg, hg] at hle
  simp only [hu, hw, ↓reduceDIte] at hle
  omega

/-! ## Section 4: Arithmetic Formulas, Balanced Addition, and Circuit Compilation -/

/-- Tree-structured arithmetic formula over ring `R` and `n` variables `Fin n`. -/
inductive ArithFormula (R : Type) (n : Nat) where
  | const (c : R)
  | var (i : Fin n)
  | neg (a : ArithFormula R n)
  | add (a b : ArithFormula R n)
  | sub (a b : ArithFormula R n)
  | mul (a b : ArithFormula R n)
  deriving DecidableEq, Repr

/-- Number of nodes (gates and leaves) in an `ArithFormula`. -/
def ArithFormula.size {R : Type} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 1
  | .var _ => 1
  | .neg a => 1 + a.size
  | .add a b => 1 + a.size + b.size
  | .sub a b => 1 + a.size + b.size
  | .mul a b => 1 + a.size + b.size

/-- Every `ArithFormula` has positive size (`1 ≤ f.size`). -/
theorem ArithFormula.one_le_size {R : Type} {n : Nat} (f : ArithFormula R n) : 1 ≤ f.size := by
  cases f <;> simp [ArithFormula.size] <;> omega

/-- Parallel depth of an `ArithFormula` (`const` and `var` have depth `0`). -/
def ArithFormula.depth {R : Type} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 0
  | .var _ => 0
  | .neg a => 1 + a.depth
  | .add a b => 1 + max a.depth b.depth
  | .sub a b => 1 + max a.depth b.depth
  | .mul a b => 1 + max a.depth b.depth

/-- Formal syntactic degree of an `ArithFormula`. -/
def ArithFormula.fdeg {R : Type} {n : Nat} : ArithFormula R n → Nat
  | .const _ => 0
  | .var _ => 1
  | .neg a => a.fdeg
  | .add a b => max a.fdeg b.fdeg
  | .sub a b => max a.fdeg b.fdeg
  | .mul a b => a.fdeg + b.fdeg

/-- Universal `R`-algebra evaluation of an `ArithFormula`. -/
def ArithFormula.evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) : ArithFormula R n → S
  | .const c => ι c
  | .var i => x i
  | .neg a => -(a.evalHom ι x)
  | .add a b => a.evalHom ι x + b.evalHom ι x
  | .sub a b => a.evalHom ι x - b.evalHom ι x
  | .mul a b => a.evalHom ι x * b.evalHom ι x

/-- Formal `MvPolynomial (Fin n) R` semantics of an `ArithFormula`. -/
noncomputable def ArithFormula.toMvPoly {R : Type} [CommRing R] {n : Nat}
    (f : ArithFormula R n) : MvPolynomial (Fin n) R :=
  f.evalHom MvPolynomial.C MvPolynomial.X

/-- Pointwise evaluation `R^n → R` of an `ArithFormula`. -/
def ArithFormula.eval {R : Type} [CommRing R] {n : Nat}
    (f : ArithFormula R n) (x : Fin n → R) : R :=
  f.evalHom (RingHom.id R) x

/-- Evaluating `f.toMvPoly` via `MvPolynomial.eval₂Hom ι x` equals `f.evalHom ι x`. -/
theorem ArithFormula.eval₂Hom_toMvPoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (f : ArithFormula R n) :
    MvPolynomial.eval₂Hom ι x f.toMvPoly = f.evalHom ι x := by
  induction f with
  | const c => simp [ArithFormula.toMvPoly, ArithFormula.evalHom]
  | var i => simp [ArithFormula.toMvPoly, ArithFormula.evalHom]
  | neg a ih =>
      simp only [ArithFormula.toMvPoly, ArithFormula.evalHom] at ih ⊢
      rw [map_neg, ih]
  | add a b iha ihb =>
      simp only [ArithFormula.toMvPoly, ArithFormula.evalHom] at iha ihb ⊢
      rw [map_add, iha, ihb]
  | sub a b iha ihb =>
      simp only [ArithFormula.toMvPoly, ArithFormula.evalHom] at iha ihb ⊢
      rw [map_sub, iha, ihb]
  | mul a b iha ihb =>
      simp only [ArithFormula.toMvPoly, ArithFormula.evalHom] at iha ihb ⊢
      rw [map_mul, iha, ihb]

/-- Evaluating `f.toMvPoly` at `x : Fin n → R` equals `f.eval x`. -/
theorem ArithFormula.eval_toMvPoly {R : Type} [CommRing R] {n : Nat}
    (f : ArithFormula R n) (x : Fin n → R) :
    MvPolynomial.eval x f.toMvPoly = f.eval x :=
  f.eval₂Hom_toMvPoly (RingHom.id R) x

/-- Balanced binary addition tree summing a list of `ArithFormula`s in logarithmic depth. -/
def balancedAdd {R : Type} [Zero R] {n : Nat} : List (ArithFormula R n) → ArithFormula R n
  | [] => .const 0
  | [t] => t
  | t1 :: t2 :: ts =>
      let all := t1 :: t2 :: ts
      let mid := all.length / 2
      .add (balancedAdd (all.take mid)) (balancedAdd (all.drop mid))
termination_by l => l.length
decreasing_by
  · simp; omega
  · simp

/-- `balancedAdd ts` computes the exact polynomial sum of `ts`. -/
theorem balancedAdd_toMvPoly {R : Type} [CommRing R] {n : Nat} :
    ∀ ts : List (ArithFormula R n),
      (balancedAdd ts).toMvPoly = (ts.map ArithFormula.toMvPoly).sum := by
  intro ts
  induction hlen : ts.length using Nat.strong_induction_on generalizing ts with
  | h m ih =>
      match ts with
      | [] => simp [balancedAdd, ArithFormula.toMvPoly, ArithFormula.evalHom]
      | [t] => simp [balancedAdd]
      | t1 :: t2 :: rest =>
          set all := t1 :: t2 :: rest
          set mid := all.length / 2
          have htake_lt : (all.take mid).length < m := by
            simp only [List.length_take, List.length_cons, all, mid] at hlen ⊢; omega
          have hdrop_lt : (all.drop mid).length < m := by
            simp only [List.length_drop, List.length_cons, all, mid] at hlen ⊢; omega
          rw [balancedAdd]
          simp only [ArithFormula.toMvPoly, ArithFormula.evalHom]
          change (balancedAdd (all.take mid)).toMvPoly + (balancedAdd (all.drop mid)).toMvPoly = _
          rw [ih _ htake_lt _ rfl, ih _ hdrop_lt _ rfl]
          rw [← List.sum_append, ← List.map_append, List.take_append_drop]

/-- Depth bound for `balancedAdd`: if every summand has depth `≤ D`, the balanced sum has depth
at most `D + ceilLog2 ts.length`. -/
theorem balancedAdd_depth_le {R : Type} [Zero R] {n : Nat} :
    ∀ (ts : List (ArithFormula R n)) (D : Nat),
      (∀ t ∈ ts, t.depth ≤ D) → (balancedAdd ts).depth ≤ D + ceilLog2 ts.length := by
  intro ts
  induction hlen : ts.length using Nat.strong_induction_on generalizing ts with
  | h m ih =>
      intro D hD
      match ts with
      | [] =>
          subst hlen
          simp [balancedAdd, ArithFormula.depth]
      | [t] =>
          subst hlen
          simp only [balancedAdd, List.length_singleton, ceilLog2_one, Nat.add_zero]
          exact hD t (by simp)
      | t1 :: t2 :: rest =>
          set all := t1 :: t2 :: rest
          set mid := all.length / 2
          have hm2 : 2 ≤ m := by
            rw [← hlen]; simp [all]
          have htake_len : (all.take mid).length = mid := by
            simp only [List.length_take, mid]; omega
          have hdrop_len : (all.drop mid).length = m - mid := by
            simp only [List.length_drop, List.length_cons, mid, all] at hlen ⊢; omega
          have htake_lt : (all.take mid).length < m := by
            rw [htake_len]; simp only [mid, all, List.length_cons] at hlen ⊢; omega
          have hdrop_lt : (all.drop mid).length < m := by
            rw [hdrop_len]; simp only [mid, all, List.length_cons] at hlen ⊢; omega
          have h1 := ih _ htake_lt (all.take mid) rfl D
            (fun t ht => hD t (List.mem_of_mem_take ht))
          have h2 := ih _ hdrop_lt (all.drop mid) rfl D
            (fun t ht => hD t (List.mem_of_mem_drop ht))
          have hmid_le : (all.take mid).length ≤ (m + 1) / 2 := by
            rw [htake_len]; simp only [mid, all, List.length_cons] at hlen ⊢; omega
          have hrem_le : (all.drop mid).length ≤ (m + 1) / 2 := by
            rw [hdrop_len]; simp only [mid, all, List.length_cons] at hlen ⊢; omega
          have hc1 : ceilLog2 (all.take mid).length ≤ ceilLog2 ((m + 1) / 2) :=
            ceilLog2_mono hmid_le
          have hc2 : ceilLog2 (all.drop mid).length ≤ ceilLog2 ((m + 1) / 2) :=
            ceilLog2_mono hrem_le
          have hstep := ceilLog2_half_add_one_le hm2
          rw [balancedAdd]
          simp only [ArithFormula.depth]
          change 1 + max (balancedAdd (all.take mid)).depth (balancedAdd (all.drop mid)).depth ≤
            D + ceilLog2 m
          omega

/-- Exact size bound for `balancedAdd`: if `ts` is nonempty and every summand has size `≤ M`, then
`(balancedAdd ts).size ≤ ts.length * M + (ts.length - 1)`. -/
theorem balancedAdd_size_le_nonempty {R : Type} [Zero R] {n : Nat} :
    ∀ (ts : List (ArithFormula R n)) (M : Nat),
      ts ≠ [] → (∀ t ∈ ts, t.size ≤ M) →
        (balancedAdd ts).size ≤ ts.length * M + (ts.length - 1) := by
  intro ts
  induction hlen : ts.length using Nat.strong_induction_on generalizing ts with
  | h m ih =>
      intro M hne hM
      match ts with
      | [] => exact absurd rfl hne
      | [t] =>
          subst hlen
          simp only [balancedAdd, List.length_singleton, Nat.one_mul, Nat.sub_self, Nat.add_zero]
          exact hM t (by simp)
      | t1 :: t2 :: rest =>
          set all := t1 :: t2 :: rest
          set mid := all.length / 2
          have hm2 : 2 ≤ m := by rw [← hlen]; simp [all]
          have htake_len : (all.take mid).length = mid := by
            simp only [List.length_take, mid]; omega
          have hdrop_len : (all.drop mid).length = m - mid := by
            simp only [List.length_drop, List.length_cons, mid, all] at hlen ⊢; omega
          have hmid_pos : 1 ≤ mid := by simp only [mid, all, List.length_cons] at hlen ⊢; omega
          have hrem_pos : 1 ≤ m - mid := by simp only [mid, all, List.length_cons] at hlen ⊢; omega
          have htake_ne : all.take mid ≠ [] := by
            intro h; rw [h] at htake_len; simp at htake_len; omega
          have hdrop_ne : all.drop mid ≠ [] := by
            intro h; rw [h] at hdrop_len; simp at hdrop_len; omega
          have htake_lt : (all.take mid).length < m := by rw [htake_len]; omega
          have hdrop_lt : (all.drop mid).length < m := by rw [hdrop_len]; omega
          have h1 := ih _ htake_lt (all.take mid) rfl M htake_ne
            (fun t ht => hM t (List.mem_of_mem_take ht))
          have h2 := ih _ hdrop_lt (all.drop mid) rfl M hdrop_ne
            (fun t ht => hM t (List.mem_of_mem_drop ht))
          rw [htake_len] at h1
          rw [hdrop_len] at h2
          rw [balancedAdd]
          simp only [ArithFormula.size]
          change 1 + (balancedAdd (all.take mid)).size + (balancedAdd (all.drop mid)).size ≤
            m * M + (m - 1)
          have hmul : mid * M + (m - mid) * M = m * M := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
          omega

/-- General size bound for `balancedAdd` (including the empty list):
`(balancedAdd ts).size ≤ max 1 (ts.length * (M + 1))`. -/
theorem balancedAdd_size_le {R : Type} [Zero R] {n : Nat}
    (ts : List (ArithFormula R n)) (M : Nat) (hM : ∀ t ∈ ts, t.size ≤ M) :
    (balancedAdd ts).size ≤ max 1 (ts.length * (M + 1)) := by
  cases ts with
  | nil => simp [balancedAdd, ArithFormula.size]
  | cons t rest =>
      have h := balancedAdd_size_le_nonempty (t :: rest) M (List.cons_ne_nil _ _) hM
      have hmul : (t :: rest).length * (M + 1) = (t :: rest).length * M + (t :: rest).length := by
        rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Append gates computing `ArithFormula` `f` onto an existing gate list `gs`, returning the
extended gate list and the output wire index. -/
def emitFormula {R : Type} {n : Nat} :
    List (ArithGate R n) → ArithFormula R n → List (ArithGate R n) × Nat
  | gs, .const c => (gs ++ [.const c], gs.length)
  | gs, .var i => (gs ++ [.var i], gs.length)
  | gs, .neg a =>
      let (gs1, ia) := emitFormula gs a
      (gs1 ++ [.neg ia], gs1.length)
  | gs, .add a b =>
      let (gs1, ia) := emitFormula gs a
      let (gs2, ib) := emitFormula gs1 b
      (gs2 ++ [.add ia ib], gs2.length)
  | gs, .sub a b =>
      let (gs1, ia) := emitFormula gs a
      let (gs2, ib) := emitFormula gs1 b
      (gs2 ++ [.sub ia ib], gs2.length)
  | gs, .mul a b =>
      let (gs1, ia) := emitFormula gs a
      let (gs2, ib) := emitFormula gs1 b
      (gs2 ++ [.mul ia ib], gs2.length)

/-- Structural specification of `emitFormula`: preserves prefix gates, adds exactly `f.size`
valid gates, and emits `f` with exact polynomial semantics and exact parallel depth. -/
theorem emitFormula_spec {R : Type} [CommRing R] {n : Nat} (f : ArithFormula R n) :
    ∀ gs : List (ArithGate R n),
      let res := emitFormula gs f
      (∃ suffix : List (ArithGate R n), res.1 = gs ++ suffix ∧ suffix.length = f.size) ∧
      res.2 < res.1.length ∧
      (arithGatesValid 0 gs = true → arithGatesValid 0 res.1 = true) ∧
      wirePoly res.1 res.2 = f.toMvPoly ∧
      wirePDepth res.1 res.2 = f.depth := by
  induction f with
  | const c =>
      intro gs
      refine ⟨⟨[.const c], rfl, rfl⟩, by simp [emitFormula], ?_, ?_, ?_⟩
      · intro hwf
        simp [emitFormula, arithGatesValid_append, hwf, arithGatesValid, ArithGate.valid]
      · simp [emitFormula, wirePoly, wireEvalHom, ArithFormula.toMvPoly, ArithFormula.evalHom]
      · simp [emitFormula, wirePDepth, ArithFormula.depth]
  | var i =>
      intro gs
      refine ⟨⟨[.var i], rfl, rfl⟩, by simp [emitFormula], ?_, ?_, ?_⟩
      · intro hwf
        simp [emitFormula, arithGatesValid_append, hwf, arithGatesValid, ArithGate.valid]
      · simp [emitFormula, wirePoly, wireEvalHom, ArithFormula.toMvPoly, ArithFormula.evalHom]
      · simp [emitFormula, wirePDepth, ArithFormula.depth]
  | neg a iha =>
      intro gs
      have h1 := iha gs
      rcases hp1 : emitFormula gs a with ⟨gs1, ia⟩
      rw [hp1] at h1
      dsimp only at h1
      obtain ⟨⟨suf1, hsuf1, hlen1⟩, hlt1, hwf1, hpol1, hdep1⟩ := h1
      refine ⟨⟨suf1 ++ [.neg ia],
          by simp only [emitFormula, hp1, hsuf1, List.append_assoc],
          by simp [ArithFormula.size, hlen1]; omega⟩,
        by simp [emitFormula, hp1], ?_, ?_, ?_⟩
      · intro hwf
        have hwf1' := hwf1 hwf
        simp [emitFormula, hp1, arithGatesValid_append, hwf1', arithGatesValid, ArithGate.valid,
          hlt1]
      · simp only [emitFormula, hp1, wirePoly, ArithFormula.toMvPoly, ArithFormula.evalHom]
        rw [wireEvalHom]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1, ↓reduceDIte]
        rw [wireEvalHom_append_left _ _ _ _ _ hlt1]
        exact congrArg Neg.neg hpol1
      · simp only [emitFormula, hp1, ArithFormula.depth]
        rw [wirePDepth]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1, ↓reduceDIte]
        rw [wirePDepth_append_left _ _ _ hlt1, hdep1]
  | add a b iha ihb =>
      intro gs
      have h1 := iha gs
      rcases hp1 : emitFormula gs a with ⟨gs1, ia⟩
      rw [hp1] at h1
      dsimp only at h1
      obtain ⟨⟨suf1, hsuf1, hlen1⟩, hlt1, hwf1, hpol1, hdep1⟩ := h1
      have h2 := ihb gs1
      rcases hp2 : emitFormula gs1 b with ⟨gs2, ib⟩
      rw [hp2] at h2
      dsimp only at h2
      obtain ⟨⟨suf2, hsuf2, hlen2⟩, hlt2, hwf2, hpol2, hdep2⟩ := h2
      have hlt1_in2 : ia < gs2.length := by
        rw [hsuf2, List.length_append]; omega
      have hpol1_in2 : wirePoly gs2 ia = a.toMvPoly := by
        rw [hsuf2, wirePoly_append_left gs1 suf2 hlt1, hpol1]
      have hdep1_in2 : wirePDepth gs2 ia = a.depth := by
        rw [hsuf2, wirePDepth_append_left gs1 suf2 _ hlt1, hdep1]
      refine ⟨⟨suf1 ++ suf2 ++ [.add ia ib],
          by simp only [emitFormula, hp1, hp2]; rw [hsuf2, hsuf1]; simp [List.append_assoc],
          by simp [ArithFormula.size, hlen1, hlen2]; omega⟩,
        by simp [emitFormula, hp1, hp2], ?_, ?_, ?_⟩
      · intro hwf
        have hwf2' := hwf2 (hwf1 hwf)
        simp [emitFormula, hp1, hp2, arithGatesValid_append, hwf2', arithGatesValid,
          ArithGate.valid, hlt1_in2, hlt2]
      · simp only [emitFormula, hp1, hp2, wirePoly, ArithFormula.toMvPoly, ArithFormula.evalHom]
        rw [wireEvalHom]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1_in2, hlt2, ↓reduceDIte]
        rw [wireEvalHom_append_left _ _ _ _ _ hlt1_in2,
          wireEvalHom_append_left _ _ _ _ _ hlt2]
        exact congrArg₂ HAdd.hAdd hpol1_in2 hpol2
      · simp only [emitFormula, hp1, hp2, ArithFormula.depth]
        rw [wirePDepth]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1_in2, hlt2, ↓reduceDIte]
        rw [wirePDepth_append_left _ _ _ hlt1_in2, wirePDepth_append_left _ _ _ hlt2,
          hdep1_in2, hdep2]
  | sub a b iha ihb =>
      intro gs
      have h1 := iha gs
      rcases hp1 : emitFormula gs a with ⟨gs1, ia⟩
      rw [hp1] at h1
      dsimp only at h1
      obtain ⟨⟨suf1, hsuf1, hlen1⟩, hlt1, hwf1, hpol1, hdep1⟩ := h1
      have h2 := ihb gs1
      rcases hp2 : emitFormula gs1 b with ⟨gs2, ib⟩
      rw [hp2] at h2
      dsimp only at h2
      obtain ⟨⟨suf2, hsuf2, hlen2⟩, hlt2, hwf2, hpol2, hdep2⟩ := h2
      have hlt1_in2 : ia < gs2.length := by
        rw [hsuf2, List.length_append]; omega
      have hpol1_in2 : wirePoly gs2 ia = a.toMvPoly := by
        rw [hsuf2, wirePoly_append_left gs1 suf2 hlt1, hpol1]
      have hdep1_in2 : wirePDepth gs2 ia = a.depth := by
        rw [hsuf2, wirePDepth_append_left gs1 suf2 _ hlt1, hdep1]
      refine ⟨⟨suf1 ++ suf2 ++ [.sub ia ib],
          by simp only [emitFormula, hp1, hp2]; rw [hsuf2, hsuf1]; simp [List.append_assoc],
          by simp [ArithFormula.size, hlen1, hlen2]; omega⟩,
        by simp [emitFormula, hp1, hp2], ?_, ?_, ?_⟩
      · intro hwf
        have hwf2' := hwf2 (hwf1 hwf)
        simp [emitFormula, hp1, hp2, arithGatesValid_append, hwf2', arithGatesValid,
          ArithGate.valid, hlt1_in2, hlt2]
      · simp only [emitFormula, hp1, hp2, wirePoly, ArithFormula.toMvPoly, ArithFormula.evalHom]
        rw [wireEvalHom]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1_in2, hlt2, ↓reduceDIte]
        rw [wireEvalHom_append_left _ _ _ _ _ hlt1_in2,
          wireEvalHom_append_left _ _ _ _ _ hlt2]
        exact congrArg₂ HSub.hSub hpol1_in2 hpol2
      · simp only [emitFormula, hp1, hp2, ArithFormula.depth]
        rw [wirePDepth]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1_in2, hlt2, ↓reduceDIte]
        rw [wirePDepth_append_left _ _ _ hlt1_in2, wirePDepth_append_left _ _ _ hlt2,
          hdep1_in2, hdep2]
  | mul a b iha ihb =>
      intro gs
      have h1 := iha gs
      rcases hp1 : emitFormula gs a with ⟨gs1, ia⟩
      rw [hp1] at h1
      dsimp only at h1
      obtain ⟨⟨suf1, hsuf1, hlen1⟩, hlt1, hwf1, hpol1, hdep1⟩ := h1
      have h2 := ihb gs1
      rcases hp2 : emitFormula gs1 b with ⟨gs2, ib⟩
      rw [hp2] at h2
      dsimp only at h2
      obtain ⟨⟨suf2, hsuf2, hlen2⟩, hlt2, hwf2, hpol2, hdep2⟩ := h2
      have hlt1_in2 : ia < gs2.length := by
        rw [hsuf2, List.length_append]; omega
      have hpol1_in2 : wirePoly gs2 ia = a.toMvPoly := by
        rw [hsuf2, wirePoly_append_left gs1 suf2 hlt1, hpol1]
      have hdep1_in2 : wirePDepth gs2 ia = a.depth := by
        rw [hsuf2, wirePDepth_append_left gs1 suf2 _ hlt1, hdep1]
      refine ⟨⟨suf1 ++ suf2 ++ [.mul ia ib],
          by simp only [emitFormula, hp1, hp2]; rw [hsuf2, hsuf1]; simp [List.append_assoc],
          by simp [ArithFormula.size, hlen1, hlen2]; omega⟩,
        by simp [emitFormula, hp1, hp2], ?_, ?_, ?_⟩
      · intro hwf
        have hwf2' := hwf2 (hwf1 hwf)
        simp [emitFormula, hp1, hp2, arithGatesValid_append, hwf2', arithGatesValid,
          ArithGate.valid, hlt1_in2, hlt2]
      · simp only [emitFormula, hp1, hp2, wirePoly, ArithFormula.toMvPoly, ArithFormula.evalHom]
        rw [wireEvalHom]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1_in2, hlt2, ↓reduceDIte]
        rw [wireEvalHom_append_left _ _ _ _ _ hlt1_in2,
          wireEvalHom_append_left _ _ _ _ _ hlt2]
        exact congrArg₂ HMul.hMul hpol1_in2 hpol2
      · simp only [emitFormula, hp1, hp2, ArithFormula.depth]
        rw [wirePDepth]
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, hlt1_in2, hlt2, ↓reduceDIte]
        rw [wirePDepth_append_left _ _ _ hlt1_in2, wirePDepth_append_left _ _ _ hlt2,
          hdep1_in2, hdep2]

/-- Compile an `ArithFormula R n` directly into an equivalent well-formed `ArithCircuit R n`. -/
def ArithFormula.toCircuit {R : Type} {n : Nat} (f : ArithFormula R n) : ArithCircuit R n :=
  let res := emitFormula [] f
  ⟨res.1, res.2⟩

/-- `f.toCircuit` is well-formed, has exact size `f.size`, exact parallel depth `f.depth`, and
computes exact polynomial `f.toMvPoly`. -/
theorem ArithFormula.toCircuit_spec {R : Type} [CommRing R] {n : Nat} (f : ArithFormula R n) :
    f.toCircuit.WellFormed = true ∧
    f.toCircuit.size = f.size ∧
    f.toCircuit.pdepth = f.depth ∧
    f.toCircuit.toMvPoly = f.toMvPoly := by
  obtain ⟨⟨suf, hsuf, hlen⟩, hlt, hwf, hpol, hdep⟩ := emitFormula_spec f []
  refine ⟨?_, ?_, hdep, hpol⟩
  · unfold ArithCircuit.WellFormed ArithFormula.toCircuit
    simp [hwf (by rfl : arithGatesValid 0 ([] : List (ArithGate R n)) = true), hlt]
  · simp [ArithCircuit.size, ArithFormula.toCircuit, hsuf, hlen]

/-! ## Section 5: Degree-`≤ 1` Affine Linear Decomposition and Balancing -/

/-- Constant term of wire `v`, equal to its evaluation at the all-zero vector. -/
def affineConst {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (v : Nat) : R :=
  wireEval gates (fun _ => 0) v

/-- Coefficient of variable-gate `w` in the affine expansion of wire `v` (for `wireDeg gates v ≤ 1`).
For any wire of formal degree `0`, every variable-gate coefficient is `0`. -/
def affineCoeff {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (w : Nat) : Nat → R
  | v =>
      match gates[v]? with
      | none => 0
      | some (.const _) => 0
      | some (.var _) => if v == w then 1 else 0
      | some (.neg u) => if _ : u < v then -(affineCoeff gates w u) else 0
      | some (.add u1 u2) =>
          (if _ : u1 < v then affineCoeff gates w u1 else 0) +
          (if _ : u2 < v then affineCoeff gates w u2 else 0)
      | some (.sub u1 u2) =>
          (if _ : u1 < v then affineCoeff gates w u1 else 0) -
          (if _ : u2 < v then affineCoeff gates w u2 else 0)
      | some (.mul u1 u2) =>
          if wireDeg gates u1 == 0 then
            (if _ : u1 < v then affineConst gates u1 else 0) *
            (if _ : u2 < v then affineCoeff gates w u2 else 0)
          else
            (if _ : u1 < v then affineCoeff gates w u1 else 0) *
            (if _ : u2 < v then affineConst gates u2 else 0)

/-- If `wireDeg gates v = 0`, then `affineCoeff gates w v = 0` for every `w`. -/
theorem affineCoeff_eq_zero_of_wireDeg_zero {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (w : Nat) :
    ∀ v : Nat, wireDeg gates v = 0 → affineCoeff gates w v = 0 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hdeg
      rw [affineCoeff]
      rw [wireDeg] at hdeg
      cases hg : gates[v]? with
      | none => rfl
      | some g =>
          rw [hg] at hdeg
          cases g with
          | const _ => rfl
          | var _ => simp at hdeg
          | neg u =>
              dsimp only at hdeg ⊢
              split_ifs with hu
              · simp only [hu, ↓reduceDIte] at hdeg
                rw [ih u hu hdeg, neg_zero]
              · rfl
          | add u1 u2 =>
              dsimp only at hdeg ⊢
              have h1 : (if _ : u1 < v then wireDeg gates u1 else 0) = 0 := by omega
              have h2 : (if _ : u2 < v then wireDeg gates u2 else 0) = 0 := by omega
              have ha : (if _ : u1 < v then affineCoeff gates w u1 else 0) = 0 := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at h1; exact ih u1 hu h1
                · rfl
              have hb : (if _ : u2 < v then affineCoeff gates w u2 else 0) = 0 := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at h2; exact ih u2 hu h2
                · rfl
              rw [ha, hb, add_zero]
          | sub u1 u2 =>
              dsimp only at hdeg ⊢
              have h1 : (if _ : u1 < v then wireDeg gates u1 else 0) = 0 := by omega
              have h2 : (if _ : u2 < v then wireDeg gates u2 else 0) = 0 := by omega
              have ha : (if _ : u1 < v then affineCoeff gates w u1 else 0) = 0 := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at h1; exact ih u1 hu h1
                · rfl
              have hb : (if _ : u2 < v then affineCoeff gates w u2 else 0) = 0 := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at h2; exact ih u2 hu h2
                · rfl
              rw [ha, hb, sub_zero]
          | mul u1 u2 =>
              dsimp only at hdeg ⊢
              have h1 : (if _ : u1 < v then wireDeg gates u1 else 0) = 0 := by omega
              have h2 : (if _ : u2 < v then wireDeg gates u2 else 0) = 0 := by omega
              by_cases hz : wireDeg gates u1 == 0
              · simp only [hz, ↓reduceIte]
                have hb : (if _ : u2 < v then affineCoeff gates w u2 else 0) = 0 := by
                  split_ifs with hu
                  · simp only [hu, ↓reduceDIte] at h2; exact ih u2 hu h2
                  · rfl
                rw [hb, mul_zero]
              · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                have ha : (if _ : u1 < v then affineCoeff gates w u1 else 0) = 0 := by
                  split_ifs with hu
                  · simp only [hu, ↓reduceDIte] at h1; exact ih u1 hu h1
                  · rfl
                rw [ha, zero_mul]

/-- List of pairs `(w, i)` for every `var i` gate at index `w < gates.length`. -/
def varGateList {R : Type} {n : Nat} (gates : List (ArithGate R n)) : List (Nat × Fin n) :=
  (List.range gates.length).filterMap fun w =>
    match gates[w]? with
    | some (ArithGate.var i) => some (w, i)
    | _ => none

/-- `varGateList gates` has length at most `gates.length`. -/
theorem varGateList_length_le {R : Type} {n : Nat} (gates : List (ArithGate R n)) :
    (varGateList gates).length ≤ gates.length := by
  unfold varGateList
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem list_sum_map_eq_zero {α M : Type} [AddCommMonoid M]
    (l : List α) (f : α → M) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, h x (by simp), zero_add]
      exact ih (fun y hy => h y (by simp [hy]))

/-- Helper: summing a list mapped by `fun p => C (f p) * X p.2` is linear in `f`. -/
private theorem list_sum_map_neg {α M : Type} [AddCommGroup M] (l : List α) (f : α → M) :
    (l.map fun x => -(f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

private theorem list_sum_map_add {α M : Type} [AddCommMonoid M] (l : List α) (f g : α → M) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

private theorem list_sum_map_sub {α M : Type} [AddCommGroup M] (l : List α) (f g : α → M) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      abel

private theorem list_sum_map_mul_left {α M : Type} [NonUnitalSemiring M]
    (l : List α) (c : M) (f : α → M) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem list_sum_ite_unique {β M : Type} [AddCommMonoid M]
    (l : List (Nat × β)) (hnd : (l.map Prod.fst).Nodup) (a : Nat) (b : β) (hab : (a, b) ∈ l)
    (g : Nat × β → M) :
    (l.map fun p => if a == p.1 then g p else 0).sum = g (a, b) := by
  induction l with
  | nil => simp at hab
  | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hab with rfl | hmem
      · have hzero : (ps.map fun q => if a == q.1 then g q else 0).sum = 0 :=
          list_sum_map_eq_zero ps _ fun q hq => by
            have hne : a ≠ q.1 := fun heq => hnd.1 ⟨q, hq, heq.symm⟩
            simp [beq_false_of_ne hne]
        rw [hzero, add_zero]
        simp
      · have hne : a ≠ p.1 := fun heq => hnd.1 ⟨(a, b), hmem, heq⟩
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih hnd.2 hmem

/-- The first coordinates of `varGateList gates` are pairwise distinct. -/
theorem varGateList_fst_nodup {R : Type} {n : Nat} (gates : List (ArithGate R n)) :
    ((varGateList gates).map Prod.fst).Nodup := by
  unfold varGateList
  have hsub : ∀ (l : List Nat), l.Nodup →
      ((l.filterMap fun w => match gates[w]? with
        | some (ArithGate.var i) => some (w, i) | _ => none).map Prod.fst).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hnd
        simp only [List.nodup_cons] at hnd
        simp only [List.filterMap_cons]
        cases hx : gates[x]? with
        | none => exact ih hnd.2
        | some g =>
            cases g with
            | var i =>
                simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_filterMap]
                refine ⟨?_, ih hnd.2⟩
                rintro ⟨⟨w, j⟩, ⟨w', hw', hmatch⟩, rfl⟩
                cases hw'' : gates[w']? with
                | none => simp [hw''] at hmatch
                | some g' =>
                    cases g' <;> simp [hw''] at hmatch
                    rcases hmatch with ⟨rfl, _⟩
                    exact hnd.1 hw'
            | const _ | neg _ | add _ _ | sub _ _ | mul _ _ => exact ih hnd.2
  exact hsub (List.range gates.length) List.nodup_range

/-- Membership characterization for `varGateList`. -/
theorem mem_varGateList_of_getElem? {R : Type} {n : Nat} (gates : List (ArithGate R n))
    {v : Nat} {i : Fin n} (hv : v < gates.length) (hg : gates[v]? = some (.var i)) :
    (v, i) ∈ varGateList gates := by
  unfold varGateList
  simp only [List.mem_filterMap, List.mem_range]
  exact ⟨v, hv, by rw [hg]⟩

/-- **Exact Degree-`≤ 1` Affine Decomposition (`wirePoly_eq_affineDecomp`):**
Every wire `v < gates.length` with formal syntactic degree `wireDeg gates v ≤ 1` evaluates to the
exact affine linear polynomial given by `affineConst` and `affineCoeff`. -/
theorem wirePoly_eq_affineDecomp {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) :
    ∀ v : Nat, v < gates.length → wireDeg gates v ≤ 1 →
      wirePoly gates v =
        MvPolynomial.C (affineConst gates v) +
        ((varGateList gates).map fun p =>
          MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv hdeg
      have hnd := varGateList_fst_nodup gates
      cases hg : gates[v]? with
      | none =>
          have : gates[v]? = some gates[v] := List.getElem?_eq_getElem hv
          rw [this] at hg
          cases hg
      | some g =>
          cases g with
          | const c =>
              have hsum : ((varGateList gates).map fun p =>
                  MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum = 0 :=
                list_sum_map_eq_zero _ _ fun p _ => by rw [affineCoeff, hg]; simp
              rw [hsum, add_zero]
              simp [wirePoly, affineConst, wireEval, wireEvalHom, hg]
          | var i =>
              have hmem : (v, i) ∈ varGateList gates := mem_varGateList_of_getElem? gates hv hg
              have hsum : ((varGateList gates).map fun p =>
                  MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum =
                  MvPolynomial.X i := by
                have hrew : ((varGateList gates).map fun p =>
                    MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2) =
                    ((varGateList gates).map fun p =>
                      if v == p.1 then MvPolynomial.X p.2 else 0) := by
                  apply List.map_congr_left
                  intro p _
                  rw [affineCoeff, hg]
                  split_ifs <;> simp
                rw [hrew]
                exact list_sum_ite_unique (varGateList gates) hnd v i hmem (fun p => MvPolynomial.X p.2)
              rw [hsum]
              simp [wirePoly, affineConst, wireEval, wireEvalHom, hg]
          | neg u =>
              rw [wireDeg, hg] at hdeg
              by_cases hu : u < v
              · simp only [hu, ↓reduceDIte] at hdeg
                have ihu := ih u hu (lt_trans hu hv) hdeg
                have hwp : wirePoly gates v = -(wirePoly gates u) := by
                  unfold wirePoly; conv_lhs => rw [wireEvalHom]
                  simp [hg, hu]
                have hac : affineConst gates v = -(affineConst gates u) := by
                  unfold affineConst wireEval; conv_lhs => rw [wireEvalHom]
                  simp [hg, hu]
                have hsum : ((varGateList gates).map fun p =>
                    MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum =
                    -((varGateList gates).map fun p =>
                      MvPolynomial.C (affineCoeff gates p.1 u) * MvPolynomial.X p.2).sum := by
                  rw [← list_sum_map_neg]
                  congr 1
                  apply List.map_congr_left
                  intro p _
                  rw [affineCoeff, hg]
                  simp [hu]
                rw [hwp, ihu, hac, hsum, map_neg]
                ring
              · have hsum : ((varGateList gates).map fun p =>
                    MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum = 0 :=
                  list_sum_map_eq_zero _ _ fun p _ => by rw [affineCoeff, hg]; simp [hu]
                rw [hsum, add_zero]
                unfold wirePoly affineConst wireEval
                conv_lhs => rw [wireEvalHom]
                conv_rhs => rw [wireEvalHom]
                simp [hg, hu]
          | add u1 u2 =>
              rw [wireDeg, hg] at hdeg
              have h1 : (if _ : u1 < v then wirePoly gates u1 else 0) =
                  MvPolynomial.C (if _ : u1 < v then affineConst gates u1 else 0) +
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u1 < v then affineCoeff gates p.1 u1 else 0) *
                      MvPolynomial.X p.2).sum := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdeg
                  exact ih u1 hu (lt_trans hu hv) ((le_max_left _ _).trans hdeg)
                · simp
              have h2 : (if _ : u2 < v then wirePoly gates u2 else 0) =
                  MvPolynomial.C (if _ : u2 < v then affineConst gates u2 else 0) +
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u2 < v then affineCoeff gates p.1 u2 else 0) *
                      MvPolynomial.X p.2).sum := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdeg
                  exact ih u2 hu (lt_trans hu hv) ((le_max_right _ _).trans hdeg)
                · simp
              have hwp : wirePoly gates v =
                  (if _ : u1 < v then wirePoly gates u1 else 0) +
                  (if _ : u2 < v then wirePoly gates u2 else 0) := by
                unfold wirePoly; conv_lhs => rw [wireEvalHom]
                simp [hg]
              have hac : affineConst gates v =
                  (if _ : u1 < v then affineConst gates u1 else 0) +
                  (if _ : u2 < v then affineConst gates u2 else 0) := by
                unfold affineConst wireEval; conv_lhs => rw [wireEvalHom]
                simp [hg]
              have hsum : ((varGateList gates).map fun p =>
                  MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum =
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u1 < v then affineCoeff gates p.1 u1 else 0) *
                      MvPolynomial.X p.2).sum +
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u2 < v then affineCoeff gates p.1 u2 else 0) *
                      MvPolynomial.X p.2).sum := by
                rw [← list_sum_map_add]
                congr 1
                apply List.map_congr_left
                intro p _
                rw [affineCoeff, hg, map_add, add_mul]
              rw [hwp, h1, h2, hac, hsum, map_add]
              ring
          | sub u1 u2 =>
              rw [wireDeg, hg] at hdeg
              have h1 : (if _ : u1 < v then wirePoly gates u1 else 0) =
                  MvPolynomial.C (if _ : u1 < v then affineConst gates u1 else 0) +
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u1 < v then affineCoeff gates p.1 u1 else 0) *
                      MvPolynomial.X p.2).sum := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdeg
                  exact ih u1 hu (lt_trans hu hv) ((le_max_left _ _).trans hdeg)
                · simp
              have h2 : (if _ : u2 < v then wirePoly gates u2 else 0) =
                  MvPolynomial.C (if _ : u2 < v then affineConst gates u2 else 0) +
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u2 < v then affineCoeff gates p.1 u2 else 0) *
                      MvPolynomial.X p.2).sum := by
                split_ifs with hu
                · simp only [hu, ↓reduceDIte] at hdeg
                  exact ih u2 hu (lt_trans hu hv) ((le_max_right _ _).trans hdeg)
                · simp
              have hwp : wirePoly gates v =
                  (if _ : u1 < v then wirePoly gates u1 else 0) -
                  (if _ : u2 < v then wirePoly gates u2 else 0) := by
                unfold wirePoly; conv_lhs => rw [wireEvalHom]
                simp [hg]
              have hac : affineConst gates v =
                  (if _ : u1 < v then affineConst gates u1 else 0) -
                  (if _ : u2 < v then affineConst gates u2 else 0) := by
                unfold affineConst wireEval; conv_lhs => rw [wireEvalHom]
                simp [hg]
              have hsum : ((varGateList gates).map fun p =>
                  MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum =
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u1 < v then affineCoeff gates p.1 u1 else 0) *
                      MvPolynomial.X p.2).sum -
                  ((varGateList gates).map fun p =>
                    MvPolynomial.C (if _ : u2 < v then affineCoeff gates p.1 u2 else 0) *
                      MvPolynomial.X p.2).sum := by
                rw [← list_sum_map_sub]
                congr 1
                apply List.map_congr_left
                intro p _
                rw [affineCoeff, hg, map_sub, sub_mul]
              rw [hwp, h1, h2, hac, hsum, map_sub]
              ring
          | mul u1 u2 =>
              rw [wireDeg, hg] at hdeg
              have hwp : wirePoly gates v =
                  (if _ : u1 < v then wirePoly gates u1 else 0) *
                  (if _ : u2 < v then wirePoly gates u2 else 0) := by
                unfold wirePoly; conv_lhs => rw [wireEvalHom]
                simp [hg]
              have hac : affineConst gates v =
                  (if _ : u1 < v then affineConst gates u1 else 0) *
                  (if _ : u2 < v then affineConst gates u2 else 0) := by
                unfold affineConst wireEval; conv_lhs => rw [wireEvalHom]
                simp [hg]
              by_cases hz : wireDeg gates u1 == 0
              · have hz1 : wireDeg gates u1 = 0 := beq_iff_eq.mp hz
                have hc1 : (if _ : u1 < v then wirePoly gates u1 else 0) =
                    MvPolynomial.C (if _ : u1 < v then affineConst gates u1 else 0) := by
                  split_ifs with hu
                  · exact wirePoly_eq_C_of_wireDeg_zero gates u1 hz1
                  · simp
                have h2 : (if _ : u2 < v then wirePoly gates u2 else 0) =
                    MvPolynomial.C (if _ : u2 < v then affineConst gates u2 else 0) +
                    ((varGateList gates).map fun p =>
                      MvPolynomial.C (if _ : u2 < v then affineCoeff gates p.1 u2 else 0) *
                        MvPolynomial.X p.2).sum := by
                  split_ifs with hu
                  · have hdeg2 : wireDeg gates u2 ≤ 1 := by
                      dsimp only at hdeg
                      simp only [hu, ↓reduceDIte] at hdeg
                      omega
                    exact ih u2 hu (lt_trans hu hv) hdeg2
                  · simp
                have hsum : ((varGateList gates).map fun p =>
                    MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum =
                    MvPolynomial.C (if _ : u1 < v then affineConst gates u1 else 0) *
                    ((varGateList gates).map fun p =>
                      MvPolynomial.C (if _ : u2 < v then affineCoeff gates p.1 u2 else 0) *
                        MvPolynomial.X p.2).sum := by
                  rw [← list_sum_map_mul_left]
                  congr 1
                  apply List.map_congr_left
                  intro p _
                  rw [affineCoeff, hg]
                  simp only [hz, ↓reduceIte, map_mul]
                  ring
                rw [hwp, hc1, h2, hac, hsum, map_mul]
                ring
              · by_cases hu1 : u1 < v
                · have hdeg1 : wireDeg gates u1 ≤ 1 := by
                    dsimp only at hdeg
                    simp only [hu1, ↓reduceDIte] at hdeg
                    omega
                  have h1 := ih u1 hu1 (lt_trans hu1 hv) hdeg1
                  have hc2 : (if _ : u2 < v then wirePoly gates u2 else 0) =
                      MvPolynomial.C (if _ : u2 < v then affineConst gates u2 else 0) := by
                    split_ifs with hu2
                    · have hne1 : wireDeg gates u1 ≠ 0 := fun h0 => hz (beq_iff_eq.mpr h0)
                      have hz2 : wireDeg gates u2 = 0 := by
                        dsimp only at hdeg
                        simp only [hu1, hu2, ↓reduceDIte] at hdeg
                        omega
                      exact wirePoly_eq_C_of_wireDeg_zero gates u2 hz2
                    · simp
                  rw [hwp, hac]
                  simp only [hu1, ↓reduceDIte]
                  rw [h1, hc2]
                  have hsum : ((varGateList gates).map fun p =>
                      MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum =
                      MvPolynomial.C (if _ : u2 < v then affineConst gates u2 else 0) *
                      ((varGateList gates).map fun p =>
                        MvPolynomial.C (affineCoeff gates p.1 u1) * MvPolynomial.X p.2).sum := by
                    rw [← list_sum_map_mul_left]
                    congr 1
                    apply List.map_congr_left
                    intro p _
                    rw [affineCoeff, hg]
                    simp only [hz, Bool.false_eq_true, ↓reduceIte, hu1, ↓reduceDIte, map_mul]
                    ring
                  rw [hsum, map_mul]
                  ring
                · have hsum : ((varGateList gates).map fun p =>
                      MvPolynomial.C (affineCoeff gates p.1 v) * MvPolynomial.X p.2).sum = 0 :=
                    list_sum_map_eq_zero _ _ fun p _ => by rw [affineCoeff, hg]; simp [hz, hu1]
                  rw [hwp, hac, hsum]
                  simp [hu1]

/-- Balanced formula for any wire `v` of formal degree `≤ 1`:
`const (affineConst gates v) + ∑_{(w, i) ∈ varGateList gates} const (affineCoeff gates w v) * var i`,
summed via `balancedAdd`. -/
def linearBalanceFormula {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) (v : Nat) : ArithFormula R n :=
  balancedAdd
    (.const (affineConst gates v) ::
      (varGateList gates).map fun p => .mul (.const (affineCoeff gates p.1 v)) (.var p.2))

/-- Exact specification of `linearBalanceFormula`: semantic equality, depth `≤ 1 + ceilLog2 (S + 1)`,
and formula size `≤ 4 * (S + 1)`. -/
theorem linearBalanceFormula_spec {R : Type} [CommRing R] {n : Nat}
    (gates : List (ArithGate R n)) {v : Nat} (hv : v < gates.length) (hdeg : wireDeg gates v ≤ 1) :
    (linearBalanceFormula gates v).toMvPoly = wirePoly gates v ∧
    (linearBalanceFormula gates v).depth ≤ 1 + ceilLog2 (gates.length + 1) ∧
    (linearBalanceFormula gates v).size ≤ 4 * (gates.length + 1) := by
  set terms : List (ArithFormula R n) :=
    .const (affineConst gates v) ::
      (varGateList gates).map fun p => .mul (.const (affineCoeff gates p.1 v)) (.var p.2)
  have hlen : terms.length ≤ gates.length + 1 := by
    simp only [terms, List.length_cons, List.length_map]
    exact Nat.succ_le_succ (varGateList_length_le gates)
  have hpol : (linearBalanceFormula gates v).toMvPoly = wirePoly gates v := by
    unfold linearBalanceFormula
    rw [balancedAdd_toMvPoly]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      ArithFormula.toMvPoly, ArithFormula.evalHom]
    exact (wirePoly_eq_affineDecomp gates v hv hdeg).symm
  have hdep : (linearBalanceFormula gates v).depth ≤ 1 + ceilLog2 (gates.length + 1) := by
    unfold linearBalanceFormula
    change (balancedAdd terms).depth ≤ 1 + ceilLog2 (gates.length + 1)
    have hd : ∀ t ∈ terms, t.depth ≤ 1 := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · simp [ArithFormula.depth]
      · rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
        simp [ArithFormula.depth]
    exact (balancedAdd_depth_le terms 1 hd).trans (Nat.add_le_add_left (ceilLog2_mono hlen) 1)
  have hsz : (linearBalanceFormula gates v).size ≤ 4 * (gates.length + 1) := by
    unfold linearBalanceFormula
    change (balancedAdd terms).size ≤ 4 * (gates.length + 1)
    have hs : ∀ t ∈ terms, t.size ≤ 3 := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · simp [ArithFormula.size]
      · rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
        simp [ArithFormula.size]
    have hb := balancedAdd_size_le_nonempty terms 3 (List.cons_ne_nil _ _) hs
    omega
  exact ⟨hpol, hdep, hsz⟩

end PNP.Hyafil79
