/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PV76BoundedFanInCircuitSimCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Paterson–Valiant (1976): Circuit Size Is Nonlinear in Depth

This module assembles the headline theorems of M. S. Paterson and L. G. Valiant,
*"Circuit size is nonlinear in depth"*, *Theoretical Computer Science* 2(3):397–400, 1976
(`doi:10.1016/0304-3975(76)90090-6`), together with sharpness witnesses and contrasts.

## Main theorems

1. **Depth compression (`pv76_circuit_depth_le_size_div_log`):**
   Every Boolean function `f : (Fin n → Bool) → Bool` computable by a fan-in-2 Boolean circuit
   of size `C ≥ 4` is computable by a fan-in-2 Boolean circuit of depth
   `≤ 160 * C / Nat.log 2 C`.
2. **Circuit size is nonlinear in depth (`pv76_circuit_size_nonlinear_in_depth`):**
   Every Boolean function `f` whose minimum fan-in-2 circuit depth `D = minCircuitDepth f`
   satisfies `D ≥ 4` requires fan-in-2 circuit size `C` obeying
   `D * Nat.log 2 D ≤ 160 * C` (`C(f) = Ω(D(f) log D(f))`).
3. **Linear size implies sublinear depth (`pv76_linear_size_implies_sublinear_depth`):**
   For every `n ≥ 4` and `k ≥ 1`, every Boolean function computable in linear size `≤ k * n`
   is computable in sublinear depth `≤ 160 * (k * n) / Nat.log 2 n` (establishing the classic
   `O(n / log n)` barrier against proving `ω(n)` size lower bounds via depth lower bounds).
4. **Explicit sequential-chain compression witness (`pv76_sequential_chain_witness`):**
   An explicit left-folded XOR chain circuit `xorChainCircuit n` of exact size `n - 1` and
   exact depth `n - 1` (computing `parityFun n`), compressed by PV76 to depth
   `≤ 160 * (n - 1) / Nat.log 2 (n - 1)` and by an associative binary XOR tree to depth
   `≤ Nat.log 2 n + 1`.
5. **Shannon counting contrast (`pv76_shannon_depth_size_contrast`):**
   For every `n ≥ 12`, there exists a Boolean function `f : (Fin n → Bool) → Bool`
   simultaneously requiring circuit size `> 2 ^ n / (4 * n)` and circuit depth
   `≥ n - Nat.log 2 n - 4`, while every Boolean function has depth `≤ 2 * n` via Shannon
   expansion (`shannon_expansion_depth_le`).
6. **Formula versus DAG gap (`pv76_formula_vs_dag_depth_contrast`):**
   Packages Spira's `O(log L)` formula depth balancing (`≤ 4 * Nat.log 2 L + 11`) beside
   Paterson–Valiant's `O(C / log C)` general-DAG depth compression (`≤ 160 * C / Nat.log 2 C`).
-/

namespace PNP

namespace PV76CircuitSizeNonlinearDepthTheorem

open PNP.BSIWGraphPebblingHardDAGCore
open PNP.PV76DAGSeparatorAndDepthCore
open PNP.PV76BoundedFanInCircuitSimCore

/-! ## Section 1: Circuit realizability, padding, and minimum size/depth -/

/-- A fan-in-2 circuit `c` computes a Boolean function `f : (Fin n → Bool) → Bool`. -/
def Computes {n : Nat} (c : FanIn2Circuit n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, c.eval x = f x

/-- `HasCircuitSize f s`: `f` is computable by a fan-in-2 circuit of size at most `s`. -/
def HasCircuitSize {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∃ c : FanIn2Circuit n, c.size ≤ s ∧ Computes c f

/-- `HasCircuitDepth f d`: `f` is computable by a fan-in-2 circuit of depth at most `d`. -/
def HasCircuitDepth {n : Nat} (f : (Fin n → Bool) → Bool) (d : Nat) : Prop :=
  ∃ c : FanIn2Circuit n, c.depth ≤ d ∧ Computes c f

/-- Pad a fan-in-2 circuit `c` with unused dummy gates up to exact size `M ≥ c.size`,
preserving exact evaluation on all inputs. -/
def padCircuit {n : Nat} (c : FanIn2Circuit n) (M : Nat) (hM : c.size ≤ M) :
    FanIn2Circuit n where
  size := M
  gates := fun i =>
    if i < c.size then c.gates i else ⟨.constFalse, .const false, .const false⟩
  acyclic := by
    intro i _
    by_cases hi : i < c.size
    · simp only [hi, ↓reduceIte]
      exact c.acyclic i hi
    · simp only [hi, ↓reduceIte]
      exact ⟨trivial, trivial⟩
  out := c.out
  out_valid := c.out_valid.mono hM

/-- Padding preserves gate evaluation on every original gate `i < c.size`. -/
theorem padCircuit_evalGate {n : Nat} (c : FanIn2Circuit n) (M : Nat) (hM : c.size ≤ M)
    (x : Fin n → Bool) (i : Nat) (hi : i < c.size) :
    (padCircuit c M hM).evalGate x i = c.evalGate x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      have hiM : i < (padCircuit c M hM).size := lt_of_lt_of_le hi hM
      rw [(padCircuit c M hM).evalGate_eq x hiM, c.evalGate_eq x hi]
      have hg : (padCircuit c M hM).gates i = c.gates i := by
        dsimp [padCircuit]; simp [hi]
      rw [hg]
      have hwire : ∀ (w : Wire n), w.ValidBefore i →
          (padCircuit c M hM).evalWire x w = c.evalWire x w := by
        intro w hw
        cases w with
        | const _ => rfl
        | inp _ => rfl
        | gate g =>
            simp only [Wire.ValidBefore] at hw
            exact ih g hw (lt_trans hw hi)
      have hac := c.acyclic i hi
      rw [hwire _ hac.1, hwire _ hac.2]

/-- Padding preserves the exact Boolean function computed by `c`. -/
theorem padCircuit_eval {n : Nat} (c : FanIn2Circuit n) (M : Nat) (hM : c.size ≤ M)
    (x : Fin n → Bool) : (padCircuit c M hM).eval x = c.eval x := by
  have hv := c.out_valid
  change (padCircuit c M hM).evalWire x c.out = c.evalWire x c.out
  cases h : c.out with
  | const _ => rfl
  | inp _ => rfl
  | gate g =>
      rw [h] at hv
      simp only [Wire.ValidBefore] at hv
      exact padCircuit_evalGate c M hM x g hv

/-- Constructive Shannon expansion of an `n`-variable Boolean function into a binary formula
of depth at most `2 * n` (built by recursing on the number of active input coordinates `k`). -/
def shannonFormulaAux {n : Nat} : (k : Nat) → k ≤ n → ((Fin n → Bool) → Bool) → BinFormula n
  | 0, _, f => .const (f (fun _ => false))
  | k + 1, hk, f =>
      let idx : Fin n := ⟨k, hk⟩
      let fT : (Fin n → Bool) → Bool := fun x => f (fun j => if j = idx then true else x j)
      let fF : (Fin n → Bool) → Bool := fun x => f (fun j => if j = idx then false else x j)
      BinFormula.ite (.inp idx) (shannonFormulaAux k (by omega) fT)
        (shannonFormulaAux k (by omega) fF)

/-- Depth bound for `shannonFormulaAux k`: at most `2 * k`. -/
theorem shannonFormulaAux_depth {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f : (Fin n → Bool) → Bool),
      (shannonFormulaAux k hk f).depth ≤ 2 * k := by
  intro k
  induction k with
  | zero => intro _ _; simp [shannonFormulaAux, BinFormula.depth]
  | succ k ih =>
      intro hk f
      simp only [shannonFormulaAux, BinFormula.depth_ite, BinFormula.depth]
      have h1 := ih (by omega) (fun x => f (fun j => if j = ⟨k, hk⟩ then true else x j))
      have h2 := ih (by omega) (fun x => f (fun j => if j = ⟨k, hk⟩ then false else x j))
      omega

/-- Evaluation of `shannonFormulaAux k` agrees with `f` on every input `x` that is `false` on
all coordinates `≥ k`. -/
theorem shannonFormulaAux_eval {n : Nat} :
    ∀ (k : Nat) (hk : k ≤ n) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool),
      (∀ j : Fin n, k ≤ j.val → x j = false) → (shannonFormulaAux k hk f).eval x = f x := by
  intro k
  induction k with
  | zero =>
      intro _ f x hx
      simp only [shannonFormulaAux, BinFormula.eval]
      congr 1
      funext j
      exact (hx j (Nat.zero_le _)).symm
  | succ k ih =>
      intro hk f x hx
      simp only [shannonFormulaAux, BinFormula.eval_ite, BinFormula.eval]
      let x0 : Fin n → Bool := fun j => if j = ⟨k, hk⟩ then false else x j
      have hx0 : ∀ j : Fin n, k ≤ j.val → x0 j = false := by
        intro j hj
        by_cases hjk : j = ⟨k, hk⟩
        · simp [x0, hjk]
        · have hjgt : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun h => hjk (Fin.ext h)
            omega
          simp [x0, hjk, hx j hjgt]
      by_cases hxk : x ⟨k, hk⟩ = true
      · simp only [hxk, ↓reduceIte]
        have hsub : (shannonFormulaAux k (by omega)
            (fun y => f (fun j => if j = ⟨k, hk⟩ then true else y j))).eval x =
            (shannonFormulaAux k (by omega)
              (fun y => f (fun j => if j = ⟨k, hk⟩ then true else y j))).eval x0 := by
          have hind : ∀ (m : Nat) (hm : m ≤ n) (g : (Fin n → Bool) → Bool)
              (u v : Fin n → Bool), (∀ j : Fin n, j.val < m → u j = v j) →
              (shannonFormulaAux m hm g).eval u = (shannonFormulaAux m hm g).eval v := by
            intro m
            induction m with
            | zero => intro _ _ _ _ _; rfl
            | succ m ihm =>
                intro hm g u v huv
                simp only [shannonFormulaAux, BinFormula.eval_ite, BinFormula.eval]
                have hbit : u ⟨m, hm⟩ = v ⟨m, hm⟩ := huv ⟨m, hm⟩ (Nat.lt_succ_self m)
                rw [ihm (by omega) _ u v (fun j hj => huv j (Nat.lt_succ_of_lt hj)),
                  ihm (by omega) _ u v (fun j hj => huv j (Nat.lt_succ_of_lt hj))]
                by_cases h1 : u ⟨m, hm⟩ = true
                · have h2 : v ⟨m, hm⟩ = true := hbit ▸ h1
                  simp [h1, h2]
                · have h1f : u ⟨m, hm⟩ = false := Bool.eq_false_iff.mpr h1
                  have h2f : v ⟨m, hm⟩ = false := hbit ▸ h1f
                  simp [h1f, h2f]
          apply hind k (by omega) _ x x0
          intro j hj
          have hne : j ≠ ⟨k, hk⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [x0, hne]
        rw [hsub, ih (by omega) _ x0 hx0]
        congr 1
        funext j
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [hxk]
        · simp [x0, hjk]
      · have hxkf : x ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hxk
        simp only [hxkf, Bool.false_eq_true, ↓reduceIte]
        have hx_le : ∀ j : Fin n, k ≤ j.val → x j = false := by
          intro j hj
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk; exact hxkf
          · have : j.val ≠ k := fun h => hjk (Fin.ext h)
            exact hx j (by omega)
        rw [ih (by omega) _ x hx_le]
        congr 1
        funext j
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp [hxkf]
        · simp [hjk]

/-- **Universal Shannon expansion:** every Boolean function `f : (Fin n → Bool) → Bool` is
computable by a fan-in-2 Boolean circuit of depth at most `2 * n`. -/
theorem shannon_expansion_depth_le {n : Nat} (f : (Fin n → Bool) → Bool) :
    HasCircuitDepth f (2 * n) := by
  let φ := shannonFormulaAux n (le_refl n) f
  refine ⟨φ.toCircuit, ?_, ?_⟩
  · rw [φ.toCircuit_depth]
    exact shannonFormulaAux_depth n (le_refl n) f
  · intro x
    rw [φ.toCircuit_eval]
    exact shannonFormulaAux_eval n (le_refl n) f x (fun j hj => by omega)

/-- Every Boolean function on `n` bits is computable by some fan-in-2 circuit. -/
theorem exists_circuit_of_bool_fun {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ s, HasCircuitSize f s := by
  obtain ⟨c, _, hc⟩ := shannon_expansion_depth_le f
  exact ⟨c.size, c, le_refl c.size, hc⟩

/-- Every Boolean function on `n` bits is computable in some finite depth. -/
theorem exists_depth_of_bool_fun {n : Nat} (f : (Fin n → Bool) → Bool) :
    ∃ d, HasCircuitDepth f d :=
  ⟨2 * n, shannon_expansion_depth_le f⟩

/-- Minimum fan-in-2 circuit size `C(f)` of a Boolean function `f : (Fin n → Bool) → Bool`. -/
noncomputable def minCircuitSize {n : Nat} (f : (Fin n → Bool) → Bool) : Nat := by
  classical
  exact Nat.find (exists_circuit_of_bool_fun f)

/-- Minimum fan-in-2 circuit depth `D(f)` of a Boolean function `f : (Fin n → Bool) → Bool`. -/
noncomputable def minCircuitDepth {n : Nat} (f : (Fin n → Bool) → Bool) : Nat := by
  classical
  exact Nat.find (exists_depth_of_bool_fun f)

/-- `minCircuitSize f` is achieved by a fan-in-2 circuit computing `f`. -/
theorem minCircuitSize_spec {n : Nat} (f : (Fin n → Bool) → Bool) :
    HasCircuitSize f (minCircuitSize f) := by
  classical
  exact Nat.find_spec (exists_circuit_of_bool_fun f)

/-- Every circuit computing `f` has size at least `minCircuitSize f`. -/
theorem minCircuitSize_le {n : Nat} {f : (Fin n → Bool) → Bool} {c : FanIn2Circuit n}
    (hc : Computes c f) : minCircuitSize f ≤ c.size := by
  classical
  exact Nat.find_min' (exists_circuit_of_bool_fun f) ⟨c, le_refl c.size, hc⟩

/-- `minCircuitDepth f` is achieved by a fan-in-2 circuit computing `f`. -/
theorem minCircuitDepth_spec {n : Nat} (f : (Fin n → Bool) → Bool) :
    HasCircuitDepth f (minCircuitDepth f) := by
  classical
  exact Nat.find_spec (exists_depth_of_bool_fun f)

/-- Every circuit computing `f` has depth at least `minCircuitDepth f`. -/
theorem minCircuitDepth_le {n : Nat} {f : (Fin n → Bool) → Bool} {c : FanIn2Circuit n}
    (hc : Computes c f) : minCircuitDepth f ≤ c.depth := by
  classical
  exact Nat.find_min' (exists_depth_of_bool_fun f) ⟨c, le_refl c.depth, hc⟩

/-- Minimum depth never exceeds minimum size: `D(f) ≤ C(f)`. -/
theorem minCircuitDepth_le_minCircuitSize {n : Nat} (f : (Fin n → Bool) → Bool) :
    minCircuitDepth f ≤ minCircuitSize f := by
  obtain ⟨c, hsz, hc⟩ := minCircuitSize_spec f
  exact le_trans (minCircuitDepth_le hc) (le_trans c.depth_le_size hsz)

/-- Minimum depth of every `n`-variable Boolean function is at most `2 * n`. -/
theorem minCircuitDepth_le_two_mul {n : Nat} (f : (Fin n → Bool) → Bool) :
    minCircuitDepth f ≤ 2 * n := by
  obtain ⟨c, hd, hc⟩ := shannon_expansion_depth_le f
  exact le_trans (minCircuitDepth_le hc) hd

/-! ## Section 2: Paterson–Valiant (1976) headline theorems -/

/-- **Flagship Theorem 1 (Paterson–Valiant 1976, depth compression):**
every Boolean function `f : (Fin n → Bool) → Bool` computable by a fan-in-2 Boolean circuit
`c` of size `C = c.size ≥ 4` is computable by a fan-in-2 Boolean circuit `c'` of depth
`c'.depth ≤ 160 * C / Nat.log 2 C`. -/
theorem pv76_circuit_depth_le_size_div_log {n : Nat} {f : (Fin n → Bool) → Bool}
    (c : FanIn2Circuit n) (hc : Computes c f) (hC : 4 ≤ c.size) :
    ∃ c' : FanIn2Circuit n, c'.depth ≤ 160 * c.size / Nat.log 2 c.size ∧ Computes c' f := by
  set C := c.size
  set k := Nat.log 2 C
  have hwin : ∀ g, g < C → PVWin (circuitToIdxDAG c) ∅ g (75 * C / k) := fun g hg =>
    pv76_pebble_game_size_div_log (circuitToIdxDAG c) (circuitToIdxDAG_preds_length_le_two c)
      hC g hg
  obtain ⟨c', hd, hev⟩ := pv_game_to_depth_circuit c (75 * C / k) hwin
  refine ⟨c', ?_, fun x => (hev x).trans (hc x)⟩
  have hk_pos : 0 < k := by
    have := Nat.log_mono_right (b := 2) hC
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  have h2 : 2 * (75 * C / k) ≤ 150 * C / k := by
    have h := div_add_div_le_add_div (75 * C) (75 * C) k
    have hsum : 75 * C + 75 * C = 150 * C := by ring
    rw [hsum] at h
    omega
  have h1 : 1 ≤ 10 * C / k := by
    rw [Nat.le_div_iff_mul_le hk_pos]
    have hlt : k < C := Nat.log_lt_self 2 (by omega)
    omega
  have hcomb := div_add_div_le_add_div (150 * C) (10 * C) k
  have hsum160 : 150 * C + 10 * C = 160 * C := by ring
  rw [hsum160] at hcomb
  omega

/-- Minimum-measure form of `pv76_circuit_depth_le_size_div_log`: if `4 ≤ minCircuitSize f`,
then `minCircuitDepth f ≤ 160 * minCircuitSize f / Nat.log 2 (minCircuitSize f)`. -/
theorem pv76_minCircuitDepth_le_size_div_log {n : Nat} (f : (Fin n → Bool) → Bool)
    (hC : 4 ≤ minCircuitSize f) :
    minCircuitDepth f ≤ 160 * minCircuitSize f / Nat.log 2 (minCircuitSize f) := by
  obtain ⟨c, hsz, hc⟩ := minCircuitSize_spec f
  have hc_ge : minCircuitSize f ≤ c.size := minCircuitSize_le hc
  have hceq : c.size = minCircuitSize f := by omega
  obtain ⟨c', hd, hc'⟩ := pv76_circuit_depth_le_size_div_log c hc (by omega)
  rw [hceq] at hd
  exact le_trans (minCircuitDepth_le hc') hd

/-- **Flagship Theorem 2 (Paterson–Valiant 1976 — circuit size is nonlinear in depth):**
for every Boolean function `f : (Fin n → Bool) → Bool` with minimum fan-in-2 circuit depth
`D = minCircuitDepth f ≥ 4`, every fan-in-2 circuit `c` computing `f` satisfies
`D * Nat.log 2 D ≤ 160 * c.size` (equivalently `C(f) = Ω(D(f) log D(f))`). -/
theorem pv76_circuit_size_nonlinear_in_depth {n : Nat} (f : (Fin n → Bool) → Bool)
    (hD : 4 ≤ minCircuitDepth f) (c : FanIn2Circuit n) (hc : Computes c f) :
    minCircuitDepth f * Nat.log 2 (minCircuitDepth f) ≤ 160 * c.size := by
  have hDC : minCircuitDepth f ≤ c.size := le_trans (minCircuitDepth_le hc) c.depth_le_size
  have hC4 : 4 ≤ c.size := le_trans hD hDC
  obtain ⟨c', hd, hc'⟩ := pv76_circuit_depth_le_size_div_log c hc hC4
  have hDle : minCircuitDepth f ≤ 160 * c.size / Nat.log 2 c.size :=
    le_trans (minCircuitDepth_le hc') hd
  have hk_pos : 0 < Nat.log 2 c.size := by
    have := Nat.log_mono_right (b := 2) hC4
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  have hmul : minCircuitDepth f * Nat.log 2 c.size ≤ 160 * c.size :=
    (Nat.le_div_iff_mul_le hk_pos).mp hDle
  have hlog_mono : Nat.log 2 (minCircuitDepth f) ≤ Nat.log 2 c.size :=
    Nat.log_mono_right hDC
  exact le_trans (Nat.mul_le_mul_left _ hlog_mono) hmul

/-- Minimum-size form of `pv76_circuit_size_nonlinear_in_depth`:
`minCircuitDepth f * Nat.log 2 (minCircuitDepth f) ≤ 160 * minCircuitSize f`. -/
theorem pv76_minCircuitSize_nonlinear_in_depth {n : Nat} (f : (Fin n → Bool) → Bool)
    (hD : 4 ≤ minCircuitDepth f) :
    minCircuitDepth f * Nat.log 2 (minCircuitDepth f) ≤ 160 * minCircuitSize f := by
  obtain ⟨c, hsz, hc⟩ := minCircuitSize_spec f
  have hnl := pv76_circuit_size_nonlinear_in_depth f hD c hc
  exact le_trans hnl (Nat.mul_le_mul_left 160 hsz)

/-- **Flagship Theorem 3 (linear size implies sublinear depth):**
for every `n ≥ 4`, `k ≥ 1`, and Boolean function `f : (Fin n → Bool) → Bool` computable in
linear circuit size `≤ k * n`, `f` is computable in sublinear depth `≤ 160 * (k * n) / Nat.log 2 n`. -/
theorem pv76_linear_size_implies_sublinear_depth {n k : Nat} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (f : (Fin n → Bool) → Bool) (hlin : HasCircuitSize f (k * n)) :
    HasCircuitDepth f (160 * (k * n) / Nat.log 2 n) := by
  obtain ⟨c, hsz, hc⟩ := hlin
  let cPad := padCircuit c (k * n) hsz
  have hcPad : Computes cPad f := fun x => (padCircuit_eval c (k * n) hsz x).trans (hc x)
  have hkn4 : 4 ≤ k * n := by nlinarith
  obtain ⟨c', hd, hc'⟩ := pv76_circuit_depth_le_size_div_log cPad hcPad hkn4
  have hlog_le : Nat.log 2 n ≤ Nat.log 2 (k * n) := Nat.log_mono_right (by nlinarith)
  have hlog_pos : 0 < Nat.log 2 n := by
    have := Nat.log_mono_right (b := 2) hn
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  refine ⟨c', le_trans hd (Nat.div_le_div_left hlog_le hlog_pos), hc'⟩

/-! ## Section 3: Explicit sequential-chain compression witness -/

/-- Exact parity function on `n` Boolean inputs: XOR of `x 0, …, x (n - 1)`. -/
def parityFun (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

/-- Prefix parity over the first `m ≤ n` coordinates of `x`. -/
def parityPrefix {n : Nat} (x : Fin n → Bool) : (m : Nat) → m ≤ n → Bool
  | 0, _ => false
  | m + 1, hm => xor (parityPrefix x m (by omega)) (x ⟨m, hm⟩)

/-- Safe bit lookup on `Fin n → Bool` returning `false` for out-of-range indices. -/
def bitAt {n : Nat} (x : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then x ⟨i, h⟩ else false

/-- `parityFun n x` agrees with `parityPrefix x n (le_refl n)`. -/
theorem parityFun_eq_parityPrefix (n : Nat) (x : Fin n → Bool) :
    parityFun n x = parityPrefix x n (le_refl n) := by
  have hfold : ∀ (m : Nat) (hm : m ≤ n),
      ((List.range m).map (bitAt x)).foldl xor false = parityPrefix x m hm := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        have hmlt : m < n := by omega
        rw [List.range_succ, List.map_append, List.foldl_append]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          ih (by omega), bitAt, hmlt, ↓reduceDIte]
        rfl
  have hfin : (List.finRange n).map x = (List.range n).map (bitAt x) := by
    apply List.ext_getElem
    · simp
    · intro i h1 _
      simp only [List.length_map, List.length_finRange] at h1
      simp [bitAt, h1]
  have hmap_fold : ∀ (L : List (Fin n)) (a : Bool),
      L.foldl (fun acc i => xor acc (x i)) a = (L.map x).foldl xor a := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons i is ih => intro a; simp [ih]
  rw [parityFun, hmap_fold, hfin]
  exact hfold n (le_refl n)

/-- Explicit sequential left-folded XOR chain circuit of exact size `n - 1` and exact depth
`n - 1` (for `n ≥ 1`), computing `parityFun n`. -/
def xorChainCircuit (n : Nat) (hn : 1 ≤ n) : FanIn2Circuit n where
  size := n - 1
  gates := fun i =>
    if h : i + 1 < n then
      if hi0 : i = 0 then ⟨.xorOp, .inp ⟨0, hn⟩, .inp ⟨1, by omega⟩⟩
      else ⟨.xorOp, .gate (i - 1), .inp ⟨i + 1, h⟩⟩
    else ⟨.constFalse, .const false, .const false⟩
  acyclic := by
    intro i hi
    have hi' : i + 1 < n := by omega
    simp only [hi', ↓reduceDIte]
    split
    · exact ⟨trivial, trivial⟩
    · exact ⟨by simp only [Wire.ValidBefore]; omega, trivial⟩
  out := if n = 1 then .inp ⟨0, hn⟩ else .gate (n - 2)
  out_valid := by
    split
    · trivial
    · simp only [Wire.ValidBefore]; omega

/-- Gate `i < n - 1` of `xorChainCircuit n` computes `parityPrefix x (i + 2)`. -/
theorem xorChainCircuit_evalGate (n : Nat) (hn : 1 ≤ n) (x : Fin n → Bool) :
    ∀ i (hi : i < n - 1),
      (xorChainCircuit n hn).evalGate x i = parityPrefix x (i + 2) (by omega) := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [(xorChainCircuit n hn).evalGate_eq x hi]
      have h1 : 0 + 1 < n := by omega
      simp only [xorChainCircuit, h1, ↓reduceDIte, FanIn2Circuit.evalWire,
        BinOp.xorOp_eval, parityPrefix, Bool.false_xor]
  | succ i ih =>
      intro hi
      rw [(xorChainCircuit n hn).evalGate_eq x hi]
      have h1 : i + 1 + 1 < n := by omega
      have hg : (xorChainCircuit n hn).gates (i + 1) =
          ⟨.xorOp, .gate i, .inp ⟨i + 1 + 1, h1⟩⟩ := by
        dsimp [xorChainCircuit]
        simp [h1]
      rw [hg]
      simp only [FanIn2Circuit.evalWire, BinOp.xorOp_eval]
      rw [ih (by omega)]
      rfl

/-- `xorChainCircuit n` computes `parityFun n` exactly. -/
theorem xorChainCircuit_computes (n : Nat) (hn : 1 ≤ n) :
    Computes (xorChainCircuit n hn) (parityFun n) := by
  intro x
  rw [parityFun_eq_parityPrefix]
  unfold FanIn2Circuit.eval
  by_cases hn1 : n = 1
  · subst hn1
    simp [xorChainCircuit, FanIn2Circuit.evalWire, parityPrefix]
  · have hout : (xorChainCircuit n hn).out = .gate (n - 2) := by
      simp [xorChainCircuit, hn1]
    rw [hout]
    simp only [FanIn2Circuit.evalWire]
    rw [xorChainCircuit_evalGate n hn x (n - 2) (by omega)]
    have hcongr : ∀ m₁ m₂ (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n), m₁ = m₂ →
        parityPrefix x m₁ h₁ = parityPrefix x m₂ h₂ := by
      intro m₁ m₂ h₁ h₂ heq; subst heq; rfl
    exact hcongr (n - 2 + 2) n (by omega) (le_refl n) (by omega)

/-- Gate `i < n - 1` of `xorChainCircuit n` has exact depth `i + 1`. -/
theorem xorChainCircuit_gateDepth (n : Nat) (hn : 1 ≤ n) :
    ∀ i, i < n - 1 → (xorChainCircuit n hn).gateDepth i = i + 1 := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [(xorChainCircuit n hn).gateDepth_eq hi]
      have h1 : 0 + 1 < n := by omega
      simp [xorChainCircuit, h1, FanIn2Circuit.wireDepth]
  | succ i ih =>
      intro hi
      rw [(xorChainCircuit n hn).gateDepth_eq hi]
      have h1 : i + 1 + 1 < n := by omega
      have hg : (xorChainCircuit n hn).gates (i + 1) =
          ⟨.xorOp, .gate i, .inp ⟨i + 1 + 1, h1⟩⟩ := by
        dsimp [xorChainCircuit]
        simp [h1]
      rw [hg]
      simp only [FanIn2Circuit.wireDepth]
      rw [ih (by omega)]
      omega

/-- `xorChainCircuit n` has exact depth `n - 1` (matching its size `n - 1`). -/
theorem xorChainCircuit_depth (n : Nat) (hn : 1 ≤ n) :
    (xorChainCircuit n hn).depth = n - 1 := by
  unfold FanIn2Circuit.depth
  by_cases hn1 : n = 1
  · subst hn1; simp [xorChainCircuit, FanIn2Circuit.wireDepth]
  · have hout : (xorChainCircuit n hn).out = .gate (n - 2) := by
      simp [xorChainCircuit, hn1]
    rw [hout]
    simp only [FanIn2Circuit.wireDepth]
    rw [xorChainCircuit_gateDepth n hn (n - 2) (by omega)]
    omega

/-- Balanced binary XOR tree over a sub-range `[lo, lo + len)` of `Fin n`. -/
def balancedXorTree {n : Nat} : (lo len : Nat) → lo + len ≤ n → BinFormula n
  | _, 0, _ => .const false
  | lo, 1, h => .inp ⟨lo, by omega⟩
  | lo, len + 2, h =>
      let half := (len + 2) / 2
      .node .xorOp
        (balancedXorTree lo half (by omega))
        (balancedXorTree (lo + half) (len + 2 - half) (by omega))
termination_by _ len _ => len

/-- Exact XOR semantics of `balancedXorTree`: folds XOR over `[lo, lo + len)`. -/
theorem balancedXorTree_eval {n : Nat} (x : Fin n → Bool) :
    ∀ (len lo : Nat) (h : lo + len ≤ n),
      (balancedXorTree lo len h).eval x =
        ((List.range len).map (fun k => bitAt x (lo + k))).foldl xor false := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro lo h
      match len with
      | 0 => simp [balancedXorTree, BinFormula.eval]
      | 1 =>
          have hlo : lo < n := by omega
          simp [balancedXorTree, BinFormula.eval, List.range_succ, bitAt, hlo]
      | len' + 2 =>
          set m := len' + 2
          set half := m / 2
          have h1 : half < m := by omega
          have h2 : m - half < m := by omega
          rw [balancedXorTree]
          simp only [BinFormula.eval, BinOp.xorOp_eval]
          rw [ih half h1 lo (by omega), ih (m - half) h2 (lo + half) (by omega)]
          have hfold_xor : ∀ (L₁ L₂ : List Bool),
              xor (L₁.foldl xor false) (L₂.foldl xor false) = (L₁ ++ L₂).foldl xor false := by
            intro L₁ L₂
            rw [List.foldl_append]
            have hshift : ∀ (L : List Bool) (a : Bool),
                L.foldl xor a = xor a (L.foldl xor false) := by
              intro L
              induction L with
              | nil => intro a; simp
              | cons b bs ihb =>
                  intro a
                  simp only [List.foldl_cons, Bool.false_xor]
                  rw [ihb (xor a b), ihb b, Bool.xor_assoc]
            rw [hshift L₂ (L₁.foldl xor false)]
          rw [hfold_xor]
          congr 1
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.length_append, List.length_map, List.length_range] at hi1 hi2
            by_cases hih : i < half
            · rw [List.getElem_append_left (by simp [hih])]
              simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
              congr 1
              omega

/-- Depth of `balancedXorTree` for length `len ≤ 2 ^ k` is at most `k`. -/
theorem balancedXorTree_depth_le_of_le_pow {n : Nat} :
    ∀ (k len lo : Nat) (h : lo + len ≤ n), len ≤ 2 ^ k →
      (balancedXorTree lo len h).depth ≤ k := by
  intro k
  induction k with
  | zero =>
      intro len lo h hle
      match len with
      | 0 => simp [balancedXorTree, BinFormula.depth]
      | 1 => simp [balancedXorTree, BinFormula.depth]
      | _ + 2 => simp at hle
  | succ k ih =>
      intro len lo h hle
      match len with
      | 0 => simp [balancedXorTree, BinFormula.depth]
      | 1 => simp [balancedXorTree, BinFormula.depth]
      | l' + 2 =>
          rw [balancedXorTree]
          simp only [BinFormula.depth]
          have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have d1 := ih ((l' + 2) / 2) lo (by omega) (by omega)
          have d2 := ih (l' + 2 - (l' + 2) / 2) (lo + (l' + 2) / 2) (by omega) (by omega)
          omega

/-- Depth bound of `balancedXorTree`: at most `Nat.log 2 len + 1`. -/
theorem balancedXorTree_depth {n : Nat} (len lo : Nat) (h : lo + len ≤ n) :
    (balancedXorTree lo len h).depth ≤ Nat.log 2 len + 1 :=
  balancedXorTree_depth_le_of_le_pow (Nat.log 2 len + 1) len lo h
    (le_of_lt (Nat.lt_pow_succ_log_self (by decide) len))

/-- **Explicit sequential-chain compression witness:**
for every `n ≥ 5`, `xorChainCircuit n` computes `parityFun n` with exact size `C = n - 1`
and exact depth `C = n - 1`, yet compresses via PV76 to depth `≤ 160 * C / Nat.log 2 C`
and via the associative binary XOR tree to depth `≤ Nat.log 2 n + 1`. -/
theorem pv76_sequential_chain_witness (n : Nat) (hn : 5 ≤ n) :
    let c := xorChainCircuit n (by omega)
    c.size = n - 1 ∧
    c.depth = n - 1 ∧
    Computes c (parityFun n) ∧
    (∃ cPV : FanIn2Circuit n,
      cPV.depth ≤ 160 * (n - 1) / Nat.log 2 (n - 1) ∧ Computes cPV (parityFun n)) ∧
    (∃ cTree : FanIn2Circuit n,
      cTree.depth ≤ Nat.log 2 n + 1 ∧ Computes cTree (parityFun n)) := by
  have hcomp := xorChainCircuit_computes n (by omega)
  have hdep := xorChainCircuit_depth n (by omega)
  obtain ⟨cPV, hdPV, hcPV⟩ :=
    pv76_circuit_depth_le_size_div_log (xorChainCircuit n (by omega)) hcomp (by
      dsimp [xorChainCircuit]; omega)
  let t := balancedXorTree (n := n) 0 n (by omega)
  have ht_eval : Computes t.toCircuit (parityFun n) := by
    intro x
    rw [t.toCircuit_eval, balancedXorTree_eval x n 0 (by omega)]
    have hmap_fold : ∀ (L : List (Fin n)) (a : Bool),
        L.foldl (fun acc i => xor acc (x i)) a = (L.map x).foldl xor a := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons i is ih => intro a; simp [ih]
    rw [parityFun, hmap_fold]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 _
      simp only [List.length_map, List.length_range] at h1
      simp [bitAt, h1]
  have ht_dep : t.toCircuit.depth ≤ Nat.log 2 n + 1 := by
    rw [t.toCircuit_depth]
    exact balancedXorTree_depth n 0 (by omega)
  exact ⟨rfl, hdep, hcomp, ⟨cPV, hdPV, hcPV⟩, ⟨t.toCircuit, ht_dep, ht_eval⟩⟩

/-! ## Section 4: Shannon counting lower bounds for circuit size and circuit depth -/

/-- Equivalence between `BinOp` and four Boolean truth-table entries (`Fintype.card BinOp = 16`). -/
def binOpEquiv : BinOp ≃ Bool × Bool × Bool × Bool where
  toFun op := (op.ff, op.ft, op.tf, op.tt)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv op := by cases op; rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

/-- `Fintype` instance on `BinOp`. -/
instance : Fintype BinOp := Fintype.ofEquiv _ binOpEquiv.symm

/-- There are exactly `16` binary Boolean connectives in `B₂`. -/
theorem card_binOp : Fintype.card BinOp = 16 := by
  rw [Fintype.card_congr binOpEquiv]
  decide

/-- Complete binary formula tree of exact uniform depth `d` over `n` variables and constants. -/
def FullTree (n : Nat) : Nat → Type
  | 0 => Bool ⊕ Fin n
  | d + 1 => BinOp × FullTree n d × FullTree n d

/-- `Fintype` instance on `FullTree n d`. -/
instance instFintypeFullTree (n : Nat) : ∀ d, Fintype (FullTree n d)
  | 0 => inferInstanceAs (Fintype (Bool ⊕ Fin n))
  | d + 1 =>
      let _ := instFintypeFullTree n d
      inferInstanceAs (Fintype (BinOp × FullTree n d × FullTree n d))

/-- Evaluate a `FullTree n d` on input assignment `x`. -/
def FullTree.eval {n : Nat} : ∀ {d : Nat}, FullTree n d → (Fin n → Bool) → Bool
  | 0, .inl b, _ => b
  | 0, .inr i, x => x i
  | _ + 1, (op, l, r), x => op.eval (l.eval x) (r.eval x)

/-- Pad any `BinFormula n` of depth `≤ d` into a uniform `FullTree n d` with identical semantics. -/
def binFormulaToFullTree {n : Nat} : ∀ (d : Nat) (φ : BinFormula n), φ.depth ≤ d → FullTree n d
  | 0, .const b, _ => .inl b
  | 0, .inp i, _ => .inr i
  | 0, .node _ _ _, h => by simp [BinFormula.depth] at h
  | d + 1, .const b, _ =>
      let t := binFormulaToFullTree d (.const b) (by simp [BinFormula.depth])
      (.fstOp, t, t)
  | d + 1, .inp i, _ =>
      let t := binFormulaToFullTree d (.inp i) (by simp [BinFormula.depth])
      (.fstOp, t, t)
  | d + 1, .node op l r, h =>
      (op, binFormulaToFullTree d l (by simp [BinFormula.depth] at h; omega),
           binFormulaToFullTree d r (by simp [BinFormula.depth] at h; omega))

/-- Padding a binary formula into `FullTree n d` preserves exact Boolean evaluation. -/
theorem binFormulaToFullTree_eval {n : Nat} (x : Fin n → Bool) :
    ∀ (d : Nat) (φ : BinFormula n) (h : φ.depth ≤ d),
      (binFormulaToFullTree d φ h).eval x = φ.eval x := by
  intro d
  induction d with
  | zero =>
      intro φ h
      cases φ with
      | const b => rfl
      | inp i => rfl
      | node _ _ _ => simp [BinFormula.depth] at h
  | succ d ih =>
      intro φ h
      cases φ with
      | const b =>
          simp only [binFormulaToFullTree, FullTree.eval, ih (.const b) (by simp [BinFormula.depth])]
          cases b <;> rfl
      | inp i =>
          simp only [binFormulaToFullTree, FullTree.eval, ih (.inp i) (by simp [BinFormula.depth]),
            BinFormula.eval]
          cases x i <;> rfl
      | node op l r =>
          simp only [binFormulaToFullTree, FullTree.eval, BinFormula.eval]
          rw [ih l, ih r]

/-- Cardinality upper bound for `FullTree n d`: at most `(16 * (n + 2)) ^ (2 ^ d)`. -/
theorem card_fullTree_le (n : Nat) :
    ∀ d, Fintype.card (FullTree n d) ≤ (16 * (n + 2)) ^ (2 ^ d) := by
  intro d
  induction d with
  | zero =>
      change Fintype.card (Bool ⊕ Fin n) ≤ (16 * (n + 2)) ^ 1
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, pow_one]
      omega
  | succ d ih =>
      change Fintype.card (BinOp × FullTree n d × FullTree n d) ≤ (16 * (n + 2)) ^ (2 ^ (d + 1))
      rw [Fintype.card_prod, Fintype.card_prod, card_binOp]
      have hpow : (16 * (n + 2)) ^ (2 ^ (d + 1)) =
          (16 * (n + 2)) ^ (2 ^ d) * (16 * (n + 2)) ^ (2 ^ d) := by
        rw [← pow_add]; congr 1; ring
      -- Wait: `16 * card(d)^2` could exceed `(16 * (n+2))^(2^(d+1))` by a factor of `16`!
      -- Instead prove `16 * card(d) ≤ (16 * (n + 2)) ^ (2 ^ d)` cleanly!
      have hstrong : ∀ k, 16 * Fintype.card (FullTree n k) ≤ (16 * (n + 2)) ^ (2 ^ k) := by
        intro k
        induction k with
        | zero =>
            change 16 * Fintype.card (Bool ⊕ Fin n) ≤ (16 * (n + 2)) ^ 1
            simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, pow_one]
            omega
        | succ k ihk =>
            change 16 * Fintype.card (BinOp × FullTree n k × FullTree n k) ≤
              (16 * (n + 2)) ^ (2 ^ (k + 1))
            rw [Fintype.card_prod, Fintype.card_prod, card_binOp]
            have hp : (16 * (n + 2)) ^ (2 ^ (k + 1)) =
                (16 * (n + 2)) ^ (2 ^ k) * (16 * (n + 2)) ^ (2 ^ k) := by
              rw [← pow_add]; congr 1; ring
            rw [hp]
            have hmul := Nat.mul_le_mul ihk ihk
            have heq : 16 * (16 * (Fintype.card (FullTree n k) * Fintype.card (FullTree n k))) =
                (16 * Fintype.card (FullTree n k)) * (16 * Fintype.card (FullTree n k)) := by ring
            rw [heq]
            exact hmul
      have hs := hstrong (d + 1)
      change 16 * Fintype.card (BinOp × FullTree n d × FullTree n d) ≤ _ at hs
      rw [Fintype.card_prod, Fintype.card_prod, card_binOp] at hs
      omega

/-- Finite encoding of a normalized size-`s` fan-in-2 circuit on `n` variables: `s` gate
specifications (each picking a `BinOp` and two wires from `Fin (2 + n + s)`) plus an output wire. -/
abbrev CircuitCode (n s : Nat) :=
  (Fin s → BinOp × Fin (2 + n + s) × Fin (2 + n + s)) × Fin (2 + n + s)

/-- Encode a valid wire below `s` into `Fin (2 + n + s)`. -/
def encodeWire {n s : Nat} (w : Wire n) (hw : w.ValidBefore s) : Fin (2 + n + s) :=
  match w with
  | .const false => ⟨0, by omega⟩
  | .const true => ⟨1, by omega⟩
  | .inp i => ⟨2 + i.val, by omega⟩
  | .gate g => ⟨2 + n + g, by simp [Wire.ValidBefore] at hw; omega⟩

/-- Decode an encoded wire from `Fin (2 + n + s)` back to `Wire n`. -/
def decodeWire {n s : Nat} (idx : Fin (2 + n + s)) : Wire n :=
  if _h0 : idx.val = 0 then .const false
  else if _h1 : idx.val = 1 then .const true
  else if _h2 : idx.val < 2 + n then .inp ⟨idx.val - 2, by omega⟩
  else .gate (idx.val - 2 - n)

/-- `decodeWire` is a left inverse to `encodeWire`. -/
theorem decodeWire_encodeWire {n s : Nat} (w : Wire n) (hw : w.ValidBefore s) :
    decodeWire (encodeWire w hw) = w := by
  cases w with
  | const b => cases b <;> rfl
  | inp i =>
      unfold encodeWire decodeWire
      have h1 : ¬ (2 + i.val = 1) := by omega
      have h2 : 2 + i.val < 2 + n := by omega
      simp [h1, h2]
  | gate g =>
      unfold encodeWire decodeWire
      have h1 : ¬ (2 + n + g = 1) := by omega
      have h2 : ¬ (2 + n + g < 2 + n) := by omega
      have hsub : 2 + n + g - 2 - n = g := by omega
      simp [h1, h2, hsub]

/-- Encode a size-`s` fan-in-2 circuit into `CircuitCode n s`. -/
def encodeCircuit {n s : Nat} (c : FanIn2Circuit n) (hs : c.size = s) : CircuitCode n s :=
  (fun i =>
    let hac := c.acyclic i.val (by omega)
    ((c.gates i.val).op,
      encodeWire (c.gates i.val).lhs (hac.1.mono (by omega)),
      encodeWire (c.gates i.val).rhs (hac.2.mono (by omega))),
   encodeWire c.out (c.out_valid.mono (by omega)))

/-- Two circuits of equal size `s` with the same `CircuitCode n s` evaluate identically. -/
theorem eval_eq_of_encodeCircuit_eq {n s : Nat} (c1 c2 : FanIn2Circuit n)
    (hs1 : c1.size = s) (hs2 : c2.size = s)
    (hcode : encodeCircuit c1 hs1 = encodeCircuit c2 hs2) (x : Fin n → Bool) :
    c1.eval x = c2.eval x := by
  have hgates : ∀ i, i < s → c1.gates i = c2.gates i := by
    intro i hi
    have hfun := congrArg (fun p => p.1 ⟨i, hi⟩) hcode
    dsimp only [encodeCircuit] at hfun
    have hop := congrArg Prod.fst hfun
    have hlhs := congrArg (fun q => decodeWire q.2.1) hfun
    have hrhs := congrArg (fun q => decodeWire q.2.2) hfun
    rw [decodeWire_encodeWire, decodeWire_encodeWire] at hlhs hrhs
    cases h1 : c1.gates i; cases h2 : c2.gates i
    simp only [h1, h2] at hop hlhs hrhs
    simp [hop, hlhs, hrhs]
  have hout : c1.out = c2.out := by
    have h := congrArg (fun p => decodeWire p.2) hcode
    dsimp only [encodeCircuit] at h
    rwa [decodeWire_encodeWire, decodeWire_encodeWire] at h
  have hevGate : ∀ i, i < s → c1.evalGate x i = c2.evalGate x i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi
        rw [c1.evalGate_eq x (by omega), c2.evalGate_eq x (by omega), hgates i hi]
        have hwire : ∀ (w : Wire n), w.ValidBefore i → c1.evalWire x w = c2.evalWire x w := by
          intro w hw
          cases w with
          | const _ => rfl
          | inp _ => rfl
          | gate g =>
              simp only [Wire.ValidBefore] at hw
              exact ih g hw (lt_trans hw hi)
        have hac := c2.acyclic i (by omega)
        rw [hwire _ hac.1, hwire _ hac.2]
  unfold FanIn2Circuit.eval
  rw [hout]
  have hv := c2.out_valid
  cases h : c2.out with
  | const _ => rfl
  | inp _ => rfl
  | gate g =>
      rw [h] at hv
      simp only [Wire.ValidBefore] at hv
      exact hevGate g (by omega)

/-- Cardinality of `CircuitCode n s`: `(16 * (2 + n + s) ^ 2) ^ s * (2 + n + s)`. -/
theorem card_circuitCode (n s : Nat) :
    Fintype.card (CircuitCode n s) = (16 * (2 + n + s) ^ 2) ^ s * (2 + n + s) := by
  simp only [CircuitCode, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, card_binOp]
  ring

/-- Upper bound on the number of Boolean functions computable in depth `≤ d`. -/
theorem card_depth_le_functions (n d : Nat) [DecidablePred (fun f : (Fin n → Bool) → Bool =>
    HasCircuitDepth f d)] :
    (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => HasCircuitDepth f d)).card ≤
      (16 * (n + 2)) ^ (2 ^ d) := by
  have hsub : Finset.univ.filter (fun f : (Fin n → Bool) → Bool => HasCircuitDepth f d) ⊆
      Finset.univ.image (fun t : FullTree n d => t.eval) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨c, hd, hc⟩ := hf
    let φ := c.unwind
    have hφd : φ.depth ≤ d := by rw [c.unwind_depth]; exact hd
    let t := binFormulaToFullTree d φ hφd
    rw [Finset.mem_image]
    refine ⟨t, Finset.mem_univ t, ?_⟩
    funext x
    rw [binFormulaToFullTree_eval x d φ hφd, c.unwind_eval x, hc x]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by simpa using card_fullTree_le n d))

/-- Upper bound on the number of Boolean functions computable in size `≤ s`. -/
theorem card_size_le_functions (n s : Nat) [DecidablePred (fun f : (Fin n → Bool) → Bool =>
    HasCircuitSize f s)] :
    (Finset.univ.filter (fun f : (Fin n → Bool) → Bool => HasCircuitSize f s)).card ≤
      (16 * (2 + n + s) ^ 2) ^ s * (2 + n + s) := by
  classical
  let codeToFun : CircuitCode n s → ((Fin n → Bool) → Bool) := fun code =>
    if h : ∃ c : FanIn2Circuit n, ∃ hs : c.size = s, encodeCircuit c hs = code then
      (Classical.choose h).eval
    else fun _ => false
  have hsub : Finset.univ.filter (fun f : (Fin n → Bool) → Bool => HasCircuitSize f s) ⊆
      Finset.univ.image codeToFun := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨c, hsz, hc⟩ := hf
    let cP := padCircuit c s hsz
    have hsP : cP.size = s := rfl
    let code := encodeCircuit cP hsP
    rw [Finset.mem_image]
    refine ⟨code, Finset.mem_univ code, ?_⟩
    have hex : ∃ c' : FanIn2Circuit n, ∃ hs' : c'.size = s, encodeCircuit c' hs' = code :=
      ⟨cP, hsP, rfl⟩
    simp only [codeToFun, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    obtain ⟨hs', hcode'⟩ := hspec
    funext x
    rw [eval_eq_of_encodeCircuit_eq (Classical.choose hex) cP hs' hsP hcode' x,
      padCircuit_eval c s hsz x, hc x]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans Finset.card_image_le (by simpa using le_of_eq (card_circuitCode n s)))

/-- **Shannon counting lower bound (simultaneous size and depth hardness):**
for every `n ≥ 12`, there exists a Boolean function `f : (Fin n → Bool) → Bool` whose minimum
fan-in-2 circuit size exceeds `2 ^ n / (4 * n)` and whose minimum fan-in-2 circuit depth is
at least `n - Nat.log 2 n - 4` (while every function has depth `≤ 2 * n`), showing that
Paterson–Valiant's `O(C / log C)` compression is non-trivial specifically in the
sub-exponential size regime. -/
theorem pv76_shannon_depth_size_contrast (n : Nat) (hn : 12 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      2 ^ n / (4 * n) < minCircuitSize f ∧
      n - Nat.log 2 n - 4 ≤ minCircuitDepth f ∧
      minCircuitDepth f ≤ 2 * n := by
  classical
  set s := 2 ^ n / (4 * n)
  set d := n - Nat.log 2 n - 5
  let Ssize : Finset ((Fin n → Bool) → Bool) := Finset.univ.filter (fun f => HasCircuitSize f s)
  let Sdep : Finset ((Fin n → Bool) → Bool) := Finset.univ.filter (fun f => HasCircuitDepth f d)
  -- Helper: `4 * n * n < 2 ^ n` for all `n ≥ 12`.
  have h4nn : 4 * n * n < 2 ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
        by_cases hk : k < 12
        · have hk11 : k = 11 := by omega
          subst hk11; decide
        · have hih := ih (by omega)
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          nlinarith
  -- Step 1: Bound `Ssize.card < 2 ^ (2 ^ n - 1)`.
  have hSsize_lt : Ssize.card < 2 ^ (2 ^ n - 1) := by
    have hcard := card_size_le_functions n s
    -- `2 + n + s ≤ 2 ^ (n - 2)`? Even simpler: `2 + n + s ≤ 2 ^ n`!
    have hbase : 2 + n + s ≤ 2 ^ n := by
      have hs_le : 4 * n * s ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) (4 * n)
      have hs_half : 2 * s ≤ 2 ^ n := by nlinarith
      nlinarith
    have h16 : 16 * (2 + n + s) ^ 2 ≤ 2 ^ (2 * n + 4) := by
      calc 16 * (2 + n + s) ^ 2
          ≤ 16 * (2 ^ n) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hbase 2)
        _ = 2 ^ 4 * 2 ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]; norm_num
        _ = 2 ^ (2 * n + 4) := by rw [← pow_add, Nat.add_comm]
    have hpow_le : (16 * (2 + n + s) ^ 2) ^ s * (2 + n + s) ≤ 2 ^ ((2 * n + 4) * s + n) := by
      calc (16 * (2 + n + s) ^ 2) ^ s * (2 + n + s)
          ≤ (2 ^ (2 * n + 4)) ^ s * 2 ^ n :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h16 s) hbase
        _ = 2 ^ ((2 * n + 4) * s + n) := by rw [← pow_mul, ← pow_add]
    have hexp_lt : (2 * n + 4) * s + n < 2 ^ n - 1 := by
      have hs_le : 4 * n * s ≤ 2 ^ n := Nat.mul_div_le (2 ^ n) (4 * n)
      -- `(2 * n + 4) * s ≤ 3 * n * s` (for `n ≥ 4`), and `4 * n * s ≤ 2 ^ n` gives
      -- `s ≤ 2 ^ n / (4 * n)`, so `3 * n * s ≤ (3 / 4) * 2 ^ n`, leaving `(1 / 4) * 2 ^ n > n + 1`!
      have h3n : (2 * n + 4) * s ≤ 3 * n * s := by nlinarith
      have h4s : 4 * ((2 * n + 4) * s + n + 1) < 4 * 2 ^ n := by
        -- `4 * (3 * n * s) = 3 * (4 * n * s) ≤ 3 * 2 ^ n`, and `4 * (n + 1) < 2 ^ n`.
        nlinarith
      omega
    have hlt_pow : 2 ^ ((2 * n + 4) * s + n) < 2 ^ (2 ^ n - 1) :=
      Nat.pow_lt_pow_right (by decide) hexp_lt
    exact lt_of_le_of_lt (le_trans hcard hpow_le) hlt_pow
  -- Step 2: Bound `Sdep.card < 2 ^ (2 ^ n - 1)`.
  have hSdep_lt : Sdep.card < 2 ^ (2 ^ n - 1) := by
    have hcard := card_depth_le_functions n d
    -- `16 * (n + 2) ≤ 2 ^ (Nat.log 2 n + 5)` since `n + 2 < 2 * 2 ^ (Nat.log 2 n) = 2 ^ (log2 n + 1)`
    -- Wait: for `n ≥ 12`, `n + 2 ≤ 2 * n < 2 ^ (Nat.log 2 n + 2)`, so `16 * (n + 2) ≤ 2 ^ (Nat.log 2 n + 6)`!
    have hn_lt : n + 2 ≤ 2 ^ (Nat.log 2 n + 2) := by
      have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have h2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by ring
      omega
    have h16 : 16 * (n + 2) ≤ 2 ^ (Nat.log 2 n + 6) := by
      have hpow : 2 ^ (Nat.log 2 n + 6) = 16 * 2 ^ (Nat.log 2 n + 2) := by
        rw [show Nat.log 2 n + 6 = 4 + (Nat.log 2 n + 2) by omega, pow_add]; norm_num
      omega
    have hpow_le : (16 * (n + 2)) ^ (2 ^ d) ≤ 2 ^ ((Nat.log 2 n + 6) * 2 ^ d) := by
      calc (16 * (n + 2)) ^ (2 ^ d)
          ≤ (2 ^ (Nat.log 2 n + 6)) ^ (2 ^ d) := Nat.pow_le_pow_left h16 _
        _ = 2 ^ ((Nat.log 2 n + 6) * 2 ^ d) := by rw [← pow_mul]
    -- Show `(Nat.log 2 n + 6) * 2 ^ d < 2 ^ n - 1`.
    -- Note `Nat.log 2 n ≤ n - 6` for `n ≥ 12` (actually `Nat.log 2 n + 5 ≤ n` since `2 ^ (log2 n) ≤ n`
    -- and `k + 5 < 2 ^ k` for `k ≥ 4`, while for `n = 12..15`, `log2 n = 3` and `3 + 5 = 8 ≤ 12`).
    have hlog_le : Nat.log 2 n + 5 ≤ n := by
      have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      by_cases hl : Nat.log 2 n ≤ 4
      · omega
      · have hsq := sq_lt_two_pow (Nat.log 2 n) (by omega)
        nlinarith
    -- Also `Nat.log 2 n + 6 ≤ 2 ^ (Nat.log 2 n + 4)` (in fact `k + 6 ≤ 2 ^ (k + 3)` for all `k`!).
    have hlin_pow : Nat.log 2 n + 6 < 2 ^ (Nat.log 2 n + 4) := by
      set L := Nat.log 2 n
      have h3 : 3 ≤ L := by
        have := Nat.log_mono_right (b := 2) (by omega : 8 ≤ n)
        have h8 : Nat.log 2 8 = 3 := by decide
        omega
      have hsq := sq_lt_two_pow (L + 4) (by omega)
      nlinarith
    have hmul_lt : (Nat.log 2 n + 6) * 2 ^ d < 2 ^ (n - 1) := by
      have hadd : (Nat.log 2 n + 4) + d = n - 1 := by omega
      calc (Nat.log 2 n + 6) * 2 ^ d
          < 2 ^ (Nat.log 2 n + 4) * 2 ^ d := Nat.mul_lt_mul_of_pos_right hlin_pow (by positivity)
        _ = 2 ^ (n - 1) := by rw [← pow_add, hadd]
    have hhalf_lt : 2 ^ (n - 1) < 2 ^ n - 1 := by
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ, mul_comm]
      have hpos : 2 ≤ 2 ^ (n - 1) := by
        have : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega
    have hlt_pow : 2 ^ ((Nat.log 2 n + 6) * 2 ^ d) < 2 ^ (2 ^ n - 1) :=
      Nat.pow_lt_pow_right (by decide) (lt_trans hmul_lt hhalf_lt)
    exact lt_of_le_of_lt (le_trans hcard hpow_le) hlt_pow
  -- Step 3: Total covered functions `(Ssize ∪ Sdep).card < 2 ^ (2 ^ n) = univ.card`.
  have hunion_lt : (Ssize ∪ Sdep).card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    have huniv : (Finset.univ : Finset ((Fin n → Bool) → Bool)).card = 2 ^ (2 ^ n) := by
      simp [Fintype.card_pi]
    have h2 : 2 ^ (2 ^ n) = 2 * 2 ^ (2 ^ n - 1) := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hle := Finset.card_union_le Ssize Sdep
    omega
  have hne : (Finset.univ \ (Ssize ∪ Sdep)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ Ssize ∪ Sdep := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨f, hf⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_union] at hf
  have hnot_size : ¬ HasCircuitSize f s := fun h =>
    hf.2 (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩))
  have hnot_dep : ¬ HasCircuitDepth f d := fun h =>
    hf.2 (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩))
  refine ⟨f, ?_, ?_, minCircuitDepth_le_two_mul f⟩
  · by_contra hle
    exact hnot_size (by
      obtain ⟨c, hsz, hc⟩ := minCircuitSize_spec f
      exact ⟨c, by omega, hc⟩)
  · by_contra hlt
    have hlog_le : Nat.log 2 n + 5 ≤ n := by
      have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      by_cases hl : Nat.log 2 n ≤ 4
      · omega
      · have hsq := sq_lt_two_pow (Nat.log 2 n) (by omega)
        nlinarith
    have hle_d : minCircuitDepth f ≤ d := by
      have : n - Nat.log 2 n - 4 = d + 1 := by omega
      omega
    exact hnot_dep (by
      obtain ⟨c, hd, hc⟩ := minCircuitDepth_spec f
      exact ⟨c, le_trans hd hle_d, hc⟩)

/-! ## Section 5: Formula vs. DAG depth contrast -/

/-- **Formula versus DAG depth contrast:**
1. Every binary formula `φ` (fan-out-`≤ 1` tree circuit) of `L = φ.leaves` leaves balances to
   logarithmic depth `≤ 4 * Nat.log 2 L + 11` via Spira's specialization of `PVGame`.
2. Every general fan-in-2 DAG circuit `c` (unrestricted fan-out) of size `C ≥ 4` compresses to
   sublinear depth `≤ 160 * C / Nat.log 2 C` via Paterson–Valiant (1976).
3. Every Boolean function of minimum depth `D ≥ 4` requires circuit size
   `C ≥ D * Nat.log 2 D / 160`. -/
theorem pv76_formula_vs_dag_depth_contrast :
    (∀ (n : Nat) (φ : BinFormula n),
      ∃ c' : FanIn2Circuit n, c'.depth ≤ 4 * Nat.log 2 φ.leaves + 11 ∧
        Computes c' φ.eval) ∧
    (∀ (n : Nat) (f : (Fin n → Bool) → Bool) (c : FanIn2Circuit n),
      Computes c f → 4 ≤ c.size →
      ∃ c' : FanIn2Circuit n, c'.depth ≤ 160 * c.size / Nat.log 2 c.size ∧ Computes c' f) ∧
    (∀ (n : Nat) (f : (Fin n → Bool) → Bool),
      4 ≤ minCircuitDepth f →
      minCircuitDepth f * Nat.log 2 (minCircuitDepth f) ≤ 160 * minCircuitSize f) :=
  ⟨fun _ φ => spira_formula_balancing_via_pv_game φ,
   fun _ _ c hc hC => pv76_circuit_depth_le_size_div_log c hc hC,
   fun _ f hD => pv76_minCircuitSize_nonlinear_in_depth f hD⟩

end PV76CircuitSizeNonlinearDepthTheorem

end PNP
