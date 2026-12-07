/-
Copyright (c) 2026 Josh Liebow-Feeser.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.AW85IteratedSimplificationCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Ajtai–Wigderson (1985) Subexponential Uniform `AC⁰` Derandomization Theorem

This module proves the flagship pseudorandom generator, uniform subexponential `BPP-AC⁰`
derandomization, concrete finite-field witnesses, and `(n - 1)`-wise parity sharpness theorems
for Miklós Ajtai & Avi Wigderson, *Deterministic simulation of probabilistic constant depth
circuits*, 26th IEEE FOCS, pp. 11–19 (1985), `doi:10.1109/sfcs.1985.19`:

1. **`aw85_sublinear_seed_ac0_prg`:** For every depth `d ≥ 1`, size/error exponent `c ≥ 1`, and
   seed root `m ≥ 1`, the explicit computable generator `aw85PRG d c m n` has strictly sublinear
   seed length `(aw85SeedLen d c m n) ^ m ≤ n` (`≤ n^{1/m}` bits) and fools every well-formed
   unbounded fan-in `AC⁰` circuit of depth `≤ d` and size `≤ n^c` to error `≤ 1 / n^c`.
2. **`aw85_uniform_subexp_ac0_derand`:** Given any `BPP-AC⁰` circuit family `(r, C)` deciding a
   language `L` with two-sided error `≤ 1/3` using `r(n) ≤ n^c` random coins, the explicit
   deterministic seed-enumeration majority decider `aw85DerandDecide` decides `L` with zero error
   for all sufficiently large `n`, enumerating `2^{s(n)}` seeds with `s(n)^m ≤ n`
   (`DTIME(2^{O(n^{1/m})})` sample/gate-evaluation complexity and `2 * s(n) + 1 = O(n^{1/m})`
   seed-plus-counter register space, with zero non-uniform advice).
3. **Concrete Verified Witnesses:** Exact zero-error expectation checks for `k = 2` over `ZMod 5`,
   `k = 3` over `ZMod 7`, and `k = 2` over binary extension fields `GF(2^r)` on concrete depth-`2`
   decision trees (`9/25`, `12/49`, and `3/4`).
4. **Sharpness Contrast (`aw85_kwise_fails_parity`):** For every `n ≥ 1`, the uniform distribution
   `evenParityDist n hn` on even-parity strings is `(n - 1)`-wise uniform yet has advantage `1/2`
   on `PARITY_n`, demonstrating why `k`-wise independence alone cannot fool `AC⁰[2]`.
-/

set_option autoImplicit false

namespace PNP.AW85SubexpAC0DerandTheorem

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.AW85KWiseRestrictionCore
open PNP.AW85IteratedSimplificationCore

/-! ## Section 1: Flagship Sublinear-Seed `AC⁰` PRG Theorem -/

section FlagshipPRG

/-- **Flagship Theorem 1 (`aw85_sublinear_seed_ac0_prg`, Ajtai–Wigderson 1985):**
For every fixed circuit depth `d ≥ 1`, polynomial size/error exponent `c ≥ 1`, and target seed
root `m ≥ 1`, there exists `N₀` such that for all `n ≥ N₀`:
1. The explicit computable generator `aw85PRG d c m n` uses `s = aw85SeedLen d c m n` seed bits
   satisfying `s ^ m ≤ n` (`s ≤ n^{1/m}`).
2. For every well-formed unbounded fan-in `AWAC0 n` circuit `C` of depth `≤ d` and size `≤ n ^ c`,
   `|probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤ 1 / n ^ c`. -/
theorem aw85_sublinear_seed_ac0_prg (d c m : Nat) (_hd : 1 ≤ d) (_hc : 1 ≤ c) (hm : 1 ≤ m) :
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      (aw85SeedLen d c m n) ^ m ≤ n ∧
      ∀ C : AWAC0 n, C.WellFormed → C.depth ≤ d → C.size ≤ n ^ c →
        |probEvent (aw85PRGDist d c m n) C.eval - probEvent (unifDist (Fin n → Bool)) C.eval| ≤
          1 / (n : ℚ) ^ c :=
  aw85_iterated_ac0_prg d c m hm

/-- For every `m ≥ 2` and sufficiently large `n`, `aw85SeedLen d c m n < n` (strict stretch). -/
theorem aw85_sublinear_seed_strictly_shorter (d c m : Nat) (hd : 1 ≤ d) (hc : 1 ≤ c) (hm : 2 ≤ m) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, aw85SeedLen d c m n < n := by
  obtain ⟨N₁, hN₁⟩ := aw85_sublinear_seed_ac0_prg d c m hd hc (by omega)
  refine ⟨max N₁ 2, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hpow : (aw85SeedLen d c m n) ^ m ≤ n := (hN₁ n hn1).1
  by_contra hge
  have hle : n ≤ aw85SeedLen d c m n := by omega
  have hsq : n * n ≤ (aw85SeedLen d c m n) ^ m := by
    calc
      n * n = n ^ 2 := by ring
      _ ≤ n ^ m := Nat.pow_le_pow_right (by omega) hm
      _ ≤ (aw85SeedLen d c m n) ^ m := Nat.pow_le_pow_left hle m
  nlinarith

end FlagshipPRG

/-! ## Section 2: Uniform Subexponential Deterministic Simulation of `BPP-AC⁰` -/

section UniformSubexpDerand

/-- Probabilistic unbounded fan-in `AC⁰` circuit on `n` input bits and `r` random coin bits. -/
abbrev ProbAWAC0 (n r : Nat) := AWAC0 (n + r)

/-- Concatenate an `n`-bit input `x` and an `r`-bit random tape `y` into `Fin (n + r) → Bool`. -/
def appendBits {n r : Nat} (x : Fin n → Bool) (y : Fin r → Bool) : Fin (n + r) → Bool :=
  fun i => if hi : i.1 < n then x ⟨i.1, hi⟩ else y ⟨i.1 - n, by omega⟩

/-- Truncate an `R`-bit random tape to its first `r` bits (`r ≤ R`). -/
def truncBits {r R : Nat} (hr : r ≤ R) (y : Fin R → Bool) : Fin r → Bool :=
  fun i => y ⟨i.1, lt_of_lt_of_le i.isLt hr⟩

/-- Pushing `unifDist (Fin R → Bool)` along `truncBits hr` yields `unifDist (Fin r → Bool)`. -/
theorem mapDist_truncBits_unif {r R : Nat} (hr : r ≤ R) :
    mapDist (truncBits hr) (unifDist (Fin R → Bool)) = unifDist (Fin r → Bool) := by
  let idx : Fin r → Fin R := fun i => ⟨i.1, lt_of_lt_of_le i.isLt hr⟩
  have hinj : Function.Injective idx := fun i j h => Fin.ext (by simpa [idx] using congrArg Fin.val h)
  have hku : IsKWiseUniformVal R (unifDist (Fin R → Bool)) :=
    unifDist_isKWiseUniformVal (n := R) (k := R)
  exact hku r hr idx hinj

/-- Embed a gate over `n + r` variables into `n + R` variables (`r ≤ R`) without changing depth
or semantics on the first `n + r` wires. -/
def padCoinsAWGate {n r R : Nat} (hr : r ≤ R) : AWGate (n + r) → AWGate (n + R)
  | .const b => .const b
  | .lit l => .lit ⟨⟨l.var.1, by omega⟩, l.pos⟩
  | .or ins => .or ins
  | .and ins => .and ins

/-- Embed `C : ProbAWAC0 n r` into `ProbAWAC0 n R` (`r ≤ R`) by ignoring extra coin bits. -/
def padCoinsAWAC0 {n r R : Nat} (hr : r ≤ R) (C : ProbAWAC0 n r) : ProbAWAC0 n R :=
  ⟨C.gates.map (padCoinsAWGate hr), C.output⟩

/-- `padCoinsAWAC0` preserves `WellFormed`, `size`, `depth`, and exact evaluation on `appendBits`. -/
theorem padCoinsAWAC0_props {n r R : Nat} (hr : r ≤ R) (C : ProbAWAC0 n r) (hWF : C.WellFormed) :
    (padCoinsAWAC0 hr C).WellFormed ∧
    (padCoinsAWAC0 hr C).size = C.size ∧
    (padCoinsAWAC0 hr C).depth = C.depth ∧
    ∀ (x : Fin n → Bool) (y : Fin R → Bool),
      (padCoinsAWAC0 hr C).eval (appendBits x y) = C.eval (appendBits x (truncBits hr y)) := by
  have hsz : (padCoinsAWAC0 hr C).size = C.size := by simp [padCoinsAWAC0, AWAC0.size]
  have hwf : (padCoinsAWAC0 hr C).WellFormed := by
    refine ⟨by simpa [padCoinsAWAC0] using hWF.1, fun i => ?_⟩
    have hi : i.1 < C.gates.length := by simpa [padCoinsAWAC0] using i.isLt
    have hgi := hWF.2 ⟨i.1, hi⟩
    simp only [padCoinsAWAC0, List.getElem_map]
    cases hg : C.gates[i.1] <;> simp [hg, padCoinsAWGate, AWGate.valid] at hgi ⊢ <;> exact hgi
  have hdep_eq : awGateDepths (C.gates.map (padCoinsAWGate hr)) = awGateDepths C.gates := by
    have hpref : ∀ (gs : List (AWGate (n + r))) (acc : List Nat),
        (gs.map (padCoinsAWGate hr)).foldl (fun ds g => ds ++ [awGateDepth ds g]) acc =
          gs.foldl (fun ds g => ds ++ [awGateDepth ds g]) acc := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons]
          have hd : awGateDepth acc (padCoinsAWGate hr g) = awGateDepth acc g := by
            cases g <;> rfl
          rw [hd, ih]
    exact hpref C.gates []
  have hdep : (padCoinsAWAC0 hr C).depth = C.depth := by
    unfold AWAC0.depth padCoinsAWAC0; rw [hdep_eq]
  have heval : ∀ (x : Fin n → Bool) (y : Fin R → Bool),
      (padCoinsAWAC0 hr C).eval (appendBits x y) = C.eval (appendBits x (truncBits hr y)) := by
    intro x y
    have hfold : ∀ (gs : List (AWGate (n + r))) (acc : List Bool),
        evalAWGates (appendBits x y) (gs.map (padCoinsAWGate hr)) acc =
          evalAWGates (appendBits x (truncBits hr y)) gs acc := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro acc
          unfold evalAWGates
          simp only [List.map_cons, List.foldl_cons]
          have hg : (padCoinsAWGate hr g).eval (appendBits x y) acc =
              g.eval (appendBits x (truncBits hr y)) acc := by
            cases g with
            | const _ => rfl
            | lit l =>
                simp only [padCoinsAWGate, AWGate.eval, AWLit.eval, appendBits, truncBits]
            | or _ => rfl
            | and _ => rfl
          rw [hg]
          exact ih _
    unfold AWAC0.eval padCoinsAWAC0
    rw [hfold C.gates []]
  exact ⟨hwf, hsz, hdep, heval⟩

/-- Hardwire the `n`-bit input `x` into an `AWGate (n + r)`, producing an `AWGate r` over the
random coin wires alone. -/
def fixInputAWGate {n r : Nat} (x : Fin n → Bool) : AWGate (n + r) → AWGate r
  | .const b => .const b
  | .lit l =>
      if hv : l.var.1 < n then .const (if l.pos then x ⟨l.var.1, hv⟩ else !(x ⟨l.var.1, hv⟩))
      else .lit ⟨⟨l.var.1 - n, by omega⟩, l.pos⟩
  | .or ins => .or ins
  | .and ins => .and ins

/-- Hardwire the `n`-bit input `x` into `C : ProbAWAC0 n r`, obtaining a residual `AWAC0 r` circuit
over the `r` random coins. -/
def fixInputAWAC0 {n r : Nat} (x : Fin n → Bool) (C : ProbAWAC0 n r) : AWAC0 r :=
  ⟨C.gates.map (fixInputAWGate x), C.output⟩

/-- `fixInputAWAC0` preserves `WellFormed`, `size`, and `depth`, and satisfies exact residual
evaluation `(fixInputAWAC0 x C).eval y = C.eval (appendBits x y)`. -/
theorem fixInputAWAC0_props {n r : Nat} (x : Fin n → Bool) (C : ProbAWAC0 n r) (hWF : C.WellFormed) :
    (fixInputAWAC0 x C).WellFormed ∧
    (fixInputAWAC0 x C).size = C.size ∧
    (fixInputAWAC0 x C).depth = C.depth ∧
    ∀ y : Fin r → Bool, (fixInputAWAC0 x C).eval y = C.eval (appendBits x y) := by
  have hsz : (fixInputAWAC0 x C).size = C.size := by simp [fixInputAWAC0, AWAC0.size]
  have hwf : (fixInputAWAC0 x C).WellFormed := by
    refine ⟨by simpa [fixInputAWAC0] using hWF.1, fun i => ?_⟩
    have hi : i.1 < C.gates.length := by simpa [fixInputAWAC0] using i.isLt
    have hgi := hWF.2 ⟨i.1, hi⟩
    simp only [fixInputAWAC0, List.getElem_map]
    cases hg : C.gates[i.1] with
    | const _ => rfl
    | lit l =>
        simp only [fixInputAWGate]; split_ifs <;> rfl
    | or ins => simpa [hg, fixInputAWGate, AWGate.valid] using hgi
    | and ins => simpa [hg, fixInputAWGate, AWGate.valid] using hgi
  have hdep_eq : awGateDepths (C.gates.map (fixInputAWGate x)) = awGateDepths C.gates := by
    have hpref : ∀ (gs : List (AWGate (n + r))) (acc : List Nat),
        (gs.map (fixInputAWGate x)).foldl (fun ds g => ds ++ [awGateDepth ds g]) acc =
          gs.foldl (fun ds g => ds ++ [awGateDepth ds g]) acc := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons]
          have hd : awGateDepth acc (fixInputAWGate x g) = awGateDepth acc g := by
            cases g with
            | const _ => rfl
            | lit l => simp only [fixInputAWGate]; split_ifs <;> rfl
            | or _ => rfl
            | and _ => rfl
          rw [hd, ih]
    exact hpref C.gates []
  have hdep : (fixInputAWAC0 x C).depth = C.depth := by
    unfold AWAC0.depth fixInputAWAC0; rw [hdep_eq]
  have heval : ∀ y : Fin r → Bool, (fixInputAWAC0 x C).eval y = C.eval (appendBits x y) := by
    intro y
    have hfold : ∀ (gs : List (AWGate (n + r))) (acc : List Bool),
        evalAWGates y (gs.map (fixInputAWGate x)) acc = evalAWGates (appendBits x y) gs acc := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro acc
          unfold evalAWGates
          simp only [List.map_cons, List.foldl_cons]
          have hg : (fixInputAWGate x g).eval y acc = g.eval (appendBits x y) acc := by
            cases g with
            | const _ => rfl
            | lit l =>
                simp only [fixInputAWGate]
                by_cases hv : l.var.1 < n <;> simp [AWGate.eval, AWLit.eval, appendBits, hv]
            | or _ => rfl
            | and _ => rfl
          rw [hg]
          exact ih _
    unfold AWAC0.eval fixInputAWAC0
    rw [hfold C.gates []]
  exact ⟨hwf, hsz, hdep, heval⟩

/-- A `BPP-AC⁰` circuit family `(r, C)` deciding a Boolean language `L` at depth `≤ d` and
polynomial size/coin budget `≤ n ^ c` with standard two-sided error `≤ 1/3` (`≥ 2/3` on YES,
`≤ 1/3` on NO). -/
def IsBPPAC0Family (d c : Nat) (r : Nat → Nat) (C : ∀ n, ProbAWAC0 n (r n))
    (L : ∀ n, (Fin n → Bool) → Bool) : Prop :=
  (∀ n, (C n).WellFormed ∧ (C n).depth ≤ d ∧ (C n).size ≤ n ^ c ∧ r n ≤ n ^ c) ∧
  ∀ (n : Nat) (x : Fin n → Bool),
    (L n x = true →
      (2 / 3 : ℚ) ≤ probEvent (unifDist (Fin (r n) → Bool)) (fun y => (C n).eval (appendBits x y))) ∧
    (L n x = false →
      probEvent (unifDist (Fin (r n) → Bool)) (fun y => (C n).eval (appendBits x y)) ≤ (1 / 3 : ℚ))

/-- Seed bit-length used by the uniform Ajtai–Wigderson derandomizer for input length `n` and
coin count `r`, using effective root `c * m` on padded tape length `max r n`. -/
def aw85DerandSeedLen (d c m n r : Nat) : Nat :=
  aw85SeedLen d c (c * m) (max r n)

/-- Computable exact count of seeds in `{0, 1}^{s}` on which `C(x, G(seed))` accepts. -/
def aw85DerandAcceptCount (d c m n r : Nat) (C : ProbAWAC0 n r) (x : Fin n → Bool) : Nat :=
  let R := max r n
  let s := aw85DerandSeedLen d c m n r
  (Finset.univ.filter fun seed : Fin s → Bool =>
    C.eval (appendBits x (truncBits (le_max_left r n) (aw85PRG d c (c * m) R seed)))).card

/-- **Explicit Computable Deterministic Majority Decider (`aw85DerandDecide`):**
Enumerates all `2^{s}` seeds of `aw85PRG d c (c * m) (max r n)` with zero non-uniform advice and
returns `true` iff at least half of the pseudorandom samples accept. -/
def aw85DerandDecide (d c m n r : Nat) (C : ProbAWAC0 n r) (x : Fin n → Bool) : Bool :=
  decide (2 ^ aw85DerandSeedLen d c m n r ≤ 2 * aw85DerandAcceptCount d c m n r C x)

/-- Exact deterministic resource accounting record for `aw85DerandDecide` at input length `n`. -/
structure AW85DerandResources where
  -- Seed bit-length `s(n)` of the explicit `AC⁰` PRG.
  seedBits : Nat
  -- Total number of deterministic seed samples enumerated (`2 ^ seedBits`).
  seedSamples : Nat
  -- Total gate-evaluation steps (`seedSamples * circuitSize`).
  totalGateSteps : Nat
  -- Deterministic register workspace bits (`2 * seedBits + 1`: seed register + accept counter).
  registerBits : Nat
  deriving DecidableEq

/-- Resource profile of `aw85DerandDecide` on a circuit of size `circSize`. -/
def aw85DerandResources (d c m n r circSize : Nat) : AW85DerandResources :=
  let s := aw85DerandSeedLen d c m n r
  ⟨s, 2 ^ s, 2 ^ s * circSize, 2 * s + 1⟩

/-- The acceptance fraction `aw85DerandAcceptCount / 2 ^ s` equals the `aw85PRGDist` acceptance
probability of the input-hardwired padded circuit. -/
theorem aw85DerandAcceptCount_div_eq_probEvent (d c m n r : Nat) (C : ProbAWAC0 n r)
    (hWF : C.WellFormed) (x : Fin n → Bool) :
    ((aw85DerandAcceptCount d c m n r C x : ℚ) / ((2 ^ aw85DerandSeedLen d c m n r : Nat) : ℚ)) =
      probEvent (aw85PRGDist d c (c * m) (max r n))
        (fixInputAWAC0 x (padCoinsAWAC0 (le_max_left r n) C)).eval := by
  set R := max r n
  set s := aw85DerandSeedLen d c m n r
  have hpad := padCoinsAWAC0_props (le_max_left r n) C hWF
  have hfix := fixInputAWAC0_props x (padCoinsAWAC0 (le_max_left r n) C) hpad.1
  have hpe :
      probEvent (aw85PRGDist d c (c * m) R)
          (fixInputAWAC0 x (padCoinsAWAC0 (le_max_left r n) C)).eval =
        probEvent (unifDist (Fin s → Bool))
          (fun seed => C.eval (appendBits x (truncBits (le_max_left r n)
            (aw85PRG d c (c * m) R seed)))) := by
    have hfn :
        (fun seed : Fin s → Bool =>
          (fixInputAWAC0 x (padCoinsAWAC0 (le_max_left r n) C)).eval (aw85PRG d c (c * m) R seed)) =
        (fun seed : Fin s → Bool =>
          C.eval (appendBits x (truncBits (le_max_left r n) (aw85PRG d c (c * m) R seed)))) := by
      funext seed
      rw [hfix.2.2.2, hpad.2.2.2]
    exact (probEvent_mapDist (aw85PRG d c (c * m) R) (unifDist (Fin s → Bool))
      (fixInputAWAC0 x (padCoinsAWAC0 (le_max_left r n) C)).eval).trans
      (congrArg (probEvent (unifDist (Fin s → Bool))) hfn)
  rw [hpe]
  unfold probEvent aw85DerandAcceptCount
  have hcard : Fintype.card (Fin s → Bool) = 2 ^ s := by simp
  have hsum :
      (∑ seed : Fin s → Bool,
          if C.eval (appendBits x (truncBits (le_max_left r n) (aw85PRG d c (c * m) R seed))) = true
          then (unifDist (Fin s → Bool)).p seed else 0) =
        ((Finset.univ.filter fun seed : Fin s → Bool =>
          C.eval (appendBits x (truncBits (le_max_left r n) (aw85PRG d c (c * m) R seed))) = true).card : ℚ) *
          (((2 ^ s : Nat) : ℚ)⁻¹) := by
    rw [← Finset.sum_filter]
    have hconst : ∀ seed : Fin s → Bool,
        (unifDist (Fin s → Bool)).p seed = ((2 ^ s : Nat) : ℚ)⁻¹ := by
      intro seed; simp [unifDist_apply, hcard]
    simp_rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, div_eq_mul_inv]

/-- **Flagship Theorem 2 (`aw85_uniform_subexp_ac0_derand`, Ajtai–Wigderson 1985):**
For every fixed depth `d ≥ 1`, polynomial exponent `c ≥ 1`, seed root `m ≥ 1`, and every
`BPP-AC⁰` circuit family `(r, C)` deciding language `L`:
there exists `N₀` such that for all `n ≥ N₀`, the explicit zero-advice majority decider
`aw85DerandDecide` satisfies:
1. Exact zero-error correctness: `aw85DerandDecide d c m n (r n) (C n) x = L n x` for every `x`.
2. Sublinear `n^{1/m}` seed length: `(res.seedBits) ^ m ≤ n`.
3. Subexponential `DTIME(2^{O(n^{1/m})})` sample/step complexity: `res.seedSamples = 2 ^ res.seedBits`
   and `res.totalGateSteps ≤ 2 ^ res.seedBits * n ^ c`.
4. Sublinear `DSPACE(O(n^{1/m}))` register workspace: `res.registerBits = 2 * res.seedBits + 1`. -/
theorem aw85_uniform_subexp_ac0_derand (d c m : Nat) (hd : 1 ≤ d) (hc : 1 ≤ c) (hm : 1 ≤ m)
    (r : Nat → Nat) (C : ∀ n, ProbAWAC0 n (r n)) (L : ∀ n, (Fin n → Bool) → Bool)
    (hBPP : IsBPPAC0Family d c r C L) :
    ∃ N₀ : Nat, ∀ n ≥ N₀,
      let res := aw85DerandResources d c m n (r n) (C n).size
      (∀ x : Fin n → Bool, aw85DerandDecide d c m n (r n) (C n) x = L n x) ∧
      res.seedBits ^ m ≤ n ∧
      res.seedSamples = 2 ^ res.seedBits ∧
      res.totalGateSteps ≤ 2 ^ res.seedBits * n ^ c ∧
      res.registerBits = 2 * res.seedBits + 1 := by
  have hcm : 1 ≤ c * m := Nat.mul_pos hc hm
  obtain ⟨N₁, hPRG⟩ := aw85_sublinear_seed_ac0_prg d c (c * m) hd hc hcm
  refine ⟨max N₁ 7, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn7 : 7 ≤ n := le_trans (le_max_right _ _) hn
  have ⟨hCwf, hCdep, hCsz, hr_le⟩ := hBPP.1 n
  set R := max (r n) n
  have hR_ge_n : n ≤ R := le_max_right _ _
  have hR_ge_N1 : N₁ ≤ R := le_trans hn1 hR_ge_n
  have hR_le_nc : R ≤ n ^ c := by
    apply max_le hr_le
    calc
      n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ c := Nat.pow_le_pow_right (by omega) hc
  have ⟨hseed_cm, hfool⟩ := hPRG R hR_ge_N1
  -- Deduce `seedBits ^ m ≤ n` from `seedBits ^ (c * m) ≤ R ≤ n ^ c`!
  have hseed_m : (aw85DerandSeedLen d c m n (r n)) ^ m ≤ n := by
    have hpowc : ((aw85DerandSeedLen d c m n (r n)) ^ m) ^ c ≤ n ^ c := by
      have heq : ((aw85DerandSeedLen d c m n (r n)) ^ m) ^ c =
          (aw85DerandSeedLen d c m n (r n)) ^ (c * m) := by
        rw [← pow_mul, Nat.mul_comm]
      rw [heq]
      exact le_trans hseed_cm hR_le_nc
    by_contra hgt
    have hlt : n < (aw85DerandSeedLen d c m n (r n)) ^ m := by omega
    have hltc : n ^ c < ((aw85DerandSeedLen d c m n (r n)) ^ m) ^ c :=
      Nat.pow_lt_pow_left hlt (by omega)
    omega
  refine ⟨?_, hseed_m, rfl, Nat.mul_le_mul_left _ hCsz, rfl⟩
  intro x
  have hpad := padCoinsAWAC0_props (le_max_left (r n) n) (C n) hCwf
  have hfix := fixInputAWAC0_props x (padCoinsAWAC0 (le_max_left (r n) n) (C n)) hpad.1
  let Cx : AWAC0 R := fixInputAWAC0 x (padCoinsAWAC0 (le_max_left (r n) n) (C n))
  have hCx_sz : Cx.size ≤ R ^ c := by
    have h1 : n ^ c ≤ R ^ c := Nat.pow_le_pow_left hR_ge_n c
    dsimp only [Cx]
    omega
  have herr := hfool Cx hfix.1 (by dsimp only [Cx]; omega) hCx_sz
  -- Relate `probEvent (unifDist (Fin R → Bool)) Cx.eval` to original `r n`-coin probability!
  have hunif_eq :
      probEvent (unifDist (Fin R → Bool)) Cx.eval =
        probEvent (unifDist (Fin (r n) → Bool)) (fun y => (C n).eval (appendBits x y)) := by
    have hfn : Cx.eval = fun y => (C n).eval (appendBits x (truncBits (le_max_left (r n) n) y)) := by
      funext y
      dsimp only [Cx]
      rw [hfix.2.2.2, hpad.2.2.2]
    rw [hfn, ← mapDist_truncBits_unif (le_max_left (r n) n), probEvent_mapDist]
  have hprg_eq := aw85DerandAcceptCount_div_eq_probEvent d c m n (r n) (C n) hCwf x
  have hRc_ge7 : (7 : ℚ) ≤ (R : ℚ) ^ c := by
    have h1 : 7 ≤ R ^ c := by
      calc
        7 ≤ R := by omega
        _ = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ c := Nat.pow_le_pow_right (by omega) hc
    exact_mod_cast h1
  have herr_lt : (1 : ℚ) / (R : ℚ) ^ c < 1 / 6 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgap : |((aw85DerandAcceptCount d c m n (r n) (C n) x : ℚ) /
      ((2 ^ aw85DerandSeedLen d c m n (r n) : Nat) : ℚ)) -
      probEvent (unifDist (Fin (r n) → Bool)) (fun y => (C n).eval (appendBits x y))| < 1 / 6 := by
    rw [hprg_eq, ← hunif_eq]
    exact lt_of_le_of_lt herr herr_lt
  have htwo_pos : (0 : ℚ) < ((2 ^ aw85DerandSeedLen d c m n (r n) : Nat) : ℚ) := by positivity
  have ⟨habs_lo, habs_hi⟩ := abs_lt.mp hgap
  unfold aw85DerandDecide
  cases hLx : L n x with
  | true =>
      have hyes := (hBPP.2 n x).1 hLx
      have hgt_half : (1 / 2 : ℚ) <
          (aw85DerandAcceptCount d c m n (r n) (C n) x : ℚ) /
            ((2 ^ aw85DerandSeedLen d c m n (r n) : Nat) : ℚ) := by linarith
      have hmul : ((2 ^ aw85DerandSeedLen d c m n (r n) : Nat) : ℚ) <
          2 * (aw85DerandAcceptCount d c m n (r n) (C n) x : ℚ) := by
        rw [div_lt_div_iff₀ (by norm_num) htwo_pos] at hgt_half
        linarith
      have hnat : 2 ^ aw85DerandSeedLen d c m n (r n) ≤
          2 * aw85DerandAcceptCount d c m n (r n) (C n) x := by
        have hnat' : 2 ^ aw85DerandSeedLen d c m n (r n) <
            2 * aw85DerandAcceptCount d c m n (r n) (C n) x := by exact_mod_cast hmul
        omega
      exact decide_eq_true hnat
  | false =>
      have hno := (hBPP.2 n x).2 hLx
      have hlt_half :
          (aw85DerandAcceptCount d c m n (r n) (C n) x : ℚ) /
            ((2 ^ aw85DerandSeedLen d c m n (r n) : Nat) : ℚ) < 1 / 2 := by linarith
      have hmul : 2 * (aw85DerandAcceptCount d c m n (r n) (C n) x : ℚ) <
          ((2 ^ aw85DerandSeedLen d c m n (r n) : Nat) : ℚ) := by
        rw [div_lt_div_iff₀ htwo_pos (by norm_num)] at hlt_half
        linarith
      have hnat : 2 * aw85DerandAcceptCount d c m n (r n) (C n) x <
          2 ^ aw85DerandSeedLen d c m n (r n) := by exact_mod_cast hmul
      exact decide_eq_false (by omega)

end UniformSubexpDerand

/-! ## Section 3: Concrete Verified `k`-Wise Decision-Tree Witnesses -/

section ConcreteWitnesses

/-- Concrete depth-`2` decision tree over `5` variables querying coordinates `0` and `2`. -/
def aw85WitnessDT5 : AWDT 5 :=
  .branch ⟨0, by decide⟩ (.branch ⟨2, by decide⟩ (.leaf false) (.leaf true)) (.leaf true)

/-- Concrete depth-`2` decision tree over `7` variables querying coordinates `1`, `4`, and `6`. -/
def aw85WitnessDT7 : AWDT 7 :=
  .branch ⟨1, by decide⟩
    (.branch ⟨4, by decide⟩ (.leaf false) (.leaf true))
    (.branch ⟨6, by decide⟩ (.leaf true) (.leaf false))

/-- Concrete depth-`2` decision tree over `4` Boolean variables querying coordinates `0` and `3`. -/
def aw85WitnessDT4 : AWDT 4 :=
  .branch ⟨0, by decide⟩ (.branch ⟨3, by decide⟩ (.leaf false) (.leaf true)) (.leaf true)

/-- **Concrete `k = 2` Witness over `ZMod 5` (`witness_k2_zmod5_exact_zero_error`):**
`polyKWiseGenDist 5 2 5` achieves exact `0`-error expectation on `aw85WitnessDT5` composed with
zero-testing `z ↦ (z == 0)`, with both expectations equal to `9 / 25`. -/
theorem witness_k2_zmod5_exact_zero_error :
    let g : ZMod 5 → Bool := fun z => decide (z = 0)
    let ev : (Fin 5 → ZMod 5) → Bool := fun x => aw85WitnessDT5.eval (fun i => g (x i))
    probEvent (polyKWiseGenDist 5 2 5) ev = probEvent (unifDist (Fin 5 → ZMod 5)) ev ∧
    probEvent (polyKWiseGenDist 5 2 5) ev = 9 / 25 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g : ZMod 5 → Bool := fun z => decide (z = 0)
  let ev : (Fin 5 → ZMod 5) → Bool := fun x => aw85WitnessDT5.eval (fun i => g (x i))
  have heq : probEvent (polyKWiseGenDist 5 2 5) ev = probEvent (unifDist (Fin 5 → ZMod 5)) ev :=
    kWiseVal_fools_shallow_dt (polyKWiseGen_isKWiseUniform (n := 5) (k := 2) (q := 5) le_rfl)
      g aw85WitnessDT5 (by decide)
  refine ⟨heq, ?_⟩
  rw [heq]
  -- Project `unifDist (Fin 5 → ZMod 5)` onto the 2 queried coordinates `(0, 2)`.
  let idx : Fin 2 → Fin 5 := ![⟨0, by decide⟩, ⟨2, by decide⟩]
  have hinj : Function.Injective idx := by decide
  have hproj : mapDist (projCoords idx) (unifDist (Fin 5 → ZMod 5)) = unifDist (Fin 2 → ZMod 5) :=
    unifDist_isKWiseUniformVal (n := 5) (k := 2) 2 le_rfl idx hinj
  let ev2 : (Fin 2 → ZMod 5) → Bool := fun y =>
    if g (y 0) then true else g (y 1)
  have hfac : ev = fun x => ev2 (projCoords idx x) := by
    funext x
    simp only [ev, ev2, aw85WitnessDT5, AWDT.eval, projCoords, idx, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change (if g (x ⟨0, by decide⟩) = true then true
      else if g (x ⟨2, by decide⟩) = true then true else false) =
      if g (x ⟨0, by decide⟩) = true then true else g (x ⟨2, by decide⟩)
    cases g (x ⟨0, by decide⟩) <;> cases g (x ⟨2, by decide⟩) <;> rfl
  rw [hfac, ← probEvent_mapDist, hproj]
  -- Evaluate `probEvent (unifDist (Fin 2 → ZMod 5)) ev2 = 9 / 25` cleanly via product equivalence.
  let e : (ZMod 5 × ZMod 5) ≃ (Fin 2 → ZMod 5) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun y => (y 0, y 1)
      left_inv := fun _ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  have he : ∀ p : ZMod 5 × ZMod 5, e p = ![p.1, p.2] := fun _ => rfl
  unfold probEvent
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hp_unif : ∀ y : Fin 2 → ZMod 5, (unifDist (Fin 2 → ZMod 5)).p y = 1 / 25 := by
    intro y; simp [unifDist_apply]
  simp_rw [hp_unif]
  have hinner : ∀ a : ZMod 5,
      (∑ b : ZMod 5, if ev2 (e (a, b)) = true then (1 / 25 : ℚ) else 0) =
        if a = 0 then 5 / 25 else 1 / 25 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h1 : ∀ b : ZMod 5, ev2 (e (0, b)) = true := fun b => by simp [ev2, he, g]
      simp [h1]; ring
    · have h1 : ∀ b : ZMod 5, ev2 (e (a, b)) = true ↔ b = 0 := fun b => by
        simp [ev2, he, g, ha]
      simp_rw [h1]
      simp [ha]
  simp_rw [hinner]
  have hsplit : (∑ a : ZMod 5, if a = 0 then (5 / 25 : ℚ) else 1 / 25) =
      (∑ a : ZMod 5, if a = 0 then (4 / 25 : ℚ) else 0) + ∑ _a : ZMod 5, (1 / 25 : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hsplit]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  norm_num

/-- **Concrete `k = 3` Witness over `ZMod 7` (`witness_k3_zmod7_exact_zero_error`):**
`polyKWiseGenDist 7 3 7` achieves exact `0`-error expectation on `aw85WitnessDT7` (which queries
`3` distinct coordinates `1, 4, 6` at depth `2 ≤ 3`), with both expectations equal to `12 / 49`. -/
theorem witness_k3_zmod7_exact_zero_error :
    let g : ZMod 7 → Bool := fun z => decide (z = 0)
    let ev : (Fin 7 → ZMod 7) → Bool := fun x => aw85WitnessDT7.eval (fun i => g (x i))
    probEvent (polyKWiseGenDist 7 3 7) ev = probEvent (unifDist (Fin 7 → ZMod 7)) ev ∧
    probEvent (polyKWiseGenDist 7 3 7) ev = 12 / 49 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let g : ZMod 7 → Bool := fun z => decide (z = 0)
  let ev : (Fin 7 → ZMod 7) → Bool := fun x => aw85WitnessDT7.eval (fun i => g (x i))
  have heq : probEvent (polyKWiseGenDist 7 3 7) ev = probEvent (unifDist (Fin 7 → ZMod 7)) ev :=
    kWiseVal_fools_shallow_dt (polyKWiseGen_isKWiseUniform (n := 7) (k := 3) (q := 7) le_rfl)
      g aw85WitnessDT7 (by decide)
  refine ⟨heq, ?_⟩
  rw [heq]
  let idx : Fin 3 → Fin 7 := ![⟨1, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩]
  have hinj : Function.Injective idx := by decide
  have hproj : mapDist (projCoords idx) (unifDist (Fin 7 → ZMod 7)) = unifDist (Fin 3 → ZMod 7) :=
    unifDist_isKWiseUniformVal (n := 7) (k := 3) 3 le_rfl idx hinj
  let ev3 : (Fin 3 → ZMod 7) → Bool := fun y =>
    if g (y 0) then !(g (y 2)) else g (y 1)
  have hfac : ev = fun x => ev3 (projCoords idx x) := by
    funext x
    change (if g (x ⟨1, by decide⟩) = true then
        if g (x ⟨6, by decide⟩) = true then false else true
      else if g (x ⟨4, by decide⟩) = true then true else false) =
      if g (x ⟨1, by decide⟩) = true then !(g (x ⟨6, by decide⟩)) else g (x ⟨4, by decide⟩)
    cases g (x ⟨1, by decide⟩) <;> cases g (x ⟨4, by decide⟩) <;>
      cases g (x ⟨6, by decide⟩) <;> rfl
  rw [hfac, ← probEvent_mapDist, hproj]
  let e : (ZMod 7 × (ZMod 7 × ZMod 7)) ≃ (Fin 3 → ZMod 7) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun y => (y 0, (y 1, y 2))
      left_inv := fun _ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  unfold probEvent
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hp_unif : ∀ y : Fin 3 → ZMod 7, (unifDist (Fin 3 → ZMod 7)).p y = 1 / 343 := by
    intro y; simp [unifDist_apply]
  simp_rw [hp_unif, Fintype.sum_prod_type]
  have hinner : ∀ a : ZMod 7,
      (∑ b : ZMod 7, ∑ c : ZMod 7, if ev3 (e (a, b, c)) = true then (1 / 343 : ℚ) else 0) =
        if a = 0 then 42 / 343 else 7 / 343 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h1 : ∀ b c : ZMod 7, ev3 (e (0, b, c)) = true ↔ c ≠ 0 := fun b c => by
        have hv0 : e (0, b, c) 0 = 0 := rfl
        have hv2 : e (0, b, c) 2 = c := rfl
        simp [ev3, hv0, hv2, g]
      simp_rw [h1]
      have hc : (∑ c : ZMod 7, if c ≠ 0 then (1 / 343 : ℚ) else 0) = 6 / 343 := by
        have htot : (∑ c : ZMod 7, if c ≠ 0 then (1 / 343 : ℚ) else 0) + (1 / 343 : ℚ) =
            ∑ _c : ZMod 7, (1 / 343 : ℚ) := by
          have h0 : (1 / 343 : ℚ) = ∑ c : ZMod 7, if c = 0 then (1 / 343 : ℚ) else 0 := by simp
          rw [h0, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by by_cases hc0 : c = 0 <;> simp [hc0]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at htot
        linarith
      simp_rw [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      norm_num
    · have h1 : ∀ b c : ZMod 7, ev3 (e (a, b, c)) = true ↔ b = 0 := fun b c => by
        have hv0 : e (a, b, c) 0 = a := rfl
        have hv1 : e (a, b, c) 1 = b := rfl
        simp [ev3, hv0, hv1, g, ha]
      simp_rw [h1]
      have h2 : ∀ b : ZMod 7,
          (∑ _c : ZMod 7, if b = 0 then (1 / 343 : ℚ) else 0) =
            if b = 0 then 7 / 343 else 0 := by
        intro b
        split_ifs
        · simp; norm_num
        · simp
      simp_rw [h2]
      simp [ha]
  simp_rw [hinner]
  have hsplit : (∑ a : ZMod 7, if a = 0 then (42 / 343 : ℚ) else 7 / 343) =
      (∑ a : ZMod 7, if a = 0 then (35 / 343 : ℚ) else 0) + ∑ _a : ZMod 7, (7 / 343 : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hsplit]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul]
  norm_num

/-- **Concrete `k = 2` Boolean `GF(2^r)` Witness (`witness_k2_bool_gf2_exact`):**
`polyKWiseBoolDist 4 2` achieves exact `0`-error expectation `3 / 4` on `aw85WitnessDT4`. -/
theorem witness_k2_bool_gf2_exact :
    probEvent (polyKWiseBoolDist 4 2) aw85WitnessDT4.eval =
      probEvent (unifDist (Fin 4 → Bool)) aw85WitnessDT4.eval ∧
    probEvent (polyKWiseBoolDist 4 2) aw85WitnessDT4.eval = 3 / 4 := by
  have heq := kWise_fools_shallow_dt (polyKWiseBoolGen_isKWiseUniform 4 2) aw85WitnessDT4 (by decide)
  refine ⟨heq, ?_⟩
  rw [heq]
  let idx : Fin 2 → Fin 4 := ![⟨0, by decide⟩, ⟨3, by decide⟩]
  have hinj : Function.Injective idx := by decide
  have hproj : mapDist (projCoords idx) (unifDist (Fin 4 → Bool)) = unifDist (Fin 2 → Bool) :=
    unifDist_isKWiseUniformVal (n := 4) (k := 2) 2 le_rfl idx hinj
  let ev2 : (Fin 2 → Bool) → Bool := fun y => y 0 || y 1
  have hfac : aw85WitnessDT4.eval = fun x => ev2 (projCoords idx x) := by
    funext x
    change (if x ⟨0, by decide⟩ = true then true
      else if x ⟨3, by decide⟩ = true then true else false) =
      (x ⟨0, by decide⟩ || x ⟨3, by decide⟩)
    cases x ⟨0, by decide⟩ <;> cases x ⟨3, by decide⟩ <;> rfl
  rw [hfac, ← probEvent_mapDist, hproj]
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun y => (y 0, y 1)
      left_inv := fun _ => rfl
      right_inv := fun y => by funext i; fin_cases i <;> rfl }
  have he : ∀ p : Bool × Bool, e p = ![p.1, p.2] := fun _ => rfl
  unfold probEvent
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hp_unif : ∀ y : Fin 2 → Bool, (unifDist (Fin 2 → Bool)).p y = 1 / 4 := by
    intro y; simp [unifDist_apply]
  simp_rw [hp_unif]
  simp [ev2, he]
  norm_num

end ConcreteWitnesses

/-! ## Section 4: Sharpness Contrast — `(n - 1)`-Wise Uniformity Fails `PARITY_n` -/

section ParitySharpness

/-- Boolean parity (`XOR` of all `n` coordinates) on `Fin n → Bool`. -/
def awParity {n : Nat} (x : Fin n → Bool) : Bool :=
  (List.finRange n).foldr (fun i acc => xor (x i) acc) false

/-- Flipping any single coordinate `v` negates `awParity x`. -/
theorem awParity_update {n : Nat} (x : Fin n → Bool) (v : Fin n) (b : Bool) :
    awParity (Function.update x v b) = xor (xor b (x v)) (awParity x) := by
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun i acc => xor (Function.update x v b i) acc) false =
        if v ∈ l then xor (xor b (x v)) (l.foldr (fun i acc => xor (x i) acc) false)
        else l.foldr (fun i acc => xor (x i) acc) false := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
        intro hnd
        obtain ⟨hanin, hasnd⟩ := List.nodup_cons.mp hnd
        simp only [List.foldr_cons, ih hasnd]
        by_cases hva : v = a
        · subst hva
          simp only [List.mem_cons, true_or, ↓reduceIte, hanin, Function.update_self]
          cases b <;> cases x v <;> cases as.foldr (fun i acc => xor (x i) acc) false <;> rfl
        · have hne : a ≠ v := Ne.symm hva
          simp only [List.mem_cons, hva, false_or, Function.update_of_ne hne]
          by_cases hvas : v ∈ as
          · simp only [hvas, ↓reduceIte]
            cases b <;> cases x v <;> cases x a <;>
              cases as.foldr (fun i acc => xor (x i) acc) false <;> rfl
          · simp only [hvas, ↓reduceIte]
  have h := hfold (List.finRange n) (List.nodup_finRange n)
  simpa [awParity, List.mem_finRange] using h

/-- Flipping coordinate `v` to `!x v` strictly negates `awParity x`. -/
theorem awParity_flip {n : Nat} (x : Fin n → Bool) (v : Fin n) :
    awParity (Function.update x v (!(x v))) = !(awParity x) := by
  rw [awParity_update]
  cases x v <;> cases awParity x <;> rfl

/-- Cardinality of even-parity strings matching any partial assignment on `S` when `v₀ ∉ S`:
there are exactly `2 ^ (n - 1 - S.card)` such strings. -/
theorem card_evenParity_matching {n : Nat} (S : Finset (Fin n)) (v₀ : Fin n) (hv₀ : v₀ ∉ S)
    (y : S → Bool) :
    (Finset.univ.filter fun x : Fin n → Bool =>
        (∀ i : S, x i.1 = y i) ∧ awParity x = false).card = 2 ^ (n - 1 - S.card) := by
  let R : Finset (Fin n) := (Finset.univ.erase v₀) \ S
  have hR_card : R.card = n - 1 - S.card := by
    have hsub : S ⊆ Finset.univ.erase v₀ := fun i hi =>
      Finset.mem_erase.mpr ⟨fun heq => hv₀ (heq ▸ hi), Finset.mem_univ i⟩
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ, Fintype.card_fin]
  -- Define explicit bijection between `R → Bool` and the filtered even-parity strings!
  let baseOf (z : R → Bool) : Fin n → Bool := fun i =>
    if hS : i ∈ S then y ⟨i, hS⟩
    else if hR : i ∈ R then z ⟨i, hR⟩
    else false
  let extOf (z : R → Bool) : Fin n → Bool :=
    Function.update (baseOf z) v₀ (awParity (baseOf z))
  have hbase_v0 : ∀ z : R → Bool, baseOf z v₀ = false := by
    intro z
    have hvR : v₀ ∉ R := by simp [R]
    simp [baseOf, hv₀, hvR]
  have hext_even : ∀ z : R → Bool, awParity (extOf z) = false := by
    intro z
    dsimp only [extOf]
    rw [awParity_update, hbase_v0]
    cases awParity (baseOf z) <;> rfl
  have hext_S : ∀ (z : R → Bool) (i : S), extOf z i.1 = y i := by
    intro z i
    have hne : i.1 ≠ v₀ := fun h => hv₀ (h ▸ i.2)
    simp [extOf, hne, baseOf, i.2]
  have hext_R : ∀ (z : R → Bool) (i : R), extOf z i.1 = z i := by
    intro z i
    have hne : i.1 ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp i.2).1).1
    have hninS : i.1 ∉ S := (Finset.mem_sdiff.mp i.2).2
    simp [extOf, hne, baseOf, hninS, i.2]
  have hbij : (Finset.univ : Finset (R → Bool)).card =
      (Finset.univ.filter fun x : Fin n → Bool =>
        (∀ i : S, x i.1 = y i) ∧ awParity x = false).card := by
    refine Finset.card_bij (fun z _ => extOf z) ?_ ?_ ?_
    · intro z _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_S z, hext_even z⟩
    · intro z₁ _ z₂ _ heq
      funext i
      have h1 := congrFun heq i.1
      rw [hext_R z₁ i, hext_R z₂ i] at h1
      exact h1
    · intro x hx
      obtain ⟨_, hxS, hxEven⟩ := Finset.mem_filter.mp hx
      refine ⟨fun i => x i.1, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i = v₀
      · rw [hi]
        have hagree : ∀ j ≠ v₀, x j = baseOf (fun k => x k.1) j := by
          intro j hj
          by_cases hjS : j ∈ S
          · simp [baseOf, hjS, hxS ⟨j, hjS⟩]
          · have hjR : j ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hjS⟩
            simp [baseOf, hjS, hjR]
        have hx_upd : x = Function.update (baseOf (fun k => x k.1)) v₀ (x v₀) := by
          funext j
          by_cases hj : j = v₀
          · subst hj; simp
          · simp [hj, hagree j hj]
        have hpar : awParity (baseOf (fun k => x k.1)) = x v₀ := by
          have hp := congrArg awParity hx_upd
          rw [hxEven, awParity_update, hbase_v0 (fun k => x k.1)] at hp
          cases hxv : x v₀ <;> cases hpb : awParity (baseOf (fun k => x k.1)) <;>
            simp [hxv, hpb] at hp ⊢
        simp [extOf, hpar]
      · by_cases hiS : i ∈ S
        · simp [extOf, hi, baseOf, hiS, hxS ⟨i, hiS⟩]
        · have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, hiS⟩
          simp [extOf, hi, baseOf, hiS, hiR]
  rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hR_card]

/-- Uniform distribution on even-parity strings `{x : Fin n → Bool | awParity x = false}` (`n ≥ 1`). -/
def evenParityDist (n : Nat) (hn : 1 ≤ n) : NisanZuckermanExtractorCore.Dist (Fin n → Bool) where
  p x := if awParity x = false then ((2 ^ (n - 1) : Nat) : ℚ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_evenParity_matching (n := n) (∅ : Finset (Fin n)) ⟨0, by omega⟩
      (Finset.notMem_empty _) (fun i => absurd i.2 (Finset.notMem_empty _))
    have hfilt : (Finset.univ.filter fun x : Fin n → Bool => awParity x = false) =
        Finset.univ.filter fun x : Fin n → Bool =>
          (∀ i : (∅ : Finset (Fin n)), x i.1 = absurd i.2 (Finset.notMem_empty _)) ∧
            awParity x = false := by
      ext x; simp
    rw [hfilt, hcard]
    simp only [Finset.card_empty, Nat.sub_zero]
    have hne : ((2 ^ (n - 1) : Nat) : ℚ) ≠ 0 := by positivity
    exact mul_inv_cancel₀ hne

/-- `evenParityDist n hn` is exact `(n - 1)`-wise uniform on `Fin n → Bool`! -/
theorem evenParityDist_isKWiseUniform (n : Nat) (hn : 1 ≤ n) :
    IsKWiseUniform (n - 1) (evenParityDist n hn) := by
  intro m hm idx hinj
  ext y
  simp only [mapDist, unifDist_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let S : Finset (Fin n) := Finset.univ.image idx
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [hScard, Finset.card_univ, Fintype.card_fin]; omega
  have hex : ∃ v₀ : Fin n, v₀ ∉ S := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ S := fun v _ => hno v
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v₀, hv₀⟩ := hex
  -- Define target partial assignment `yS : S → Bool` corresponding to `y : Fin m → Bool`.
  let yS : S → Bool := fun s =>
    y (Classical.choose (Finset.mem_image.mp s.2))
  have hyS_at : ∀ j : Fin m, yS ⟨idx j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ = y j := by
    intro j
    dsimp only [yS]
    have hspec := (Classical.choose_spec
      (Finset.mem_image.mp (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩ : idx j ∈ S))).2
    rw [hinj hspec]
  have hsum_eq :
      (∑ x : Fin n → Bool, if projCoords idx x = y then (evenParityDist n hn).p x else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool =>
            (∀ i : S, x i.1 = yS i) ∧ awParity x = false),
          ((2 ^ (n - 1) : Nat) : ℚ)⁻¹ := by
    rw [← Finset.sum_filter]
    have hfilt_eq :
        (Finset.univ.filter fun x : Fin n → Bool => projCoords idx x = y) =
          (Finset.univ.filter fun x : Fin n → Bool => ∀ i : S, x i.1 = yS i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, projCoords]
      constructor
      · intro h ⟨v, hv⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hyS_at j]; exact h j
      · intro h j
        have := h ⟨idx j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
        rwa [hyS_at j] at this
    rw [hfilt_eq]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [evenParityDist]
    split_ifs <;> simp_all
  rw [hsum_eq, Finset.sum_const, card_evenParity_matching S v₀ hv₀ yS, hScard, nsmul_eq_mul]
  have hadd : (n - 1 - m) + m = n - 1 := by omega
  have hpow : ((2 ^ (n - 1) : Nat) : ℚ) = ((2 ^ (n - 1 - m) : Nat) : ℚ) * ((2 ^ m : Nat) : ℚ) := by
    rw [← Nat.cast_mul, ← pow_add, hadd]
  rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `evenParityDist n hn` puts probability `0` on odd-parity (`awParity = true`) strings. -/
theorem probEvent_evenParityDist_parity (n : Nat) (hn : 1 ≤ n) :
    probEvent (evenParityDist n hn) awParity = 0 := by
  unfold probEvent evenParityDist
  refine Finset.sum_eq_zero fun x _ => ?_
  cases h : awParity x <;> simp [h]

/-- Under `unifDist (Fin n → Bool)` (`n ≥ 1`), `awParity` has exact probability `1 / 2`. -/
theorem probEvent_unifDist_parity (n : Nat) (hn : 1 ≤ n) :
    probEvent (unifDist (Fin n → Bool)) awParity = 1 / 2 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let flip0 : Equiv.Perm (Fin n → Bool) :=
    { toFun := fun x => Function.update x v₀ (!(x v₀))
      invFun := fun x => Function.update x v₀ (!(x v₀))
      left_inv := fun x => by
        funext i; by_cases h : i = v₀
        · subst h; simp
        · simp [h]
      right_inv := fun x => by
        funext i; by_cases h : i = v₀
        · subst h; simp
        · simp [h] }
  have hcomp : probEvent (unifDist (Fin n → Bool)) (fun x => !(awParity x)) =
      probEvent (unifDist (Fin n → Bool)) awParity := by
    unfold probEvent
    rw [← Equiv.sum_comp flip0]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfl : awParity (flip0 x) = !(awParity x) := awParity_flip x v₀
    simp [hfl, unifDist_apply]
  have hsum1 : probEvent (unifDist (Fin n → Bool)) awParity +
      probEvent (unifDist (Fin n → Bool)) (fun x => !(awParity x)) = 1 := by
    unfold probEvent
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x : Fin n → Bool,
        (if awParity x = true then (unifDist (Fin n → Bool)).p x else 0) +
          (if (!(awParity x)) = true then (unifDist (Fin n → Bool)).p x else 0) =
          (unifDist (Fin n → Bool)).p x := by
      intro x; cases awParity x <;> simp
    simp_rw [h1]
    exact (unifDist (Fin n → Bool)).sum_one
  linarith

/-- **Sharpness Contrast (`aw85_kwise_fails_parity`):**
For every `n ≥ 1`, there exists an explicit computable distribution `D = evenParityDist n hn` on
`{0, 1}^n` that is `(n - 1)`-wise uniform yet is distinguished from uniform by `PARITY_n` with
exact advantage `1 / 2`. Hence `k`-wise independence alone cannot fool `AC⁰[2]` even at `k = n - 1`,
highlighting why Ajtai–Wigderson's restriction collapse is intrinsically an `AC⁰` theorem. -/
theorem aw85_kwise_fails_parity (n : Nat) (hn : 1 ≤ n) :
    IsKWiseUniform (n - 1) (evenParityDist n hn) ∧
    |probEvent (evenParityDist n hn) awParity - probEvent (unifDist (Fin n → Bool)) awParity| =
      1 / 2 := by
  refine ⟨evenParityDist_isKWiseUniform n hn, ?_⟩
  rw [probEvent_evenParityDist_parity n hn, probEvent_unifDist_parity n hn]
  norm_num

end ParitySharpness

end PNP.AW85SubexpAC0DerandTheorem
