/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AllenderKouckySelfReducibilityCore
import PNP.Depth3TC0AndPRFFrontier

/-!
# Multi-Output `TC⁰` & `ACC⁰[m]` Composition Engine & Integer Ceiling-Root Algebra

This module develops the exact integer root arithmetic and zero-depth-overhead multi-output
circuit composition engine underlying Eric Allender & Michal Koucký's (*CCC 2008*, pp. 25–30;
*J. ACM* 57(3):Article 14, 2010) lower-bound amplification theorem for `TC⁰` and `ACC⁰[m]`:

1. **Exact Integer Root Ceiling (`natCeilRoot`) & Amplification Exponent Algebra (`Section 1`):**
   - Choice-free integer ceiling `t`-th root `natCeilRoot t n` (`(r - 1)^t < n ≤ r^t`) with
     monotonicity, anti-monotonicity in `t`, exactness on `t`-th powers, and the pure-`Nat`
     Allender–Koucký block-power inequality (`ak_block_power_bound`) bounding `m^{k + c - 1}` both
     by `2^{k + c} * N * natCeilRoot t N` and in root-free power form
     `(m^{k + c - 1})^t ≤ (2^{k + c} * N)^t * N` at `k = c * t`.
2. **Multi-Output `TC⁰` & `ACC⁰[m]` Composition Engine (`Section 2`):**
   - Defines `TC0MultiCircuit` and `ACC0MultiCircuit m` with exact `depth`, `size`, `wireCount`,
     and `maxAbsWeight`, together with zero-depth-overhead subcircuit rewiring
     (`appendTC0Subcircuit`, `appendACC0Subcircuit`), parallel layer replication
     (`replicateLayerTC0`, `replicateLayerACC0`), and `(k + 1)`-level `m`-ary block-tree
     composition (`composeBlockTreeTC0`, `composeBlockTreeACC0`) satisfying additive depth
     `≤ (k + 1) · d`, multiplicative gate/wire bounds `≤ (k + 1) · m^k · S(m)`, and exact bit-level
     agreement with `evalS5BitsBlockTree` (`evalReduceLayers_s5_spec`).

## Attribution & Prior Art

Builds on Allender–Koucký (*CCC 2008* / *JACM* 2010) and Barrington (*JCSS* 1989), connecting
`PNP.AllenderKouckySelfReducibilityCore`, `PNP.ThresholdAndNaturalProofsFrontier`,
`PNP.Depth3TC0AndPRFFrontier`, and `PNP.WilliamsACC0Bridge`. Related Lean 4 prior art on `TC⁰`
circuits appears in `cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/TC0/*`).

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.AllenderKouckyTC0Amplification

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.AlogtimeAndBFVP (BitProj evalProjList evalProjList_length lookup_evalProjList ProjReduces
  treeBits treeBits_add_two treeBits_pos bfvpHeight bfvpHeight_treeBits evalTreeBits bfvpWord
  bfvpWord_in_nc1 nc1_reduces_to_bfvp)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons TC0GateOp TC0Circuit
  ltfWireSum tc0EvalGates tc0GateDepth tc0Depths InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0GateFanIn tc0WireCount gates_length_le_wireCount)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.AllenderKouckySelfReducibility

/-! ## Section 1: Exact Integer Ceiling Roots (`natCeilRoot`) & Amplification Exponent Algebra -/

/-- Constructive integer ceiling `t`-th root: for `t ≥ 1`, returns the least `r : Nat` such that
`n ≤ r ^ t`. -/
def natCeilRoot (t n : Nat) : Nat :=
  ((List.range (n + 1)).find? (fun r => decide (n ≤ r ^ t))).getD n

private theorem self_le_pow_self {t : Nat} (ht : 1 ≤ t) (n : Nat) : n ≤ n ^ t := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Nat.zero_le _
  · calc
      n = n ^ 1 := (Nat.pow_one n).symm
      _ ≤ n ^ t := Nat.pow_le_pow_right hpos ht

private theorem natCeilRoot_find_some {t : Nat} (ht : 1 ≤ t) (n : Nat) :
    ∃ r, (List.range (n + 1)).find? (fun r => decide (n ≤ r ^ t)) = some r := by
  by_contra hnone
  push Not at hnone
  have hall : (List.range (n + 1)).find? (fun r => decide (n ≤ r ^ t)) = none := by
    cases h : (List.range (n + 1)).find? (fun r => decide (n ≤ r ^ t)) with
    | none => rfl
    | some r => exact absurd h (hnone r)
  have hmem : n ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_self n)
  have hfalse := List.find?_eq_none.mp hall n hmem
  simp [self_le_pow_self ht n] at hfalse

/-- Fundamental upper bound `n ≤ (natCeilRoot t n) ^ t` for `t ≥ 1`. -/
theorem le_pow_natCeilRoot {t : Nat} (ht : 1 ≤ t) (n : Nat) :
    n ≤ (natCeilRoot t n) ^ t := by
  obtain ⟨r, hr⟩ := natCeilRoot_find_some ht n
  dsimp only [natCeilRoot]
  rw [hr, Option.getD_some]
  exact decide_eq_true_eq.mp (List.find?_some (p := fun x => decide (n ≤ x ^ t)) hr)

/-- Minimality of `natCeilRoot`: every `r < natCeilRoot t n` satisfies `r ^ t < n` (for `t ≥ 1`). -/
theorem natCeilRoot_min {t : Nat} (ht : 1 ≤ t) (n r : Nat) (hr : r < natCeilRoot t n) :
    r ^ t < n := by
  obtain ⟨m, hm⟩ := natCeilRoot_find_some ht n
  have hmeq : natCeilRoot t n = m := by dsimp only [natCeilRoot]; rw [hm, Option.getD_some]
  rw [hmeq] at hr
  have hlt_n1 : m < n + 1 := List.mem_range.mp (List.mem_of_find?_eq_some hm)
  by_contra hge
  have hle : n ≤ r ^ t := Nat.le_of_not_lt hge
  -- Any earlier element in `List.range (n + 1)` before `find?` must evaluate to `false`.
  have hsplit : List.range (n + 1) = List.range r ++ (r :: (List.range (n + 1)).drop (r + 1)) := by
    apply List.ext_getElem?
    intro i
    by_cases hi1 : i < r
    · rw [List.getElem?_range (by omega), List.getElem?_append_left (by simp [hi1]),
        List.getElem?_range hi1]
    · by_cases hi2 : i = r
      · subst hi2
        rw [List.getElem?_range (by omega), List.getElem?_append_right (by simp),
          List.length_range, Nat.sub_self, List.getElem?_cons_zero]
      · rw [List.getElem?_append_right (by simp; omega), List.length_range]
        have hpos : 0 < i - r := by omega
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - r ≠ 0) with ⟨d, hd⟩
        rw [hd, List.getElem?_cons_succ, List.getElem?_drop]
        congr 1; omega
  rw [hsplit, List.find?_append] at hm
  cases hf : (List.range r).find? (fun x => decide (n ≤ x ^ t)) with
  | some u =>
      rw [hf] at hm
      have humeq : u = m := Option.some.inj hm
      have hu : u < r := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      omega
  | none =>
      rw [hf] at hm
      simp only [Option.none_or, List.find?_cons, decide_eq_true hle,
        Option.some.injEq] at hm
      omega

/-- Positivity: `1 ≤ natCeilRoot t n` whenever `1 ≤ t` and `1 ≤ n`. -/
theorem natCeilRoot_pos {t n : Nat} (ht : 1 ≤ t) (hn : 1 ≤ n) : 1 ≤ natCeilRoot t n := by
  by_contra h0
  have hz : natCeilRoot t n = 0 := by omega
  have hle := le_pow_natCeilRoot ht n
  rw [hz, Nat.zero_pow (by omega)] at hle
  omega

/-- Monotonicity of `natCeilRoot t` in `n` for `1 ≤ t`. -/
theorem natCeilRoot_mono {t n₁ n₂ : Nat} (ht : 1 ≤ t) (hle : n₁ ≤ n₂) :
    natCeilRoot t n₁ ≤ natCeilRoot t n₂ := by
  by_contra hgt
  have hlt : natCeilRoot t n₂ < natCeilRoot t n₁ := Nat.lt_of_not_le hgt
  have h1 := natCeilRoot_min ht n₁ (natCeilRoot t n₂) hlt
  have h2 := le_pow_natCeilRoot ht n₂
  omega

/-- Monotonicity inverse for `t`-th powers (`1 ≤ t`): `a ^ t ≤ b ^ t → a ≤ b`. -/
theorem le_of_pow_le_pow {t a b : Nat} (ht : 1 ≤ t) (h : a ^ t ≤ b ^ t) : a ≤ b := by
  by_contra hgt
  have hba : b < a := Nat.lt_of_not_le hgt
  have hpow : b ^ t < a ^ t := Nat.pow_lt_pow_left hba (by omega)
  omega

/-- Strict monotonicity inverse for `t`-th powers (`1 ≤ t`): `a ^ t < b ^ t → a < b`. -/
theorem lt_of_pow_lt_pow {t a b : Nat} (_ht : 1 ≤ t) (h : a ^ t < b ^ t) : a < b := by
  by_contra hge
  have hab : b ≤ a := Nat.le_of_not_lt hge
  have hpow : b ^ t ≤ a ^ t := Nat.pow_le_pow_left hab t
  omega

/-- Anti-monotonicity of `natCeilRoot` in the root index `t` for `n ≥ 1`:
`1 ≤ t₁ → t₁ ≤ t₂ → natCeilRoot t₂ n ≤ natCeilRoot t₁ n`. -/
theorem natCeilRoot_anti_exp {t₁ t₂ n : Nat} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) (hn : 1 ≤ n) :
    natCeilRoot t₂ n ≤ natCeilRoot t₁ n := by
  have hr1_pos := natCeilRoot_pos ht₁ hn
  have hpow : n ≤ (natCeilRoot t₁ n) ^ t₂ :=
    Nat.le_trans (le_pow_natCeilRoot ht₁ n) (Nat.pow_le_pow_right hr1_pos hle)
  by_contra hgt
  have hlt : natCeilRoot t₁ n < natCeilRoot t₂ n := Nat.lt_of_not_le hgt
  have hmin := natCeilRoot_min (by omega) n (natCeilRoot t₁ n) hlt
  omega

/-- Exactness of `natCeilRoot` on exact `t`-th powers (`t ≥ 1`): `natCeilRoot t (r ^ t) = r`. -/
theorem natCeilRoot_pow_exact {t : Nat} (ht : 1 ≤ t) (r : Nat) :
    natCeilRoot t (r ^ t) = r := by
  apply Nat.le_antisymm
  · by_contra hgt
    have hlt : r < natCeilRoot t (r ^ t) := Nat.lt_of_not_le hgt
    have hmin := natCeilRoot_min ht (r ^ t) r hlt
    omega
  · exact le_of_pow_le_pow ht (le_pow_natCeilRoot ht (r ^ t))

/-- **Master Pure-`Nat` Allender–Koucký Exponent Lemma (`ak_block_power_bound`):**
For `1 ≤ c`, `1 ≤ t`, `1 ≤ N`, setting `k = c * t` and `m = natCeilRoot k N` gives `1 ≤ m`,
`N ≤ m ^ k`, `m ^ (k + c - 1) ≤ 2 ^ (k + c) * N * natCeilRoot t N`, and the root-free power
inequality `(m ^ (k + c - 1)) ^ t ≤ (2 ^ (k + c) * N) ^ t * N`. -/
theorem ak_block_power_bound {c t N : Nat} (hc : 1 ≤ c) (ht : 1 ≤ t) (hN : 1 ≤ N) :
    let k := c * t
    let m := natCeilRoot k N
    1 ≤ m ∧ N ≤ m ^ k ∧
    m ^ (k + c - 1) ≤ 2 ^ (k + c) * N * natCeilRoot t N ∧
    (m ^ (k + c - 1)) ^ t ≤ (2 ^ (k + c) * N) ^ t * N := by
  intro k m
  have hk : 1 ≤ k := Nat.mul_pos hc ht
  have hm_pos : 1 ≤ m := natCeilRoot_pos hk hN
  have hN_le : N ≤ m ^ k := le_pow_natCeilRoot hk N
  have hr_pos : 1 ≤ natCeilRoot t N := natCeilRoot_pos ht hN
  refine ⟨hm_pos, hN_le, ?_, ?_⟩
  · by_cases hm2 : m = 1
    · rw [hm2, Nat.one_pow]
      have h2pos : 1 ≤ 2 ^ (k + c) := Nat.one_le_two_pow
      calc
        1 = 1 * 1 * 1 := rfl
        _ ≤ 2 ^ (k + c) * N * natCeilRoot t N :=
            Nat.mul_le_mul (Nat.mul_le_mul h2pos hN) hr_pos
    · have hm_ge2 : 2 ≤ m := by omega
      have hm1_lt : (m - 1) ^ k < N := natCeilRoot_min hk N (m - 1) (by omega)
      have hm_le2 : m ≤ 2 * (m - 1) := by omega
      have hpow_ct : ((m - 1) ^ c) ^ t < (natCeilRoot t N) ^ t := by
        rw [← Nat.pow_mul]
        exact Nat.lt_of_lt_of_le hm1_lt (le_pow_natCeilRoot ht N)
      have hm1c_le : (m - 1) ^ c ≤ natCeilRoot t N :=
        Nat.le_of_lt (lt_of_pow_lt_pow ht hpow_ct)
      have hmk : m ^ k ≤ 2 ^ k * N := by
        calc
          m ^ k ≤ (2 * (m - 1)) ^ k := Nat.pow_le_pow_left hm_le2 k
          _ = 2 ^ k * (m - 1) ^ k := Nat.mul_pow 2 (m - 1) k
          _ ≤ 2 ^ k * N := Nat.mul_le_mul_left (2 ^ k) (Nat.le_of_lt hm1_lt)
      have hmc : m ^ (c - 1) ≤ 2 ^ c * natCeilRoot t N := by
        calc
          m ^ (c - 1) ≤ m ^ c := Nat.pow_le_pow_right hm_pos (by omega)
          _ ≤ (2 * (m - 1)) ^ c := Nat.pow_le_pow_left hm_le2 c
          _ = 2 ^ c * (m - 1) ^ c := Nat.mul_pow 2 (m - 1) c
          _ ≤ 2 ^ c * natCeilRoot t N := Nat.mul_le_mul_left (2 ^ c) hm1c_le
      have hsplit : k + c - 1 = k + (c - 1) := by omega
      calc
        m ^ (k + c - 1) = m ^ k * m ^ (c - 1) := by rw [hsplit, Nat.pow_add]
        _ ≤ (2 ^ k * N) * (2 ^ c * natCeilRoot t N) := Nat.mul_le_mul hmk hmc
        _ = (2 ^ k * 2 ^ c) * N * natCeilRoot t N := by ac_rfl
        _ = 2 ^ (k + c) * N * natCeilRoot t N := by rw [← Nat.pow_add]
  · by_cases hm2 : m = 1
    · rw [hm2, Nat.one_pow, Nat.one_pow]
      have hpos1 : 1 ≤ (2 ^ (k + c) * N) ^ t :=
        Nat.pow_pos (Nat.mul_pos Nat.one_le_two_pow hN)
      exact Nat.mul_pos hpos1 hN
    · have hm_ge2 : 2 ≤ m := by omega
      have hm1_lt : (m - 1) ^ k < N := natCeilRoot_min hk N (m - 1) (by omega)
      have hm_le2 : m ≤ 2 * (m - 1) := by omega
      have hmk : m ^ k ≤ 2 ^ k * N := by
        calc
          m ^ k ≤ (2 * (m - 1)) ^ k := Nat.pow_le_pow_left hm_le2 k
          _ = 2 ^ k * (m - 1) ^ k := Nat.mul_pow 2 (m - 1) k
          _ ≤ 2 ^ k * N := Nat.mul_le_mul_left (2 ^ k) (Nat.le_of_lt hm1_lt)
      have hmc_pow : (m ^ (c - 1)) ^ t ≤ (2 ^ c) ^ t * N := by
        have hm1_ct : ((m - 1) ^ c) ^ t ≤ N := by
          rw [← Nat.pow_mul]; exact Nat.le_of_lt hm1_lt
        calc
          (m ^ (c - 1)) ^ t ≤ (m ^ c) ^ t :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_right hm_pos (by omega)) t
          _ ≤ ((2 * (m - 1)) ^ c) ^ t :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_left hm_le2 c) t
          _ = (2 ^ c * (m - 1) ^ c) ^ t := by rw [Nat.mul_pow 2 (m - 1) c]
          _ = (2 ^ c) ^ t * ((m - 1) ^ c) ^ t := Nat.mul_pow (2 ^ c) ((m - 1) ^ c) t
          _ ≤ (2 ^ c) ^ t * N := Nat.mul_le_mul_left _ hm1_ct
      have hsplit : k + c - 1 = k + (c - 1) := by omega
      calc
        (m ^ (k + c - 1)) ^ t = (m ^ k) ^ t * (m ^ (c - 1)) ^ t := by
            rw [hsplit, Nat.pow_add, Nat.mul_pow]
        _ ≤ (2 ^ k * N) ^ t * ((2 ^ c) ^ t * N) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hmk t) hmc_pow
        _ = ((2 ^ k) ^ t * N ^ t) * ((2 ^ c) ^ t * N) := by rw [Nat.mul_pow]
        _ = ((2 ^ k * 2 ^ c) ^ t * N ^ t) * N := by rw [Nat.mul_pow]; ac_rfl
        _ = (2 ^ (k + c) * N) ^ t * N := by rw [← Nat.pow_add, Nat.mul_pow]

/-! ## Section 2: Multi-Output `TC⁰` (`TC0MultiCircuit`) & `ACC⁰[m]` (`ACC0MultiCircuit`) Composition -/

/-- Source specification when wiring a subcircuit's inputs into an enclosing gate list:
constant bit, primary circuit input bit, or an already-computed internal gate wire. -/
inductive WireSrc : Type where
  | const (b : Bool)
  | input (idx : Nat)
  | wire (w : Nat)
  deriving DecidableEq, Repr

/-- Evaluates a `WireSrc` given primary input `x` and prior wire values `vals`. -/
def WireSrc.eval (x vals : Word) : WireSrc → Bool
  | .const b => b
  | .input idx => lookup x idx
  | .wire w => lookup vals w

/-- Checks bounds validity of a `WireSrc` against `totalVars` primary inputs and `bound` prior wires. -/
def WireSrc.valid (totalVars bound : Nat) : WireSrc → Prop
  | .const _ => True
  | .input idx => idx < totalVars
  | .wire w => w < bound

/-- Materializes the `r`-bit effective input word defined by `inp : Nat → WireSrc`. -/
def evalWireSrcWord (x vals : Word) (r : Nat) (inp : Nat → WireSrc) : Word :=
  (List.range r).map fun j => (inp j).eval x vals

private theorem lookup_evalWireSrcWord (x vals : Word) (r : Nat) (inp : Nat → WireSrc)
    {j : Nat} (hj : j < r) :
    lookup (evalWireSrcWord x vals r inp) j = (inp j).eval x vals := by
  dsimp only [lookup, evalWireSrcWord]
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- Multi-output unbounded-fan-in threshold circuit (`TC⁰`). -/
structure TC0MultiCircuit where
  -- Number of primary Boolean input bits.
  varCount : Nat
  -- Topologically ordered threshold gate list.
  gates : List TC0GateOp
  -- Output wire indices read in order.
  outputs : List Nat
  deriving DecidableEq, Repr

/-- Evaluates a `TC0MultiCircuit` on input word `x`, returning `outputs.length` bits. -/
def TC0MultiCircuit.eval (C : TC0MultiCircuit) (x : Word) : Word :=
  let vals := tc0EvalGates x C.gates []
  C.outputs.map (lookup vals)

/-- Well-formedness of a `TC0MultiCircuit`: valid output indices and valid gate references. -/
def TC0MultiCircuit.WellFormed (C : TC0MultiCircuit) : Prop :=
  (∀ o ∈ C.outputs, o < C.gates.length) ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Threshold layer depth of a `TC0MultiCircuit`. -/
def TC0MultiCircuit.depth (C : TC0MultiCircuit) : Nat :=
  (tc0Depths C.gates).foldl max 0

/-- Gate-count size of a `TC0MultiCircuit`. -/
def TC0MultiCircuit.size (C : TC0MultiCircuit) : Nat :=
  C.gates.length

/-- Total gate-plus-fan-in wire count of a `TC0MultiCircuit`. -/
def TC0MultiCircuit.wireCount (C : TC0MultiCircuit) : Nat :=
  C.gates.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0

/-- Maximum absolute weight across all `.ltf` gates in a `TC0MultiCircuit`. -/
def TC0MultiCircuit.maxAbsWeight (C : TC0MultiCircuit) : Nat :=
  C.gates.foldl
    (fun acc g => match g with
      | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
      | _ => acc)
    0

/-- Views a single-output `TC0Circuit` as a 1-output `TC0MultiCircuit`. -/
def TC0Circuit.toMulti (C : TC0Circuit) : TC0MultiCircuit :=
  ⟨C.varCount, C.gates, [C.output]⟩

/-- Extracts a single-output `TC0Circuit` from a `TC0MultiCircuit` (defaulting output to `0`). -/
def TC0MultiCircuit.toSingle (C : TC0MultiCircuit) : TC0Circuit :=
  ⟨C.varCount, C.gates, C.outputs.headD 0⟩

/-- Multi-output unbounded-fan-in modular circuit (`ACC⁰[m]`). -/
structure ACC0MultiCircuit (m : Nat) where
  -- Number of primary Boolean input bits.
  varCount : Nat
  -- Topologically ordered `ACC⁰[m]` gate list.
  gates : List ACC0GateOp
  -- Output wire indices read in order.
  outputs : List Nat
  deriving DecidableEq, Repr

/-- Evaluates an `ACC0MultiCircuit m` on input word `x`. -/
def ACC0MultiCircuit.eval {m : Nat} (C : ACC0MultiCircuit m) (x : Word) : Word :=
  let vals := acc0EvalGates m x C.gates []
  C.outputs.map (lookup vals)

/-- Well-formedness of an `ACC0MultiCircuit m`. -/
def ACC0MultiCircuit.WellFormed {m : Nat} (C : ACC0MultiCircuit m) : Prop :=
  (∀ o ∈ C.outputs, o < C.gates.length) ∧
  ∀ i : Fin C.gates.length, (C.gates[i.val]).valid C.varCount i.val = true

/-- Layer depth of an `ACC0MultiCircuit m`. -/
def ACC0MultiCircuit.depth {m : Nat} (C : ACC0MultiCircuit m) : Nat :=
  (acc0Depths C.gates).foldl max 0

/-- Gate-count size of an `ACC0MultiCircuit m`. -/
def ACC0MultiCircuit.size {m : Nat} (C : ACC0MultiCircuit m) : Nat :=
  C.gates.length

/-- Views a single-output `ACC0Circuit m` as a 1-output `ACC0MultiCircuit m`. -/
def ACC0Circuit.toMulti {m : Nat} (C : ACC0Circuit m) : ACC0MultiCircuit m :=
  ⟨C.varCount, C.gates, [C.output]⟩

/-- Extracts a single-output `ACC0Circuit m` from an `ACC0MultiCircuit m`. -/
def ACC0MultiCircuit.toSingle {m : Nat} (C : ACC0MultiCircuit m) : ACC0Circuit m :=
  ⟨C.varCount, C.gates, C.outputs.headD 0⟩

/-! ### 2.1: Zero-Depth-Overhead Subcircuit Rewiring (`appendTC0Subcircuit` & `appendACC0Subcircuit`) -/

/-- Adapter gate emitted at wire `base + j` before shifting `C.gates`: negates `.wire w` so a
second `.neg (base + j)` inside the shifted circuit recovers `w` with zero depth increase. -/
def tc0AdaptGate (src : WireSrc) : TC0GateOp :=
  match src with
  | .const b => .const b
  | .input idx => .input idx
  | .wire w => .neg w

/-- Shifts internal wire indices of a `TC0GateOp` by `off = base + r` and rewires `.input idx`
via `inp` and the adapter block at `base`. -/
def shiftTC0Gate (off base r : Nat) (inp : Nat → WireSrc) : TC0GateOp → TC0GateOp
  | .const b => .const b
  | .input idx =>
      if idx < r then
        match inp idx with
        | .const b => .const b
        | .input k => .input k
        | .wire _ => .neg (base + idx)
      else .const false
  | .neg s => .neg (off + s)
  | .maj srcs => .maj (srcs.map (off + ·))
  | .ltf srcs ws th => .ltf (srcs.map (off + ·)) ws th

/-- Appends a rewired copy of `C : TC0MultiCircuit` onto `pre`, returning `(newGates, outWires)`. -/
def appendTC0Subcircuit (pre : List TC0GateOp) (C : TC0MultiCircuit) (inp : Nat → WireSrc) :
    List TC0GateOp × List Nat :=
  let base := pre.length
  let r := C.varCount
  let off := base + r
  let adapt := (List.range r).map fun j => tc0AdaptGate (inp j)
  let shifted := C.gates.map (shiftTC0Gate off base r inp)
  (pre ++ adapt ++ shifted, C.outputs.map (off + ·))

private theorem tc0EvalGates_length (x : Word) :
    ∀ (gs : List TC0GateOp) (prev : List Bool),
      (tc0EvalGates x gs prev).length = prev.length + gs.length
  | [], prev => by simp [tc0EvalGates]
  | g :: gs, prev => by
      have hstep : tc0EvalGates x (g :: gs) prev = tc0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      rw [hstep, tc0EvalGates_length x gs, List.length_append, List.length_singleton,
        List.length_cons]
      omega

/-- Prefix preservation of `tc0EvalGates` for wire indices `< prev.length`. -/
theorem tc0EvalGates_prefix (x : Word) :
    ∀ (gs : List TC0GateOp) (prev : List Bool) {w : Nat},
      w < prev.length → lookup (tc0EvalGates x gs prev) w = lookup prev w
  | [], _, _, _ => rfl
  | g :: gs, prev, w, hw => by
      have hstep : tc0EvalGates x (g :: gs) prev = tc0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      rw [hstep, tc0EvalGates_prefix x gs (prev ++ [g.eval x prev])
        (by rw [List.length_append]; omega)]
      dsimp only [lookup]
      rw [List.getElem?_append_left hw]

private theorem tc0Depths_step_length :
    ∀ (gs : List TC0GateOp) (ds : List Nat),
      (gs.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds).length = ds.length + gs.length
  | [], ds => by simp
  | g :: gs, ds => by
      rw [List.foldl_cons, tc0Depths_step_length gs, List.length_append, List.length_singleton,
        List.length_cons]
      omega

/-- `tc0Depths gs` has exact length `gs.length`. -/
theorem tc0Depths_length (gs : List TC0GateOp) :
    (tc0Depths gs).length = gs.length := by
  simpa [tc0Depths] using tc0Depths_step_length gs []

private theorem tc0Depths_prefix :
    ∀ (gs : List TC0GateOp) (ds : List Nat) {w : Nat},
      w < ds.length →
      (gs.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds).getD w 0 = ds.getD w 0
  | [], _, _, _ => rfl
  | g :: gs, ds, w, hw => by
      rw [List.foldl_cons, tc0Depths_prefix gs (ds ++ [tc0GateDepth ds g])
        (by rw [List.length_append]; omega)]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

private theorem ltfWireSum_shift (off : Nat) (preVals subVals : List Bool)
    (hpre : preVals.length = off) (srcs : List Nat) (ws : List Int) :
    ltfWireSum (preVals ++ subVals) (srcs.map (off + ·)) ws = ltfWireSum subVals srcs ws := by
  dsimp only [ltfWireSum]
  suffices hgen : ∀ (ss : List Nat) (vs : List Int) (init : Int),
      ((ss.map (off + ·)).zip vs).foldl
        (fun acc a => acc + if lookup (preVals ++ subVals) a.1 = true then a.2 else 0) init =
      (ss.zip vs).foldl
        (fun acc a => acc + if lookup subVals a.1 = true then a.2 else 0) init from
    hgen srcs ws 0
  intro ss
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro vs init
      cases vs with
      | nil => simp [List.zip_nil_right]
      | cons v vs =>
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
          have hlu : lookup (preVals ++ subVals) (off + s) = lookup subVals s := by
            dsimp only [lookup]
            rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
          rw [hlu]
          exact ih vs _

private theorem filter_lookup_shift (off : Nat) (preVals subVals : List Bool)
    (hpre : preVals.length = off) :
    ∀ srcs : List Nat,
      ((srcs.map (off + ·)).filter (lookup (preVals ++ subVals))).length =
        (srcs.filter (lookup subVals)).length
  | [] => rfl
  | s :: srcs => by
      have hlu : lookup (preVals ++ subVals) (off + s) = lookup subVals s := by
        dsimp only [lookup]
        rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
      simp only [List.map_cons, List.filter_cons, hlu]
      cases lookup subVals s <;>
        simp [filter_lookup_shift off preVals subVals hpre srcs]

private theorem tc0EvalGates_adapt (x preVals : Word) (base : Nat) (hbase : preVals.length = base)
    (r : Nat) (inp : Nat → WireSrc)
    (hinp : ∀ j < r, match inp j with | .wire w => w < base | _ => True) :
    let adapt := (List.range r).map fun j => tc0AdaptGate (inp j)
    let adaptVals := tc0EvalGates x adapt preVals
    adaptVals.length = base + r ∧
    (∀ w < base, lookup adaptVals w = lookup preVals w) ∧
    (∀ j < r, ∀ w, inp j = .wire w → lookup adaptVals (base + j) = !(lookup preVals w)) := by
  have hneg : ∀ (r : Nat),
      (∀ j < r, match inp j with | .wire w => w < base | _ => True) →
      ∀ j < r, ∀ w, inp j = .wire w →
        lookup (tc0EvalGates x ((List.range r).map fun j => tc0AdaptGate (inp j)) preVals)
          (base + j) = !(lookup preVals w) := by
    intro r'
    induction r' with
    | zero => intro _ _ hj; omega
    | succ r' ih =>
        intro hinp' j hj w hjw
        have ih' := ih fun j' hj' => hinp' j' (by omega)
        have hlen_r' :
            (tc0EvalGates x ((List.range r').map fun j => tc0AdaptGate (inp j)) preVals).length =
              base + r' := by
          rw [tc0EvalGates_length, hbase, List.length_map, List.length_range]
        dsimp only [tc0EvalGates]
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        change lookup (tc0EvalGates x ((List.range r').map fun j => tc0AdaptGate (inp j)) preVals ++
            [(tc0AdaptGate (inp r')).eval x
              (tc0EvalGates x ((List.range r').map fun j => tc0AdaptGate (inp j)) preVals)])
            (base + j) = !(lookup preVals w)
        by_cases hjr : j < r'
        · dsimp only [lookup]
          rw [List.getElem?_append_left (by omega)]
          exact ih' j hjr w hjw
        · have hjeq : j = r' := by omega
          subst hjeq
          have hwlt : w < base := by have := hinp' j hj; rw [hjw] at this; exact this
          dsimp only [lookup]
          rw [List.getElem?_append_right (by omega), hlen_r', Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have had_r : tc0AdaptGate (inp j) = .neg w := by rw [hjw]; rfl
          rw [had_r]
          exact congrArg Bool.not
            (tc0EvalGates_prefix x ((List.range j).map fun k => tc0AdaptGate (inp k)) preVals
              (by omega))
  refine ⟨?_, fun w hw => tc0EvalGates_prefix x _ preVals (by omega), hneg r hinp⟩
  rw [tc0EvalGates_length, hbase, List.length_map, List.length_range]

private theorem shiftTC0Gate_eval (x preVals adaptVals subVals : Word)
    (base r : Nat) (inp : Nat → WireSrc)
    (_hbase : preVals.length = base) (hadapt : adaptVals.length = base + r)
    (_hpre_eq : ∀ w < base, lookup adaptVals w = lookup preVals w)
    (hw_neg : ∀ j < r, ∀ w, inp j = .wire w → lookup adaptVals (base + j) = !(lookup preVals w))
    (g : TC0GateOp) (hg : ∀ idx, g = .input idx → idx < r) :
    (shiftTC0Gate (base + r) base r inp g).eval x (adaptVals ++ subVals) =
      g.eval (evalWireSrcWord x preVals r inp) subVals := by
  cases g with
  | const _ => rfl
  | input idx =>
      have hidx : idx < r := hg idx rfl
      dsimp only [shiftTC0Gate]
      simp only [hidx, ↓reduceIte]
      dsimp only [TC0GateOp.eval]
      rw [lookup_evalWireSrcWord x preVals r inp hidx]
      cases hinp_eq : inp idx with
      | const b => rfl
      | input k => rfl
      | wire w =>
          dsimp only [TC0GateOp.eval, WireSrc.eval]
          have hlt : base + idx < adaptVals.length := by omega
          have hlu : lookup (adaptVals ++ subVals) (base + idx) = lookup adaptVals (base + idx) := by
            dsimp only [lookup]; rw [List.getElem?_append_left hlt]
          rw [hlu, hw_neg idx hidx w hinp_eq, Bool.not_not]
  | neg s =>
      dsimp only [shiftTC0Gate, TC0GateOp.eval]
      congr 1
      dsimp only [lookup]
      rw [List.getElem?_append_right (by omega), hadapt, Nat.add_sub_cancel_left]
  | maj srcs =>
      dsimp only [shiftTC0Gate, TC0GateOp.eval]
      rw [List.length_map, filter_lookup_shift (base + r) adaptVals subVals hadapt srcs]
  | ltf srcs ws th =>
      dsimp only [shiftTC0Gate, TC0GateOp.eval]
      rw [ltfWireSum_shift (base + r) adaptVals subVals hadapt srcs ws]

private theorem shiftTC0Gates_eval_loop (x preVals adaptVals : Word)
    (base r : Nat) (inp : Nat → WireSrc)
    (hbase : preVals.length = base) (hadapt : adaptVals.length = base + r)
    (hpre_eq : ∀ w < base, lookup adaptVals w = lookup preVals w)
    (hw_neg : ∀ j < r, ∀ w, inp j = .wire w → lookup adaptVals (base + j) = !(lookup preVals w)) :
    ∀ (gs : List TC0GateOp) (subVals : List Bool),
      (∀ g ∈ gs, ∀ idx, g = .input idx → idx < r) →
      tc0EvalGates x (gs.map (shiftTC0Gate (base + r) base r inp)) (adaptVals ++ subVals) =
        adaptVals ++ tc0EvalGates (evalWireSrcWord x preVals r inp) gs subVals
  | [], subVals, _ => rfl
  | g :: gs, subVals, hgs => by
      have h1 : tc0EvalGates x ((g :: gs).map (shiftTC0Gate (base + r) base r inp))
          (adaptVals ++ subVals) =
          tc0EvalGates x (gs.map (shiftTC0Gate (base + r) base r inp))
            ((adaptVals ++ subVals) ++
              [(shiftTC0Gate (base + r) base r inp g).eval x (adaptVals ++ subVals)]) := rfl
      have h2 : tc0EvalGates (evalWireSrcWord x preVals r inp) (g :: gs) subVals =
          tc0EvalGates (evalWireSrcWord x preVals r inp) gs
            (subVals ++ [g.eval (evalWireSrcWord x preVals r inp) subVals]) := rfl
      rw [h1, h2, shiftTC0Gate_eval x preVals adaptVals subVals base r inp hbase hadapt
        hpre_eq hw_neg g (hgs g List.mem_cons_self), List.append_assoc]
      exact shiftTC0Gates_eval_loop x preVals adaptVals base r inp hbase hadapt hpre_eq hw_neg
        gs (subVals ++ [g.eval (evalWireSrcWord x preVals r inp) subVals])
        fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')

/-- **Exact Semantic Specification of `appendTC0Subcircuit` (`appendTC0Subcircuit_eval`):**
Appending `C` preserves all prior wire values `< pre.length` and computes `C.eval` on the
remapped input word at the returned output wires. -/
theorem appendTC0Subcircuit_eval (pre : List TC0GateOp) (C : TC0MultiCircuit)
    (inp : Nat → WireSrc) (hC : C.WellFormed)
    (hinp : ∀ j < C.varCount, match inp j with | .wire w => w < pre.length | _ => True)
    (x : Word) :
    let res := appendTC0Subcircuit pre C inp
    let preVals := tc0EvalGates x pre []
    let newVals := tc0EvalGates x res.1 []
    (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
    res.2.map (lookup newVals) = C.eval (evalWireSrcWord x preVals C.varCount inp) := by
  intro res preVals newVals
  have hpre_len : preVals.length = pre.length := by
    simpa using tc0EvalGates_length x pre []
  have had := tc0EvalGates_adapt x preVals pre.length hpre_len C.varCount inp hinp
  have hgs_in : ∀ g ∈ C.gates, ∀ idx, g = .input idx → idx < C.varCount := by
    intro g hg idx hidx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hg
    have hv := hC.2 ⟨i, hi⟩
    rw [hget, hidx] at hv
    exact decide_eq_true_eq.mp hv
  let adapt := (List.range C.varCount).map fun j => tc0AdaptGate (inp j)
  let adaptVals := tc0EvalGates x adapt preVals
  have hnew_eq : newVals =
      adaptVals ++ tc0EvalGates (evalWireSrcWord x preVals C.varCount inp) C.gates [] := by
    dsimp only [newVals, res, appendTC0Subcircuit, tc0EvalGates]
    rw [List.foldl_append, List.foldl_append]
    simpa [adaptVals, adapt, preVals, tc0EvalGates] using
      shiftTC0Gates_eval_loop x preVals adaptVals pre.length C.varCount inp
        hpre_len had.1 had.2.1 had.2.2 C.gates [] hgs_in
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [hnew_eq]
    dsimp only [lookup]
    rw [List.getElem?_append_left (by rw [had.1]; omega)]
    exact had.2.1 w hw
  · dsimp only [res, appendTC0Subcircuit, TC0MultiCircuit.eval]
    rw [List.map_map]
    apply List.map_congr_left
    intro o _
    dsimp only [Function.comp_apply]
    rw [hnew_eq]
    dsimp only [lookup]
    rw [List.getElem?_append_right (by rw [had.1]; omega), had.1, Nat.add_sub_cancel_left]

/-- **Exact Validity Preservation of `appendTC0Subcircuit` (`appendTC0Subcircuit_valid`):**
If `pre` is valid on `totalVars` and `C.WellFormed` and `inp` is valid, then `res.1` is valid on
`totalVars` and every output wire in `res.2` is `< res.1.length`. -/
theorem appendTC0Subcircuit_valid (totalVars : Nat) (pre : List TC0GateOp) (C : TC0MultiCircuit)
    (inp : Nat → WireSrc)
    (hpre : ∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true)
    (hC : C.WellFormed)
    (hinp : ∀ j < C.varCount, (inp j).valid totalVars pre.length) :
    let res := appendTC0Subcircuit pre C inp
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
    res.1.length = pre.length + C.varCount + C.gates.length ∧
    res.2.length = C.outputs.length := by
  intro res
  have hlen : res.1.length = pre.length + C.varCount + C.gates.length := by
    simp only [res, appendTC0Subcircuit, List.length_append, List.length_map, List.length_range]
  refine ⟨fun o ho => ?_, fun ⟨i, hi⟩ => ?_, hlen, by simp [res, appendTC0Subcircuit]⟩
  · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    have hlt := hC.1 o' ho'
    rw [hlen]; omega
  · let adapt := (List.range C.varCount).map fun j => tc0AdaptGate (inp j)
    let shifted := C.gates.map (shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp)
    let allG := pre ++ adapt ++ shifted
    have had_len : adapt.length = C.varCount := by simp [adapt]
    have hpa_len : (pre ++ adapt).length = pre.length + C.varCount := by
      rw [List.length_append, had_len]
    have hi' : i < allG.length := hi
    change (allG[i]'hi').valid totalVars i = true
    by_cases hi1 : i < pre.length
    · have hget : allG[i]'hi' = pre[i]'hi1 := by
        dsimp only [allG]
        rw [List.getElem_append_left (by rw [hpa_len]; omega), List.getElem_append_left hi1]
      rw [hget]
      exact hpre ⟨i, hi1⟩
    · by_cases hi2 : i < pre.length + C.varCount
      · have hj : i - pre.length < C.varCount := by omega
        have hget : allG[i]'hi' = tc0AdaptGate (inp (i - pre.length)) := by
          dsimp only [allG]
          rw [List.getElem_append_left (by rw [hpa_len]; exact hi2),
            List.getElem_append_right (Nat.le_of_not_lt hi1)]
          simp [adapt]
        rw [hget]
        have hv := hinp (i - pre.length) hj
        cases hsrc : inp (i - pre.length) with
        | const _ => rfl
        | input idx =>
            rw [hsrc] at hv; exact decide_eq_true hv
        | wire w =>
            rw [hsrc] at hv
            dsimp only [WireSrc.valid] at hv
            dsimp only [tc0AdaptGate, TC0GateOp.valid]
            exact decide_eq_true (by omega)
      · have hk : i - (pre.length + C.varCount) < C.gates.length := by rw [hlen] at hi; omega
        have hget : allG[i]'hi' =
            shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp
              (C.gates[i - (pre.length + C.varCount)]'hk) := by
          dsimp only [allG]
          rw [List.getElem_append_right (by rw [hpa_len]; omega)]
          simp only [shifted, hpa_len, List.getElem_map]
        rw [hget]
        have hcg := hC.2 ⟨i - (pre.length + C.varCount), hk⟩
        cases hg : C.gates[i - (pre.length + C.varCount)]'hk with
        | const _ => rfl
        | input idx =>
            dsimp only [shiftTC0Gate]
            split_ifs with hidx
            · have hv := hinp idx hidx
              cases hsrc : inp idx with
              | const _ => rfl
              | input k => rw [hsrc] at hv; exact decide_eq_true hv
              | wire w =>
                  dsimp only [TC0GateOp.valid]; exact decide_eq_true (by omega)
            · rfl
        | neg s =>
            rw [hg] at hcg
            have hs : s < i - (pre.length + C.varCount) := decide_eq_true_eq.mp hcg
            dsimp only [shiftTC0Gate, TC0GateOp.valid]
            exact decide_eq_true (by omega)
        | maj srcs =>
            rw [hg] at hcg
            simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hcg
            simp only [shiftTC0Gate, TC0GateOp.valid, List.all_map, List.all_eq_true,
              Function.comp_apply, decide_eq_true_eq]
            intro s hs
            have := hcg s hs; omega
        | ltf srcs ws th =>
            rw [hg] at hcg
            simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hcg
            simp only [shiftTC0Gate, TC0GateOp.valid, List.length_map, decide_eq_true hcg.1,
              Bool.true_and, List.all_map, List.all_eq_true, Function.comp_apply,
              decide_eq_true_eq]
            intro s hs
            have := hcg.2 s hs; omega

/-- Upper bound on a `foldl max` accumulator from bounds on `init` and all list elements. -/
theorem foldl_max_le_of_mem {α : Type} (l : List α) (f : α → Nat) (init B : Nat)
    (hi : init ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc x => max acc (f x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons a l ih =>
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        fun x hx => hl x (List.mem_cons_of_mem _ hx)

private theorem init_le_foldl_max :
    ∀ (ds : List Nat) (m : Nat), m ≤ ds.foldl max m
  | [], m => Nat.le_refl m
  | e :: ds, m => Nat.le_trans (Nat.le_max_left m e) (init_le_foldl_max ds (max m e))

private theorem getD_le_foldl_max :
    ∀ (ds : List Nat) (init i : Nat), ds.getD i 0 ≤ ds.foldl max init
  | [], _, _ => by simp
  | d :: ds, init, 0 => by
      simp only [List.getD_cons_zero, List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_right init d) (init_le_foldl_max ds (max init d))
  | d :: ds, init, i + 1 => by
      simp only [List.getD_cons_succ, List.foldl_cons]
      exact getD_le_foldl_max ds (max init d) i

private theorem init_le_foldl_max_fun {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (m : Nat), m ≤ xs.foldl (fun acc v => max acc (f v)) m
  | [], m => Nat.le_refl m
  | x :: xs, m => Nat.le_trans (Nat.le_max_left m (f x)) (init_le_foldl_max_fun f xs (max m (f x)))

private theorem foldl_max_fun_mono {α : Type} (f : α → Nat) :
    ∀ (xs : List α) {p q : Nat}, p ≤ q →
      xs.foldl (fun acc v => max acc (f v)) p ≤ xs.foldl (fun acc v => max acc (f v)) q
  | [], _, _, h => h
  | x :: xs, _, q, h =>
      foldl_max_fun_mono f xs
        (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left q (f x)), Nat.le_max_right q (f x)⟩)

private theorem mem_le_foldl_max_fun {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {s : α}, s ∈ xs → f s ≤ xs.foldl (fun acc v => max acc (f v)) 0
  | [], _, h => by cases h
  | a :: as, s, hs => by
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right 0 (f s)) (init_le_foldl_max_fun f as (max 0 (f s)))
      · exact Nat.le_trans (mem_le_foldl_max_fun f hmem)
          (foldl_max_fun_mono f as (Nat.zero_le (max 0 (f a))))

/-- **Two-Tier Parallel/Sequential Depth Lemma (`appendTC0Subcircuit_depths`):**
If all wires `< base₀` (from the previous layer) have depth `≤ D_prev`, all wires in `pre` have
depth `≤ D_layer` (`D_prev + C.depth ≤ D_layer`), and `inp` only references `.wire w` with
`w < base₀`, then `appendTC0Subcircuit pre C inp` preserves BOTH bounds! -/
theorem appendTC0Subcircuit_depths (base₀ D_prev D_layer : Nat)
    (pre : List TC0GateOp) (C : TC0MultiCircuit) (inp : Nat → WireSrc)
    (hbase₀ : base₀ ≤ pre.length)
    (hd_prev : ∀ w < base₀, (tc0Depths pre).getD w 0 ≤ D_prev)
    (hd_layer : ∀ d ∈ tc0Depths pre, d ≤ D_layer)
    (hd_sum : D_prev + C.depth ≤ D_layer)
    (hinp : ∀ j < C.varCount, match inp j with | .wire w => w < base₀ | _ => True) :
    let res := appendTC0Subcircuit pre C inp
    (∀ w < base₀, (tc0Depths res.1).getD w 0 ≤ D_prev) ∧
    (∀ d ∈ tc0Depths res.1, d ≤ D_layer) := by
  intro res
  let base := pre.length
  let r := C.varCount
  let adapt := (List.range r).map fun j => tc0AdaptGate (inp j)
  let shifted := C.gates.map (shiftTC0Gate (base + r) base r inp)
  have hpre_dlen : (tc0Depths pre).length = base := tc0Depths_length pre
  -- Step 1: depth after `adapt`
  have had_step :
      let ds1 := adapt.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) (tc0Depths pre)
      ds1.length = base + r ∧
      (∀ w < base, ds1.getD w 0 = (tc0Depths pre).getD w 0) ∧
      (∀ j < r, ds1.getD (base + j) 0 ≤ D_prev) ∧
      (∀ d ∈ ds1, d ≤ D_layer) := by
    dsimp only [adapt]
    suffices hgen : ∀ k ≤ r,
        let ak := (List.range k).map fun j => tc0AdaptGate (inp j)
        let dsk := ak.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) (tc0Depths pre)
        dsk.length = base + k ∧
        (∀ w < base, dsk.getD w 0 = (tc0Depths pre).getD w 0) ∧
        (∀ j < k, dsk.getD (base + j) 0 ≤ D_prev) ∧
        (∀ d ∈ dsk, d ≤ D_layer) from hgen r (Nat.le_refl r)
    intro k hk
    induction k with
    | zero =>
        refine ⟨by simp [hpre_dlen], fun _ _ => rfl, fun _ hj => by omega, hd_layer⟩
    | succ k ih =>
        obtain ⟨hlk, hprek, hjk, hmemk⟩ := ih (by omega)
        let ak := (List.range k).map fun j => tc0AdaptGate (inp j)
        let dsk := ak.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) (tc0Depths pre)
        have heq_dsk : ((List.range (k + 1)).map fun j => tc0AdaptGate (inp j)).foldl
            (fun acc g => acc ++ [tc0GateDepth acc g]) (tc0Depths pre) =
            dsk ++ [tc0GateDepth dsk (tc0AdaptGate (inp k))] := by
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
        have hg_le : tc0GateDepth dsk (tc0AdaptGate (inp k)) ≤ D_prev := by
          have hk_in := hinp k (by omega)
          cases hsrc : inp k with
          | const _ | input _ => simp [tc0AdaptGate, tc0GateDepth]
          | wire w =>
              rw [hsrc] at hk_in
              dsimp only [tc0AdaptGate, tc0GateDepth]
              rw [hprek w (by omega)]
              exact hd_prev w hk_in
        refine ⟨by rw [heq_dsk, List.length_append, List.length_singleton, hlk]; omega,
          fun w hw => ?_, fun j hj => ?_, fun d hd => ?_⟩
        · rw [heq_dsk, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hlk]; omega), ← List.getD_eq_getElem?_getD]
          exact hprek w hw
        · rw [heq_dsk]
          by_cases hjk_lt : j < k
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by rw [hlk]; omega), ← List.getD_eq_getElem?_getD]
            exact hjk j hjk_lt
          · have hjeq : j = k := by omega
            subst hjeq
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_of_eq hlk), hlk, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact hg_le
        · rw [heq_dsk] at hd
          rcases List.mem_append.mp hd with hm | hm
          · exact hmemk d hm
          · rw [List.mem_singleton.mp hm]; omega
  obtain ⟨hds1_len, hds1_pre, hds1_j, hds1_mem⟩ := had_step
  let ds1 := adapt.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) (tc0Depths pre)
  -- Step 2: pointwise dominance `(ds_shifted)[base + r + i] ≤ D_prev + (tc0Depths C.gates)[i]`
  have hshift_step : ∀ (gs : List TC0GateOp),
      let dsg := (gs.map (shiftTC0Gate (base + r) base r inp)).foldl
        (fun acc g => acc ++ [tc0GateDepth acc g]) ds1
      let subDs := tc0Depths gs
      dsg.length = base + r + gs.length ∧
      (∀ w < base + r, dsg.getD w 0 = ds1.getD w 0) ∧
      (∀ i < gs.length, dsg.getD (base + r + i) 0 ≤ D_prev + subDs.getD i 0) := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
        refine ⟨by dsimp only [ds1]; simp [hds1_len], fun _ _ => rfl, fun _ hi => by simp at hi⟩
    | append_singleton gs g ih =>
        obtain ⟨hlen_gs, hpre_gs, hi_gs⟩ := ih
        let dsg := (gs.map (shiftTC0Gate (base + r) base r inp)).foldl
          (fun acc u => acc ++ [tc0GateDepth acc u]) ds1
        let subDs := tc0Depths gs
        have hsub_len : subDs.length = gs.length := tc0Depths_length gs
        have hnew_g : tc0GateDepth dsg (shiftTC0Gate (base + r) base r inp g) ≤
            D_prev + tc0GateDepth subDs g := by
          cases g with
          | const _ => simp [shiftTC0Gate, tc0GateDepth]
          | input idx =>
              dsimp only [shiftTC0Gate, tc0GateDepth]
              split_ifs with hidx
              · cases inp idx with
                | const _ | input _ => simp
                | wire _ =>
                    dsimp only [tc0GateDepth]
                    have h1 : dsg.getD (base + idx) 0 = ds1.getD (base + idx) 0 :=
                      hpre_gs (base + idx) (by omega)
                    rw [h1]
                    have := hds1_j idx hidx; omega
              · simp
          | neg s =>
              dsimp only [shiftTC0Gate, tc0GateDepth]
              by_cases hs : s < gs.length
              · exact hi_gs s hs
              · rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_none (by rw [hlen_gs]; omega), Option.getD_none]
                exact Nat.zero_le _
          | maj srcs | ltf srcs _ _ =>
              dsimp only [shiftTC0Gate, tc0GateDepth]
              have hsrc_le : ∀ s ∈ srcs,
                  dsg.getD (base + r + s) 0 ≤ D_prev + subDs.getD s 0 := fun s _ => by
                by_cases hs : s < gs.length
                · exact hi_gs s hs
                · rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by rw [hlen_gs]; omega), Option.getD_none]
                  exact Nat.zero_le _
              have hfold_le : (srcs.map (base + r + ·)).foldl
                  (fun acc u => max acc (dsg.getD u 0)) 0 ≤
                  D_prev + srcs.foldl (fun acc s => max acc (subDs.getD s 0)) 0 := by
                apply foldl_max_le_of_mem _ _ 0 _ (Nat.zero_le _)
                intro u hu
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
                have h1 := hsrc_le s hs
                have h2 : subDs.getD s 0 ≤ srcs.foldl (fun acc v => max acc (subDs.getD v 0)) 0 :=
                  mem_le_foldl_max_fun (fun v => subDs.getD v 0) hs
                omega
              omega
        have heq_dsg : ((gs ++ [g]).map (shiftTC0Gate (base + r) base r inp)).foldl
            (fun acc u => acc ++ [tc0GateDepth acc u]) ds1 =
            dsg ++ [tc0GateDepth dsg (shiftTC0Gate (base + r) base r inp g)] := by
          rw [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
            List.foldl_cons, List.foldl_nil]
        have heq_sub : tc0Depths (gs ++ [g]) = subDs ++ [tc0GateDepth subDs g] := by
          dsimp only [tc0Depths, subDs]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by rw [heq_dsg, List.length_append, List.length_singleton, hlen_gs,
          List.length_append, List.length_singleton]; omega,
          fun w hw => ?_, fun i hi => ?_⟩
        · rw [heq_dsg, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [hlen_gs]; omega), ← List.getD_eq_getElem?_getD]
          exact hpre_gs w hw
        · rw [heq_dsg, heq_sub]
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < gs.length
          · have hL : (dsg ++ [tc0GateDepth dsg (shiftTC0Gate (base + r) base r inp g)]).getD
                (base + r + i) 0 = dsg.getD (base + r + i) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_gs]; omega),
                ← List.getD_eq_getElem?_getD]
            have hR : (subDs ++ [tc0GateDepth subDs g]).getD i 0 = subDs.getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hsub_len]; exact hlt),
                ← List.getD_eq_getElem?_getD]
            rw [hL, hR]
            exact hi_gs i hlt
          · have hieq : i = gs.length := by omega
            subst hieq
            have hL : (dsg ++ [tc0GateDepth dsg (shiftTC0Gate (base + r) base r inp g)]).getD
                (base + r + gs.length) 0 = tc0GateDepth dsg (shiftTC0Gate (base + r) base r inp g) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen_gs),
                hlen_gs, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hR : (subDs ++ [tc0GateDepth subDs g]).getD gs.length 0 = tc0GateDepth subDs g := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hsub_len),
                hsub_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hL, hR]
            exact hnew_g
  obtain ⟨hfin_len, hfin_pre, hfin_i⟩ := hshift_step C.gates
  let dsgFin := (C.gates.map (shiftTC0Gate (base + r) base r inp)).foldl
    (fun acc g => acc ++ [tc0GateDepth acc g]) ds1
  have hres_ds : tc0Depths res.1 = dsgFin := by
    dsimp only [res, appendTC0Subcircuit, tc0Depths, dsgFin, ds1]
    rw [List.foldl_append, List.foldl_append]
  refine ⟨fun w hw => ?_, fun d hd => ?_⟩
  · rw [hres_ds, hfin_pre w (by omega), hds1_pre w (by omega)]
    exact hd_prev w hw
  · rw [hres_ds] at hd
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
    have hgetD : dsgFin[idx]'hidx = dsgFin.getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hgetD]
    by_cases hlt : idx < base + r
    · change ((C.gates.map _).foldl _ ds1).getD idx 0 ≤ D_layer
      rw [hfin_pre idx hlt]
      have hidx1 : idx < ds1.length := by dsimp only [ds1]; omega
      have hmem1 : ds1.getD idx 0 ∈ ds1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1, Option.getD_some]
        exact List.getElem_mem hidx1
      exact hds1_mem _ hmem1
    · let k := idx - (base + r)
      have hik : k < C.gates.length := by dsimp only [dsgFin, k] at hidx ⊢; omega
      have heq_idx : idx = base + r + k := by omega
      rw [heq_idx]
      exact Nat.le_trans (hfin_i k hik)
        (Nat.le_trans (Nat.add_le_add_left (getD_le_foldl_max (tc0Depths C.gates) 0 k) D_prev) hd_sum)

private def tc0GateMaxWeight : TC0GateOp → Nat
  | .ltf _ ws _ => ws.foldl (fun m w => max m w.natAbs) 0
  | _ => 0

private theorem maxAbsWeight_foldl_shift :
    ∀ (gs : List TC0GateOp) (init : Nat),
      gs.foldl (fun acc g => max acc (tc0GateMaxWeight g)) init =
        max init (gs.foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0)
  | [], init => by simp
  | g :: gs, init => by
      simp only [List.foldl_cons, Nat.zero_max]
      rw [maxAbsWeight_foldl_shift gs (max init (tc0GateMaxWeight g)),
        maxAbsWeight_foldl_shift gs (tc0GateMaxWeight g), Nat.max_assoc]

/-- **Weight & Wire-Count Bounds of `appendTC0Subcircuit` (`appendTC0Subcircuit_bounds`):** -/
theorem appendTC0Subcircuit_bounds (pre : List TC0GateOp) (C : TC0MultiCircuit)
    (inp : Nat → WireSrc) :
    let res := appendTC0Subcircuit pre C inp
    (TC0MultiCircuit.mk 0 res.1 res.2).maxAbsWeight =
      max (TC0MultiCircuit.mk 0 pre []).maxAbsWeight C.maxAbsWeight ∧
    (TC0MultiCircuit.mk 0 res.1 res.2).wireCount ≤
      (TC0MultiCircuit.mk 0 pre []).wireCount + 2 * C.varCount + 2 * C.wireCount := by
  intro res
  have hwt_eq : ∀ gs : List TC0GateOp,
      (TC0MultiCircuit.mk 0 gs []).maxAbsWeight =
        gs.foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0 := by
    intro gs; dsimp only [TC0MultiCircuit.maxAbsWeight]
    congr 1; funext acc g; cases g <;> simp [tc0GateMaxWeight]
  refine ⟨?_, ?_⟩
  · let adapt := (List.range C.varCount).map fun j => tc0AdaptGate (inp j)
    let shifted := C.gates.map (shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp)
    have had_zero : adapt.foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0 = 0 := by
      dsimp only [adapt]
      suffices h : ∀ (l : List Nat),
          (l.map fun j => tc0AdaptGate (inp j)).foldl
            (fun acc g => max acc (tc0GateMaxWeight g)) 0 = 0 from h _
      intro l; induction l with
      | nil => rfl
      | cons j l ih =>
          have hj0 : tc0GateMaxWeight (tc0AdaptGate (inp j)) = 0 := by
            cases inp j <;> rfl
          simp only [List.map_cons, List.foldl_cons, hj0, Nat.max_zero, ih]
    have hsh_wt : ∀ g : TC0GateOp,
        tc0GateMaxWeight (shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp g) =
          tc0GateMaxWeight g := by
      intro g
      cases g with
      | const _ | neg _ | maj _ | ltf _ _ _ => rfl
      | input idx =>
          dsimp only [shiftTC0Gate]
          split_ifs
          · cases inp idx <;> rfl
          · rfl
    have hsh_eq : shifted.foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0 =
        C.gates.foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0 := by
      dsimp only [shifted]
      suffices h : ∀ (gs : List TC0GateOp) (init : Nat),
          (gs.map (shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp)).foldl
            (fun acc g => max acc (tc0GateMaxWeight g)) init =
          gs.foldl (fun acc g => max acc (tc0GateMaxWeight g)) init from h C.gates 0
      intro gs; induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro init
          simp only [List.map_cons, List.foldl_cons, hsh_wt g, ih]
    have h1 : (TC0MultiCircuit.mk 0 res.1 res.2).maxAbsWeight =
        res.1.foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0 := hwt_eq res.1
    have h2 := hwt_eq pre
    have h3 : C.maxAbsWeight = C.gates.foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0 := by
      dsimp only [TC0MultiCircuit.maxAbsWeight]; congr 1; funext acc g
      cases g <;> simp [tc0GateMaxWeight]
    rw [h1, h2, h3]
    change (pre ++ adapt ++ shifted).foldl (fun acc g => max acc (tc0GateMaxWeight g)) 0 = _
    rw [List.foldl_append, List.foldl_append,
      maxAbsWeight_foldl_shift shifted, maxAbsWeight_foldl_shift adapt,
      had_zero, Nat.max_zero, hsh_eq]
  · have hwc_shift : ∀ (gs : List TC0GateOp) (init : Nat),
        gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) init =
          init + gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
      intro gs; induction gs with
      | nil => intro init; simp
      | cons g gs ih =>
          intro init
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (init + 1 + tc0GateFanIn g), ih (1 + tc0GateFanIn g)]; omega
    dsimp only [TC0MultiCircuit.wireCount, res, appendTC0Subcircuit]
    rw [List.foldl_append, List.foldl_append, hwc_shift, hwc_shift]
    have had_wc : (((List.range C.varCount).map fun j => tc0AdaptGate (inp j)).foldl
        (fun acc g => acc + 1 + tc0GateFanIn g) 0) ≤ 2 * C.varCount := by
      suffices h : ∀ l : List Nat,
          ((l.map fun j => tc0AdaptGate (inp j)).foldl
            (fun acc g => acc + 1 + tc0GateFanIn g) 0) ≤ 2 * l.length by
        simpa using h (List.range C.varCount)
      intro l; induction l with
      | nil => exact Nat.le_refl 0
      | cons j l ih =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add, List.length_cons]
          rw [hwc_shift]
          have hfan : tc0GateFanIn (tc0AdaptGate (inp j)) ≤ 1 := by
            cases inp j <;> simp [tc0AdaptGate, tc0GateFanIn]
          omega
    have hsh_wc : ((C.gates.map
        (shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp)).foldl
        (fun acc g => acc + 1 + tc0GateFanIn g) 0) ≤
        2 * (C.gates.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0) := by
      suffices h : ∀ gs : List TC0GateOp,
          ((gs.map (shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp)).foldl
            (fun acc g => acc + 1 + tc0GateFanIn g) 0) ≤
          2 * (gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0) from h C.gates
      intro gs; induction gs with
      | nil => exact Nat.le_refl 0
      | cons g gs ih =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [hwc_shift (gs.map _) _, hwc_shift gs _]
          have hg_fan : 1 + tc0GateFanIn
              (shiftTC0Gate (pre.length + C.varCount) pre.length C.varCount inp g) ≤
              2 * (1 + tc0GateFanIn g) := by
            cases g with
            | const _ => simp [shiftTC0Gate, tc0GateFanIn]
            | input idx =>
                dsimp only [shiftTC0Gate]
                split_ifs
                · cases inp idx <;> simp [tc0GateFanIn]
                · simp [tc0GateFanIn]
            | neg _ => simp [shiftTC0Gate, tc0GateFanIn]
            | maj srcs | ltf srcs _ _ =>
                simp only [shiftTC0Gate, tc0GateFanIn, List.length_map]; omega
          omega
    omega

/-! ### 2.2: Mirror Rewiring Engine for `ACC⁰[m]` (`appendACC0Subcircuit`) -/

/-- Adapter gate for `ACC0GateOp` preserving zero depth increase on `.wire w` via double negation. -/
def acc0AdaptGate (src : WireSrc) : ACC0GateOp :=
  match src with
  | .const b => .const b
  | .input idx => .input idx
  | .wire w => .neg w

/-- Shifts internal wire indices of an `ACC0GateOp` and rewires `.input idx` via `inp`. -/
def shiftACC0Gate (off base r : Nat) (inp : Nat → WireSrc) : ACC0GateOp → ACC0GateOp
  | .const b => .const b
  | .input idx =>
      if idx < r then
        match inp idx with
        | .const b => .const b
        | .input k => .input k
        | .wire _ => .neg (base + idx)
      else .const false
  | .neg s => .neg (off + s)
  | .andGate srcs => .andGate (srcs.map (off + ·))
  | .orGate srcs => .orGate (srcs.map (off + ·))
  | .modGate srcs => .modGate (srcs.map (off + ·))

/-- Appends a rewired copy of `C : ACC0MultiCircuit m` onto `pre`, returning `(newGates, outWires)`. -/
def appendACC0Subcircuit {m : Nat} (pre : List ACC0GateOp) (C : ACC0MultiCircuit m)
    (inp : Nat → WireSrc) : List ACC0GateOp × List Nat :=
  let base := pre.length
  let r := C.varCount
  let off := base + r
  let adapt := (List.range r).map fun j => acc0AdaptGate (inp j)
  let shifted := C.gates.map (shiftACC0Gate off base r inp)
  (pre ++ adapt ++ shifted, C.outputs.map (off + ·))

private theorem acc0EvalGates_length (m : Nat) (x : Word) :
    ∀ (gs : List ACC0GateOp) (prev : List Bool),
      (acc0EvalGates m x gs prev).length = prev.length + gs.length
  | [], prev => by simp [acc0EvalGates]
  | g :: gs, prev => by
      have hstep : acc0EvalGates m x (g :: gs) prev =
          acc0EvalGates m x gs (prev ++ [g.eval m x prev]) := rfl
      rw [hstep, acc0EvalGates_length m x gs, List.length_append, List.length_singleton,
        List.length_cons]
      omega

/-- Prefix preservation of `acc0EvalGates` for wire indices `< prev.length`. -/
theorem acc0EvalGates_prefix (m : Nat) (x : Word) :
    ∀ (gs : List ACC0GateOp) (prev : List Bool) {w : Nat},
      w < prev.length → lookup (acc0EvalGates m x gs prev) w = lookup prev w
  | [], _, _, _ => rfl
  | g :: gs, prev, w, hw => by
      have hstep : acc0EvalGates m x (g :: gs) prev =
          acc0EvalGates m x gs (prev ++ [g.eval m x prev]) := rfl
      rw [hstep, acc0EvalGates_prefix m x gs (prev ++ [g.eval m x prev])
        (by rw [List.length_append]; omega)]
      dsimp only [lookup]
      rw [List.getElem?_append_left hw]

private theorem acc0Depths_step_length :
    ∀ (gs : List ACC0GateOp) (ds : List Nat),
      (gs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds).length = ds.length + gs.length
  | [], ds => by simp
  | g :: gs, ds => by
      rw [List.foldl_cons, acc0Depths_step_length gs, List.length_append, List.length_singleton,
        List.length_cons]
      omega

/-- `acc0Depths gs` has exact length `gs.length`. -/
theorem acc0Depths_length (gs : List ACC0GateOp) :
    (acc0Depths gs).length = gs.length := by
  simpa [acc0Depths] using acc0Depths_step_length gs []

private theorem acc0EvalGates_adapt (m : Nat) (x preVals : Word) (base : Nat)
    (hbase : preVals.length = base) (r : Nat) (inp : Nat → WireSrc)
    (hinp : ∀ j < r, match inp j with | .wire w => w < base | _ => True) :
    let adapt := (List.range r).map fun j => acc0AdaptGate (inp j)
    let adaptVals := acc0EvalGates m x adapt preVals
    adaptVals.length = base + r ∧
    (∀ w < base, lookup adaptVals w = lookup preVals w) ∧
    (∀ j < r, ∀ w, inp j = .wire w → lookup adaptVals (base + j) = !(lookup preVals w)) := by
  have hneg : ∀ (r : Nat),
      (∀ j < r, match inp j with | .wire w => w < base | _ => True) →
      ∀ j < r, ∀ w, inp j = .wire w →
        lookup (acc0EvalGates m x ((List.range r).map fun j => acc0AdaptGate (inp j)) preVals)
          (base + j) = !(lookup preVals w) := by
    intro r'
    induction r' with
    | zero => intro _ _ hj; omega
    | succ r' ih =>
        intro hinp' j hj w hjw
        have ih' := ih fun j' hj' => hinp' j' (by omega)
        have hlen_r' :
            (acc0EvalGates m x ((List.range r').map fun j => acc0AdaptGate (inp j)) preVals).length =
              base + r' := by
          rw [acc0EvalGates_length, hbase, List.length_map, List.length_range]
        dsimp only [acc0EvalGates]
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        change lookup
            (acc0EvalGates m x ((List.range r').map fun j => acc0AdaptGate (inp j)) preVals ++
              [(acc0AdaptGate (inp r')).eval m x
                (acc0EvalGates m x ((List.range r').map fun j => acc0AdaptGate (inp j)) preVals)])
            (base + j) = !(lookup preVals w)
        by_cases hjr : j < r'
        · dsimp only [lookup]
          rw [List.getElem?_append_left (by omega)]
          exact ih' j hjr w hjw
        · have hjeq : j = r' := by omega
          subst hjeq
          have hwlt : w < base := by have := hinp' j hj; rw [hjw] at this; exact this
          dsimp only [lookup]
          rw [List.getElem?_append_right (by omega), hlen_r', Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have had_r : acc0AdaptGate (inp j) = .neg w := by rw [hjw]; rfl
          rw [had_r]
          exact congrArg Bool.not
            (acc0EvalGates_prefix m x ((List.range j).map fun k => acc0AdaptGate (inp k)) preVals
              (by omega))
  refine ⟨?_, fun w hw => acc0EvalGates_prefix m x _ preVals (by omega), hneg r hinp⟩
  rw [acc0EvalGates_length, hbase, List.length_map, List.length_range]

private theorem shiftACC0Gate_eval (m : Nat) (x preVals adaptVals subVals : Word)
    (base r : Nat) (inp : Nat → WireSrc)
    (_hbase : preVals.length = base) (hadapt : adaptVals.length = base + r)
    (hw_neg : ∀ j < r, ∀ w, inp j = .wire w → lookup adaptVals (base + j) = !(lookup preVals w))
    (g : ACC0GateOp) (hg : ∀ idx, g = .input idx → idx < r) :
    (shiftACC0Gate (base + r) base r inp g).eval m x (adaptVals ++ subVals) =
      g.eval m (evalWireSrcWord x preVals r inp) subVals := by
  have hlu_shift : ∀ s : Nat,
      lookup (adaptVals ++ subVals) (base + r + s) = lookup subVals s := fun s => by
    dsimp only [lookup]
    rw [List.getElem?_append_right (by omega), hadapt, Nat.add_sub_cancel_left]
  cases g with
  | const _ => rfl
  | input idx =>
      have hidx : idx < r := hg idx rfl
      dsimp only [shiftACC0Gate]
      simp only [hidx, ↓reduceIte]
      dsimp only [ACC0GateOp.eval]
      rw [lookup_evalWireSrcWord x preVals r inp hidx]
      cases hinp_eq : inp idx with
      | const _ => rfl
      | input _ => rfl
      | wire w =>
          dsimp only [ACC0GateOp.eval, WireSrc.eval]
          have hlt : base + idx < adaptVals.length := by omega
          have hlu : lookup (adaptVals ++ subVals) (base + idx) = lookup adaptVals (base + idx) := by
            dsimp only [lookup]; rw [List.getElem?_append_left hlt]
          rw [hlu, hw_neg idx hidx w hinp_eq, Bool.not_not]
  | neg s => dsimp only [shiftACC0Gate, ACC0GateOp.eval]; rw [hlu_shift]
  | andGate srcs =>
      dsimp only [shiftACC0Gate, ACC0GateOp.eval]
      rw [List.all_map]; congr 1; funext s; exact hlu_shift s
  | orGate srcs =>
      dsimp only [shiftACC0Gate, ACC0GateOp.eval]
      rw [List.any_map]; congr 1; funext s; exact hlu_shift s
  | modGate srcs =>
      dsimp only [shiftACC0Gate, ACC0GateOp.eval]
      rw [filter_lookup_shift (base + r) adaptVals subVals hadapt srcs]

/-- **Exact Semantic Specification of `appendACC0Subcircuit` (`appendACC0Subcircuit_eval`):** -/
theorem appendACC0Subcircuit_eval {m : Nat} (pre : List ACC0GateOp) (C : ACC0MultiCircuit m)
    (inp : Nat → WireSrc) (hC : C.WellFormed)
    (hinp : ∀ j < C.varCount, match inp j with | .wire w => w < pre.length | _ => True)
    (x : Word) :
    let res := appendACC0Subcircuit pre C inp
    let preVals := acc0EvalGates m x pre []
    let newVals := acc0EvalGates m x res.1 []
    (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
    res.2.map (lookup newVals) = C.eval (evalWireSrcWord x preVals C.varCount inp) := by
  intro res preVals newVals
  have hpre_len : preVals.length = pre.length := by
    simpa using acc0EvalGates_length m x pre []
  have had := acc0EvalGates_adapt m x preVals pre.length hpre_len C.varCount inp hinp
  have hgs_in : ∀ g ∈ C.gates, ∀ idx, g = .input idx → idx < C.varCount := by
    intro g hg idx hidx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hg
    have hv := hC.2 ⟨i, hi⟩
    rw [hget, hidx] at hv
    exact decide_eq_true_eq.mp hv
  let adapt := (List.range C.varCount).map fun j => acc0AdaptGate (inp j)
  let adaptVals := acc0EvalGates m x adapt preVals
  have hloop : ∀ (gs : List ACC0GateOp) (subVals : List Bool),
      (∀ g ∈ gs, ∀ idx, g = .input idx → idx < C.varCount) →
      acc0EvalGates m x (gs.map (shiftACC0Gate (pre.length + C.varCount) pre.length C.varCount inp))
        (adaptVals ++ subVals) =
        adaptVals ++ acc0EvalGates m (evalWireSrcWord x preVals C.varCount inp) gs subVals := by
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
        intro subVals hgs
        have h1 : acc0EvalGates m x
            ((g :: gs).map (shiftACC0Gate (pre.length + C.varCount) pre.length C.varCount inp))
            (adaptVals ++ subVals) =
            acc0EvalGates m x
              (gs.map (shiftACC0Gate (pre.length + C.varCount) pre.length C.varCount inp))
              ((adaptVals ++ subVals) ++
                [(shiftACC0Gate (pre.length + C.varCount) pre.length C.varCount inp g).eval m x
                  (adaptVals ++ subVals)]) := rfl
        have h2 : acc0EvalGates m (evalWireSrcWord x preVals C.varCount inp) (g :: gs) subVals =
            acc0EvalGates m (evalWireSrcWord x preVals C.varCount inp) gs
              (subVals ++ [g.eval m (evalWireSrcWord x preVals C.varCount inp) subVals]) := rfl
        rw [h1, h2, shiftACC0Gate_eval m x preVals adaptVals subVals pre.length C.varCount inp
          hpre_len had.1 had.2.2 g (hgs g List.mem_cons_self), List.append_assoc]
        exact ih _ fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
  have hnew_eq : newVals =
      adaptVals ++ acc0EvalGates m (evalWireSrcWord x preVals C.varCount inp) C.gates [] := by
    dsimp only [newVals, res, appendACC0Subcircuit, acc0EvalGates]
    rw [List.foldl_append, List.foldl_append]
    simpa [adaptVals, adapt, preVals, acc0EvalGates] using hloop C.gates [] hgs_in
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [hnew_eq]; dsimp only [lookup]
    rw [List.getElem?_append_left (by rw [had.1]; omega)]
    exact had.2.1 w hw
  · dsimp only [res, appendACC0Subcircuit, ACC0MultiCircuit.eval]
    rw [List.map_map]; apply List.map_congr_left; intro o _
    dsimp only [Function.comp_apply]; rw [hnew_eq]; dsimp only [lookup]
    rw [List.getElem?_append_right (by rw [had.1]; omega), had.1, Nat.add_sub_cancel_left]

/-- **Exact Validity Preservation of `appendACC0Subcircuit` (`appendACC0Subcircuit_valid`):** -/
theorem appendACC0Subcircuit_valid {m : Nat} (totalVars : Nat) (pre : List ACC0GateOp)
    (C : ACC0MultiCircuit m) (inp : Nat → WireSrc)
    (hpre : ∀ i : Fin pre.length, (pre[i.val]).valid totalVars i.val = true)
    (hC : C.WellFormed)
    (hinp : ∀ j < C.varCount, (inp j).valid totalVars pre.length) :
    let res := appendACC0Subcircuit pre C inp
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ i : Fin res.1.length, (res.1[i.val]).valid totalVars i.val = true) ∧
    res.1.length = pre.length + C.varCount + C.gates.length ∧
    res.2.length = C.outputs.length := by
  intro res
  have hlen : res.1.length = pre.length + C.varCount + C.gates.length := by
    simp only [res, appendACC0Subcircuit, List.length_append, List.length_map, List.length_range]
  refine ⟨fun o ho => ?_, fun ⟨i, hi⟩ => ?_, hlen, by simp [res, appendACC0Subcircuit]⟩
  · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
    have hlt := hC.1 o' ho'
    rw [hlen]; omega
  · let adapt := (List.range C.varCount).map fun j => acc0AdaptGate (inp j)
    let shifted := C.gates.map (shiftACC0Gate (pre.length + C.varCount) pre.length C.varCount inp)
    let allG := pre ++ adapt ++ shifted
    have hpa_len : (pre ++ adapt).length = pre.length + C.varCount := by simp [adapt]
    have hi' : i < allG.length := hi
    change (allG[i]'hi').valid totalVars i = true
    by_cases hi1 : i < pre.length
    · have hget : allG[i]'hi' = pre[i]'hi1 := by
        dsimp only [allG]
        rw [List.getElem_append_left (by rw [hpa_len]; omega), List.getElem_append_left hi1]
      rw [hget]; exact hpre ⟨i, hi1⟩
    · by_cases hi2 : i < pre.length + C.varCount
      · have hj : i - pre.length < C.varCount := by omega
        have hget : allG[i]'hi' = acc0AdaptGate (inp (i - pre.length)) := by
          dsimp only [allG]
          rw [List.getElem_append_left (by rw [hpa_len]; exact hi2),
            List.getElem_append_right (Nat.le_of_not_lt hi1)]
          simp [adapt]
        rw [hget]
        have hv := hinp (i - pre.length) hj
        cases hsrc : inp (i - pre.length) with
        | const _ => rfl
        | input idx => rw [hsrc] at hv; exact decide_eq_true hv
        | wire w => rw [hsrc] at hv; dsimp only [WireSrc.valid] at hv; exact decide_eq_true (by omega)
      · have hk : i - (pre.length + C.varCount) < C.gates.length := by rw [hlen] at hi; omega
        have hget : allG[i]'hi' =
            shiftACC0Gate (pre.length + C.varCount) pre.length C.varCount inp
              (C.gates[i - (pre.length + C.varCount)]'hk) := by
          dsimp only [allG]
          rw [List.getElem_append_right (by rw [hpa_len]; omega)]
          simp only [shifted, hpa_len, List.getElem_map]
        rw [hget]
        have hcg := hC.2 ⟨i - (pre.length + C.varCount), hk⟩
        cases hg : C.gates[i - (pre.length + C.varCount)]'hk with
        | const _ => rfl
        | input idx =>
            dsimp only [shiftACC0Gate]
            split_ifs with hidx
            · have hv := hinp idx hidx
              cases hsrc : inp idx with
              | const _ => rfl
              | input k => rw [hsrc] at hv; exact decide_eq_true hv
              | wire _ => exact decide_eq_true (by omega)
            · rfl
        | neg s =>
            rw [hg] at hcg
            have hs : s < i - (pre.length + C.varCount) := decide_eq_true_eq.mp hcg
            exact decide_eq_true (by omega)
        | andGate srcs | orGate srcs | modGate srcs =>
            rw [hg] at hcg
            simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hcg
            simp only [shiftACC0Gate, ACC0GateOp.valid, List.all_map, List.all_eq_true,
              Function.comp_apply, decide_eq_true_eq]
            intro s hs; have := hcg s hs; omega

/-- **Two-Tier Parallel/Sequential Depth Lemma for `ACC⁰[m]` (`appendACC0Subcircuit_depths`):** -/
theorem appendACC0Subcircuit_depths {m : Nat} (base₀ D_prev D_layer : Nat)
    (pre : List ACC0GateOp) (C : ACC0MultiCircuit m) (inp : Nat → WireSrc)
    (hbase₀ : base₀ ≤ pre.length)
    (hd_prev : ∀ w < base₀, (acc0Depths pre).getD w 0 ≤ D_prev)
    (hd_layer : ∀ d ∈ acc0Depths pre, d ≤ D_layer)
    (hd_sum : D_prev + C.depth ≤ D_layer)
    (hinp : ∀ j < C.varCount, match inp j with | .wire w => w < base₀ | _ => True) :
    let res := appendACC0Subcircuit pre C inp
    (∀ w < base₀, (acc0Depths res.1).getD w 0 ≤ D_prev) ∧
    (∀ d ∈ acc0Depths res.1, d ≤ D_layer) := by
  -- Translate each `ACC0GateOp` to an identically-depthed `TC0GateOp` (`and`/`or`/`mod` ↦ `maj`)!
  let toTC0 : ACC0GateOp → TC0GateOp := fun g =>
    match g with
    | .const b => .const b
    | .input idx => .input idx
    | .neg s => .neg s
    | .andGate srcs | .orGate srcs | .modGate srcs => .maj srcs
  have hgd : ∀ (ds : List Nat) (g : ACC0GateOp),
      tc0GateDepth ds (toTC0 g) = acc0GateDepth ds g := by
    intro ds g; cases g <;> rfl
  have hds : ∀ gs : List ACC0GateOp, tc0Depths (gs.map toTC0) = acc0Depths gs := by
    intro gs
    suffices h : ∀ (xs : List ACC0GateOp) (ds : List Nat),
        (xs.map toTC0).foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds =
          xs.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds from h gs []
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
        intro ds
        simp only [List.map_cons, List.foldl_cons, hgd ds x]
        exact ih _
  let C_tc0 : TC0MultiCircuit := ⟨C.varCount, C.gates.map toTC0, C.outputs⟩
  have hC_dep : C_tc0.depth = C.depth := by
    dsimp only [TC0MultiCircuit.depth, ACC0MultiCircuit.depth, C_tc0]
    rw [hds]
  have happ_eq : (appendACC0Subcircuit pre C inp).1.map toTC0 =
      (appendTC0Subcircuit (pre.map toTC0) C_tc0 inp).1 := by
    dsimp only [appendACC0Subcircuit, appendTC0Subcircuit, C_tc0]
    simp only [List.map_append, List.map_map, List.length_map]
    congr 2
    · congr 1
      · funext j; dsimp only [Function.comp_apply]; cases inp j <;> rfl
    · funext g; dsimp only [Function.comp_apply]
      cases g with
      | const _ | neg _ | andGate _ | orGate _ | modGate _ => rfl
      | input idx =>
          dsimp only [shiftACC0Gate, shiftTC0Gate, toTC0]
          split_ifs
          · cases inp idx <;> rfl
          · rfl
  have htc := appendTC0Subcircuit_depths base₀ D_prev D_layer (pre.map toTC0) C_tc0 inp
    (by rw [List.length_map]; exact hbase₀)
    (by rw [hds]; exact hd_prev)
    (by rw [hds]; exact hd_layer)
    (by rw [hC_dep]; exact hd_sum)
    hinp
  intro res
  rw [← hds res.1, happ_eq]
  exact htc

/-! ### 2.3: Parallel Layer Replication (`replicateLayerTC0` & `replicateLayerACC0`) -/

/-- Appends `count` parallel copies of `C : TC0MultiCircuit` onto `pre`, where copy `i < count`
receives input map `inpFn i`, returning `(finalGates, allOutputsFlattened)`. -/
def replicateLayerTC0 (count : Nat) (pre : List TC0GateOp) (C : TC0MultiCircuit)
    (inpFn : Nat → Nat → WireSrc) : List TC0GateOp × List Nat :=
  (List.range count).foldl
    (fun st i =>
      let res := appendTC0Subcircuit st.1 C (inpFn i)
      (res.1, st.2 ++ res.2))
    (pre, [])

/-- Exact combined invariant of `replicateLayerTC0`: preserves prior wires, evaluates all `count`
copies in parallel against `preVals` (independent of each other!), preserves depth `≤ D_prev +
C.depth`, and multiplies gate/wire counts by `count`. -/
theorem replicateLayerTC0_spec (totalVars count D_prev : Nat) (pre : List TC0GateOp)
    (C : TC0MultiCircuit) (inpFn : Nat → Nat → WireSrc)
    (hpre_wf : ∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true)
    (hd_prev : ∀ d ∈ tc0Depths pre, d ≤ D_prev)
    (hC : C.WellFormed)
    (hinp : ∀ i < count, ∀ j < C.varCount, (inpFn i j).valid totalVars pre.length) :
    let res := replicateLayerTC0 count pre C inpFn
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ idx : Fin res.1.length, (res.1[idx.val]).valid totalVars idx.val = true) ∧
    res.1.length = pre.length + count * (C.varCount + C.gates.length) ∧
    res.2.length = count * C.outputs.length ∧
    (∀ d ∈ tc0Depths res.1, d ≤ D_prev + C.depth) ∧
    (TC0MultiCircuit.mk 0 res.1 []).maxAbsWeight ≤
      max (TC0MultiCircuit.mk 0 pre []).maxAbsWeight C.maxAbsWeight ∧
    (TC0MultiCircuit.mk 0 res.1 []).wireCount ≤
      (TC0MultiCircuit.mk 0 pre []).wireCount + count * (2 * C.varCount + 2 * C.wireCount) ∧
    (∀ x : Word,
      let preVals := tc0EvalGates x pre []
      let newVals := tc0EvalGates x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      res.2.map (lookup newVals) =
        ((List.range count).map fun i =>
          C.eval (evalWireSrcWord x preVals C.varCount (inpFn i))).flatten) := by
  have hpre_getD : ∀ w < pre.length, (tc0Depths pre).getD w 0 ≤ D_prev := fun w hw => by
    have hlen := tc0Depths_length pre
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hd_prev _ (List.getElem_mem (by omega))
  let invTC0 (k : Nat) (res : List TC0GateOp × List Nat) : Prop :=
    pre.length ≤ res.1.length ∧
    (∀ w < pre.length, (tc0Depths res.1).getD w 0 ≤ D_prev) ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ idx : Fin res.1.length, (res.1[idx.val]).valid totalVars idx.val = true) ∧
    res.1.length = pre.length + k * (C.varCount + C.gates.length) ∧
    res.2.length = k * C.outputs.length ∧
    (∀ d ∈ tc0Depths res.1, d ≤ D_prev + C.depth) ∧
    (TC0MultiCircuit.mk 0 res.1 []).maxAbsWeight ≤
      max (TC0MultiCircuit.mk 0 pre []).maxAbsWeight C.maxAbsWeight ∧
    (TC0MultiCircuit.mk 0 res.1 []).wireCount ≤
      (TC0MultiCircuit.mk 0 pre []).wireCount + k * (2 * C.varCount + 2 * C.wireCount) ∧
    (∀ x : Word,
      let preVals := tc0EvalGates x pre []
      let newVals := tc0EvalGates x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      res.2.map (lookup newVals) =
        ((List.range k).map fun i =>
          C.eval (evalWireSrcWord x preVals C.varCount (inpFn i))).flatten)
  suffices hgen : ∀ k ≤ count, invTC0 k (replicateLayerTC0 k pre C inpFn) by
    obtain ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hgen count (Nat.le_refl count)
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  intro k hk
  induction k with
  | zero =>
      refine ⟨Nat.le_refl _, hpre_getD, (fun _ h => by cases h), hpre_wf,
        (by simp [replicateLayerTC0]), (by simp [replicateLayerTC0]),
        fun d hd => Nat.le_trans (hd_prev d hd) (Nat.le_add_right _ _),
        Nat.le_max_left _ _, (by simp [replicateLayerTC0]), fun _ => ⟨fun _ _ => rfl, rfl⟩⟩
  | succ k ih =>
      let prev := replicateLayerTC0 k pre C inpFn
      have hprev_inv : invTC0 k prev := ih (by omega)
      obtain ⟨hple, hd0, hout, hwf, hlen1, hlen2, hd_all, hwt, hwc, hev⟩ := hprev_inv
      have hstep_eq : replicateLayerTC0 (k + 1) pre C inpFn =
          let step := appendTC0Subcircuit prev.1 C (inpFn k)
          (step.1, prev.2 ++ step.2) := by
        dsimp only [replicateLayerTC0, prev]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hinp_k : ∀ j < C.varCount, (inpFn k j).valid totalVars prev.1.length := fun j hj => by
        have hv := hinp k (by omega) j hj
        cases hsrc : inpFn k j with
        | const _ => trivial
        | input idx => rw [hsrc] at hv; exact hv
        | wire w => rw [hsrc] at hv; dsimp only [WireSrc.valid] at hv ⊢; omega
      have hinp_base : ∀ j < C.varCount,
          match inpFn k j with | .wire w => w < pre.length | _ => True := fun j hj => by
        have hv := hinp k (by omega) j hj
        cases hsrc : inpFn k j with
        | const _ | input _ => trivial
        | wire w => rw [hsrc] at hv; exact hv
      have hinp_prev : ∀ j < C.varCount,
          match inpFn k j with | .wire w => w < prev.1.length | _ => True := fun j hj => by
        have hb := hinp_base j hj
        cases hsrc : inpFn k j with
        | const _ | input _ => trivial
        | wire w => rw [hsrc] at hb; omega
      have hv_step := appendTC0Subcircuit_valid totalVars prev.1 C (inpFn k) hwf hC hinp_k
      have hd_step := appendTC0Subcircuit_depths pre.length D_prev (D_prev + C.depth)
        prev.1 C (inpFn k) hple hd0 hd_all (Nat.le_refl _) hinp_base
      have hb_step := appendTC0Subcircuit_bounds prev.1 C (inpFn k)
      let step := appendTC0Subcircuit prev.1 C (inpFn k)
      rw [hstep_eq]
      dsimp only [invTC0]
      refine ⟨by have := hv_step.2.2.1; omega,
        hd_step.1, fun o ho => ?_, hv_step.2.1,
        by rw [hv_step.2.2.1, Nat.succ_mul]; omega,
        by rw [List.length_append, hv_step.2.2.2, Nat.succ_mul]; omega,
        hd_step.2, ?_, ?_, fun x => ?_⟩
      · rcases List.mem_append.mp ho with hm | hm
        · have := hout o hm; have := hv_step.2.2.1; omega
        · exact hv_step.1 o hm
      · have heq_wt : (TC0MultiCircuit.mk 0 step.1 []).maxAbsWeight =
            (TC0MultiCircuit.mk 0 step.1 step.2).maxAbsWeight := rfl
        rw [heq_wt, hb_step.1]
        exact Nat.max_le.mpr ⟨hwt, Nat.le_max_right _ _⟩
      · have heq_wc : (TC0MultiCircuit.mk 0 step.1 []).wireCount =
            (TC0MultiCircuit.mk 0 step.1 step.2).wireCount := rfl
        rw [heq_wc, Nat.succ_mul]
        have hb2 : (TC0MultiCircuit.mk 0 step.1 step.2).wireCount ≤
            (TC0MultiCircuit.mk 0 prev.1 []).wireCount + 2 * C.varCount + 2 * C.wireCount :=
          hb_step.2
        exact Nat.le_trans hb2 (by omega)
      · obtain ⟨hprev_lu, hprev_map⟩ := hev x
        have hev_step := appendTC0Subcircuit_eval prev.1 C (inpFn k) hC hinp_prev x
        refine ⟨fun w hw => ?_, ?_⟩
        · rw [hev_step.1 w (by omega), hprev_lu w hw]
        · rw [List.map_append, List.range_succ, List.map_append, List.map_cons, List.map_nil,
            List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          congr 1
          · have hpres : prev.2.map (lookup (tc0EvalGates x step.1 [])) =
                prev.2.map (lookup (tc0EvalGates x prev.1 [])) :=
              List.map_congr_left fun o ho => hev_step.1 o (hout o ho)
            rw [hpres, hprev_map]
          · rw [hev_step.2]
            congr 1
            apply List.ext_getElem?
            intro j
            by_cases hj : j < C.varCount
            · dsimp only [evalWireSrcWord]
              rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj, Option.map_some,
                Option.map_some]
              congr 1
              have hb := hinp_base j hj
              cases hsrc : inpFn k j with
              | const _ | input _ => rfl
              | wire w =>
                  rw [hsrc] at hb
                  dsimp only [WireSrc.eval]
                  exact hprev_lu w hb
            · dsimp only [evalWireSrcWord]
              rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Parallel layer replication for `ACC0MultiCircuit m`. -/
def replicateLayerACC0 {m : Nat} (count : Nat) (pre : List ACC0GateOp) (C : ACC0MultiCircuit m)
    (inpFn : Nat → Nat → WireSrc) : List ACC0GateOp × List Nat :=
  (List.range count).foldl
    (fun st i =>
      let res := appendACC0Subcircuit st.1 C (inpFn i)
      (res.1, st.2 ++ res.2))
    (pre, [])

/-- Exact combined invariant of `replicateLayerACC0`. -/
theorem replicateLayerACC0_spec {m : Nat} (totalVars count D_prev : Nat) (pre : List ACC0GateOp)
    (C : ACC0MultiCircuit m) (inpFn : Nat → Nat → WireSrc)
    (hpre_wf : ∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true)
    (hd_prev : ∀ d ∈ acc0Depths pre, d ≤ D_prev)
    (hC : C.WellFormed)
    (hinp : ∀ i < count, ∀ j < C.varCount, (inpFn i j).valid totalVars pre.length) :
    let res := replicateLayerACC0 count pre C inpFn
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ idx : Fin res.1.length, (res.1[idx.val]).valid totalVars idx.val = true) ∧
    res.1.length = pre.length + count * (C.varCount + C.gates.length) ∧
    res.2.length = count * C.outputs.length ∧
    (∀ d ∈ acc0Depths res.1, d ≤ D_prev + C.depth) ∧
    (∀ x : Word,
      let preVals := acc0EvalGates m x pre []
      let newVals := acc0EvalGates m x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      res.2.map (lookup newVals) =
        ((List.range count).map fun i =>
          C.eval (evalWireSrcWord x preVals C.varCount (inpFn i))).flatten) := by
  have hpre_getD : ∀ w < pre.length, (acc0Depths pre).getD w 0 ≤ D_prev := fun w hw => by
    have hlen := acc0Depths_length pre
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hd_prev _ (List.getElem_mem (by omega))
  let invACC0 (k : Nat) (res : List ACC0GateOp × List Nat) : Prop :=
    pre.length ≤ res.1.length ∧
    (∀ w < pre.length, (acc0Depths res.1).getD w 0 ≤ D_prev) ∧
    (∀ o ∈ res.2, o < res.1.length) ∧
    (∀ idx : Fin res.1.length, (res.1[idx.val]).valid totalVars idx.val = true) ∧
    res.1.length = pre.length + k * (C.varCount + C.gates.length) ∧
    res.2.length = k * C.outputs.length ∧
    (∀ d ∈ acc0Depths res.1, d ≤ D_prev + C.depth) ∧
    (∀ x : Word,
      let preVals := acc0EvalGates m x pre []
      let newVals := acc0EvalGates m x res.1 []
      (∀ w < pre.length, lookup newVals w = lookup preVals w) ∧
      res.2.map (lookup newVals) =
        ((List.range k).map fun i =>
          C.eval (evalWireSrcWord x preVals C.varCount (inpFn i))).flatten)
  suffices hgen : ∀ k ≤ count, invACC0 k (replicateLayerACC0 k pre C inpFn) by
    obtain ⟨_, _, h1, h2, h3, h4, h5, h6⟩ := hgen count (Nat.le_refl count)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  intro k hk
  induction k with
  | zero =>
      refine ⟨Nat.le_refl _, hpre_getD, (fun _ h => by cases h), hpre_wf,
        (by simp [replicateLayerACC0]), (by simp [replicateLayerACC0]),
        fun d hd => Nat.le_trans (hd_prev d hd) (Nat.le_add_right _ _),
        fun _ => ⟨fun _ _ => rfl, rfl⟩⟩
  | succ k ih =>
      let prev := replicateLayerACC0 k pre C inpFn
      have hprev_inv : invACC0 k prev := ih (by omega)
      obtain ⟨hple, hd0, hout, hwf, hlen1, hlen2, hd_all, hev⟩ := hprev_inv
      have hstep_eq : replicateLayerACC0 (k + 1) pre C inpFn =
          let step := appendACC0Subcircuit prev.1 C (inpFn k)
          (step.1, prev.2 ++ step.2) := by
        dsimp only [replicateLayerACC0, prev]
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hinp_k : ∀ j < C.varCount, (inpFn k j).valid totalVars prev.1.length := fun j hj => by
        have hv := hinp k (by omega) j hj
        cases hsrc : inpFn k j with
        | const _ => trivial
        | input idx => rw [hsrc] at hv; exact hv
        | wire w => rw [hsrc] at hv; dsimp only [WireSrc.valid] at hv ⊢; omega
      have hinp_base : ∀ j < C.varCount,
          match inpFn k j with | .wire w => w < pre.length | _ => True := fun j hj => by
        have hv := hinp k (by omega) j hj
        cases hsrc : inpFn k j with
        | const _ | input _ => trivial
        | wire w => rw [hsrc] at hv; exact hv
      have hinp_prev : ∀ j < C.varCount,
          match inpFn k j with | .wire w => w < prev.1.length | _ => True := fun j hj => by
        have hb := hinp_base j hj
        cases hsrc : inpFn k j with
        | const _ | input _ => trivial
        | wire w => rw [hsrc] at hb; omega
      have hv_step := appendACC0Subcircuit_valid totalVars prev.1 C (inpFn k) hwf hC hinp_k
      have hd_step := appendACC0Subcircuit_depths pre.length D_prev (D_prev + C.depth)
        prev.1 C (inpFn k) hple hd0 hd_all (Nat.le_refl _) hinp_base
      let step := appendACC0Subcircuit prev.1 C (inpFn k)
      rw [hstep_eq]
      dsimp only [invACC0]
      refine ⟨by have := hv_step.2.2.1; omega,
        hd_step.1, fun o ho => ?_, hv_step.2.1,
        by rw [hv_step.2.2.1, Nat.succ_mul]; omega,
        by rw [List.length_append, hv_step.2.2.2, Nat.succ_mul]; omega,
        hd_step.2, fun x => ?_⟩
      · rcases List.mem_append.mp ho with hm | hm
        · have := hout o hm; have := hv_step.2.2.1; omega
        · exact hv_step.1 o hm
      · obtain ⟨hprev_lu, hprev_map⟩ := hev x
        have hev_step := appendACC0Subcircuit_eval prev.1 C (inpFn k) hC hinp_prev x
        refine ⟨fun w hw => ?_, ?_⟩
        · rw [hev_step.1 w (by omega), hprev_lu w hw]
        · rw [List.map_append, List.range_succ, List.map_append, List.map_cons, List.map_nil,
            List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          congr 1
          · have hpres : prev.2.map (lookup (acc0EvalGates m x step.1 [])) =
                prev.2.map (lookup (acc0EvalGates m x prev.1 [])) :=
              List.map_congr_left fun o ho => hev_step.1 o (hout o ho)
            rw [hpres, hprev_map]
          · rw [hev_step.2]
            congr 1
            apply List.ext_getElem?
            intro j
            by_cases hj : j < C.varCount
            · dsimp only [evalWireSrcWord]
              rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj, Option.map_some,
                Option.map_some]
              congr 1
              have hb := hinp_base j hj
              cases hsrc : inpFn k j with
              | const _ | input _ => rfl
              | wire w =>
                  rw [hsrc] at hb
                  dsimp only [WireSrc.eval]
                  exact hprev_lu w hb
            · dsimp only [evalWireSrcWord]
              rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ### 2.4: `k`-Level `m`-Ary Block-Tree Composition (`composeBlockTreeTC0` & `composeBlockTreeACC0`) -/

/-- Bottom-up `k`-layer `m`-ary reduction on top of an existing wire vector `curWires` of length
`r * m ^ k`: peels `k` layers of `m^(k-1), ..., 1` parallel copies of `C_blk`. -/
def reduceLayersTC0 (r m : Nat) (C_blk : TC0MultiCircuit) :
    Nat → List TC0GateOp → List Nat → List TC0GateOp × List Nat
  | 0, pre, curWires => (pre, curWires)
  | k + 1, pre, curWires =>
      let next := replicateLayerTC0 (m ^ k) pre C_blk
        (fun i j => .wire (curWires.getD (i * (r * m) + j) 0))
      reduceLayersTC0 r m C_blk k next.1 next.2

/-- Full `(k + 1)`-level `m`-ary block-tree `TC0MultiCircuit` on `totalVars` primary inputs:
Level 0 runs `m ^ k` parallel copies of `C_blk` directly on `baseInp` (`r * m ^ (k + 1)` virtual
bits), followed by `k` wire-reduction layers down to `r` output wires! -/
def composeBlockTreeTC0 (totalVars r m : Nat) (C_blk : TC0MultiCircuit)
    (baseInp : Nat → WireSrc) (k : Nat) : TC0MultiCircuit :=
  let bot := replicateLayerTC0 (m ^ k) [] C_blk
    (fun i j => baseInp (i * (r * m) + j))
  let fin := reduceLayersTC0 r m C_blk k bot.1 bot.2
  ⟨totalVars, fin.1, fin.2⟩

/-- Pure functional `k`-layer `m`-ary reduction matching `reduceLayersTC0`. -/
def evalReduceLayers (r m : Nat) (f : Word → Word) : Nat → Word → Word
  | 0, w => w
  | k + 1, w =>
      let next := ((List.range (m ^ k)).map fun i =>
        f ((List.range (r * m)).map fun j => lookup w (i * (r * m) + j))).flatten
      evalReduceLayers r m f k next

private theorem getElem?_take_lt {α : Type} :
    ∀ (k j : Nat) (xs : List α), j < k → getElem? (xs.take k) j = xs[j]?
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, _, [], _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | k + 1, j + 1, _ :: xs, hj => by
      simpa only [List.take_succ_cons, List.getElem?_cons_succ] using
        getElem?_take_lt k j xs (Nat.lt_of_succ_lt_succ hj)

private theorem range_succ_cons_map :
    ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | n + 1 => by
      have ih := range_succ_cons_map n
      conv_lhs => rw [List.range_succ, ih, List.cons_append]
      conv_rhs => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]

private theorem splitBlocks_eq_range_map (chunk cnt : Nat) (w : Word)
    (hw : w.length = cnt * chunk) :
    splitBlocks chunk cnt w =
      (List.range cnt).map fun i => (List.range chunk).map fun j => lookup w (i * chunk + j) := by
  induction cnt generalizing w with
  | zero => rfl
  | succ cnt ih =>
      dsimp only [splitBlocks]
      have hlen_add : w.length = chunk + cnt * chunk := by rw [hw, Nat.succ_mul, Nat.add_comm]
      have hdrop : (w.drop chunk).length = cnt * chunk := by rw [List.length_drop]; omega
      rw [ih (w.drop chunk) hdrop, range_succ_cons_map cnt, List.map_cons, List.map_map]
      congr 1
      · apply List.ext_getElem?
        intro j
        by_cases hj : j < chunk
        · rw [getElem?_take_lt chunk j w hj, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Nat.zero_mul, Nat.zero_add]
          dsimp only [lookup]
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
            List.getElem?_eq_none (by simp; omega)]
      · apply List.map_congr_left
        intro i _
        dsimp only [Function.comp_apply]
        apply List.map_congr_left
        intro j _
        dsimp only [lookup]
        rw [List.getElem?_drop, Nat.succ_mul]
        congr 2; omega

/-- **Exact Invariants of `reduceLayersTC0`:** -/
theorem reduceLayersTC0_spec (totalVars r m : Nat) (hm : 1 ≤ m) (C_blk : TC0MultiCircuit)
    (hC_wf : C_blk.WellFormed) (hC_vc : C_blk.varCount = r * m) (hC_out : C_blk.outputs.length = r) :
    ∀ (k D_init : Nat) (pre : List TC0GateOp) (curWires : List Nat),
      (∀ o ∈ curWires, o < pre.length) →
      curWires.length = r * m ^ k →
      (∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true) →
      (∀ d ∈ tc0Depths pre, d ≤ D_init) →
      let fin := reduceLayersTC0 r m C_blk k pre curWires
      (∀ o ∈ fin.2, o < fin.1.length) ∧
      (∀ idx : Fin fin.1.length, (fin.1[idx.val]).valid totalVars idx.val = true) ∧
      fin.1.length ≤ pre.length + k * m ^ k * (C_blk.varCount + C_blk.gates.length) ∧
      fin.2.length = r ∧
      (∀ d ∈ tc0Depths fin.1, d ≤ D_init + k * C_blk.depth) ∧
      (TC0MultiCircuit.mk 0 fin.1 []).maxAbsWeight ≤
        max (TC0MultiCircuit.mk 0 pre []).maxAbsWeight C_blk.maxAbsWeight ∧
      (TC0MultiCircuit.mk 0 fin.1 []).wireCount ≤
        (TC0MultiCircuit.mk 0 pre []).wireCount +
          k * m ^ k * (2 * C_blk.varCount + 2 * C_blk.wireCount) ∧
      (∀ x : Word,
        let curWord := curWires.map (lookup (tc0EvalGates x pre []))
        fin.2.map (lookup (tc0EvalGates x fin.1 [])) =
          evalReduceLayers r m C_blk.eval k curWord) := by
  intro k
  induction k with
  | zero =>
      intro D_init pre curWires hcur_lt hcur_len hpre_wf hd_init
      dsimp only [reduceLayersTC0, evalReduceLayers]
      refine ⟨hcur_lt, hpre_wf, (by simp), (by simpa using hcur_len),
        (by simpa using hd_init), Nat.le_max_left _ _, (by simp), fun _ => rfl⟩
  | succ k ih =>
      intro D_init pre curWires hcur_lt hcur_len hpre_wf hd_init
      dsimp only [reduceLayersTC0]
      let inpFn (i j : Nat) : WireSrc := .wire (curWires.getD (i * (r * m) + j) 0)
      have hinp_valid : ∀ i < m ^ k, ∀ j < C_blk.varCount, (inpFn i j).valid totalVars pre.length := by
        intro i hi j hj
        rw [hC_vc] at hj
        have hidx : i * (r * m) + j < curWires.length := by
          rw [hcur_len, Nat.pow_succ]
          have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi
          have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        dsimp only [inpFn, WireSrc.valid]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact hcur_lt _ (List.getElem_mem hidx)
      have hrep := replicateLayerTC0_spec totalVars (m ^ k) D_init pre C_blk inpFn
        hpre_wf hd_init hC_wf hinp_valid
      let next := replicateLayerTC0 (m ^ k) pre C_blk inpFn
      have hnext_out_len : next.2.length = r * m ^ k := by
        rw [hrep.2.2.2.1, hC_out, Nat.mul_comm]
      have hih := ih (D_init + C_blk.depth) next.1 next.2
        hrep.1 hnext_out_len hrep.2.1 hrep.2.2.2.2.1
      have hmk_le : m ^ k ≤ m ^ (k + 1) := Nat.pow_le_pow_right hm (Nat.le_succ k)
      refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2.1, ?_, ?_, ?_, fun x => ?_⟩
      · have h1 : (reduceLayersTC0 r m C_blk k next.1 next.2).1.length ≤
            next.1.length + k * m ^ k * (C_blk.varCount + C_blk.gates.length) := hih.2.2.1
        have h2 : next.1.length ≤
            pre.length + m ^ k * (C_blk.varCount + C_blk.gates.length) := Nat.le_of_eq hrep.2.2.1
        have hmul : m ^ k + k * m ^ k ≤ (k + 1) * m ^ (k + 1) := by
          calc
            m ^ k + k * m ^ k = (k + 1) * m ^ k := by rw [Nat.succ_mul, Nat.add_comm]
            _ ≤ (k + 1) * m ^ (k + 1) := Nat.mul_le_mul_left (k + 1) hmk_le
        have h3 := Nat.mul_le_mul_right (C_blk.varCount + C_blk.gates.length) hmul
        rw [Nat.add_mul] at h3
        exact Nat.le_trans h1 (by omega)
      · intro d hd
        have := hih.2.2.2.2.1 d hd
        rw [Nat.succ_mul]; omega
      · exact Nat.le_trans hih.2.2.2.2.2.1
          (Nat.max_le.mpr ⟨hrep.2.2.2.2.2.1, Nat.le_max_right _ _⟩)
      · have h1 : (TC0MultiCircuit.mk 0 (reduceLayersTC0 r m C_blk k next.1 next.2).1 []).wireCount ≤
            (TC0MultiCircuit.mk 0 next.1 []).wireCount +
              k * m ^ k * (2 * C_blk.varCount + 2 * C_blk.wireCount) := hih.2.2.2.2.2.2.1
        have h2 : (TC0MultiCircuit.mk 0 next.1 []).wireCount ≤
            (TC0MultiCircuit.mk 0 pre []).wireCount +
              m ^ k * (2 * C_blk.varCount + 2 * C_blk.wireCount) := hrep.2.2.2.2.2.2.1
        have hmul : m ^ k + k * m ^ k ≤ (k + 1) * m ^ (k + 1) := by
          calc
            m ^ k + k * m ^ k = (k + 1) * m ^ k := by rw [Nat.succ_mul, Nat.add_comm]
            _ ≤ (k + 1) * m ^ (k + 1) := Nat.mul_le_mul_left (k + 1) hmk_le
        have h3 := Nat.mul_le_mul_right (2 * C_blk.varCount + 2 * C_blk.wireCount) hmul
        rw [Nat.add_mul] at h3
        exact Nat.le_trans h1 (by omega)
      · rw [hih.2.2.2.2.2.2.2 x]
        dsimp only [evalReduceLayers]
        congr 1
        rw [(hrep.2.2.2.2.2.2.2 x).2]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hi' : i < m ^ k := List.mem_range.mp hi
        congr 1
        rw [hC_vc]
        dsimp only [evalWireSrcWord]
        apply List.map_congr_left
        intro j hj
        have hj' : j < r * m := List.mem_range.mp hj
        have hidx : i * (r * m) + j < curWires.length := by
          rw [hcur_len, Nat.pow_succ]
          have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi'
          have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        dsimp only [inpFn, WireSrc.eval, lookup]
        rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
          Option.getD_some, Option.map_some, Option.getD_some]
        dsimp only [lookup]

/-- **Exact Master Specification of `composeBlockTreeTC0` (`composeBlockTreeTC0_spec`):**
Composing `(k + 1)` levels of an `m`-ary block circuit `C_blk` (`varCount = r * m`, `r` outputs)
evaluates `r * m ^ (k + 1)` virtual bits in depth `≤ (k + 1) * C_blk.depth` and gate count
`≤ (k + 1) * m ^ k * (C_blk.varCount + C_blk.size)`! -/
theorem composeBlockTreeTC0_spec (totalVars r m : Nat) (hm : 1 ≤ m) (C_blk : TC0MultiCircuit)
    (hC_wf : C_blk.WellFormed) (hC_vc : C_blk.varCount = r * m) (hC_out : C_blk.outputs.length = r)
    (k : Nat) (baseInp : Nat → WireSrc)
    (hbase : ∀ p < r * m ^ (k + 1), (baseInp p).valid totalVars 0) :
    let M := composeBlockTreeTC0 totalVars r m C_blk baseInp k
    M.WellFormed ∧
    M.varCount = totalVars ∧
    M.outputs.length = r ∧
    M.depth ≤ (k + 1) * C_blk.depth ∧
    M.size ≤ (k + 1) * m ^ k * (C_blk.varCount + C_blk.size) ∧
    M.maxAbsWeight ≤ C_blk.maxAbsWeight ∧
    M.wireCount ≤ (k + 1) * m ^ k * (2 * C_blk.varCount + 2 * C_blk.wireCount) ∧
    (∀ x : Word,
      let v := evalWireSrcWord x [] (r * m ^ (k + 1)) baseInp
      M.eval x = evalReduceLayers r m C_blk.eval (k + 1) v) := by
  intro M
  let botInp (i j : Nat) : WireSrc := baseInp (i * (r * m) + j)
  have hbot_in : ∀ i < m ^ k, ∀ j < C_blk.varCount, (botInp i j).valid totalVars ([] : List TC0GateOp).length := by
    intro i hi j hj
    rw [hC_vc] at hj
    have hp : i * (r * m) + j < r * m ^ (k + 1) := by
      rw [Nat.pow_succ]
      have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi
      have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact hbase _ hp
  have hbot := replicateLayerTC0_spec totalVars (m ^ k) 0 [] C_blk botInp
    (fun idx => absurd idx.isLt (Nat.not_lt_zero _))
    (fun _ h => by simp [tc0Depths] at h) hC_wf hbot_in
  let bot := replicateLayerTC0 (m ^ k) [] C_blk botInp
  have hbot_out : bot.2.length = r * m ^ k := by
    rw [hbot.2.2.2.1, hC_out, Nat.mul_comm]
  have hbot_dep : ∀ d ∈ tc0Depths bot.1, d ≤ C_blk.depth := by
    intro d hd; have := hbot.2.2.2.2.1 d hd; omega
  have hred := reduceLayersTC0_spec totalVars r m hm C_blk hC_wf hC_vc hC_out
    k C_blk.depth bot.1 bot.2 hbot.1 hbot_out hbot.2.1 hbot_dep
  let fin := reduceLayersTC0 r m C_blk k bot.1 bot.2
  refine ⟨⟨hred.1, hred.2.1⟩, rfl, hred.2.2.2.1, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · change (tc0Depths fin.1).foldl max 0 ≤ (k + 1) * C_blk.depth
    apply foldl_max_le_of_mem _ id 0 _ (Nat.zero_le _)
    intro d hd
    dsimp only [id]
    have := hred.2.2.2.2.1 d hd
    rw [Nat.succ_mul]; omega
  · have h1 : fin.1.length ≤ bot.1.length + k * m ^ k * (C_blk.varCount + C_blk.gates.length) :=
      hred.2.2.1
    have h2 : bot.1.length = m ^ k * (C_blk.varCount + C_blk.gates.length) := by
      simpa using hbot.2.2.1
    dsimp only [M, composeBlockTreeTC0, TC0MultiCircuit.size]
    change fin.1.length ≤ (k + 1) * m ^ k * (C_blk.varCount + C_blk.gates.length)
    rw [h2] at h1
    rw [Nat.succ_mul, Nat.add_mul]
    omega
  · have h1 := hred.2.2.2.2.2.1
    have h2 : (TC0MultiCircuit.mk 0 bot.1 []).maxAbsWeight ≤ C_blk.maxAbsWeight := by
      simpa [TC0MultiCircuit.maxAbsWeight] using hbot.2.2.2.2.2.1
    have heq : M.maxAbsWeight = (TC0MultiCircuit.mk 0 fin.1 []).maxAbsWeight := rfl
    rw [heq]
    exact Nat.le_trans h1 (Nat.max_le.mpr ⟨h2, Nat.le_refl _⟩)
  · have h1 : (TC0MultiCircuit.mk 0 fin.1 []).wireCount ≤
        (TC0MultiCircuit.mk 0 bot.1 []).wireCount +
          k * m ^ k * (2 * C_blk.varCount + 2 * C_blk.wireCount) := hred.2.2.2.2.2.2.1
    have h2 : (TC0MultiCircuit.mk 0 bot.1 []).wireCount ≤
        m ^ k * (2 * C_blk.varCount + 2 * C_blk.wireCount) := by
      simpa [TC0MultiCircuit.wireCount] using hbot.2.2.2.2.2.2.1
    have heq : M.wireCount = (TC0MultiCircuit.mk 0 fin.1 []).wireCount := rfl
    rw [heq, Nat.succ_mul, Nat.add_mul]
    exact Nat.le_trans h1 (by omega)
  · change fin.2.map (lookup (tc0EvalGates x fin.1 [])) = _
    rw [hred.2.2.2.2.2.2.2 x]
    dsimp only [evalReduceLayers]
    congr 1
    rw [(hbot.2.2.2.2.2.2.2 x).2]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < m ^ k := List.mem_range.mp hi
    congr 1
    rw [hC_vc]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < r * m
    · dsimp only [evalWireSrcWord, tc0EvalGates]
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, List.getElem?_map,
        List.getElem?_range hj, Option.map_some]
      congr 1
      have hp : i * (r * m) + j < r * m ^ (k + 1) := by
        rw [Nat.pow_succ]
        have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi'
        have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact (lookup_evalWireSrcWord x [] (r * m ^ (k + 1)) baseInp hp).symm
    · dsimp only [evalWireSrcWord]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Additive depth bound `(k + 1) * C_blk.depth` for `composeBlockTreeTC0`. -/
theorem composeBlockTree_depth (totalVars r m : Nat) (hm : 1 ≤ m) (C_blk : TC0MultiCircuit)
    (hC_wf : C_blk.WellFormed) (hC_vc : C_blk.varCount = r * m) (hC_out : C_blk.outputs.length = r)
    (k : Nat) (baseInp : Nat → WireSrc)
    (hbase : ∀ p < r * m ^ (k + 1), (baseInp p).valid totalVars 0) :
    (composeBlockTreeTC0 totalVars r m C_blk baseInp k).depth ≤ (k + 1) * C_blk.depth :=
  (composeBlockTreeTC0_spec totalVars r m hm C_blk hC_wf hC_vc hC_out k baseInp hbase).2.2.2.1

/-- Multiplicative gate-size bound `(k + 1) * m ^ k * (C_blk.varCount + C_blk.size)` for
`composeBlockTreeTC0`. -/
theorem composeBlockTree_size (totalVars r m : Nat) (hm : 1 ≤ m) (C_blk : TC0MultiCircuit)
    (hC_wf : C_blk.WellFormed) (hC_vc : C_blk.varCount = r * m) (hC_out : C_blk.outputs.length = r)
    (k : Nat) (baseInp : Nat → WireSrc)
    (hbase : ∀ p < r * m ^ (k + 1), (baseInp p).valid totalVars 0) :
    (composeBlockTreeTC0 totalVars r m C_blk baseInp k).size ≤
      (k + 1) * m ^ k * (C_blk.varCount + C_blk.size) :=
  (composeBlockTreeTC0_spec totalVars r m hm C_blk hC_wf hC_vc hC_out k baseInp hbase).2.2.2.2.1

/-- Exact evaluation semantics of `composeBlockTreeTC0`. -/
theorem composeBlockTree_eval (totalVars r m : Nat) (hm : 1 ≤ m) (C_blk : TC0MultiCircuit)
    (hC_wf : C_blk.WellFormed) (hC_vc : C_blk.varCount = r * m) (hC_out : C_blk.outputs.length = r)
    (k : Nat) (baseInp : Nat → WireSrc)
    (hbase : ∀ p < r * m ^ (k + 1), (baseInp p).valid totalVars 0) (x : Word) :
    (composeBlockTreeTC0 totalVars r m C_blk baseInp k).eval x =
      evalReduceLayers r m C_blk.eval (k + 1)
        (evalWireSrcWord x [] (r * m ^ (k + 1)) baseInp) :=
  (composeBlockTreeTC0_spec totalVars r m hm C_blk hC_wf hC_vc hC_out k baseInp hbase).2.2.2.2.2.2.2 x

/-- Bottom-up `k`-layer `m`-ary reduction for `ACC0MultiCircuit modM`. -/
def reduceLayersACC0 {modM : Nat} (r m : Nat) (C_blk : ACC0MultiCircuit modM) :
    Nat → List ACC0GateOp → List Nat → List ACC0GateOp × List Nat
  | 0, pre, curWires => (pre, curWires)
  | k + 1, pre, curWires =>
      let next := replicateLayerACC0 (m ^ k) pre C_blk
        (fun i j => .wire (curWires.getD (i * (r * m) + j) 0))
      reduceLayersACC0 r m C_blk k next.1 next.2

/-- Full `(k + 1)`-level `m`-ary block-tree `ACC0MultiCircuit modM` on `totalVars` primary inputs. -/
def composeBlockTreeACC0 {modM : Nat} (totalVars r m : Nat) (C_blk : ACC0MultiCircuit modM)
    (baseInp : Nat → WireSrc) (k : Nat) : ACC0MultiCircuit modM :=
  let bot := replicateLayerACC0 (m ^ k) [] C_blk
    (fun i j => baseInp (i * (r * m) + j))
  let fin := reduceLayersACC0 r m C_blk k bot.1 bot.2
  ⟨totalVars, fin.1, fin.2⟩

/-- Exact invariants of `reduceLayersACC0`. -/
theorem reduceLayersACC0_spec {modM : Nat} (totalVars r m : Nat) (hm : 1 ≤ m)
    (C_blk : ACC0MultiCircuit modM)
    (hC_wf : C_blk.WellFormed) (hC_vc : C_blk.varCount = r * m) (hC_out : C_blk.outputs.length = r) :
    ∀ (k D_init : Nat) (pre : List ACC0GateOp) (curWires : List Nat),
      (∀ o ∈ curWires, o < pre.length) →
      curWires.length = r * m ^ k →
      (∀ idx : Fin pre.length, (pre[idx.val]).valid totalVars idx.val = true) →
      (∀ d ∈ acc0Depths pre, d ≤ D_init) →
      let fin := reduceLayersACC0 r m C_blk k pre curWires
      (∀ o ∈ fin.2, o < fin.1.length) ∧
      (∀ idx : Fin fin.1.length, (fin.1[idx.val]).valid totalVars idx.val = true) ∧
      fin.1.length ≤ pre.length + k * m ^ k * (C_blk.varCount + C_blk.gates.length) ∧
      fin.2.length = r ∧
      (∀ d ∈ acc0Depths fin.1, d ≤ D_init + k * C_blk.depth) ∧
      (∀ x : Word,
        let curWord := curWires.map (lookup (acc0EvalGates modM x pre []))
        fin.2.map (lookup (acc0EvalGates modM x fin.1 [])) =
          evalReduceLayers r m C_blk.eval k curWord) := by
  intro k
  induction k with
  | zero =>
      intro D_init pre curWires hcur_lt hcur_len hpre_wf hd_init
      dsimp only [reduceLayersACC0, evalReduceLayers]
      refine ⟨hcur_lt, hpre_wf, (by simp), (by simpa using hcur_len),
        (by simpa using hd_init), fun _ => rfl⟩
  | succ k ih =>
      intro D_init pre curWires hcur_lt hcur_len hpre_wf hd_init
      dsimp only [reduceLayersACC0]
      let inpFn (i j : Nat) : WireSrc := .wire (curWires.getD (i * (r * m) + j) 0)
      have hinp_valid : ∀ i < m ^ k, ∀ j < C_blk.varCount, (inpFn i j).valid totalVars pre.length := by
        intro i hi j hj
        rw [hC_vc] at hj
        have hidx : i * (r * m) + j < curWires.length := by
          rw [hcur_len, Nat.pow_succ]
          have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi
          have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        dsimp only [inpFn, WireSrc.valid]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        exact hcur_lt _ (List.getElem_mem hidx)
      have hrep := replicateLayerACC0_spec totalVars (m ^ k) D_init pre C_blk inpFn
        hpre_wf hd_init hC_wf hinp_valid
      let next := replicateLayerACC0 (m ^ k) pre C_blk inpFn
      have hnext_out_len : next.2.length = r * m ^ k := by
        rw [hrep.2.2.2.1, hC_out, Nat.mul_comm]
      have hih := ih (D_init + C_blk.depth) next.1 next.2
        hrep.1 hnext_out_len hrep.2.1 hrep.2.2.2.2.1
      have hmk_le : m ^ k ≤ m ^ (k + 1) := Nat.pow_le_pow_right hm (Nat.le_succ k)
      refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2.1, ?_, fun x => ?_⟩
      · have h1 : (reduceLayersACC0 r m C_blk k next.1 next.2).1.length ≤
            next.1.length + k * m ^ k * (C_blk.varCount + C_blk.gates.length) := hih.2.2.1
        have h2 : next.1.length ≤
            pre.length + m ^ k * (C_blk.varCount + C_blk.gates.length) := Nat.le_of_eq hrep.2.2.1
        have hmul : m ^ k + k * m ^ k ≤ (k + 1) * m ^ (k + 1) := by
          calc
            m ^ k + k * m ^ k = (k + 1) * m ^ k := by rw [Nat.succ_mul, Nat.add_comm]
            _ ≤ (k + 1) * m ^ (k + 1) := Nat.mul_le_mul_left (k + 1) hmk_le
        have h3 := Nat.mul_le_mul_right (C_blk.varCount + C_blk.gates.length) hmul
        rw [Nat.add_mul] at h3
        exact Nat.le_trans h1 (by omega)
      · intro d hd
        have := hih.2.2.2.2.1 d hd
        rw [Nat.succ_mul]; omega
      · rw [hih.2.2.2.2.2 x]
        dsimp only [evalReduceLayers]
        congr 1
        rw [(hrep.2.2.2.2.2 x).2]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hi' : i < m ^ k := List.mem_range.mp hi
        congr 1
        rw [hC_vc]
        dsimp only [evalWireSrcWord]
        apply List.map_congr_left
        intro j hj
        have hj' : j < r * m := List.mem_range.mp hj
        have hidx : i * (r * m) + j < curWires.length := by
          rw [hcur_len, Nat.pow_succ]
          have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi'
          have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        dsimp only [inpFn, WireSrc.eval, lookup]
        rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
          Option.getD_some, Option.map_some, Option.getD_some]
        dsimp only [lookup]

/-- **Exact Master Specification of `composeBlockTreeACC0` (`composeBlockTreeACC0_spec`):** -/
theorem composeBlockTreeACC0_spec {modM : Nat} (totalVars r m : Nat) (hm : 1 ≤ m)
    (C_blk : ACC0MultiCircuit modM)
    (hC_wf : C_blk.WellFormed) (hC_vc : C_blk.varCount = r * m) (hC_out : C_blk.outputs.length = r)
    (k : Nat) (baseInp : Nat → WireSrc)
    (hbase : ∀ p < r * m ^ (k + 1), (baseInp p).valid totalVars 0) :
    let M := composeBlockTreeACC0 totalVars r m C_blk baseInp k
    M.WellFormed ∧
    M.varCount = totalVars ∧
    M.outputs.length = r ∧
    M.depth ≤ (k + 1) * C_blk.depth ∧
    M.size ≤ (k + 1) * m ^ k * (C_blk.varCount + C_blk.size) ∧
    (∀ x : Word,
      let v := evalWireSrcWord x [] (r * m ^ (k + 1)) baseInp
      M.eval x = evalReduceLayers r m C_blk.eval (k + 1) v) := by
  intro M
  let botInp (i j : Nat) : WireSrc := baseInp (i * (r * m) + j)
  have hbot_in : ∀ i < m ^ k, ∀ j < C_blk.varCount,
      (botInp i j).valid totalVars ([] : List ACC0GateOp).length := by
    intro i hi j hj
    rw [hC_vc] at hj
    have hp : i * (r * m) + j < r * m ^ (k + 1) := by
      rw [Nat.pow_succ]
      have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi
      have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact hbase _ hp
  have hbot := replicateLayerACC0_spec totalVars (m ^ k) 0 [] C_blk botInp
    (fun idx => absurd idx.isLt (Nat.not_lt_zero _))
    (fun _ h => by simp [acc0Depths] at h) hC_wf hbot_in
  let bot := replicateLayerACC0 (m ^ k) [] C_blk botInp
  have hbot_out : bot.2.length = r * m ^ k := by
    rw [hbot.2.2.2.1, hC_out, Nat.mul_comm]
  have hbot_dep : ∀ d ∈ acc0Depths bot.1, d ≤ C_blk.depth := by
    intro d hd; have := hbot.2.2.2.2.1 d hd; omega
  have hred := reduceLayersACC0_spec totalVars r m hm C_blk hC_wf hC_vc hC_out
    k C_blk.depth bot.1 bot.2 hbot.1 hbot_out hbot.2.1 hbot_dep
  let fin := reduceLayersACC0 r m C_blk k bot.1 bot.2
  refine ⟨⟨hred.1, hred.2.1⟩, rfl, hred.2.2.2.1, ?_, ?_, fun x => ?_⟩
  · change (acc0Depths fin.1).foldl max 0 ≤ (k + 1) * C_blk.depth
    apply foldl_max_le_of_mem _ id 0 _ (Nat.zero_le _)
    intro d hd
    dsimp only [id]
    have := hred.2.2.2.2.1 d hd
    rw [Nat.succ_mul]; omega
  · have h1 : fin.1.length ≤ bot.1.length + k * m ^ k * (C_blk.varCount + C_blk.gates.length) :=
      hred.2.2.1
    have h2 : bot.1.length = m ^ k * (C_blk.varCount + C_blk.gates.length) := by
      simpa using hbot.2.2.1
    dsimp only [M, composeBlockTreeACC0, ACC0MultiCircuit.size]
    change fin.1.length ≤ (k + 1) * m ^ k * (C_blk.varCount + C_blk.gates.length)
    rw [h2] at h1
    rw [Nat.succ_mul, Nat.add_mul]
    omega
  · change fin.2.map (lookup (acc0EvalGates modM x fin.1 [])) = _
    rw [hred.2.2.2.2.2 x]
    dsimp only [evalReduceLayers]
    congr 1
    rw [(hbot.2.2.2.2.2 x).2]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < m ^ k := List.mem_range.mp hi
    congr 1
    rw [hC_vc]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < r * m
    · dsimp only [evalWireSrcWord, acc0EvalGates]
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, List.getElem?_map,
        List.getElem?_range hj, Option.map_some]
      congr 1
      have hp : i * (r * m) + j < r * m ^ (k + 1) := by
        rw [Nat.pow_succ]
        have h1 : (i + 1) * (r * m) ≤ m ^ k * (r * m) := Nat.mul_le_mul_right _ hi'
        have h2 : m ^ k * (r * m) = r * (m ^ k * m) := by ac_rfl
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact (lookup_evalWireSrcWord x [] (r * m ^ (k + 1)) baseInp hp).symm
    · dsimp only [evalWireSrcWord]
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem encodePerm5List_splitBlocks :
    ∀ (m cnt : Nat) (ps : List Perm5), ps.length = cnt * m →
      splitBlocks (7 * m) cnt (encodePerm5List ps) = (splitBlocks m cnt ps).map encodePerm5List
  | _, 0, _, _ => rfl
  | m, cnt + 1, ps, hlen => by
      have hlen_add : ps.length = m + cnt * m := by rw [hlen, Nat.succ_mul, Nat.add_comm]
      have htake_len : (ps.take m).length = m := by rw [List.length_take]; omega
      have hdrop_len : (ps.drop m).length = cnt * m := by rw [List.length_drop]; omega
      have henc_split : encodePerm5List ps =
          encodePerm5List (ps.take m) ++ encodePerm5List (ps.drop m) := by
        conv_lhs => rw [← List.take_append_drop m ps]
        exact encodePerm5List_append _ _
      have henc_take_len : (encodePerm5List (ps.take m)).length = 7 * m := by
        rw [encodePerm5List_length, htake_len]
      dsimp only [splitBlocks]
      rw [List.map_cons, henc_split,
        List.take_append_of_le_length (Nat.le_of_eq henc_take_len.symm),
        List.take_of_length_le (Nat.le_of_eq henc_take_len),
        List.drop_append_of_le_length (Nat.le_of_eq henc_take_len.symm),
        List.drop_eq_nil_of_le (Nat.le_of_eq henc_take_len), List.nil_append,
        encodePerm5List_splitBlocks m cnt (ps.drop m) hdrop_len]

/-- Bottom-up `k`-layer reduction on `encodePerm5List ps` (`ps.length = m ^ k`) evaluates to
`encodePerm5 (wordProblemS5 ps)` for every `k : Nat`. -/
theorem evalReduceLayers_encodePerm5List (m : Nat) (f : Word → Word)
    (hf : ∀ u : Word, u.length = 7 * m →
      f u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u))) :
    ∀ (k : Nat) (ps : List Perm5), ps.length = m ^ k →
      evalReduceLayers 7 m f k (encodePerm5List ps) = encodePerm5 (wordProblemS5 ps)
  | 0, ps, hlen => by
      cases ps with
      | nil => simp at hlen
      | cons p rest =>
          have hz : rest = [] := by simpa [List.length_cons] using hlen
          rw [hz]
          simp [evalReduceLayers, encodePerm5List]
  | k + 1, ps, hlen => by
      dsimp only [evalReduceLayers]
      have hlen' : ps.length = m ^ k * m := by rw [hlen, Nat.pow_succ]
      have hwlen : (encodePerm5List ps).length = m ^ k * (7 * m) := by
        rw [encodePerm5List_length, hlen']; ac_rfl
      have hcomp : ((List.range (m ^ k)).map fun i =>
          f ((List.range (7 * m)).map fun j => lookup (encodePerm5List ps) (i * (7 * m) + j))) =
          ((List.range (m ^ k)).map fun i =>
            (List.range (7 * m)).map fun j => lookup (encodePerm5List ps) (i * (7 * m) + j)).map f := by
        rw [List.map_map]; rfl
      rw [hcomp, ← splitBlocks_eq_range_map (7 * m) (m ^ k) (encodePerm5List ps) hwlen,
        encodePerm5List_splitBlocks m (m ^ k) ps hlen', List.map_map]
      have hmap_eq : (splitBlocks m (m ^ k) ps).map (f ∘ encodePerm5List) =
          (splitBlocks m (m ^ k) ps).map (fun blk => encodePerm5 (wordProblemS5 blk)) := by
        apply List.map_congr_left
        intro blk hblk
        dsimp only [Function.comp_apply]
        have hblen := splitBlocks_mem_length m (m ^ k) ps hlen' blk hblk
        rw [hf (encodePerm5List blk) (by rw [encodePerm5List_length, hblen]),
          decodePerm5Blocks_encodePerm5List]
      rw [hmap_eq]
      have hflat : ∀ blks : List (List Perm5),
          (blks.map fun blk => encodePerm5 (wordProblemS5 blk)).flatten =
            encodePerm5List (blks.map wordProblemS5) := by
        intro blks; induction blks with
        | nil => rfl
        | cons b bs ih =>
            simp only [List.map_cons, List.flatten_cons, encodePerm5List, List.flatMap_cons, ih]
      rw [hflat, evalReduceLayers_encodePerm5List m f hf k
        ((splitBlocks m (m ^ k) ps).map wordProblemS5)
        (by rw [List.length_map, splitBlocks_length]),
        ← wordProblemS5_block_compose m (m ^ k) ps hlen']

/-- **Bit-Level Equivalence of `(k + 1)`-Layer Bottom-Up Reduction and `S_5` Block Trees
(`evalReduceLayers_s5_spec`):**
On every `7 * m ^ (k + 1)`-bit word `v`, `evalReduceLayers 7 m f (k + 1) v` equals both
`encodePerm5 (wordProblemS5 (decodePerm5Blocks v))` and `evalS5BitsBlockTree m f (k + 1) v`. -/
theorem evalReduceLayers_s5_spec (m : Nat) (f : Word → Word)
    (hf : ∀ u : Word, u.length = 7 * m →
      f u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u)))
    (k : Nat) (v : Word) (hv : v.length = 7 * m ^ (k + 1)) :
    evalReduceLayers 7 m f (k + 1) v = encodePerm5 (wordProblemS5 (decodePerm5Blocks v)) ∧
    evalReduceLayers 7 m f (k + 1) v = evalS5BitsBlockTree m f (k + 1) v := by
  have htree := wordProblemS5_bits_k_level_compose m f hf (k + 1) v hv
  suffices hred : evalReduceLayers 7 m f (k + 1) v =
      encodePerm5 (wordProblemS5 (decodePerm5Blocks v)) from ⟨hred, hred.trans htree.symm⟩
  dsimp only [evalReduceLayers]
  have hv' : v.length = m ^ k * (7 * m) := by rw [hv, Nat.pow_succ]; ac_rfl
  have hcomp : ((List.range (m ^ k)).map fun i =>
      f ((List.range (7 * m)).map fun j => lookup v (i * (7 * m) + j))) =
      ((List.range (m ^ k)).map fun i =>
        (List.range (7 * m)).map fun j => lookup v (i * (7 * m) + j)).map f := by
    rw [List.map_map]; rfl
  rw [hcomp, ← splitBlocks_eq_range_map (7 * m) (m ^ k) v hv']
  have hmap : (splitBlocks (7 * m) (m ^ k) v).map f =
      (splitBlocks (7 * m) (m ^ k) v).map
        (fun blk => encodePerm5 (wordProblemS5 (decodePerm5Blocks blk))) :=
    List.map_congr_left fun blk hblk =>
      hf blk (splitBlocks_mem_length (7 * m) (m ^ k) v hv' blk hblk)
  rw [hmap]
  have hflat : ∀ blks : List Word,
      (blks.map fun blk => encodePerm5 (wordProblemS5 (decodePerm5Blocks blk))).flatten =
        encodePerm5List (blks.map fun blk => wordProblemS5 (decodePerm5Blocks blk)) := by
    intro blks; induction blks with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.map_cons, List.flatten_cons, encodePerm5List, List.flatMap_cons, ih]
  rw [hflat, evalReduceLayers_encodePerm5List m f hf k _
    (by rw [List.length_map, splitBlocks_length])]
  congr 1
  have hdec_split : (splitBlocks (7 * m) (m ^ k) v).map decodePerm5Blocks =
      splitBlocks m (m ^ k) (decodePerm5Blocks v) := by
    -- Reuse `decodePerm5Blocks_append` inductively over `cnt = m ^ k`:
    have hgen : ∀ (cnt : Nat) (w : Word), w.length = cnt * (7 * m) →
        (splitBlocks (7 * m) cnt w).map decodePerm5Blocks =
          splitBlocks m cnt (decodePerm5Blocks w) := by
      intro cnt; induction cnt with
      | zero => intro _ _; rfl
      | succ cnt ih =>
          intro w hw
          have hw_add : w.length = 7 * m + cnt * (7 * m) := by rw [hw, Nat.succ_mul, Nat.add_comm]
          have ht : (w.take (7 * m)).length = 7 * m := by rw [List.length_take]; omega
          have hd : (w.drop (7 * m)).length = cnt * (7 * m) := by rw [List.length_drop]; omega
          have hsp : decodePerm5Blocks w =
              decodePerm5Blocks (w.take (7 * m)) ++ decodePerm5Blocks (w.drop (7 * m)) := by
            conv_lhs => rw [← List.take_append_drop (7 * m) w]
            exact decodePerm5Blocks_append _ _ (by rw [ht]; omega)
          have hdt : (decodePerm5Blocks (w.take (7 * m))).length = m := by
            dsimp only [decodePerm5Blocks]
            rw [decodePerm5BlocksAux_length, ht, Nat.mul_div_right _ (by decide : 0 < 7)]
          dsimp only [splitBlocks]
          rw [List.map_cons, hsp,
            List.take_append_of_le_length (Nat.le_of_eq hdt.symm),
            List.take_of_length_le (Nat.le_of_eq hdt),
            List.drop_append_of_le_length (Nat.le_of_eq hdt.symm),
            List.drop_eq_nil_of_le (Nat.le_of_eq hdt), List.nil_append,
            ih _ hd]
    exact hgen (m ^ k) v hv'
  have hmap2 : ((splitBlocks (7 * m) (m ^ k) v).map
      fun blk => wordProblemS5 (decodePerm5Blocks blk)) =
      ((splitBlocks (7 * m) (m ^ k) v).map decodePerm5Blocks).map wordProblemS5 := by
    rw [List.map_map]; rfl
  have hdeclen : (decodePerm5Blocks v).length = m ^ k * m := by
    dsimp only [decodePerm5Blocks]
    rw [decodePerm5BlocksAux_length, hv, Nat.mul_div_right _ (by decide : 0 < 7), Nat.pow_succ]
  rw [hmap2, hdec_split, ← wordProblemS5_block_compose m (m ^ k) (decodePerm5Blocks v) hdeclen]

end PNP.AllenderKouckyTC0Amplification
