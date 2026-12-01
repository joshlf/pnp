/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AllenderKouckyTC0Amplification

/-!
# Quantifier Sharpness (`∀ d ∃ ε(d)` vs. `∃ ε ∀ d`), Fixed-Point Blocking, & `ACC⁰[m] ⊆ TC⁰`

This module provides the foundational quantifier-separation profiles, wire-canonicalization
combinators, and unconditional `ACC⁰[m] → TC⁰` threshold compilation atop
`PNP.AllenderKouckyTC0Amplification`, following Eric Allender & Michal Koucký
(*CCC 2008*, pp. 25–30; *J. ACM* 57(3):Article 14, 2010) and Russell Impagliazzo, Ramamohan Paturi,
& Michael E. Saks (*SICOMP* 26(3):693–707, 1997):

1. **Quantifier Sharpness (`∀ d ∃ ε(d)` vs. `∃ ε ∀ d`) & Depth Blow-Up Fixed-Point Blocking (`Section 1`):**
   - Formalizes `DepthDependentSuperlinearLB` (`∀ d ≥ 1, ∃ t ≥ 1`) vs. `DepthIndependentSuperlinearLB`
     (`∃ t ≥ 1, ∀ d ≥ 1`) over growth profiles, together with their circuit counterparts
     `DepthDependentTC0LB`, `DepthIndependentTC0LB`, and `DepthIndependentTC0WiresLB`.
   - Constructs explicit decaying-exponent profiles `ipsLinearDecayProfile` (`n^{1 + 1/d}`) and
     `ipsExpDecayProfile` (`n^{1 + 2^{-d}}`), proving `depth_dependent_eps_vs_depth_independent_eps_gap`
     and `allender_koucky_depth_blowup_blocked_by_decaying_eps`: under the Allender–Koucký depth
     blow-up `d ↦ k * d` (`k ≥ c * t`), `n^{1 + 1/(kd)} ≤ n^{1 + 1/t}` holds for every `n`, so
     depth-dependent super-linear lower bounds remain consistent with polynomial-size `TC⁰` circuits
     and induce zero contradiction.
2. **Canonicalizing Duplicate `ACC⁰[m]` Fan-In Wires & Unconditional `InACC0 m ⊆ InTC0Wires ⊆ InTC0` (`Section 2`):**
   - Deduplicates Boolean gate fan-in lists (`canonBoolSrcs`) and reduces modular gate fan-in
     multiplicities modulo `m` (`canonModSrcs`), bounding fan-in by `m * G` without any external
     fan-in hypothesis.
   - Compiles `MOD_m` (`m ≥ 2`) in threshold depth `2` with `±1` weights (`maxAbsWeight ≤ 1`) via
     mutually exclusive quotient-avoidance pairs (`emitModToTC0`, `compileACC0ToTC0`), proving
     unconditional inclusions `inACC0_implies_inTC0Wires` and `inACC0_implies_inTC0` for every
     modulus `m : Nat`.

## Attribution & Prior Art

Builds on Allender–Koucký (*CCC 2008* / *JACM* 2010) and Impagliazzo–Paturi–Saks (*SICOMP* 1997)
atop `PNP.AllenderKouckyTC0Amplification`, `PNP.ThresholdAndNaturalProofsFrontier`,
`PNP.Depth3TC0AndPRFFrontier`, and `PNP.WilliamsACC0Bridge`. Related Lean 4 prior art on `TC⁰`
circuits and monoid branching programs appears in `cslib-community/cslib-frontier`
(`Computability/Circuit/Boolean/TC0/*`, `Computability/BranchingProgram/MonoidProgram.lean`).

Standard open questions (`TC⁰ ≠ NC¹`, `ACC⁰[6] ≠ NC¹`) remain open; no unresolved separation is
claimed or assumed. All proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.TC0SizeHierarchyAndBarrierBridge

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons TC0GateOp TC0Circuit
  ltfWireSum tc0EvalGates tc0GateDepth tc0Depths InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0GateFanIn tc0WireCount gates_length_le_wireCount)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.AllenderKouckySelfReducibility
open PNP.AllenderKouckyTC0Amplification

/-! ## Section 1: Quantifier Sharpness (`∀ d ∃ ε(d)` vs. `∃ ε ∀ d`) & Fixed-Point Blocking -/

/-- Depth-dependent super-linear lower-bound profile (`∀ d ≥ 1, ∃ t ≥ 1`):
for every constant depth `d ≥ 1`, there exists an integer root index `t ≥ 1` (`ε(d) = 1 / t > 0`)
such that `f d n` exceeds `B * (n + 2) * natCeilRoot t (n + 2)` infinitely often (for every `B`). -/
def DepthDependentSuperlinearLB (f : Nat → Nat → Nat) : Prop :=
  ∀ d : Nat, 1 ≤ d →
    ∃ t : Nat, 1 ≤ t ∧ ∀ B : Nat, ∃ n : Nat, B * (n + 2) * natCeilRoot t (n + 2) < f d n

/-- Depth-independent super-linear lower-bound profile (`∃ t ≥ 1, ∀ d ≥ 1`):
there exists ONE fixed integer root index `t ≥ 1` (`ε = 1 / t > 0`, independent of depth `d`)
such that for every constant depth `d ≥ 1` and constant `B`, `f d n` exceeds
`B * (n + 2) * natCeilRoot t (n + 2)`. -/
def DepthIndependentSuperlinearLB (f : Nat → Nat → Nat) : Prop :=
  ∃ t : Nat, 1 ≤ t ∧
    ∀ d : Nat, 1 ≤ d → ∀ B : Nat, ∃ n : Nat, B * (n + 2) * natCeilRoot t (n + 2) < f d n

/-- Explicit inverse-linear decaying-exponent size profile `(n + 2) * ⌈(n + 2)^{1 / max d 1}⌉`
(`= Θ(n^{1 + 1/d})`), whose super-linear exponent `1 / d` vanishes as depth `d` grows. -/
def ipsLinearDecayProfile (d n : Nat) : Nat :=
  (n + 2) * natCeilRoot (max d 1) (n + 2)

/-- Explicit exponentially decaying-exponent size profile `(n + 2) * ⌈(n + 2)^{1 / 2^d}⌉`
(`= Θ(n^{1 + 2^{-d}})`), modeling the Impagliazzo–Paturi–Saks (*SICOMP* 1997) `n^{1 + c^{-d}}`
threshold-wire lower-bound regime for `PARITY` at constant depth `d`. -/
def ipsExpDecayProfile (d n : Nat) : Nat :=
  (n + 2) * natCeilRoot (2 ^ d) (n + 2)

/-- Language-level depth-dependent super-linear `TC⁰` gate lower bound (`∀ d ≥ 1, ∃ t ≥ 1`):
at every constant depth `d ≥ 1`, there exists `t ≥ 1` such that no polynomial-weight depth-`d`
`TC0Circuit` family of size `≤ B * (n + 2) * natCeilRoot t (n + 2)` decides `L`. -/
def DepthDependentTC0LB (L : Word → Bool) : Prop :=
  ∀ d : Nat, 1 ≤ d →
    ∃ t : Nat, 1 ≤ t ∧
      ∀ (B wExp : Nat) (C : Nat → TC0Circuit),
        (∀ n, (C n).WellFormed) →
        (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) →
        (∀ n, (C n).maxAbsWeight ≤ B * (n + 2) ^ wExp) →
        (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x) →
        ∃ n : Nat, B * (n + 2) * natCeilRoot t (n + 2) < (C n).gates.length

/-- Language-level depth-independent super-linear `TC⁰` gate lower bound (`∃ t ≥ 1, ∀ d ≥ 1`):
there exists a single `t ≥ 1` (`ε = 1 / t > 0`) that defeats `O(n · n^{1/t})`-size polynomial-weight
`TC0Circuit` families at every constant depth `d ≥ 1`. -/
def DepthIndependentTC0LB (L : Word → Bool) : Prop :=
  ∃ t : Nat, 1 ≤ t ∧
    ∀ d : Nat, 1 ≤ d →
      ∀ (B wExp : Nat) (C : Nat → TC0Circuit),
        (∀ n, (C n).WellFormed) →
        (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) →
        (∀ n, (C n).maxAbsWeight ≤ B * (n + 2) ^ wExp) →
        (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x) →
        ∃ n : Nat, B * (n + 2) * natCeilRoot t (n + 2) < (C n).gates.length

/-- Wire-count counterpart of `DepthIndependentTC0LB`: `∃ t ≥ 1, ∀ d ≥ 1`, every depth-`d`
`TC0Circuit` family for `L` exceeds `B * (n + 2) * natCeilRoot t (n + 2)` wires. -/
def DepthIndependentTC0WiresLB (L : Word → Bool) : Prop :=
  ∃ t : Nat, 1 ≤ t ∧
    ∀ d : Nat, 1 ≤ d →
      ∀ (B wExp : Nat) (C : Nat → TC0Circuit),
        (∀ n, (C n).WellFormed) →
        (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) →
        (∀ n, (C n).maxAbsWeight ≤ B * (n + 2) ^ wExp) →
        (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x) →
        ∃ n : Nat, B * (n + 2) * natCeilRoot t (n + 2) < tc0WireCount (C n)

/-- Exact logical equivalence: `DepthIndependentTC0LB L ↔ ∃ t ≥ 1, ¬ InNearLinearTC0 t L`. -/
theorem depthIndependentTC0LB_iff_exists_not_nearLinear (L : Word → Bool) :
    DepthIndependentTC0LB L ↔ ∃ t : Nat, 1 ≤ t ∧ ¬ InNearLinearTC0 t L := by
  constructor
  · rintro ⟨t, ht, hlb⟩
    refine ⟨t, ht, ?_⟩
    rintro ⟨d, B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩
    have hd1 : 1 ≤ max d 1 := Nat.le_max_right d 1
    obtain ⟨n, hgt⟩ := hlb (max d 1) hd1 B wExp C hwf hvc
      (fun n => Nat.le_trans (hdep n) (Nat.le_max_left d 1)) hwt hev
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hsz n))
  · rintro ⟨t, ht, hnot⟩
    refine ⟨t, ht, fun d _hd B wExp C hwf hvc hdep hwt hev => ?_⟩
    by_contra hall
    push Not at hall
    exact hnot ⟨d, B, wExp, C, hwf, hvc, hdep, hall, hwt, hev⟩

/-- Exact logical equivalence for wires:
`DepthIndependentTC0WiresLB L ↔ ∃ t ≥ 1, ¬ InNearLinearTC0Wires t L`. -/
theorem depthIndependentTC0WiresLB_iff_exists_not_nearLinear (L : Word → Bool) :
    DepthIndependentTC0WiresLB L ↔ ∃ t : Nat, 1 ≤ t ∧ ¬ InNearLinearTC0Wires t L := by
  constructor
  · rintro ⟨t, ht, hlb⟩
    refine ⟨t, ht, ?_⟩
    rintro ⟨d, B, wExp, C, hwf, hvc, hdep, hwc, hwt, hev⟩
    obtain ⟨n, hgt⟩ := hlb (max d 1) (Nat.le_max_right d 1) B wExp C hwf hvc
      (fun n => Nat.le_trans (hdep n) (Nat.le_max_left d 1)) hwt hev
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (hwc n))
  · rintro ⟨t, ht, hnot⟩
    refine ⟨t, ht, fun d _hd B wExp C hwf hvc hdep hwt hev => ?_⟩
    by_contra hall
    push Not at hall
    exact hnot ⟨d, B, wExp, C, hwf, hvc, hdep, hall, hwt, hev⟩

/-- Every depth-independent `TC⁰` lower bound implies a depth-dependent `TC⁰` lower bound. -/
theorem depthIndependentTC0LB_implies_depthDependentTC0LB {L : Word → Bool}
    (h : DepthIndependentTC0LB L) : DepthDependentTC0LB L := by
  rcases h with ⟨t, ht, hlb⟩
  exact fun d hd => ⟨t, ht, hlb d hd⟩

private theorem self_le_two_pow : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => Nat.zero_le 1
  | k + 1 => by
      have ih := self_le_two_pow k
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem two_le_pow_of_ge_two {R e : Nat} (hR : 2 ≤ R) (he : 1 ≤ e) : 2 ≤ R ^ e := by
  calc 2 ≤ R ^ 1 := by rw [Nat.pow_one]; exact hR
    _ ≤ R ^ e := Nat.pow_le_pow_right (by omega) he

/-- **Quantifier Sharpness Theorem (`depth_dependent_eps_vs_depth_independent_eps_gap`):**
Separates the two quantifier orders `∃ ε > 0, ∀ d` and `∀ d, ∃ ε(d) > 0`:
1. `DepthIndependentSuperlinearLB f → DepthDependentSuperlinearLB f` for every profile `f`;
2. `ipsLinearDecayProfile` (`n^{1 + 1/d}`) satisfies `DepthDependentSuperlinearLB` yet refutes
   `DepthIndependentSuperlinearLB`;
3. `ipsExpDecayProfile` (`n^{1 + 2^{-d}}`, the Impagliazzo–Paturi–Saks *SICOMP* 1997 regime)
   likewise satisfies `DepthDependentSuperlinearLB` yet refutes `DepthIndependentSuperlinearLB`. -/
theorem depth_dependent_eps_vs_depth_independent_eps_gap :
    (∀ f : Nat → Nat → Nat,
      DepthIndependentSuperlinearLB f → DepthDependentSuperlinearLB f) ∧
    (DepthDependentSuperlinearLB ipsLinearDecayProfile ∧
      ¬ DepthIndependentSuperlinearLB ipsLinearDecayProfile) ∧
    (DepthDependentSuperlinearLB ipsExpDecayProfile ∧
      ¬ DepthIndependentSuperlinearLB ipsExpDecayProfile) := by
  refine ⟨fun _ ⟨t, ht, hf⟩ d hd => ⟨t, ht, hf d hd⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `DepthDependentSuperlinearLB ipsLinearDecayProfile`: at depth `d ≥ 1`, take `t = 2 * d`
    intro d hd
    refine ⟨2 * d, by omega, fun B => ?_⟩
    let R := B + 2
    have hR2 : 2 ≤ R := by dsimp only [R]; omega
    have h2d : 1 ≤ 2 * d := by omega
    have hge2 : 2 ≤ R ^ (2 * d) := two_le_pow_of_ge_two hR2 h2d
    let n := R ^ (2 * d) - 2
    have hn2 : n + 2 = R ^ (2 * d) := Nat.sub_add_cancel hge2
    refine ⟨n, ?_⟩
    dsimp only [ipsLinearDecayProfile]
    rw [Nat.max_eq_left hd, hn2, natCeilRoot_pow_exact h2d R]
    have hsq : R ^ (2 * d) = (R ^ 2) ^ d := by rw [← Nat.pow_mul]
    rw [hsq, natCeilRoot_pow_exact hd (R ^ 2)]
    have hlt_R : B * R < R ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_lt_mul_of_pos_right (by dsimp only [R]; omega) (by omega)
    have hpos : 0 < (R ^ 2) ^ d := Nat.pow_pos (by omega)
    calc B * (R ^ 2) ^ d * R
        = (R ^ 2) ^ d * (B * R) := by ac_rfl
      _ < (R ^ 2) ^ d * R ^ 2 := Nat.mul_lt_mul_of_pos_left hlt_R hpos
  · -- `¬ DepthIndependentSuperlinearLB ipsLinearDecayProfile`: test `d = t`, `B = 1`
    rintro ⟨t, ht, hlb⟩
    obtain ⟨n, hgt⟩ := hlb t ht 1
    dsimp only [ipsLinearDecayProfile] at hgt
    rw [Nat.max_eq_left ht, Nat.one_mul] at hgt
    exact Nat.lt_irrefl _ hgt
  · -- `DepthDependentSuperlinearLB ipsExpDecayProfile`: at depth `d ≥ 1`, take `t = 2 * 2 ^ d`
    intro d _hd
    have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have ht_pos : 1 ≤ 2 * 2 ^ d := by omega
    refine ⟨2 * 2 ^ d, ht_pos, fun B => ?_⟩
    let R := B + 2
    have hR2 : 2 ≤ R := by dsimp only [R]; omega
    have hge2 : 2 ≤ R ^ (2 * 2 ^ d) := two_le_pow_of_ge_two hR2 ht_pos
    let n := R ^ (2 * 2 ^ d) - 2
    have hn2 : n + 2 = R ^ (2 * 2 ^ d) := Nat.sub_add_cancel hge2
    refine ⟨n, ?_⟩
    dsimp only [ipsExpDecayProfile]
    rw [hn2, natCeilRoot_pow_exact ht_pos R]
    have hsq : R ^ (2 * 2 ^ d) = (R ^ 2) ^ (2 ^ d) := by rw [← Nat.pow_mul]
    rw [hsq, natCeilRoot_pow_exact h2d_pos (R ^ 2)]
    have hlt_R : B * R < R ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_lt_mul_of_pos_right (by dsimp only [R]; omega) (by omega)
    have hpos : 0 < (R ^ 2) ^ (2 ^ d) := Nat.pow_pos (by omega)
    calc B * (R ^ 2) ^ (2 ^ d) * R
        = (R ^ 2) ^ (2 ^ d) * (B * R) := by ac_rfl
      _ < (R ^ 2) ^ (2 ^ d) * R ^ 2 := Nat.mul_lt_mul_of_pos_left hlt_R hpos
  · -- `¬ DepthIndependentSuperlinearLB ipsExpDecayProfile`: test `d = t`, `B = 1`
    rintro ⟨t, ht, hlb⟩
    obtain ⟨n, hgt⟩ := hlb t ht 1
    dsimp only [ipsExpDecayProfile] at hgt
    rw [Nat.one_mul] at hgt
    have hle : natCeilRoot (2 ^ t) (n + 2) ≤ natCeilRoot t (n + 2) :=
      natCeilRoot_anti_exp ht (self_le_two_pow t) (by omega)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hgt (Nat.mul_le_mul_left (n + 2) hle))

/-- **Fixed-Point Blocking of Allender–Koucký Depth Blow-Up (`allender_koucky_depth_blowup_blocked_by_decaying_eps`):**
Explains constructively why Allender–Koucký's `d ↦ k * d` self-reducibility amplification (`k ≥ c * t`)
yields a contradiction against `∃ ε ∀ d` (`DepthIndependentSuperlinearLB`), yet hits **zero**
contradiction against `∀ d ∃ ε(d)` (`DepthDependentSuperlinearLB`):
both `ipsLinearDecayProfile` (`n^{1 + 1/d}`) and `ipsExpDecayProfile` (`n^{1 + 2^{-d}}`) are
simultaneously polynomially bounded (`≤ (n + 2) ^ 2`), super-linear at every fixed depth `d ≥ 1`,
AND upper-bounded at the amplified depth `d' = k * d` by the target near-linear size
`(n + 2) * natCeilRoot t (n + 2)` (`n^{1 + 1/(kd)} ≤ n^{1 + 1/t}`) for ALL `n`! -/
theorem allender_koucky_depth_blowup_blocked_by_decaying_eps :
    (∀ d n : Nat,
      ipsLinearDecayProfile d n ≤ (n + 2) ^ 2 ∧
      ipsExpDecayProfile d n ≤ (n + 2) ^ 2) ∧
    DepthDependentSuperlinearLB ipsLinearDecayProfile ∧
    DepthDependentSuperlinearLB ipsExpDecayProfile ∧
    (∀ (c d t k : Nat), 1 ≤ c → 1 ≤ d → 1 ≤ t → c * t ≤ k → ∀ n : Nat,
      ipsLinearDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2) ∧
      ipsExpDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2)) := by
  refine ⟨fun d n => ⟨?_, ?_⟩,
    depth_dependent_eps_vs_depth_independent_eps_gap.2.1.1,
    depth_dependent_eps_vs_depth_independent_eps_gap.2.2.1,
    fun c d t k hc hd ht hct n => ⟨?_, ?_⟩⟩
  · dsimp only [ipsLinearDecayProfile]
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left (n + 2) (natCeilRoot_le_self (Nat.le_max_right d 1) (n + 2))
  · dsimp only [ipsExpDecayProfile]
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left (n + 2) (natCeilRoot_le_self Nat.one_le_two_pow (n + 2))
  · have ht_le_ct : t ≤ c * t := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right t hc
    have ht_le_kd : t ≤ k * d :=
      Nat.le_trans ht_le_ct (Nat.le_trans hct (Nat.le_mul_of_pos_right k hd))
    have hkd1 : 1 ≤ k * d := Nat.le_trans ht ht_le_kd
    dsimp only [ipsLinearDecayProfile]
    rw [Nat.max_eq_left hkd1]
    exact Nat.mul_le_mul_left (n + 2) (natCeilRoot_anti_exp ht ht_le_kd (by omega))
  · have ht_le_ct : t ≤ c * t := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right t hc
    have ht_le_2kd : t ≤ 2 ^ (k * d) :=
      Nat.le_trans ht_le_ct
        (Nat.le_trans hct
          (Nat.le_trans (Nat.le_mul_of_pos_right k hd) (self_le_two_pow (k * d))))
    dsimp only [ipsExpDecayProfile]
    exact Nat.mul_le_mul_left (n + 2) (natCeilRoot_anti_exp ht ht_le_2kd (by omega))

/-! ## Section 2: Wire Canonicalization & Unconditional Containment `InACC0 m ⊆ InTC0Wires ⊆ InTC0` -/

/-! ### 2.1: Canonicalizing Duplicate `ACC⁰[m]` Fan-In Wires (`canonBoolSrcs`, `canonModSrcs`) -/

/-- Deduplicates a bounded wire list `srcs` (`∀ s ∈ srcs, s < bound`) into a sorted sub-list of
`List.range bound` of length `≤ bound`, preserving `.all` and `.any`. -/
def canonBoolSrcs (bound : Nat) (srcs : List Nat) : List Nat :=
  (List.range bound).filter fun w => decide (w ∈ srcs)

/-- Membership in `canonBoolSrcs bound srcs` matches `srcs` whenever all wires lie below `bound`. -/
theorem canonBoolSrcs_mem {bound : Nat} {srcs : List Nat}
    (hb : ∀ s ∈ srcs, s < bound) (w : Nat) :
    w ∈ canonBoolSrcs bound srcs ↔ w ∈ srcs := by
  simp only [canonBoolSrcs, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hb w h, h⟩⟩

/-- Canonicalized Boolean wire lists have length at most `bound`. -/
theorem canonBoolSrcs_length_le (bound : Nat) (srcs : List Nat) :
    (canonBoolSrcs bound srcs).length ≤ bound := by
  calc (canonBoolSrcs bound srcs).length
      ≤ (List.range bound).length := List.length_filter_le _ _
    _ = bound := List.length_range

/-- `canonBoolSrcs` preserves `.all p` for bounded wire lists. -/
theorem canonBoolSrcs_all {bound : Nat} {srcs : List Nat}
    (hb : ∀ s ∈ srcs, s < bound) (p : Nat → Bool) :
    (canonBoolSrcs bound srcs).all p = srcs.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, canonBoolSrcs_mem hb]

/-- `canonBoolSrcs` preserves `.any p` for bounded wire lists. -/
theorem canonBoolSrcs_any {bound : Nat} {srcs : List Nat}
    (hb : ∀ s ∈ srcs, s < bound) (p : Nat → Bool) :
    (canonBoolSrcs bound srcs).any p = srcs.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, canonBoolSrcs_mem hb]

/-- Canonicalizes a modular gate's input wire list `srcs` (`∀ s ∈ srcs, s < bound`) modulo `m ≥ 1`
by keeping at most `srcs.count w % m` copies of each wire `w < bound`, bounding total fan-in by
`m * bound` while preserving `(srcs.filter p).length % m` identically. -/
def canonModSrcs (m bound : Nat) (srcs : List Nat) : List Nat :=
  (List.range bound).flatMap fun w => List.replicate (srcs.count w % m) w

/-- Every wire in `canonModSrcs m bound srcs` lies below `bound` and belongs to `srcs`. -/
theorem canonModSrcs_subset {m bound : Nat} {srcs : List Nat} {u : Nat}
    (hu : u ∈ canonModSrcs m bound srcs) : u < bound ∧ u ∈ srcs := by
  dsimp only [canonModSrcs] at hu
  rw [List.mem_flatMap] at hu
  obtain ⟨w, hw_rng, hw_rep⟩ := hu
  have hw_lt : w < bound := List.mem_range.mp hw_rng
  have hpos : srcs.count w % m ≠ 0 := fun hz => by
    rw [hz] at hw_rep; simp at hw_rep
  have hc_pos : 0 < srcs.count w := by
    by_contra h0
    have hz : srcs.count w = 0 := by omega
    rw [hz, Nat.zero_mod] at hpos
    exact hpos rfl
  have heq : u = w := List.eq_of_mem_replicate hw_rep
  subst heq
  exact ⟨hw_lt, List.count_pos_iff.mp hc_pos⟩

/-- Canonicalized modular wire lists modulo `m ≥ 1` have length at most `m * bound`. -/
theorem canonModSrcs_length_le {m bound : Nat} (hm : 1 ≤ m) (srcs : List Nat) :
    (canonModSrcs m bound srcs).length ≤ m * bound := by
  suffices h : ∀ k : Nat,
      ((List.range k).flatMap fun w => List.replicate (srcs.count w % m) w).length ≤ m * k from
    h bound
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, List.length_replicate, Nat.mul_succ]
      have hmod : srcs.count k % m < m := Nat.mod_lt _ hm
      omega

/-- Elementwise congruence of `List.all` restricted to list members. -/
theorem list_all_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hf x hx => (h x hx) ▸ hf x hx, fun hg x hx => (h x hx).symm ▸ hg x hx⟩

/-- Elementwise congruence of `List.any` restricted to list members. -/
theorem list_any_congr_mem {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hf⟩ => ⟨x, hx, (h x hx) ▸ hf⟩, fun ⟨x, hx, hg⟩ => ⟨x, hx, (h x hx).symm ▸ hg⟩⟩

private theorem filter_length_eq_sum_count (p : Nat → Bool) :
    ∀ (k : Nat) (xs : List Nat), (∀ s ∈ xs, s < k) →
      (xs.filter p).length =
        ((List.range k).map fun w => if p w then xs.count w else 0).sum
  | 0, xs, hxs => by
      cases xs with
      | nil => simp
      | cons a _ => exact absurd (hxs a List.mem_cons_self) (Nat.not_lt_zero _)
  | k + 1, xs, hxs => by
      let xsLo := xs.filter (fun s => decide (s < k))
      let xsHi := xs.filter (fun s => decide (s = k))
      have hpart : ∀ w, xs.count w = xsLo.count w + xsHi.count w := by
        intro w
        induction xs with
        | nil => rfl
        | cons a rest ihr =>
            dsimp only [xsLo, xsHi]
            have ha_lt := hxs a List.mem_cons_self
            have hrest : ∀ s ∈ rest, s < k + 1 := fun s hs => hxs s (List.mem_cons_of_mem _ hs)
            have ihr' := ihr hrest
            by_cases hak : a < k
            · have hne : ¬ (a = k) := by omega
              simp only [List.filter_cons, decide_eq_true hak, decide_eq_false hne,
                Bool.false_eq_true, ↓reduceIte, List.count_cons]
              omega
            · have heq : a = k := by omega
              simp only [List.filter_cons, decide_eq_false hak, decide_eq_true heq,
                Bool.false_eq_true, ↓reduceIte, List.count_cons]
              omega
      have hflt_len : (xs.filter p).length = (xsLo.filter p).length + (xsHi.filter p).length := by
        clear hpart
        induction xs with
        | nil => rfl
        | cons a rest ihr =>
            have ha_lt := hxs a List.mem_cons_self
            have ihr' := ihr (fun s hs => hxs s (List.mem_cons_of_mem _ hs))
            dsimp only [xsLo, xsHi]
            by_cases hak : a < k
            · have hne : ¬ (a = k) := by omega
              simp only [List.filter_cons, decide_eq_true hak, decide_eq_false hne,
                Bool.false_eq_true, ↓reduceIte]
              cases p a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
            · have heq : a = k := by omega
              simp only [List.filter_cons, decide_eq_false hak, decide_eq_true heq,
                Bool.false_eq_true, ↓reduceIte]
              cases p a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      have hlo_bound : ∀ s ∈ xsLo, s < k := by
        intro s hs
        simp only [xsLo, List.mem_filter, decide_eq_true_eq] at hs
        exact hs.2
      have ih := filter_length_eq_sum_count p k xsLo hlo_bound
      have hlo_cnt : ∀ w < k, xsLo.count w = xs.count w := by
        intro w hw
        have hhi0 : xsHi.count w = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          simp only [xsHi, List.mem_filter, decide_eq_true_eq] at hmem
          omega
        have hp := hpart w; omega
      have hsum_lo : ((List.range k).map fun w => if p w then xsLo.count w else 0) =
          ((List.range k).map fun w => if p w then xs.count w else 0) := by
        apply List.map_congr_left
        intro w hw
        rw [hlo_cnt w (List.mem_range.mp hw)]
      have hhi_len : (xsHi.filter p).length = if p k then xs.count k else 0 := by
        have hlo_k : xsLo.count k = 0 := by
          apply List.count_eq_zero.mpr
          intro hmem
          simp only [xsLo, List.mem_filter, decide_eq_true_eq] at hmem
          omega
        have hhi_eq : xsHi = List.replicate (xs.count k) k := by
          have hall : ∀ u ∈ xsHi, u = k := by
            intro u hu
            simp only [xsHi, List.mem_filter, decide_eq_true_eq] at hu
            exact hu.2
          have hrep : ∀ l : List Nat, (∀ u ∈ l, u = k) → l = List.replicate (l.count k) k := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons u us ihu =>
                intro hu
                have hu0 := hu u List.mem_cons_self
                subst hu0
                simp only [List.count_cons_self, List.replicate_succ]
                exact congrArg (u :: ·) (ihu fun v hv => hu v (List.mem_cons_of_mem _ hv))
          have hp := hpart k
          rw [hlo_k, Nat.zero_add] at hp
          rw [hrep xsHi hall, hp]
        rw [hhi_eq]
        cases pk : p k with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf : (List.replicate (xs.count k) k).filter p = [] := by
              rw [List.filter_replicate, pk]; simp
            rw [hf]; rfl
        | true =>
            simp only [↓reduceIte, List.filter_replicate, pk, List.length_replicate]
      rw [hflt_len, ih, hsum_lo, hhi_len, List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

private theorem sum_mod_eq_map_mod (m : Nat) :
    ∀ (l : List Nat), l.sum % m = (l.map (· % m)).sum % m
  | [] => rfl
  | a :: l => by
      simp only [List.sum_cons, List.map_cons]
      rw [Nat.add_mod a, sum_mod_eq_map_mod m l, ← Nat.add_mod, Nat.mod_add_mod]

/-- `canonModSrcs` preserves the number of `p`-satisfying wires modulo `m`. -/
theorem canonModSrcs_filter_mod {m bound : Nat} {srcs : List Nat}
    (hb : ∀ s ∈ srcs, s < bound) (p : Nat → Bool) :
    ((canonModSrcs m bound srcs).filter p).length % m = (srcs.filter p).length % m := by
  have h1 : ∀ k : Nat,
      (((List.range k).flatMap fun w => List.replicate (srcs.count w % m) w).filter p).length =
        ((List.range k).map fun w => if p w then srcs.count w % m else 0).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.filter_append, List.length_append, ih, List.map_append,
          List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        congr 1
        rw [List.filter_replicate]
        cases p k <;> simp
  dsimp only [canonModSrcs]
  rw [h1 bound, filter_length_eq_sum_count p bound srcs hb]
  rw [sum_mod_eq_map_mod m ((List.range bound).map fun w => if p w then srcs.count w else 0),
    List.map_map]
  congr 1; congr 1
  apply List.map_congr_left
  intro w _
  dsimp only [Function.comp_apply]
  cases p w <;> simp

/-! ### 2.2: Unconditional Compilation `InACC0 m ⊆ InTC0Wires ⊆ InTC0` (`maxAbsWeight ≤ 1`) -/

private theorem ltfWireSum_const_weight (vals : List Bool) (c : Int) :
    ∀ (us : List Nat),
      ltfWireSum vals us (us.map fun _ => c) =
        c * ((us.filter (lookup vals)).length : Int)
  | [] => by simp [ltfWireSum, intSum_nil]
  | u :: us => by
      dsimp only [ltfWireSum]
      rw [List.map_cons, List.zip_cons_cons, intSum_cons]
      have ih := ltfWireSum_const_weight vals c us
      dsimp only [ltfWireSum] at ih
      rw [ih]
      cases hlu : lookup vals u with
      | false =>
          simp only [List.filter_cons, hlu, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      | true =>
          simp only [List.filter_cons, hlu, ↓reduceIte, List.length_cons, Int.natCast_add,
            Int.natCast_one, Int.mul_add, Int.mul_one]
          omega

private theorem filter_length_eq_self_iff {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length = l.length ↔ ∀ a ∈ l, p a = true
  | [] => by simp
  | a :: l => by
      have hle : (l.filter p).length ≤ l.length := List.length_filter_le p l
      cases pa : p a with
      | false =>
          simp only [List.filter_cons, pa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          exact ⟨fun h => by omega, fun hall => by have := hall a List.mem_cons_self; simp [pa] at this⟩
      | true =>
          simp only [List.filter_cons, pa, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff,
            filter_length_eq_self_iff p l, List.mem_cons]
          exact ⟨fun hall x hx => hx.elim (fun h => h ▸ pa) (hall x),
            fun hall x hx => hall x (Or.inr hx)⟩

/-- Emits a single threshold gate computing `us.all (lookup prev)` with `±1` weights. -/
def tc0AndGate (us : List Nat) : TC0GateOp :=
  if us.isEmpty then .const true
  else .ltf us (us.map fun _ => (1 : Int)) (us.length : Int)

private theorem tc0AndGate_eval (x : Word) (prev : List Bool) (us : List Nat) :
    (tc0AndGate us).eval x prev = us.all (lookup prev) := by
  dsimp only [tc0AndGate]
  cases us with
  | nil => rfl
  | cons u rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, TC0GateOp.eval]
      rw [ltfWireSum_const_weight prev 1 (u :: rest), Int.one_mul]
      have hle : ((u :: rest).filter (lookup prev)).length ≤ (u :: rest).length :=
        List.length_filter_le _ _
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, List.all_eq_true]
      constructor
      · intro hge s hs
        have heq_len : ((u :: rest).filter (lookup prev)).length = (u :: rest).length := by omega
        exact (filter_length_eq_self_iff (lookup prev) (u :: rest)).mp heq_len s hs
      · intro hall
        have hf : (u :: rest).filter (lookup prev) = u :: rest := List.filter_eq_self.mpr hall
        rw [hf]

/-- Compiles a `MOD_m` gate (`m ≥ 2`) on canonicalized wires `us` into depth-2 `±1`-weight `TC⁰`
gates: for each `q ∈ List.range (us.length / m + 1)`, two mutually exclusive threshold gates test
`sum < q * m` and `q * m < sum`, and one top gate tests that all `K = us.length / m + 1` quotients
are avoided (`sum % m ≠ 0`). -/
def emitModToTC0 (m : Nat) (base : Nat) (us : List Nat) : List TC0GateOp × Nat :=
  let S := us.length
  let K := S / m + 1
  let pairGates := (List.range K).flatMap fun q =>
    let lo : TC0GateOp :=
      if q * m = 0 then .const false
      else .ltf us (us.map fun _ => (-1 : Int)) (-(((q * m - 1 : Nat) : Int)))
    let hi : TC0GateOp :=
      .ltf us (us.map fun _ => (1 : Int)) (((q * m + 1 : Nat) : Int))
    [lo, hi]
  let pairWires := (List.range (2 * K)).map (base + ·)
  let topGate : TC0GateOp := .ltf pairWires (pairWires.map fun _ => (1 : Int)) (K : Int)
  (pairGates ++ [topGate], base + 2 * K)

private theorem pairGates_length (m : Nat) (us : List Nat) :
    let K := us.length / m + 1
    ((List.range K).flatMap fun q =>
      [if q * m = 0 then TC0GateOp.const false
       else .ltf us (us.map fun _ => (-1 : Int)) (-(((q * m - 1 : Nat) : Int))),
       .ltf us (us.map fun _ => (1 : Int)) (((q * m + 1 : Nat) : Int))]).length = 2 * K := by
  intro K
  suffices h : ∀ k : Nat,
      ((List.range k).flatMap fun q =>
        [if q * m = 0 then TC0GateOp.const false
         else .ltf us (us.map fun _ => (-1 : Int)) (-(((q * m - 1 : Nat) : Int))),
         .ltf us (us.map fun _ => (1 : Int)) (((q * m + 1 : Nat) : Int))]).length = 2 * k from h K
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ih]
      simp; omega

private theorem tc0EvalGates_append (x : Word) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) := by
  dsimp only [tc0EvalGates]; exact List.foldl_append

private theorem tc0EvalGates_len (x : Word) :
    ∀ (gs : List TC0GateOp) (prev : List Bool),
      (tc0EvalGates x gs prev).length = prev.length + gs.length
  | [], prev => by simp [tc0EvalGates]
  | g :: gs, prev => by
      have h1 : tc0EvalGates x (g :: gs) prev = tc0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      rw [h1, tc0EvalGates_len x gs, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem tc0EvalGates_pref (x : Word) :
    ∀ (gs : List TC0GateOp) (prev : List Bool) {w : Nat},
      w < prev.length → lookup (tc0EvalGates x gs prev) w = lookup prev w
  | [], _, _, _ => rfl
  | g :: gs, prev, w, hw => by
      have h1 : tc0EvalGates x (g :: gs) prev = tc0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      rw [h1, tc0EvalGates_pref x gs (prev ++ [g.eval x prev]) (by rw [List.length_append]; omega)]
      dsimp only [lookup]; rw [List.getElem?_append_left hw]

private theorem tc0Depths_append (gs₁ gs₂ : List TC0GateOp) :
    tc0Depths (gs₁ ++ gs₂) =
      gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) := by
  dsimp only [tc0Depths]; exact List.foldl_append

private theorem tc0Depths_len_loc (gs : List TC0GateOp) : (tc0Depths gs).length = gs.length := by
  suffices h : ∀ (l : List TC0GateOp) (ds : List Nat),
      (l.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds).length = ds.length + l.length by
    simpa [tc0Depths] using h gs []
  intro l
  induction l with
  | nil => simp
  | cons g l ih => intro ds; rw [List.foldl_cons, ih]; simp; omega

private theorem tc0Depths_pref (gs₁ gs₂ : List TC0GateOp) {w : Nat} (hw : w < gs₁.length) :
    (tc0Depths (gs₁ ++ gs₂)).getD w 0 = (tc0Depths gs₁).getD w 0 := by
  rw [tc0Depths_append]
  suffices h : ∀ (l : List TC0GateOp) (ds : List Nat), w < ds.length →
      (l.foldl (fun acc g => acc ++ [tc0GateDepth acc g]) ds).getD w 0 = ds.getD w 0 from
    h gs₂ (tc0Depths gs₁) (by rw [tc0Depths_len_loc]; exact hw)
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons g l ih =>
      intro ds hds
      rw [List.foldl_cons, ih (ds ++ [tc0GateDepth ds g]) (by rw [List.length_append]; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hds, ← List.getD_eq_getElem?_getD]

private theorem emitModToTC0_spec {vc m : Nat} (_hm : 2 ≤ m) (pre : List TC0GateOp)
    (hpre_val : ∀ i : Fin pre.length, (pre[i.val]).valid vc i.val = true)
    (us : List Nat) (hus : ∀ u ∈ us, u < pre.length)
    (D : Nat) (hD : ∀ u ∈ us, (tc0Depths pre).getD u 0 ≤ D) :
    let res := emitModToTC0 m pre.length us
    let newG := pre ++ res.1
    res.2 = newG.length - 1 ∧
    res.2 < newG.length ∧
    res.1.length = 2 * (us.length / m + 1) + 1 ∧
    (∀ g ∈ res.1, tc0GateFanIn g ≤ 2 * us.length + 2) ∧
    (∀ g ∈ res.1, match g with
      | .ltf _ ws _ => ws.foldl (fun acc w => max acc w.natAbs) 0 ≤ 1
      | _ => True) ∧
    (∀ i : Fin newG.length, (newG[i.val]).valid vc i.val = true) ∧
    (tc0Depths newG).getD res.2 0 ≤ D + 2 ∧
    (∀ d ∈ tc0Depths newG, d ≤ max ((tc0Depths pre).foldl max 0) (D + 2)) ∧
    (∀ x : Word,
      lookup (tc0EvalGates x newG []) res.2 =
        decide ((us.filter (lookup (tc0EvalGates x pre []))).length % m ≠ 0)) := by
  intro res newG
  let S := us.length
  let K := S / m + 1
  let mkLo (q : Nat) : TC0GateOp :=
    if q * m = 0 then .const false
    else .ltf us (us.map fun _ => (-1 : Int)) (-(((q * m - 1 : Nat) : Int)))
  let mkHi (q : Nat) : TC0GateOp :=
    .ltf us (us.map fun _ => (1 : Int)) (((q * m + 1 : Nat) : Int))
  let pairGates := (List.range K).flatMap fun q => [mkLo q, mkHi q]
  let pairWires := (List.range (2 * K)).map (pre.length + ·)
  let topGate : TC0GateOp := .ltf pairWires (pairWires.map fun _ => (1 : Int)) (K : Int)
  have hpg_len : pairGates.length = 2 * K := pairGates_length m us
  have hres_eq : res = (pairGates ++ [topGate], pre.length + 2 * K) := rfl
  have hres1_len : res.1.length = 2 * K + 1 := by
    rw [hres_eq, List.length_append, hpg_len, List.length_singleton]
  have hnewG_len : newG.length = pre.length + 2 * K + 1 := by
    dsimp only [newG]; rw [List.length_append, hres1_len]; omega
  have hpg_mem : ∀ g ∈ pairGates, ∃ q < K, g = mkLo q ∨ g = mkHi q := by
    intro g hg
    dsimp only [pairGates] at hg
    rw [List.mem_flatMap] at hg
    obtain ⟨q, hq, hgh⟩ := hg
    refine ⟨q, List.mem_range.mp hq, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgh
    exact hgh
  have hwt_const : ∀ (c : Int) (l : List Nat), c.natAbs ≤ 1 →
      (l.map fun _ => c).foldl (fun acc w => max acc w.natAbs) 0 ≤ 1 := by
    intro c l hc
    suffices h : ∀ (xs : List Nat) (init : Nat), init ≤ 1 →
        (xs.map fun _ => c).foldl (fun acc w => max acc w.natAbs) init ≤ 1 from h l 0 (by omega)
    intro xs
    induction xs with
    | nil => intro init hi; exact hi
    | cons _ xs ih =>
        intro init hi
        simp only [List.map_cons, List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hc⟩)
  -- Helper: foldl max upper bound
  have hfold_max : ∀ (l : List Nat) (f : Nat → Nat) (B : Nat),
      (∀ u ∈ l, f u ≤ B) → l.foldl (fun acc u => max acc (f u)) 0 ≤ B := by
    intro l f B hl
    suffices h : ∀ (xs : List Nat) (init : Nat), init ≤ B → (∀ u ∈ xs, f u ≤ B) →
        xs.foldl (fun acc u => max acc (f u)) init ≤ B from h l 0 (Nat.zero_le B) hl
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons a xs ih =>
        intro init hi hxs
        exact ih _ (Nat.max_le.mpr ⟨hi, hxs a List.mem_cons_self⟩)
          fun u hu => hxs u (List.mem_cons_of_mem _ hu)
  -- Step A: depths after `pre ++ pairGates`
  have hpg_depths : ∀ k ≤ K,
      let gk := (List.range k).flatMap fun q => [mkLo q, mkHi q]
      (tc0Depths (pre ++ gk)).length = pre.length + 2 * k ∧
      (∀ j < 2 * k, (tc0Depths (pre ++ gk)).getD (pre.length + j) 0 ≤ D + 1) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [tc0Depths_len_loc]
    | succ k ih =>
        intro hk
        dsimp only
        obtain ⟨hlen_k, hd_k⟩ := ih (by omega)
        let gk := (List.range k).flatMap fun q => [mkLo q, mkHi q]
        have heq_gk : ((List.range (k + 1)).flatMap fun q => [mkLo q, mkHi q]) =
            gk ++ [mkLo k, mkHi k] := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
        rw [heq_gk, ← List.append_assoc]
        have hlo_d : tc0GateDepth (tc0Depths (pre ++ gk)) (mkLo k) ≤ D + 1 := by
          dsimp only [mkLo]
          by_cases hqm : k * m = 0
          · simp only [hqm, ↓reduceIte, tc0GateDepth]; exact Nat.zero_le _
          · simp only [hqm, ↓reduceIte, tc0GateDepth]
            have hf : us.foldl (fun acc u => max acc ((tc0Depths (pre ++ gk)).getD u 0)) 0 ≤ D := by
              apply hfold_max
              intro u hu
              rw [tc0Depths_pref pre gk (hus u hu)]
              exact hD u hu
            omega
        let dsLo := tc0Depths (pre ++ gk ++ [mkLo k])
        have hdsLo_eq : dsLo = tc0Depths (pre ++ gk) ++ [tc0GateDepth (tc0Depths (pre ++ gk)) (mkLo k)] := by
          dsimp only [dsLo]; rw [tc0Depths_append, List.foldl_cons, List.foldl_nil]
        have hhi_d : tc0GateDepth dsLo (mkHi k) ≤ D + 1 := by
          dsimp only [mkHi, tc0GateDepth]
          have hf : us.foldl (fun acc u => max acc (dsLo.getD u 0)) 0 ≤ D := by
            apply hfold_max
            intro u hu
            dsimp only [dsLo]
            rw [List.append_assoc, tc0Depths_pref pre (gk ++ [mkLo k]) (hus u hu)]
            exact hD u hu
          omega
        have hdsHi_eq : tc0Depths (pre ++ gk ++ [mkLo k, mkHi k]) =
            dsLo ++ [tc0GateDepth dsLo (mkHi k)] := by
          have hassoc : pre ++ gk ++ [mkLo k, mkHi k] = (pre ++ gk ++ [mkLo k]) ++ [mkHi k] := by
            simp only [List.append_assoc]; rfl
          rw [hassoc, tc0Depths_append, List.foldl_cons, List.foldl_nil]
        have hlen_succ : (tc0Depths (pre ++ gk ++ [mkLo k, mkHi k])).length =
            pre.length + 2 * (k + 1) := by
          rw [hdsHi_eq, List.length_append, List.length_singleton, hdsLo_eq,
            List.length_append, List.length_singleton, hlen_k]
          omega
        refine ⟨hlen_succ, fun j hj => ?_⟩
        rw [hdsHi_eq]
        by_cases hj1 : j < 2 * k
        · rw [List.getD_eq_getElem?_getD, hdsLo_eq, List.append_assoc,
            List.getElem?_append_left (by rw [hlen_k]; omega), ← List.getD_eq_getElem?_getD]
          exact hd_k j hj1
        · by_cases hj2 : j = 2 * k
          · subst hj2
            rw [List.getD_eq_getElem?_getD, hdsLo_eq,
              List.getElem?_append_left (by rw [List.length_append, List.length_singleton, hlen_k]; omega),
              List.getElem?_append_right (Nat.le_of_eq hlen_k), hlen_k, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            exact hlo_d
          · have hj3 : j = 2 * k + 1 := by omega
            subst hj3
            have hdsLo_len : dsLo.length = pre.length + (2 * k + 1) := by
              rw [hdsLo_eq, List.length_append, hlen_k, List.length_singleton]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hdsLo_len),
              hdsLo_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact hhi_d
  obtain ⟨hpg_dlen, hpg_dle⟩ := hpg_depths K (Nat.le_refl K)
  have hnewG_split : newG = (pre ++ pairGates) ++ [topGate] := by
    dsimp only [newG]; rw [hres_eq, List.append_assoc]
  have htop_d : tc0GateDepth (tc0Depths (pre ++ pairGates)) topGate ≤ D + 2 := by
    dsimp only [topGate, tc0GateDepth]
    have hf : pairWires.foldl
        (fun acc u => max acc ((tc0Depths (pre ++ pairGates)).getD u 0)) 0 ≤ D + 1 := by
      apply hfold_max
      intro u hu
      dsimp only [pairWires] at hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      exact hpg_dle j (List.mem_range.mp hj)
    omega
  have hds_newG : tc0Depths newG =
      tc0Depths (pre ++ pairGates) ++ [tc0GateDepth (tc0Depths (pre ++ pairGates)) topGate] := by
    rw [hnewG_split, tc0Depths_append, List.foldl_cons, List.foldl_nil]
  refine ⟨by rw [hres_eq, hnewG_len]; dsimp only; omega,
    by rw [hres_eq, hnewG_len]; dsimp only; omega,
    hres1_len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Fan-in bound `≤ 2 * S + 2`
    intro g hg
    rw [hres_eq, List.mem_append, List.mem_singleton] at hg
    rcases hg with hpg | rfl
    · obtain ⟨q, _, hlo | hhi⟩ := hpg_mem g hpg
      · subst hlo; dsimp only [mkLo]
        by_cases hqm : q * m = 0
        · simp [hqm, tc0GateFanIn]
        · simp only [hqm, ↓reduceIte, tc0GateFanIn]; omega
      · subst hhi; simp only [mkHi, tc0GateFanIn]; omega
    · dsimp only [topGate, tc0GateFanIn, pairWires]
      rw [List.length_map, List.length_range]
      have hdiv : S / m ≤ S := Nat.div_le_self S m
      dsimp only [K, S] at hdiv ⊢; omega
  · -- Weight bound `≤ 1`
    intro g hg
    rw [hres_eq, List.mem_append, List.mem_singleton] at hg
    rcases hg with hpg | rfl
    · obtain ⟨q, _, hlo | hhi⟩ := hpg_mem g hpg
      · subst hlo; dsimp only [mkLo]
        by_cases hqm : q * m = 0
        · simp [hqm]
        · simp only [hqm, ↓reduceIte]
          exact hwt_const (-1) us (by decide)
      · subst hhi; exact hwt_const 1 us (by decide)
    · exact hwt_const 1 pairWires (by decide)
  · -- Gate validity
    intro ⟨i, hi⟩
    by_cases hipre : i < pre.length
    · dsimp only [newG]
      rw [List.getElem_append_left hipre]
      exact hpre_val ⟨i, hipre⟩
    · by_cases hipg : i < pre.length + 2 * K
      · have hj : i - pre.length < pairGates.length := by rw [hpg_len]; omega
        have hget : newG[i]'hi = pairGates[i - pre.length]'hj := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hj, hnewG_split,
            List.getElem?_append_left (by rw [List.length_append, hpg_len]; exact hipg),
            List.getElem?_append_right (Nat.le_of_not_lt hipre)]
        rw [hget]
        have hmem : pairGates[i - pre.length]'hj ∈ pairGates := List.getElem_mem hj
        obtain ⟨q, _, hlo | hhi⟩ := hpg_mem _ hmem
        · rw [hlo]; dsimp only [mkLo]
          by_cases hqm : q * m = 0
          · simp [hqm, TC0GateOp.valid]
          · simp only [hqm, ↓reduceIte, TC0GateOp.valid, List.length_map, decide_true,
              Bool.true_and, List.all_eq_true, decide_eq_true_eq]
            intro u hu; have := hus u hu; omega
        · rw [hhi]
          simp only [mkHi, TC0GateOp.valid, List.length_map, decide_true, Bool.true_and,
            List.all_eq_true, decide_eq_true_eq]
          intro u hu; have := hus u hu; omega
      · have hieq : i = pre.length + 2 * K := by omega
        subst hieq
        have hget : newG[pre.length + 2 * K]'hi = topGate := by
          apply Option.some.inj
          have hlen1 : (pre ++ pairGates).length = pre.length + 2 * K := by
            rw [List.length_append, hpg_len]
          rw [← List.getElem?_eq_getElem hi, hnewG_split,
            List.getElem?_append_right (Nat.le_of_eq hlen1), hlen1, Nat.sub_self,
            List.getElem?_cons_zero]
        rw [hget]
        simp only [topGate, TC0GateOp.valid, List.length_map, decide_true, Bool.true_and,
          List.all_eq_true, decide_eq_true_eq, pairWires, List.mem_map, List.mem_range]
        rintro u ⟨j, hj, rfl⟩; omega
  · -- Output wire depth `≤ D + 2`
    rw [hres_eq, hds_newG, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq hpg_dlen), hpg_dlen, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    exact htop_d
  · -- Global depth list bound
    intro d hd
    rw [hds_newG, List.mem_append, List.mem_singleton] at hd
    rcases hd with hmem | rfl
    · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
      let dsPG := tc0Depths (pre ++ pairGates)
      have hidx' : idx < dsPG.length := hidx
      have hdsPG_len : dsPG.length = pre.length + 2 * K := hpg_dlen
      have hgd : dsPG[idx]'hidx = dsPG.getD idx 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      change dsPG[idx]'hidx ≤ _
      rw [hgd]
      by_cases hlt : idx < pre.length
      · rw [tc0Depths_pref pre pairGates hlt]
        have hidx_pre : idx < (tc0Depths pre).length := by rw [tc0Depths_len_loc]; exact hlt
        have hle_max : (tc0Depths pre).getD idx 0 ≤ (tc0Depths pre).foldl max 0 := by
          suffices h : ∀ (l : List Nat) (init j : Nat), l.getD j 0 ≤ l.foldl max init from
            h (tc0Depths pre) 0 idx
          intro l
          induction l with
          | nil => simp
          | cons a l ihl =>
              intro init j
              cases j with
              | zero =>
                  simp only [List.getD_cons_zero, List.foldl_cons]
                  suffices hm : ∀ (xs : List Nat) (v : Nat), v ≤ xs.foldl max v from
                    Nat.le_trans (Nat.le_max_right init a) (hm l (max init a))
                  intro xs; induction xs with
                  | nil => exact Nat.le_refl
                  | cons b xs ihx =>
                      intro v; exact Nat.le_trans (Nat.le_max_left v b) (ihx (max v b))
              | succ j => exact ihl (max init a) j
        exact Nat.le_trans hle_max (Nat.le_max_left _ _)
      · have hj : idx - pre.length < 2 * K := by omega
        have heq_i : idx = pre.length + (idx - pre.length) := by omega
        rw [heq_i]
        exact Nat.le_trans (hpg_dle (idx - pre.length) hj)
          (Nat.le_trans (by omega : D + 1 ≤ D + 2) (Nat.le_max_right _ _))
    · exact Nat.le_trans htop_d (Nat.le_max_right _ _)
  · -- Semantic evaluation
    intro x
    let preVals := tc0EvalGates x pre []
    have hpre_vlen : preVals.length = pre.length := by
      simpa [preVals] using tc0EvalGates_len x pre []
    let c := (us.filter (lookup preVals)).length
    have hc_le_S : c ≤ S := List.length_filter_le _ _
    -- Step 1: evaluate `pairGates`
    have hpg_eval : ∀ k ≤ K,
        let gk := (List.range k).flatMap fun q => [mkLo q, mkHi q]
        let vk := tc0EvalGates x gk preVals
        vk.length = pre.length + 2 * k ∧
        (∀ w < pre.length, lookup vk w = lookup preVals w) ∧
        (∀ q < k,
          lookup vk (pre.length + 2 * q) = decide (c < q * m) ∧
          lookup vk (pre.length + (2 * q + 1)) = decide (q * m < c)) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨by simp [hpre_vlen, tc0EvalGates], fun _ _ => rfl, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
      | succ k ih =>
          intro hk
          dsimp only
          let gk := (List.range k).flatMap fun q => [mkLo q, mkHi q]
          let vk := tc0EvalGates x gk preVals
          have ih' : vk.length = pre.length + 2 * k ∧
              (∀ w < pre.length, lookup vk w = lookup preVals w) ∧
              (∀ q < k,
                lookup vk (pre.length + 2 * q) = decide (c < q * m) ∧
                lookup vk (pre.length + (2 * q + 1)) = decide (q * m < c)) := ih (by omega)
          obtain ⟨hvlen, hvpre, hvq⟩ := ih'
          have heq_gk : ((List.range (k + 1)).flatMap fun q => [mkLo q, mkHi q]) =
              gk ++ [mkLo k, mkHi k] := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
          rw [heq_gk, tc0EvalGates_append]
          change (let vk2 := tc0EvalGates x [mkLo k, mkHi k] vk
            vk2.length = pre.length + 2 * (k + 1) ∧
            (∀ w < pre.length, lookup vk2 w = lookup preVals w) ∧
            (∀ q < k + 1,
              lookup vk2 (pre.length + 2 * q) = decide (c < q * m) ∧
              lookup vk2 (pre.length + (2 * q + 1)) = decide (q * m < c)))
          dsimp only
          have hflt_eq : ∀ vals : List Bool,
              (∀ w < pre.length, lookup vals w = lookup preVals w) →
              (us.filter (lookup vals)).length = c := by
            intro vals hvals
            dsimp only [c]
            congr 1
            apply List.filter_congr
            intro u hu
            exact hvals u (hus u hu)
          have hlo_ev : (mkLo k).eval x vk = decide (c < k * m) := by
            dsimp only [mkLo]
            by_cases hkm : k * m = 0
            · simp only [hkm, ↓reduceIte, TC0GateOp.eval, Nat.not_lt_zero, decide_false]
            · simp only [hkm, ↓reduceIte, TC0GateOp.eval]
              rw [ltfWireSum_const_weight vk (-1) us, hflt_eq vk hvpre]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              omega
          let vk1 := vk ++ [(mkLo k).eval x vk]
          have hvk1_pre : ∀ w < pre.length, lookup vk1 w = lookup preVals w := by
            intro w hw
            dsimp only [vk1, lookup]
            rw [List.getElem?_append_left (by omega)]
            exact hvpre w hw
          have hhi_ev : (mkHi k).eval x vk1 = decide (k * m < c) := by
            dsimp only [mkHi, TC0GateOp.eval]
            rw [ltfWireSum_const_weight vk1 1 us, Int.one_mul, hflt_eq vk1 hvk1_pre]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
          have hstep2 : tc0EvalGates x [mkLo k, mkHi k] vk = vk1 ++ [(mkHi k).eval x vk1] := rfl
          rw [hstep2]
          refine ⟨by dsimp only [vk1]; rw [List.length_append, List.length_append, hvlen]; simp; omega,
            fun w hw => by
              dsimp only [vk1, lookup]
              rw [List.append_assoc, List.getElem?_append_left (by omega)]
              exact hvpre w hw,
            fun q hq => ?_⟩
          by_cases hqk : q < k
          · have hprev := hvq q hqk
            have h1 : lookup (vk1 ++ [(mkHi k).eval x vk1]) (pre.length + 2 * q) =
                lookup vk (pre.length + 2 * q) := by
              dsimp only [vk1, lookup]
              rw [List.append_assoc, List.getElem?_append_left (by omega)]
            have h2 : lookup (vk1 ++ [(mkHi k).eval x vk1]) (pre.length + (2 * q + 1)) =
                lookup vk (pre.length + (2 * q + 1)) := by
              dsimp only [vk1, lookup]
              rw [List.append_assoc, List.getElem?_append_left (by omega)]
            rw [h1, h2]
            exact hprev
          · have hqeq : q = k := by omega
            subst hqeq
            constructor
            · dsimp only [vk1, lookup]
              rw [List.getElem?_append_left (by rw [List.length_append, List.length_singleton, hvlen]; omega),
                List.getElem?_append_right (Nat.le_of_eq hvlen), hvlen, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
              exact hlo_ev
            · dsimp only [vk1, lookup]
              have hv1_len : (vk ++ [(mkLo q).eval x vk]).length = pre.length + (2 * q + 1) := by
                rw [List.length_append, hvlen, List.length_singleton]; omega
              rw [List.getElem?_append_right (Nat.le_of_eq hv1_len), hv1_len, Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
              exact hhi_ev
    obtain ⟨hv_len, _, hv_pairs⟩ := hpg_eval K (Nat.le_refl K)
    let pgVals := tc0EvalGates x pairGates preVals
    have hev_all : tc0EvalGates x newG [] = pgVals ++ [topGate.eval x pgVals] := by
      rw [hnewG_split, tc0EvalGates_append, tc0EvalGates_append]
      rfl
    rw [hres_eq, hev_all]
    dsimp only
    have hlu_top : lookup (pgVals ++ [topGate.eval x pgVals]) (pre.length + 2 * K) =
        topGate.eval x pgVals := by
      dsimp only [lookup]
      rw [List.getElem?_append_right (Nat.le_of_eq hv_len), hv_len, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    rw [hlu_top]
    dsimp only [topGate, TC0GateOp.eval]
    rw [ltfWireSum_const_weight pgVals 1 pairWires, Int.one_mul]
    -- Count how many of `pairWires` evaluate to `true` in `pgVals`:
    have hcount_pairs : ∀ k ≤ K,
        (((List.range (2 * k)).map (pre.length + ·)).filter (lookup pgVals)).length =
          ((List.range k).filter (fun q => decide (c ≠ q * m))).length := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          intro hk
          have ih' := ih (by omega)
          have hr2 : List.range (2 * (k + 1)) = List.range (2 * k) ++ [2 * k, 2 * k + 1] := by
            have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
            rw [h2k, List.range_succ, List.range_succ, List.append_assoc]
            rfl
          rw [hr2, List.map_append, List.filter_append, List.length_append, ih',
            List.range_succ, List.filter_append, List.length_append]
          congr 1
          obtain ⟨hlo_k, hhi_k⟩ := hv_pairs k (by omega)
          simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
          rw [hlo_k, hhi_k]
          by_cases hlt : c < k * m
          · have hngt : ¬ (k * m < c) := by omega
            have hne : c ≠ k * m := by omega
            simp [hlt, hngt, hne]
          · by_cases hgt : k * m < c
            · have hne : c ≠ k * m := by omega
              simp [hlt, hgt, hne]
            · have heq : c = k * m := by omega
              simp [heq]
    have hcntK := hcount_pairs K (Nat.le_refl K)
    dsimp only [pairWires]
    rw [hcntK]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hge hmod0
      let q₀ := c / m
      have hq₀_le : q₀ ≤ S / m := Nat.div_le_div_right hc_le_S
      have hq₀_lt : q₀ < K := by dsimp only [K]; omega
      have hq₀_eq : c = q₀ * m := by
        have hdm := Nat.div_add_mod c m
        rw [hmod0, Nat.add_zero, Nat.mul_comm] at hdm
        exact hdm.symm
      -- Since `q₀ ∈ List.range K` fails `c ≠ q₀ * m`, filter length is `< K`!
      have hlt_K : ((List.range K).filter (fun q => decide (c ≠ q * m))).length < K := by
        by_contra hnot_lt
        have hlen_ge : K ≤ ((List.range K).filter (fun q => decide (c ≠ q * m))).length :=
          Nat.le_of_not_lt hnot_lt
        have hlen_le : ((List.range K).filter (fun q => decide (c ≠ q * m))).length ≤ K := by
          simpa using List.length_filter_le (fun q => decide (c ≠ q * m)) (List.range K)
        have heq_f : ((List.range K).filter (fun q => decide (c ≠ q * m))).length =
            (List.range K).length := by
          rw [List.length_range]; omega
        have hall := (filter_length_eq_self_iff (fun q => decide (c ≠ q * m)) (List.range K)).mp heq_f
        have hbad := decide_eq_true_eq.mp (hall q₀ (List.mem_range.mpr hq₀_lt))
        exact hbad hq₀_eq
      omega
    · intro hmod_ne
      change c % m ≠ 0 at hmod_ne
      have hall : ∀ q ∈ List.range K, decide (c ≠ q * m) = true := by
        intro q _
        exact decide_eq_true fun heq => hmod_ne (by rw [heq]; exact Nat.mul_mod_left q m)
      have hf : (List.range K).filter (fun q => decide (c ≠ q * m)) = List.range K :=
        List.filter_eq_self.mpr hall
      rw [hf, List.length_range]

/-- Compiles any well-formed `ACC0Circuit m` of size `G` and depth `d` into a `TC0Circuit` of
depth `≤ 2 * d`, gate count `≤ (2 * G + 3) * G + 1`, wire count `≤ 6 * (max m 2) * (G + 2) ^ 3`,
and maximum weight `≤ 1`. -/
def compileACC0ToTC0 (m : Nat) (C : ACC0Circuit m) : TC0Circuit :=
  let step (st : List TC0GateOp × List Nat) (g : ACC0GateOp) : List TC0GateOp × List Nat :=
    let pre := st.1
    let wMap := st.2
    let i := wMap.length
    match g with
    | .const b => (pre ++ [.const b], wMap ++ [pre.length])
    | .input idx => (pre ++ [.input idx], wMap ++ [pre.length])
    | .neg s => (pre ++ [.neg (wMap.getD s 0)], wMap ++ [pre.length])
    | .andGate srcs =>
        let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
        (pre ++ [tc0AndGate us], wMap ++ [pre.length])
    | .orGate srcs =>
        let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
        (pre ++ [tc0OrGate us], wMap ++ [pre.length])
    | .modGate srcs =>
        if m = 0 then
          let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
          (pre ++ [tc0OrGate us], wMap ++ [pre.length])
        else if m = 1 then
          (pre ++ [.const false], wMap ++ [pre.length])
        else
          let us := (canonModSrcs m i srcs).map (fun s => wMap.getD s 0)
          let res := emitModToTC0 m pre.length us
          (pre ++ res.1, wMap ++ [res.2])
  let final := C.gates.foldl step ([], [])
  if final.1.isEmpty then
    { varCount := C.varCount, gates := [.const false], output := 0 }
  else
    { varCount := C.varCount, gates := final.1, output := final.2.getD C.output 0 }

/-- Evaluating `gs` in `ACC0Circuit m` extends the wire-value accumulator by `gs.length`. -/
theorem acc0EvalGates_len_loc (m : Nat) (x : Word) :
    ∀ (gs : List ACC0GateOp) (prev : List Bool),
      (acc0EvalGates m x gs prev).length = prev.length + gs.length
  | [], prev => by simp [acc0EvalGates]
  | g :: gs, prev => by
      have h1 : acc0EvalGates m x (g :: gs) prev =
          acc0EvalGates m x gs (prev ++ [g.eval m x prev]) := rfl
      rw [h1, acc0EvalGates_len_loc m x gs, List.length_append, List.length_singleton,
        List.length_cons]
      omega

/-- `acc0EvalGates` preserves wire lookups below `prev.length`. -/
theorem acc0EvalGates_pref_loc (m : Nat) (x : Word) :
    ∀ (gs : List ACC0GateOp) (prev : List Bool) {w : Nat},
      w < prev.length → lookup (acc0EvalGates m x gs prev) w = lookup prev w
  | [], _, _, _ => rfl
  | g :: gs, prev, w, hw => by
      have h1 : acc0EvalGates m x (g :: gs) prev =
          acc0EvalGates m x gs (prev ++ [g.eval m x prev]) := rfl
      rw [h1, acc0EvalGates_pref_loc m x gs (prev ++ [g.eval m x prev])
        (by rw [List.length_append]; omega)]
      dsimp only [lookup]; rw [List.getElem?_append_left hw]

/-- `acc0Depths gs` has length `gs.length`. -/
theorem acc0Depths_len_loc (gs : List ACC0GateOp) : (acc0Depths gs).length = gs.length :=
  acc0Depths_length gs

/-- Appending gates to `gs₁` preserves `acc0Depths` entries below `gs₁.length`. -/
theorem acc0Depths_pref_loc (gs₁ gs₂ : List ACC0GateOp) {w : Nat} (hw : w < gs₁.length) :
    (acc0Depths (gs₁ ++ gs₂)).getD w 0 = (acc0Depths gs₁).getD w 0 := by
  dsimp only [acc0Depths]
  rw [List.foldl_append]
  suffices h : ∀ (l : List ACC0GateOp) (ds : List Nat), w < ds.length →
      (l.foldl (fun acc g => acc ++ [acc0GateDepth acc g]) ds).getD w 0 = ds.getD w 0 from
    h gs₂ (acc0Depths gs₁) (by rw [acc0Depths_len_loc]; exact hw)
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons g l ih =>
      intro ds hds
      rw [List.foldl_cons, ih (ds ++ [acc0GateDepth ds g]) (by rw [List.length_append]; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hds, ← List.getD_eq_getElem?_getD]

/-- **Unconditional Containment `InACC0 m ⊆ InTC0Wires` (`inACC0_implies_inTC0Wires`):**
For every modulus `m : Nat` (prime, composite, `0`, or `1`), every language in `InACC0 m` lies in
`InTC0Wires` (with `±1` integer weights `maxAbsWeight ≤ 1` and threshold depth `≤ 2 * d`). -/
theorem inACC0_implies_inTC0Wires {m : Nat} {L : Word → Bool} (hL : InACC0 m L) :
    InTC0Wires L := by
  rcases hL with ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩
  let m' := max m 2
  -- Prove invariant of `compileACC0ToTC0`'s prefix fold on any valid `ACC0Circuit m`
  have hcomp : ∀ (B : ACC0Circuit m), B.WellFormed →
      let T := compileACC0ToTC0 m B
      let G := B.gates.length
      T.WellFormed ∧ T.varCount = B.varCount ∧ T.depth ≤ 2 * B.depth ∧
      tc0WireCount T ≤ 6 * m' * (G + 2) ^ 3 ∧ T.maxAbsWeight ≤ 1 ∧
      (∀ x : Word, T.eval x = B.eval x) := by
    intro B hB
    let vc := B.varCount
    let G := B.gates.length
    let step (st : List TC0GateOp × List Nat) (g : ACC0GateOp) : List TC0GateOp × List Nat :=
      let pre := st.1
      let wMap := st.2
      let i := wMap.length
      match g with
      | .const b => (pre ++ [.const b], wMap ++ [pre.length])
      | .input idx => (pre ++ [.input idx], wMap ++ [pre.length])
      | .neg s => (pre ++ [.neg (wMap.getD s 0)], wMap ++ [pre.length])
      | .andGate srcs =>
          let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
          (pre ++ [tc0AndGate us], wMap ++ [pre.length])
      | .orGate srcs =>
          let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
          (pre ++ [tc0OrGate us], wMap ++ [pre.length])
      | .modGate srcs =>
          if m = 0 then
            let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
            (pre ++ [tc0OrGate us], wMap ++ [pre.length])
          else if m = 1 then
            (pre ++ [.const false], wMap ++ [pre.length])
          else
            let us := (canonModSrcs m i srcs).map (fun s => wMap.getD s 0)
            let res := emitModToTC0 m pre.length us
            (pre ++ res.1, wMap ++ [res.2])
    -- Prefix induction on `t ≤ G` using non-dependent `Inv` predicate
    let Inv (t₀ : Nat) (gs₀ : List ACC0GateOp) (st₀ : List TC0GateOp × List Nat) : Prop :=
      st₀.2.length = t₀ ∧
      st₀.1.length ≤ t₀ * (2 * G + 3) ∧
      tc0WireCount ⟨vc, st₀.1, 0⟩ ≤ t₀ * (6 * m' * (G + 1) ^ 2) ∧
      (∀ i : Fin st₀.1.length, (st₀.1[i.val]).valid vc i.val = true) ∧
      (TC0Circuit.mk vc st₀.1 0).maxAbsWeight ≤ 1 ∧
      (∀ j < t₀, st₀.2.getD j 0 < st₀.1.length) ∧
      (∀ j < t₀, (tc0Depths st₀.1).getD (st₀.2.getD j 0) 0 ≤ 2 * (acc0Depths gs₀).getD j 0) ∧
      (∀ u ∈ tc0Depths st₀.1, u ≤ 2 * (acc0Depths gs₀).foldl max 0) ∧
      (∀ x : Word, ∀ j < t₀,
        lookup (tc0EvalGates x st₀.1 []) (st₀.2.getD j 0) =
          lookup (acc0EvalGates m x gs₀ []) j)
    have hpref : ∀ t ≤ G, Inv t (B.gates.take t) ((B.gates.take t).foldl step ([], [])) := by
      intro t
      induction t with
      | zero =>
          intro _
          refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun i => absurd i.isLt (Nat.not_lt_zero _),
            Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _),
            fun _ hj => absurd hj (Nat.not_lt_zero _), (fun _ hu => by simp [tc0Depths] at hu),
            fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ t ih =>
          intro ht1
          have ht : t < G := by omega
          let gs := B.gates.take t
          let g := B.gates[t]'ht
          let st := gs.foldl step ([], [])
          have ih' : Inv t gs st := ih (by omega)
          obtain ⟨hwlen, hglen, hwcnt, hval, hwt, hwlt, hwdep, halldep, heval⟩ := ih'
          have htake_succ : B.gates.take (t + 1) = gs ++ [g] := List.take_succ_eq_append_getElem ht
          have hst_succ : (B.gates.take (t + 1)).foldl step ([], []) = step st g := by
            rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hst_succ, htake_succ]
          have hgv : g.valid vc t = true := hB.2 ⟨t, ht⟩
          have hacc_ds : acc0Depths (gs ++ [g]) =
              acc0Depths gs ++ [acc0GateDepth (acc0Depths gs) g] := by
            dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hacc_dlen : (acc0Depths gs).length = t := by
            rw [acc0Depths_len_loc, List.length_take_of_le (by omega)]
          have hmax_mono : (acc0Depths gs).foldl max 0 ≤ (acc0Depths (gs ++ [g])).foldl max 0 := by
            rw [hacc_ds, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact Nat.le_max_left _ _
          have hnew_acc_le_max : acc0GateDepth (acc0Depths gs) g ≤
              (acc0Depths (gs ++ [g])).foldl max 0 := by
            rw [hacc_ds, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact Nat.le_max_right _ _
          -- Helper for single-gate append `(st.1 ++ [tg], st.2 ++ [st.1.length])`
          have hsingle_step : ∀ (tg : TC0GateOp),
              tg.valid vc st.1.length = true →
              tc0GateFanIn tg ≤ t + 1 →
              (match tg with
                | .ltf _ ws _ => ws.foldl (fun acc w => max acc w.natAbs) 0 ≤ 1
                | _ => True) →
              tc0GateDepth (tc0Depths st.1) tg ≤ 2 * acc0GateDepth (acc0Depths gs) g →
              (∀ x : Word, tg.eval x (tc0EvalGates x st.1 []) =
                g.eval m x (acc0EvalGates m x gs [])) →
              Inv (t + 1) (gs ++ [g]) (st.1 ++ [tg], st.2 ++ [st.1.length]) := by
            intro tg htg_v htg_fi htg_wt htg_d htg_ev
            let st' := (st.1 ++ [tg], st.2 ++ [st.1.length])
            dsimp only [Inv]
            have hwc_step : tc0WireCount ⟨vc, st.1 ++ [tg], 0⟩ =
                tc0WireCount ⟨vc, st.1, 0⟩ + 1 + tc0GateFanIn tg := by
              dsimp only [tc0WireCount]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hfi_bound : 1 + tc0GateFanIn tg ≤ 6 * m' * (G + 1) ^ 2 := by
              have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
              have hG1 : G + 1 ≤ (G + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (G + 1)
              have h1 : 1 + (t + 1) ≤ G + 1 := by omega
              have h2 : G + 1 ≤ 6 * m' * (G + 1) ^ 2 := by
                calc G + 1 ≤ (G + 1) ^ 2 := hG1
                  _ ≤ 6 * m' * (G + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
              omega
            refine ⟨by rw [List.length_append, hwlen, List.length_singleton],
              by rw [List.length_append, List.length_singleton, Nat.succ_mul]; omega,
              by rw [hwc_step, Nat.succ_mul, Nat.add_assoc]; exact Nat.add_le_add hwcnt hfi_bound,
              fun ⟨i, hi⟩ => ?_,
              ?_, fun j hj => ?_, fun j hj => ?_, fun u hu => ?_, fun x j hj => ?_⟩
            · dsimp only
              have hi' : i < st.1.length + 1 := by
                simpa [List.length_append, List.length_singleton] using hi
              by_cases hlt : i < st.1.length
              · rw [List.getElem_append_left hlt]
                exact hval ⟨i, hlt⟩
              · have heq : i = st.1.length := by omega
                subst heq
                rw [List.getElem_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem_singleton]
                exact htg_v
            · dsimp only [TC0Circuit.maxAbsWeight] at hwt ⊢
              rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
              cases tg with
              | ltf _ ws _ => exact Nat.max_le.mpr ⟨hwt, htg_wt⟩
              | _ => exact hwt
            · rw [List.length_append, List.length_singleton]
              by_cases hjt : j < t
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hwlen]; exact hjt),
                  ← List.getD_eq_getElem?_getD]
                have := hwlt j hjt; omega
              · have hjeq : j = t := by omega
                subst hjeq
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen),
                  hwlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                omega
            · by_cases hjt : j < t
              · have hwj_eq : (st.2 ++ [st.1.length]).getD j 0 = st.2.getD j 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hwlen]; exact hjt),
                    ← List.getD_eq_getElem?_getD]
                rw [hwj_eq, tc0Depths_pref st.1 [tg] (hwlt j hjt),
                  acc0Depths_pref_loc gs [g] (by rw [List.length_take_of_le (by omega)]; exact hjt)]
                exact hwdep j hjt
              · have hjeq : j = t := by omega
                subst hjeq
                have hwj_eq : (st.2 ++ [st.1.length]).getD j 0 = st.1.length := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen),
                    hwlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                rw [hwj_eq, tc0Depths_append, List.foldl_cons, List.foldl_nil,
                  List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by rw [tc0Depths_len_loc]),
                  tc0Depths_len_loc, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
                  hacc_ds, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (Nat.le_of_eq hacc_dlen), hacc_dlen, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
                exact htg_d
            · rw [tc0Depths_append, List.foldl_cons, List.foldl_nil, List.mem_append,
                List.mem_singleton] at hu
              rcases hu with hprev | rfl
              · exact Nat.le_trans (halldep u hprev) (Nat.mul_le_mul_left 2 hmax_mono)
              · exact Nat.le_trans htg_d (Nat.mul_le_mul_left 2 hnew_acc_le_max)
            · by_cases hjt : j < t
              · have hwj_eq : (st.2 ++ [st.1.length]).getD j 0 = st.2.getD j 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hwlen]; exact hjt),
                    ← List.getD_eq_getElem?_getD]
                rw [hwj_eq, tc0EvalGates_append,
                  tc0EvalGates_pref x [tg] _ (by rw [tc0EvalGates_len]; have := hwlt j hjt; omega),
                  heval x j hjt]
                dsimp only [acc0EvalGates]
                rw [List.foldl_append]
                exact (acc0EvalGates_pref_loc m x [g] (acc0EvalGates m x gs [])
                  (by rw [acc0EvalGates_len_loc, List.length_take_of_le (by omega)]; omega)).symm
              · have hjeq : j = t := by omega
                subst hjeq
                have hwj_eq : (st.2 ++ [st.1.length]).getD j 0 = st.1.length := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen),
                    hwlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                rw [hwj_eq, tc0EvalGates_append]
                have h1 : tc0EvalGates x [tg] (tc0EvalGates x st.1 []) =
                    tc0EvalGates x st.1 [] ++ [tg.eval x (tc0EvalGates x st.1 [])] := rfl
                have h2 : acc0EvalGates m x (gs ++ [g]) [] =
                    acc0EvalGates m x gs [] ++ [g.eval m x (acc0EvalGates m x gs [])] := by
                  dsimp only [acc0EvalGates]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                have hv1_len : (tc0EvalGates x st.1 []).length = st.1.length := by
                  simpa using tc0EvalGates_len x st.1 []
                have hv2_len : (acc0EvalGates m x gs []).length = j := by
                  rw [acc0EvalGates_len_loc, List.length_nil, Nat.zero_add,
                    List.length_take_of_le (by omega)]
                rw [h1, h2]
                dsimp only [lookup]
                rw [List.getElem?_append_right (Nat.le_of_eq hv1_len), hv1_len, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some,
                  List.getElem?_append_right (Nat.le_of_eq hv2_len), hv2_len, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
                exact htg_ev x
          -- Helper for max depth of `us := (canonBoolSrcs t srcs).map (st.2.getD · 0)`
          have hbool_us : ∀ srcs : List Nat, (∀ s ∈ srcs, s < t) →
              let us := (canonBoolSrcs t srcs).map (fun s => st.2.getD s 0)
              us.length ≤ t ∧
              (∀ u ∈ us, u < st.1.length) ∧
              us.foldl (fun acc u => max acc ((tc0Depths st.1).getD u 0)) 0 ≤
                2 * srcs.foldl (fun acc s => max acc ((acc0Depths gs).getD s 0)) 0 := by
            intro srcs hsrcs us
            refine ⟨by dsimp only [us]; rw [List.length_map]; exact canonBoolSrcs_length_le t srcs,
              fun u hu => by
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
                exact hwlt s (hsrcs s ((canonBoolSrcs_mem hsrcs s).mp hs)),
              ?_⟩
            suffices hf : ∀ (xs : List Nat) (init : Nat) (B : Nat),
                init ≤ B → (∀ u ∈ xs, (tc0Depths st.1).getD u 0 ≤ B) →
                xs.foldl (fun acc u => max acc ((tc0Depths st.1).getD u 0)) init ≤ B by
              apply hf us 0 _ (Nat.zero_le _)
              intro u hu
              obtain ⟨s, hs_c, rfl⟩ := List.mem_map.mp hu
              have hs : s ∈ srcs := (canonBoolSrcs_mem hsrcs s).mp hs_c
              have h1 := hwdep s (hsrcs s hs)
              have h2 : (acc0Depths gs).getD s 0 ≤
                  srcs.foldl (fun acc v => max acc ((acc0Depths gs).getD v 0)) 0 := by
                clear * - hs
                induction srcs with
                | nil => cases hs
                | cons a rest ihr =>
                    dsimp only [List.foldl_cons]
                    rcases List.mem_cons.mp hs with rfl | hmem
                    · suffices hm : ∀ (ys : List Nat) (v : Nat),
                          v ≤ ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) v from
                        Nat.le_trans (Nat.le_max_right 0 _) (hm rest _)
                      intro ys; induction ys with
                      | nil => exact Nat.le_refl
                      | cons b ys ihy =>
                          intro v; exact Nat.le_trans (Nat.le_max_left _ _) (ihy _)
                    · suffices hmono : ∀ (ys : List Nat) {p q : Nat}, p ≤ q →
                          ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) p ≤
                            ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) q from
                        Nat.le_trans (ihr hmem) (hmono rest (Nat.zero_le _))
                      intro ys; induction ys with
                      | nil => intro _ _ h; exact h
                      | cons b ys ihy =>
                          intro p q h
                          exact ihy (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _),
                            Nat.le_max_right _ _⟩)
              omega
            intro xs
            induction xs with
            | nil => intro init B hi _; exact hi
            | cons a xs ihx =>
                intro init B hi hxs
                exact ihx _ B (Nat.max_le.mpr ⟨hi, hxs a List.mem_cons_self⟩)
                  fun u hu => hxs u (List.mem_cons_of_mem _ hu)
          -- Dispatch on gate `g`
          dsimp only [step]
          rw [hwlen]
          cases hg_eq : g with
          | const b =>
              rw [hg_eq] at hgv hnew_acc_le_max hsingle_step
              exact hsingle_step (.const b) rfl (Nat.zero_le _) trivial (Nat.zero_le _)
                (fun _ => rfl)
          | input idx =>
              rw [hg_eq] at hgv hnew_acc_le_max hsingle_step
              exact hsingle_step (.input idx) hgv (Nat.zero_le _) trivial (Nat.zero_le _)
                (fun _ => rfl)
          | neg s =>
              rw [hg_eq] at hgv hnew_acc_le_max hsingle_step
              have hs_lt : s < t := decide_eq_true_eq.mp hgv
              exact hsingle_step (.neg (st.2.getD s 0))
                (decide_eq_true (hwlt s hs_lt)) (by dsimp only [tc0GateFanIn]; omega) trivial
                (hwdep s hs_lt)
                (fun x => congrArg Bool.not (heval x s hs_lt))
          | andGate srcs =>
              rw [hg_eq] at hgv hnew_acc_le_max hsingle_step
              have hsrcs : ∀ s ∈ srcs, s < t := by
                simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgv
                exact hgv
              obtain ⟨hus_len, hus_lt, hus_dep⟩ := hbool_us srcs hsrcs
              let us := (canonBoolSrcs t srcs).map (fun s => st.2.getD s 0)
              have hus_dep' : us.foldl (fun acc u => max acc ((tc0Depths st.1).getD u 0)) 0 ≤
                  2 * srcs.foldl (fun acc s => max acc ((acc0Depths gs).getD s 0)) 0 := hus_dep
              have htg_v : (tc0AndGate us).valid vc st.1.length = true := by
                dsimp only [tc0AndGate]
                cases hus_e : us.isEmpty with
                | true => rfl
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, TC0GateOp.valid, List.length_map,
                      decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
                    exact hus_lt
              have htg_fi : tc0GateFanIn (tc0AndGate us) ≤ t + 1 := by
                dsimp only [tc0AndGate]
                cases us.isEmpty <;> simp only [↓reduceIte, Bool.false_eq_true, tc0GateFanIn]
                · have : us.length ≤ t := hus_len; omega
                · exact Nat.zero_le _
              have htg_wt : match tc0AndGate us with
                  | .ltf _ ws _ => ws.foldl (fun acc w => max acc w.natAbs) 0 ≤ 1
                  | _ => True := by
                dsimp only [tc0AndGate]
                cases us.isEmpty with
                | true => trivial
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    suffices h : ∀ (l : List Nat) (init : Nat), init ≤ 1 →
                        (l.map fun _ => (1 : Int)).foldl (fun acc w => max acc w.natAbs) init ≤ 1
                      from h us 0 (Nat.zero_le 1)
                    intro l; induction l with
                    | nil => intro init hi; exact hi
                    | cons _ l ihl =>
                        intro init hi
                        exact ihl _ (Nat.max_le.mpr ⟨hi, (by decide : (1 : Int).natAbs ≤ 1)⟩)
              have htg_d : tc0GateDepth (tc0Depths st.1) (tc0AndGate us) ≤
                  2 * acc0GateDepth (acc0Depths gs) (.andGate srcs) := by
                dsimp only [tc0AndGate, acc0GateDepth]
                cases us.isEmpty with
                | true => simp [tc0GateDepth]
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, tc0GateDepth]
                    omega
              exact hsingle_step (tc0AndGate us) htg_v htg_fi htg_wt htg_d fun x => by
                rw [tc0AndGate_eval]
                dsimp only [us, ACC0GateOp.eval]
                rw [List.all_map, ← canonBoolSrcs_all hsrcs]
                apply list_all_congr_mem
                intro s hs
                exact heval x s (hsrcs s ((canonBoolSrcs_mem hsrcs s).mp hs))
          | orGate srcs =>
              rw [hg_eq] at hgv hnew_acc_le_max hsingle_step
              have hsrcs : ∀ s ∈ srcs, s < t := by
                simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgv
                exact hgv
              obtain ⟨hus_len, hus_lt, hus_dep⟩ := hbool_us srcs hsrcs
              let us := (canonBoolSrcs t srcs).map (fun s => st.2.getD s 0)
              have hus_dep' : us.foldl (fun acc u => max acc ((tc0Depths st.1).getD u 0)) 0 ≤
                  2 * srcs.foldl (fun acc s => max acc ((acc0Depths gs).getD s 0)) 0 := hus_dep
              have htg_v : (tc0OrGate us).valid vc st.1.length = true := by
                simp only [tc0OrGate, TC0GateOp.valid, List.length_replicate, decide_true,
                  Bool.true_and, List.all_eq_true, decide_eq_true_eq]
                exact hus_lt
              have htg_fi : tc0GateFanIn (tc0OrGate us) ≤ t + 1 := by
                have : us.length ≤ t := hus_len
                dsimp only [tc0OrGate, tc0GateFanIn]; omega
              have htg_wt : match tc0OrGate us with
                  | .ltf _ ws _ => ws.foldl (fun acc w => max acc w.natAbs) 0 ≤ 1
                  | _ => True := by
                dsimp only [tc0OrGate]
                suffices h : ∀ (n : Nat) (init : Nat), init ≤ 1 →
                    (List.replicate n (1 : Int)).foldl (fun acc w => max acc w.natAbs) init ≤ 1
                  from h us.length 0 (Nat.zero_le 1)
                intro n; induction n with
                | zero => intro init hi; exact hi
                | succ n ihn =>
                    intro init hi
                    exact ihn _ (Nat.max_le.mpr ⟨hi, (by decide : (1 : Int).natAbs ≤ 1)⟩)
              have htg_d : tc0GateDepth (tc0Depths st.1) (tc0OrGate us) ≤
                  2 * acc0GateDepth (acc0Depths gs) (.orGate srcs) := by
                dsimp only [tc0OrGate, tc0GateDepth, acc0GateDepth]
                omega
              exact hsingle_step (tc0OrGate us) htg_v htg_fi htg_wt htg_d fun x => by
                rw [tc0OrGate_eval]
                dsimp only [us, ACC0GateOp.eval]
                rw [List.any_map, ← canonBoolSrcs_any hsrcs]
                apply list_any_congr_mem
                intro s hs
                exact heval x s (hsrcs s ((canonBoolSrcs_mem hsrcs s).mp hs))
          | modGate srcs =>
              rw [hg_eq] at hgv hnew_acc_le_max hacc_ds hmax_mono hsingle_step
              have hsrcs : ∀ s ∈ srcs, s < t := by
                simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgv
                exact hgv
              by_cases hm0 : m = 0
              · simp only [hm0, ↓reduceIte]
                obtain ⟨hus_len, hus_lt, hus_dep⟩ := hbool_us srcs hsrcs
                let us := (canonBoolSrcs t srcs).map (fun s => st.2.getD s 0)
                have hus_dep' : us.foldl (fun acc u => max acc ((tc0Depths st.1).getD u 0)) 0 ≤
                    2 * srcs.foldl (fun acc s => max acc ((acc0Depths gs).getD s 0)) 0 := hus_dep
                have htg_v : (tc0OrGate us).valid vc st.1.length = true := by
                  simp only [tc0OrGate, TC0GateOp.valid, List.length_replicate, decide_true,
                    Bool.true_and, List.all_eq_true, decide_eq_true_eq]
                  exact hus_lt
                have htg_fi : tc0GateFanIn (tc0OrGate us) ≤ t + 1 := by
                  have : us.length ≤ t := hus_len
                  dsimp only [tc0OrGate, tc0GateFanIn]; omega
                have htg_wt : match tc0OrGate us with
                    | .ltf _ ws _ => ws.foldl (fun acc w => max acc w.natAbs) 0 ≤ 1
                    | _ => True := by
                  dsimp only [tc0OrGate]
                  suffices h : ∀ (n : Nat) (init : Nat), init ≤ 1 →
                      (List.replicate n (1 : Int)).foldl (fun acc w => max acc w.natAbs) init ≤ 1
                    from h us.length 0 (Nat.zero_le 1)
                  intro n; induction n with
                  | zero => intro init hi; exact hi
                  | succ n ihn =>
                      intro init hi
                      exact ihn _ (Nat.max_le.mpr ⟨hi, (by decide : (1 : Int).natAbs ≤ 1)⟩)
                have htg_d : tc0GateDepth (tc0Depths st.1) (tc0OrGate us) ≤
                    2 * acc0GateDepth (acc0Depths gs) (.modGate srcs) := by
                  dsimp only [tc0OrGate, tc0GateDepth, acc0GateDepth]
                  omega
                subst hm0
                exact hsingle_step (tc0OrGate us) htg_v htg_fi htg_wt htg_d fun x => by
                  rw [tc0OrGate_eval]
                  dsimp only [us, ACC0GateOp.eval]
                  rw [Nat.mod_zero, List.any_map, canonBoolSrcs_any hsrcs]
                  have hany :
                      srcs.any (lookup (tc0EvalGates x st.1 []) ∘ fun s => st.2.getD s 0) =
                        srcs.any (lookup (acc0EvalGates 0 x gs [])) := by
                    apply list_any_congr_mem
                    intro s hs; exact heval x s (hsrcs s hs)
                  rw [hany]
                  apply Bool.eq_iff_iff.mpr
                  rw [List.any_eq_true, decide_eq_true_eq, ne_eq, List.length_eq_zero_iff,
                    List.filter_eq_nil_iff]
                  push Not
                  rfl
              · simp only [hm0, ↓reduceIte]
                by_cases hm1 : m = 1
                · simp only [hm1, ↓reduceIte]
                  subst hm1
                  exact hsingle_step (.const false) rfl (Nat.zero_le _) trivial (Nat.zero_le _)
                    fun x => by simp [ACC0GateOp.eval, TC0GateOp.eval, Nat.mod_one]
                · simp only [hm1, ↓reduceIte]
                  have hm2 : 2 ≤ m := by omega
                  let us := (canonModSrcs m t srcs).map (fun s => st.2.getD s 0)
                  have hus_len : us.length ≤ m * t := by
                    dsimp only [us]; rw [List.length_map]
                    exact canonModSrcs_length_le (by omega) srcs
                  have hus_lt : ∀ u ∈ us, u < st.1.length := by
                    intro u hu
                    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
                    exact hwlt s (canonModSrcs_subset hs).1
                  let μ := srcs.foldl (fun acc s => max acc ((acc0Depths gs).getD s 0)) 0
                  have hus_dep : ∀ u ∈ us, (tc0Depths st.1).getD u 0 ≤ 2 * μ := by
                    intro u hu
                    obtain ⟨s, hs_c, rfl⟩ := List.mem_map.mp hu
                    obtain ⟨hs_lt, hs_mem⟩ := canonModSrcs_subset hs_c
                    have h1 := hwdep s hs_lt
                    have h2 : (acc0Depths gs).getD s 0 ≤ μ := by
                      dsimp only [μ]
                      clear * - hs_mem
                      induction srcs with
                      | nil => cases hs_mem
                      | cons a rest ihr =>
                          dsimp only [List.foldl_cons]
                          rcases List.mem_cons.mp hs_mem with rfl | hmem
                          · suffices hm : ∀ (ys : List Nat) (v : Nat),
                                v ≤ ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) v from
                              Nat.le_trans (Nat.le_max_right 0 _) (hm rest _)
                            intro ys; induction ys with
                            | nil => exact Nat.le_refl
                            | cons b ys ihy =>
                                intro v; exact Nat.le_trans (Nat.le_max_left _ _) (ihy _)
                          · suffices hmono : ∀ (ys : List Nat) {p q : Nat}, p ≤ q →
                                ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) p ≤
                                  ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) q from
                              Nat.le_trans (ihr hmem) (hmono rest (Nat.zero_le _))
                            intro ys; induction ys with
                            | nil => intro _ _ h; exact h
                            | cons b ys ihy =>
                                intro p q h
                                exact ihy (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _),
                                  Nat.le_max_right _ _⟩)
                    omega
                  have hsp := emitModToTC0_spec hm2 st.1 hval us hus_lt (2 * μ) hus_dep
                  let res := emitModToTC0 m st.1.length us
                  have hres_len : res.1.length = 2 * (us.length / m + 1) + 1 := hsp.2.2.1
                  have hdiv_le : us.length / m ≤ t := by
                    have h1 : us.length / m ≤ (m * t) / m := Nat.div_le_div_right hus_len
                    rwa [Nat.mul_div_cancel_left t (by omega)] at h1
                  have hres_g : res.1.length ≤ 2 * G + 3 := by
                    rw [hres_len]; omega
                  -- Wire count of `st.1 ++ res.1`: each of `res.1`'s `≤ 2 * t + 3` gates
                  -- adds `1 + fanIn ≤ 2 * (m * t) + 3`
                  let W_each := 2 * (m * t) + 3
                  have hwc_app : tc0WireCount ⟨vc, st.1 ++ res.1, 0⟩ ≤
                      tc0WireCount ⟨vc, st.1, 0⟩ + res.1.length * W_each := by
                    dsimp only [tc0WireCount]
                    rw [List.foldl_append]
                    have hfi_each : ∀ tg ∈ res.1, 1 + tc0GateFanIn tg ≤ W_each := by
                      intro tg htg
                      have hfi1 : tc0GateFanIn tg ≤ 2 * us.length + 2 := hsp.2.2.2.1 tg htg
                      have hus_l : us.length ≤ m * t := hus_len
                      dsimp only [W_each]
                      clear * - hfi1 hus_l
                      omega
                    suffices h : ∀ (l : List TC0GateOp) (init : Nat),
                        (∀ tg ∈ l, 1 + tc0GateFanIn tg ≤ W_each) →
                        l.foldl (fun acc tg => acc + 1 + tc0GateFanIn tg) init ≤
                          init + l.length * W_each from
                      h res.1 _ hfi_each
                    intro l
                    induction l with
                    | nil => simp
                    | cons tg l ihl =>
                        intro init hl
                        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
                        have htg1 := hl tg List.mem_cons_self
                        have ih1 := ihl (init + 1 + tc0GateFanIn tg)
                          fun u hu => hl u (List.mem_cons_of_mem _ hu)
                        clear * - htg1 ih1
                        omega
                  have hprod_wc : res.1.length * W_each ≤ 6 * m' * (G + 1) ^ 2 := by
                    have hm_le : m ≤ m' := Nat.le_max_left m 2
                    have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
                    have hr_le : res.1.length ≤ 3 * (G + 1) := by rw [hres_len]; omega
                    have hf_le : W_each ≤ 2 * m' * (G + 1) := by
                      have hmt : m * t ≤ m' * G := Nat.mul_le_mul hm_le (by omega)
                      have hmg : m' * G + 2 ≤ m' * (G + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
                      dsimp only [W_each]
                      have h2 : 2 * m' * (G + 1) = 2 * (m' * (G + 1)) := Nat.mul_assoc 2 m' (G + 1)
                      rw [h2]; clear * - hmt hmg; omega
                    calc res.1.length * W_each
                        ≤ (3 * (G + 1)) * (2 * m' * (G + 1)) := Nat.mul_le_mul hr_le hf_le
                      _ = 6 * m' * ((G + 1) * (G + 1)) := by ring
                      _ = 6 * m' * (G + 1) ^ 2 := by rw [Nat.pow_two]
                  have hacc_g : acc0GateDepth (acc0Depths gs) (.modGate srcs) = 1 + μ := rfl
                  dsimp only [Inv]
                  refine ⟨by rw [List.length_append, hwlen, List.length_singleton],
                    by rw [List.length_append, Nat.succ_mul]; exact Nat.add_le_add hglen hres_g,
                    by rw [Nat.succ_mul]; exact Nat.le_trans hwc_app (Nat.add_le_add hwcnt hprod_wc),
                    hsp.2.2.2.2.2.1,
                    ?_, fun j hj => ?_, fun j hj => ?_, fun u hu => ?_, fun x j hj => ?_⟩
                  · dsimp only [TC0Circuit.maxAbsWeight] at hwt ⊢
                    rw [List.foldl_append]
                    suffices h : ∀ (l : List TC0GateOp) (init : Nat), init ≤ 1 →
                        (∀ tg ∈ l, match tg with
                          | .ltf _ ws _ => ws.foldl (fun acc w => max acc w.natAbs) 0 ≤ 1
                          | _ => True) →
                        l.foldl (fun acc tg => match tg with
                          | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
                          | _ => acc) init ≤ 1 from
                      h res.1 _ hwt hsp.2.2.2.2.1
                    intro l
                    induction l with
                    | nil => intro init hi _; exact hi
                    | cons tg l ihl =>
                        intro init hi hl
                        have htg := hl tg List.mem_cons_self
                        cases tg with
                        | ltf _ ws _ =>
                            exact ihl _ (Nat.max_le.mpr ⟨hi, htg⟩)
                              fun u hu => hl u (List.mem_cons_of_mem _ hu)
                        | _ =>
                            exact ihl _ hi fun u hu => hl u (List.mem_cons_of_mem _ hu)
                  · by_cases hjt : j < t
                    · rw [List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (by rw [hwlen]; exact hjt),
                        ← List.getD_eq_getElem?_getD, List.length_append]
                      have := hwlt j hjt; omega
                    · have hjeq : j = t := by omega
                      subst hjeq
                      rw [List.getD_eq_getElem?_getD,
                        List.getElem?_append_right (Nat.le_of_eq hwlen), hwlen, Nat.sub_self,
                        List.getElem?_cons_zero, Option.getD_some]
                      exact hsp.2.1
                  · by_cases hjt : j < t
                    · have hwj_eq : (st.2 ++ [res.2]).getD j 0 = st.2.getD j 0 := by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_append_left (by rw [hwlen]; exact hjt),
                          ← List.getD_eq_getElem?_getD]
                      rw [hwj_eq, tc0Depths_pref st.1 res.1 (hwlt j hjt),
                        acc0Depths_pref_loc gs [.modGate srcs]
                          (by rw [List.length_take_of_le (by omega)]; exact hjt)]
                      exact hwdep j hjt
                    · have hjeq : j = t := by omega
                      subst hjeq
                      have hwj_eq : (st.2 ++ [res.2]).getD j 0 = res.2 := by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_append_right (Nat.le_of_eq hwlen), hwlen, Nat.sub_self,
                          List.getElem?_cons_zero, Option.getD_some]
                      have had_eq : (acc0Depths (gs ++ [.modGate srcs])).getD j 0 = 1 + μ := by
                        rw [hacc_ds, List.getD_eq_getElem?_getD,
                          List.getElem?_append_right (Nat.le_of_eq hacc_dlen), hacc_dlen,
                          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hacc_g]
                      rw [hwj_eq, had_eq]
                      have hd_res : (tc0Depths (st.1 ++ res.1)).getD res.2 0 ≤ 2 * μ + 2 :=
                        hsp.2.2.2.2.2.2.1
                      dsimp only [res, us] at hd_res ⊢
                      omega
                  · have hd_u := hsp.2.2.2.2.2.2.2.1 u hu
                    have hm1_le : (tc0Depths st.1).foldl max 0 ≤
                        2 * (acc0Depths (gs ++ [.modGate srcs])).foldl max 0 := by
                      suffices h : ∀ (l : List Nat) (init B : Nat),
                          init ≤ B → (∀ v ∈ l, v ≤ B) → l.foldl max init ≤ B from
                        h (tc0Depths st.1) 0 _ (Nat.zero_le _) fun v hv =>
                          Nat.le_trans (halldep v hv) (Nat.mul_le_mul_left 2 hmax_mono)
                      intro l; induction l with
                      | nil => intro init B hi _; exact hi
                      | cons a l ihl =>
                          intro init B hi hl
                          exact ihl _ B (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
                            fun v hv => hl v (List.mem_cons_of_mem _ hv)
                    have hm2_le : 2 * μ + 2 ≤
                        2 * (acc0Depths (gs ++ [.modGate srcs])).foldl max 0 := by
                      have := hnew_acc_le_max
                      rw [hacc_g] at this
                      omega
                    exact Nat.le_trans hd_u (Nat.max_le.mpr ⟨hm1_le, hm2_le⟩)
                  · by_cases hjt : j < t
                    · have hwj_eq : (st.2 ++ [res.2]).getD j 0 = st.2.getD j 0 := by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_append_left (by rw [hwlen]; exact hjt),
                          ← List.getD_eq_getElem?_getD]
                      rw [hwj_eq, tc0EvalGates_append,
                        tc0EvalGates_pref x res.1 _
                          (by rw [tc0EvalGates_len]; have := hwlt j hjt; omega),
                        heval x j hjt]
                      dsimp only [acc0EvalGates]
                      rw [List.foldl_append]
                      exact (acc0EvalGates_pref_loc m x [.modGate srcs]
                        (acc0EvalGates m x gs [])
                        (by rw [acc0EvalGates_len_loc, List.length_take_of_le (by omega)]; omega)).symm
                    · have hjeq : j = t := by omega
                      subst hjeq
                      have hwj_eq : (st.2 ++ [res.2]).getD j 0 = res.2 := by
                        rw [List.getD_eq_getElem?_getD,
                          List.getElem?_append_right (Nat.le_of_eq hwlen), hwlen, Nat.sub_self,
                          List.getElem?_cons_zero, Option.getD_some]
                      have h2 : acc0EvalGates m x (gs ++ [.modGate srcs]) [] =
                          acc0EvalGates m x gs [] ++
                            [(ACC0GateOp.modGate srcs).eval m x (acc0EvalGates m x gs [])] := by
                        dsimp only [acc0EvalGates]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                      have hv2_len : (acc0EvalGates m x gs []).length = j := by
                        rw [acc0EvalGates_len_loc, List.length_nil, Nat.zero_add,
                          List.length_take_of_le (by omega)]
                      rw [hwj_eq, hsp.2.2.2.2.2.2.2.2 x, h2]
                      dsimp only [lookup]
                      rw [List.getElem?_append_right (Nat.le_of_eq hv2_len), hv2_len, Nat.sub_self,
                        List.getElem?_cons_zero, Option.getD_some]
                      dsimp only [ACC0GateOp.eval, us]
                      have hflt_map :
                          (((canonModSrcs m j srcs).map (fun s => st.2.getD s 0)).filter
                            (lookup (tc0EvalGates x st.1 []))).length =
                          ((canonModSrcs m j srcs).filter
                            (lookup (acc0EvalGates m x gs []))).length := by
                        rw [List.filter_map, List.length_map]
                        congr 1
                        apply List.filter_congr
                        intro s hs
                        exact heval x s (canonModSrcs_subset hs).1
                      rw [hflt_map, canonModSrcs_filter_mod hsrcs]
    -- Apply `hpref` at `t = G` (`B.gates.take G = B.gates`)
    let final := B.gates.foldl step ([], [])
    have hpG : Inv G B.gates final := by
      have h0 := hpref G (Nat.le_refl G)
      have htakeG : B.gates.take G = B.gates := List.take_length
      rwa [htakeG] at h0
    obtain ⟨hwlen, hglen, hwcnt, hval, hwt, hwlt, _, halldep, heval⟩ := hpG
    have hout_lt : B.output < G := hB.1
    have hfin_pos : 0 < final.1.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (hwlt B.output hout_lt)
    have hfin_ne : final.1.isEmpty = false := by
      cases hf : final.1 with
      | nil => simp [hf] at hfin_pos
      | cons _ _ => rfl
    dsimp only [compileACC0ToTC0]
    change (let final := B.gates.foldl step ([], [])
      let T := if final.1.isEmpty then
        { varCount := B.varCount, gates := [.const false], output := 0 }
      else
        { varCount := B.varCount, gates := final.1, output := final.2.getD B.output 0 }
      T.WellFormed ∧ T.varCount = B.varCount ∧ T.depth ≤ 2 * B.depth ∧
      tc0WireCount T ≤ 6 * m' * (G + 2) ^ 3 ∧ T.maxAbsWeight ≤ 1 ∧
      ∀ x, T.eval x = B.eval x)
    dsimp only
    rw [hfin_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hwlt B.output hout_lt, hval⟩, trivial, ?_, ?_, hwt, fun x => heval x B.output hout_lt⟩
    · dsimp only [TC0Circuit.depth, ACC0Circuit.depth]
      suffices h : ∀ (l : List Nat) (init M : Nat),
          init ≤ M → (∀ u ∈ l, u ≤ M) → l.foldl max init ≤ M from
        h (tc0Depths final.1) 0 _ (Nat.zero_le _) halldep
      intro l; induction l with
      | nil => intro init M hi _; exact hi
      | cons a l ihl =>
          intro init M hi hl
          exact ihl _ M (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
            fun u hu => hl u (List.mem_cons_of_mem _ hu)
    · have hc1 : G * (6 * m' * (G + 1) ^ 2) ≤ 6 * m' * (G + 2) ^ 3 := by
        have h1 : G ≤ G + 2 := by omega
        have h2 : (G + 1) ^ 2 ≤ (G + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc G * (6 * m' * (G + 1) ^ 2)
            = 6 * m' * (G * (G + 1) ^ 2) := by ring
          _ ≤ 6 * m' * ((G + 2) * (G + 2) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
          _ = 6 * m' * (G + 2) ^ 3 := by ring
      exact Nat.le_trans hwcnt hc1
  -- Assemble polynomial bounds across `n`
  let P_A := 6 * m' * (A + 2) ^ 3
  let P_k := 3 * max k 1
  refine ⟨2 * d, P_A, P_k, fun n => compileACC0ToTC0 m (C n),
    fun n => (hcomp (C n) (hwf n)).1,
    fun n => (hcomp (C n) (hwf n)).2.1.trans (hvc n),
    fun n => Nat.le_trans (hcomp (C n) (hwf n)).2.2.1 (Nat.mul_le_mul_left 2 (hdep n)),
    fun n => ?_,
    fun n => ?_,
    fun n x hx => ((hcomp (C n) (hwf n)).2.2.2.2.2 x).trans (hev n x hx)⟩
  · have hk' : 1 ≤ max k 1 := Nat.le_max_right k 1
    have hpow_k : (n + 2) ^ k ≤ (n + 2) ^ max k 1 :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left k 1)
    have h1_pow : 1 ≤ (n + 2) ^ max k 1 := Nat.one_le_pow _ _ (by omega)
    have hG_le : (C n).gates.length + 2 ≤ (A + 2) * (n + 2) ^ max k 1 := by
      have hg := Nat.le_trans (hsz n) (Nat.mul_le_mul_left A hpow_k)
      rw [Nat.add_mul]; omega
    calc tc0WireCount (compileACC0ToTC0 m (C n))
        ≤ 6 * m' * ((C n).gates.length + 2) ^ 3 := (hcomp (C n) (hwf n)).2.2.2.1
      _ ≤ 6 * m' * ((A + 2) * (n + 2) ^ max k 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG_le 3)
      _ = 6 * m' * (A + 2) ^ 3 * (n + 2) ^ (3 * max k 1) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  · have hwt1 := (hcomp (C n) (hwf n)).2.2.2.2.1
    have hpos : 1 ≤ P_A * (n + 2) ^ P_k := by
      dsimp only [P_A]
      have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
      have hA3 : 1 ≤ (A + 2) ^ 3 := Nat.pow_pos (by omega)
      have hn_p : 1 ≤ (n + 2) ^ P_k := Nat.pow_pos (by omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) hA3) hn_p
    exact Nat.le_trans hwt1 hpos

/-- **Unconditional Containment `InACC0 m ⊆ InTC0` (`inACC0_implies_inTC0`):**
Every `InACC0 m` language belongs to `InTC0`. -/
theorem inACC0_implies_inTC0 {m : Nat} {L : Word → Bool} (hL : InACC0 m L) : InTC0 L :=
  inTC0Wires_implies_inTC0 (inACC0_implies_inTC0Wires hL)

end PNP.TC0SizeHierarchyAndBarrierBridge
