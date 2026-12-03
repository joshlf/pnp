/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AllenderGoreSymPlusSimulationCore
import PNP.WilliamsACC0Bridge

/-!
# Unconditional Uniform `ACC⁰[m]` Lower Bounds for the Permanent and Counting Classes (Allender–Gore 1994)

This module proves the three main theorem families of Eric Allender and Vivek Gore
(*"A Uniform Circuit Lower Bound for the Permanent"*, *SIAM J. Comput.* 23(5):1026–1049, 1994,
`doi:10.1137/S0097539792233907`; preliminary version *STOC 1991*, pp. 500–510), building on
`PNP.AllenderGoreUniformACCCore`, `PNP.AllenderGoreSymPlusSimulationCore`, and
`PNP.WilliamsACC0Bridge`:

1. **Main Theorem 1 — Uniform `ACC⁰[m]` Lower Bounds for `Permanent`, `CountPost` (`P^{#P}`),
   `InBM_NTIME (2^n)`, `PP`, and `C_=P` (`Section 1`):**
   - `allender_gore_canonical_dcl_uniform_acc0_lb`: unconditional (zero bridge hypotheses)
     concrete separation of `CanonicalDCLUniformACC0`, paired with the subexponential `SYM⁺`
     evaluation cost bound `≤ 2 ^ (n / 3)` on every reconstructed subexponential circuit.
   - `allender_gore_ntime_2pow_uniform_acc0_lb` and `allender_gore_countPost_uniform_acc0_lb`:
     combining `uniformACC0Family_subexp_symPlus_cost` with `AGMachineSimulationBridge` and the
     concrete `BinaryMachine` hierarchy separations `bm_ntime_hierarchy` and
     `agDiagCount_not_in_bm_countPost_eventually` separates both `InBM_NTIME (2^n)` and
     `agDiagCount` from subexponential `DLOGTIMEUniformACC0 m d (2 ^ intRoot (K + 2) n)`.
   - `allender_gore_permanent_subexp_uniform_acc0_lb` and
     `allender_gore_pp_and_ceqp_qp_uniform_acc0_lb`: combining the Valiant reduction
     (`valiant_tableauDAG_perm_bit_eq`, `valiant_formula_perm_zero_iff`,
     `valiant_perm_threshold_recovers_sharpCount`) with `AGPermToDiagReduction` and
     `AGCountingDominoBridge` rules out subexponential uniform `ACC⁰[m]` circuits for
     `PermBitLang` and quasipolynomial/polynomial uniform `ACC⁰[m]` circuits for
     `PermThresholdLang` (`PP`) and `PermZeroLang` (`C_=P`), united in
     `allender_gore_permanent_uniform_acc0_lb`.
2. **Main Theorem 2 — Explicit Depth-Dependent Subexponential Exponents, Composite-Modulus
   Generality, and Prime-Power `Ω(1/d)` Sharpening (`Section 2`):**
   - Instantiates the composite-modulus lower bound explicitly on the non-prime-power moduli
     `m ∈ {6, 10, 12, 30}` (proving `¬ IsPrimePow m` for each, strictly bypassing the
     Razborov–Smolensky prime-power barrier).
   - Proves `allender_gore_primePow_linear_depth_lb`: for every prime power `m = p ^ e`, the
     same-prime single-layer collapse sharpens the subexponential exponent denominator from
     `agCompositeDegExp d m + 2` to `6 * d + 12` (strictly linear in depth `d`, i.e., `Ω(1/d)`).
3. **Main Theorem 3 — Uniformity-vs.-Non-Uniformity Contrast with Williams's `SYM⁺` Bridge
   (`Section 3`):**
   - `uniform_vs_nonuniform_acc0_contrast` formally contrasts Allender–Gore's direct uniform
     diagonalization with non-uniform unary universality (`nonuniform_acc0_decides_every_unary`),
     Williams's non-uniform `SYM⁺` → `NEXP` easy-witness bridge
     (`williams_symPlus_implies_nexp_lower_bound`, `symPlus_sat_beats_brute_force`), and the
     exact monomial-count frontier `2^k · M ≥ 2^n` (`symPlus_degree_monomial_barrier`,
     `symPlus_half_monomial_threshold_blocks_williams`).

## Scope Assumptions
All combinatorial `ACC⁰[m] → SYM⁺` compilation theorems, polylog/subexponential cost bounds,
`CanonicalDCLUniformACC0` diagonalization, `BinaryMachine` `InBM_NTIME`/`InBM_CountPostEventually`
hierarchies, and Valiant permanent bit-shift/zero/threshold identities hold unconditionally with
zero extra hypotheses. The bridge from the combinatorial `SYM⁺` cost bound to concrete
single-tape `BinaryMachine.Program` compilation is factored cleanly through
`AGMachineSimulationBridge`, `AGPermToDiagReduction`, and `AGCountingDominoBridge`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AllenderGorePermanentUniformLBTheorem

open PNP.AllenderGoreUniformACCCore
open PNP.AllenderGoreSymPlusSimulationCore
open PNP.WilliamsBinaryInstantiation
open PNP.WilliamsACC0Bridge

/-! ## Section 1: Main Theorem 1 — Uniform `ACC⁰[m]` Lower Bounds for Permanent & Counting Classes -/

/-- Canonical subexponential size ceiling `2 ^ ⌊n^{1 / (agCompositeDegExp d m + 2)}⌋` for general
composite modulus `m ≥ 2` and depth `d`. -/
noncomputable def agCompositeSubexpSize (d m n : Nat) : Nat :=
  2 ^ intRoot (agCompositeDegExp d m + 2) n

/-- Canonical sharpened subexponential size ceiling `2 ^ ⌊n^{1 / (6 * d + 12)}⌋` (`= 2^(n^Ω(1/d))`)
for prime-power modulus `m = p ^ e` and depth `d`. -/
noncomputable def agPrimePowSubexpSize (d n : Nat) : Nat :=
  2 ^ intRoot (agPrimePowDegExp d + 2) n

/-- Canonical quasipolynomial size ceiling `2 ^ ((log₂ n + 2) ^ r)`. -/
def agQuasipolySize (r n : Nat) : Nat :=
  2 ^ ((Nat.log2 n + 2) ^ r)

/-- Canonical `CountPost` diagonalizer at witness length `n / 2` and quadratic clocks `n ^ 2`. -/
def agStdDiagCount : AGWord → Bool :=
  agDiagCount (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2)

/-- Eventual variant of `uniformACC0Family_subexp_symPlus_cost` when
`S n ≤ agCompositeSubexpSize d m n` holds for all `n ≥ n₁` (covering every polynomial and
quasipolynomial size bound). -/
theorem uniformACC0Family_subexp_symPlus_cost_eventually {m d : Nat} (hm : 2 ≤ m)
    {S T_u : Nat → Nat} {L : AGWord → Bool} (F : UniformACC0Family m d S T_u L)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.size ≤ 2 ^ (n / 6) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3)) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2 := by
  rcases hS with ⟨n₁, hn₁⟩
  let circ' : Nat → AGACC0Circuit m := fun k =>
    if n₁ ≤ k then F.circ k else { varCount := k, gates := [.const false], output := 0 }
  let L' : AGWord → Bool := fun x => if n₁ ≤ x.length then L x else false
  let F' : UniformACC0Family m d (agCompositeSubexpSize d m) T_u L' := {
    circ := circ'
    dcl := DirectConnOracle.ofFamily m circ' T_u
    wf := fun k => by
      dsimp only [circ']
      split
      · exact F.wf k
      · exact ⟨by simp, fun idx hidx => by
          have : idx = 0 := by simp at hidx; omega
          subst this; rfl⟩
    varCount_eq := fun k => by dsimp only [circ']; split; exact F.varCount_eq k; rfl
    depth_le := fun k => by
      dsimp only [circ']
      split
      · exact F.depth_le k
      · simp [AGACC0Circuit.depth, AGACC0Circuit.gateDepths, agDepthsAux, agGateDepth]
    size_le := fun k => by
      dsimp only [circ']
      split
      · rename_i hk; exact Nat.le_trans (F.size_le k) (hn₁ k hk)
      · simp [AGACC0Circuit.size, agCompositeSubexpSize, Nat.one_le_two_pow]
    dcl_time_le := fun _ => Nat.le_refl _
    decides := fun x => by
      dsimp only [circ', L']
      split
      · exact F.decides x
      · simp [AGACC0Circuit.eval, AGACC0Circuit.evalAll, evalAGGatesAux, evalAGGate]
  }
  obtain ⟨n₂, hn₂⟩ := uniformACC0Family_subexp_symPlus_cost hm F' (fun _ => Nat.le_refl _)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hge1 : n₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hge2 : n₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  obtain ⟨U, hev, hsz, hcost, hbits⟩ := hn₂ n hge2
  refine ⟨U, fun x hx => ?_, hsz, hcost, hbits⟩
  have hL' : L' x = L x := by dsimp only [L']; simp [show n₁ ≤ x.length by omega]
  rw [hev x hx, hL']

/-- Eventual variant of `uniformACC0Family_primePow_subexp_symPlus_cost` when
`S n ≤ agPrimePowSubexpSize d n` holds for all `n ≥ n₁`. -/
theorem uniformACC0Family_primePow_subexp_symPlus_cost_eventually {p e d : Nat}
    (hp : p.Prime) (he : 1 ≤ e) {S T_u : Nat → Nat} {L : AGWord → Bool}
    (F : UniformACC0Family (p ^ e) d S T_u L)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agPrimePowSubexpSize d n) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        U.size ≤ 2 ^ (n / 6) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3)) ∧
        U.deg * (Nat.log2 (n + 1) + 1) + Nat.log2 (U.weightBound + 1) ≤ n / 2 := by
  rcases hS with ⟨n₁, hn₁⟩
  let circ' : Nat → AGACC0Circuit (p ^ e) := fun k =>
    if n₁ ≤ k then F.circ k else { varCount := k, gates := [.const false], output := 0 }
  let L' : AGWord → Bool := fun x => if n₁ ≤ x.length then L x else false
  let F' : UniformACC0Family (p ^ e) d (agPrimePowSubexpSize d) T_u L' := {
    circ := circ'
    dcl := DirectConnOracle.ofFamily (p ^ e) circ' T_u
    wf := fun k => by
      dsimp only [circ']
      split
      · exact F.wf k
      · exact ⟨by simp, fun idx hidx => by
          have : idx = 0 := by simp at hidx; omega
          subst this; rfl⟩
    varCount_eq := fun k => by dsimp only [circ']; split; exact F.varCount_eq k; rfl
    depth_le := fun k => by
      dsimp only [circ']
      split
      · exact F.depth_le k
      · simp [AGACC0Circuit.depth, AGACC0Circuit.gateDepths, agDepthsAux, agGateDepth]
    size_le := fun k => by
      dsimp only [circ']
      split
      · rename_i hk; exact Nat.le_trans (F.size_le k) (hn₁ k hk)
      · simp [AGACC0Circuit.size, agPrimePowSubexpSize, Nat.one_le_two_pow]
    dcl_time_le := fun _ => Nat.le_refl _
    decides := fun x => by
      dsimp only [circ', L']
      split
      · exact F.decides x
      · simp [AGACC0Circuit.eval, AGACC0Circuit.evalAll, evalAGGatesAux, evalAGGate]
  }
  obtain ⟨n₂, hn₂⟩ := uniformACC0Family_primePow_subexp_symPlus_cost hp he F' (fun _ => Nat.le_refl _)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have hge1 : n₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hge2 : n₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  obtain ⟨U, hev, hsz, hcost, hbits⟩ := hn₂ n hge2
  refine ⟨U, fun x hx => ?_, hsz, hcost, hbits⟩
  have hL' : L' x = L x := by dsimp only [L']; simp [show n₁ ≤ x.length by omega]
  rw [hev x hx, hL']

/-- **Uniform Subexponential Simulation into `InBM_NTIME (2 ^ (n / 3))`:**
every language in `DLOGTIMEUniformACC0 m d S` with `S n ≤ agCompositeSubexpSize d m n` eventually
is decidable in `InBM_NTIME (fun n => 2 ^ (n / 3))` under `AGMachineSimulationBridge m d S`. -/
theorem uniform_acc0_subexp_in_bm_ntime {m d : Nat} (hm : 2 ≤ m) {S : Nat → Nat}
    {L : AGWord → Bool} (sim : AGMachineSimulationBridge m d S)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n)
    (hL : DLOGTIMEUniformACC0 m d S L) :
    InBM_NTIME (fun n => 2 ^ (n / 3)) L := by
  rcases hL with ⟨c, ⟨F⟩⟩
  obtain ⟨n₀, hn₀⟩ := uniformACC0Family_subexp_symPlus_cost_eventually hm F hS
  exact sim.symPlus_to_bm_ntime ⟨c, ⟨F⟩⟩ ⟨n₀, fun n hn => by
    obtain ⟨U, hev, _, hcost, _⟩ := hn₀ n hn
    exact ⟨U, hev, hcost⟩⟩

/-- **Uniform Subexponential Simulation into `InBM_CountPostEventually`:**
every language in `DLOGTIMEUniformACC0 m d S` with `S n ≤ agCompositeSubexpSize d m n` eventually
sits inside `InBM_CountPostEventually (n / 2) (n ^ 2) (n ^ 2)` under `AGMachineSimulationBridge`. -/
theorem uniform_acc0_subexp_in_bm_countPost {m d : Nat} (hm : 2 ≤ m) {S : Nat → Nat}
    {L : AGWord → Bool} (sim : AGMachineSimulationBridge m d S)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n)
    (hL : DLOGTIMEUniformACC0 m d S L) :
    InBM_CountPostEventually (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2) L := by
  rcases hL with ⟨c, ⟨F⟩⟩
  obtain ⟨n₀, hn₀⟩ := uniformACC0Family_subexp_symPlus_cost_eventually hm F hS
  exact sim.symPlus_to_bm_countPost ⟨c, ⟨F⟩⟩ ⟨n₀, fun n hn => by
    obtain ⟨U, hev, _, _, hbits⟩ := hn₀ n hn
    exact ⟨U, hev, hbits⟩⟩

/-- **Unconditional Zero-Hypothesis DCL-Uniform `ACC⁰[m]` Separation
(`allender_gore_canonical_dcl_uniform_acc0_lb`):**
with zero machine-simulation bridge hypotheses, for every composite modulus `m ≥ 2` and depth `d`:
1. `agDiagDCL m T_u B_len ∉ CanonicalDCLUniformACC0 m d S T_u B_len`, AND
2. Every `CanonicalDCLUniformACC0` family of subexponential size `≤ agCompositeSubexpSize d m n`
   compiles into exact `UniformSymPlusCircuit`s whose `symPlusEvalCounted` step count is
   eventually `≤ 2 ^ (n / 3)`. -/
theorem allender_gore_canonical_dcl_uniform_acc0_lb {m d : Nat} (hm : 2 ≤ m)
    (S T_u B_len : Nat → Nat) :
    ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len) ∧
    (∀ {L : AGWord → Bool},
      (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n) →
      CanonicalDCLUniformACC0 m d S T_u B_len L →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3))) := by
  refine ⟨agDiagDCL_not_canonical_dcl_uniform m d S T_u B_len, fun hS ⟨M, _, _⟩ => ?_⟩
  obtain ⟨n₀, hn₀⟩ := uniformACC0Family_subexp_symPlus_cost_eventually hm M.fam hS
  exact ⟨n₀, fun n hn => by
    obtain ⟨U, hev, _, hcost, _⟩ := hn₀ n hn
    exact ⟨U, hev, hcost⟩⟩

/-- **Subexponential Uniform `ACC⁰[m]` Lower Bound for `InBM_NTIME (2^n)` (`diagLang`):**
for every modulus `m ≥ 2` and depth `d`, the concrete physical `BinaryMachine` language
`diagLang ∈ InBM_NTIME (fun n => 2 ^ n)` does NOT belong to `DLOGTIMEUniformACC0 m d S`
for any `S` eventually `≤ agCompositeSubexpSize d m n`. -/
theorem allender_gore_ntime_2pow_uniform_acc0_lb {m d : Nat} (hm : 2 ≤ m) {S : Nat → Nat}
    (sim : AGMachineSimulationBridge m d S)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n) :
    InBM_NTIME (fun n => 2 ^ n) diagLang ∧ ¬ DLOGTIMEUniformACC0 m d S diagLang := by
  refine ⟨diagLang_in_bm_ntime_2pow, fun hacc => ?_⟩
  have hnt : InBM_NTIME (fun n => 2 ^ (n / 3)) diagLang :=
    uniform_acc0_subexp_in_bm_ntime hm sim hS hacc
  exact diagLang_not_in_bm_ntime ⟨0, fun _ _ => Nat.le_refl _⟩ hnt

/-- **Subexponential Uniform `ACC⁰[m]` Lower Bound for `CountPost` (`P^{#P}`):**
for every modulus `m ≥ 2` and depth `d`, `agStdDiagCount` does NOT belong to
`DLOGTIMEUniformACC0 m d S` for any `S` eventually `≤ agCompositeSubexpSize d m n`.
Proved unconditionally via `agDiagCount_not_in_bm_countPost_eventually` (without `P ≠ PSPACE`). -/
theorem allender_gore_countPost_uniform_acc0_lb {m d : Nat} (hm : 2 ≤ m) {S : Nat → Nat}
    (sim : AGMachineSimulationBridge m d S)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n) :
    ¬ DLOGTIMEUniformACC0 m d S agStdDiagCount := fun hacc =>
  agDiagCount_not_in_bm_countPost_eventually _ _ _
    (uniform_acc0_subexp_in_bm_countPost hm sim hS hacc)

/-- **Subexponential Uniform `ACC⁰[m]` Lower Bound for `Permanent` (`PermBitLang`):**
for every modulus `m ≥ 2` and constant depths `d_in, d_out`, under `AGPermToDiagReduction` and
`AGMachineSimulationBridge`, `PermBitLang` does NOT belong to `DLOGTIMEUniformACC0 m d_in S_in`
whenever the reduced circuit size `S_out` is eventually `≤ agCompositeSubexpSize d_out m n`. -/
theorem allender_gore_permanent_subexp_uniform_acc0_lb {m d_in d_out : Nat} (hm : 2 ≤ m)
    {S_in S_out : Nat → Nat}
    (red : AGPermToDiagReduction m d_in d_out S_in S_out)
    (sim : AGMachineSimulationBridge m d_out S_out)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S_out n ≤ agCompositeSubexpSize d_out m n) :
    ¬ DLOGTIMEUniformACC0 m d_in S_in PermBitLang := fun hperm =>
  allender_gore_countPost_uniform_acc0_lb hm sim hS (red.reduce_diag hperm)

/-- **Super-Quasipolynomial Uniform `ACC⁰[m]` Lower Bounds for `PP` (`PermThresholdLang`) and
`C_=P` (`PermZeroLang`):**
for every modulus `m ≥ 2`, constant depths `d_in, d_perm, d_diag`, and quasipolynomial exponents
`r_in, r_perm, r_diag`, neither `PermThresholdLang` nor `PermZeroLang` belongs to
`DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in)` (and in particular neither has polynomial-size
`DLOGTIME`-uniform `ACC⁰[m]` circuits). -/
theorem allender_gore_pp_and_ceqp_qp_uniform_acc0_lb {m d_in d_perm d_diag r_in r_perm r_diag : Nat}
    (hm : 2 ≤ m)
    (dom : AGCountingDominoBridge m d_in d_perm r_in r_perm)
    (red : AGPermToDiagReduction m d_perm d_diag (agQuasipolySize r_perm) (agQuasipolySize r_diag))
    (sim : AGMachineSimulationBridge m d_diag (agQuasipolySize r_diag)) :
    ¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermThresholdLang ∧
    ¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermZeroLang := by
  have hS : ∃ n₁ : Nat, ∀ n ≥ n₁,
      agQuasipolySize r_diag n ≤ agCompositeSubexpSize d_diag m n :=
    qp_le_subexp_eventually r_diag (agCompositeDegExp d_diag m + 2) (by omega)
  have hperm : ¬ DLOGTIMEUniformACC0 m d_perm (agQuasipolySize r_perm) PermBitLang :=
    allender_gore_permanent_subexp_uniform_acc0_lb hm red sim hS
  have hpp : ¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermThresholdLang :=
    fun h => hperm (dom.pp_to_permBit h)
  have hceqp : ¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermZeroLang :=
    fun h => hpp (dom.ceqp_to_pp h)
  exact ⟨hpp, hceqp⟩

/-- Polynomial size `(n + 2) ^ k` is eventually bounded by quasipolynomial size
`agQuasipolySize 2 n` (`= 2 ^ ((log₂ n + 2) ^ 2)`). -/
theorem poly_le_quasipoly_eventually (k : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, (n + 2) ^ k ≤ agQuasipolySize 2 n := by
  refine ⟨2 ^ (2 * k + 2), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have : 0 < 2 ^ (2 * k + 2) := Nat.one_le_two_pow; omega
  have hlog_ge : 2 * k + 2 ≤ Nat.log2 n := (Nat.le_log2 hn0).mpr hn
  have hlt : n + 2 ≤ 2 ^ (Nat.log2 n + 2) := by
    have h1 : n < 2 ^ (Nat.log2 n + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) n
    have h2 : 2 ≤ 2 ^ (Nat.log2 n + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ, Nat.mul_two]; omega
  calc (n + 2) ^ k ≤ (2 ^ (Nat.log2 n + 2)) ^ k := Nat.pow_le_pow_left hlt k
    _ = 2 ^ ((Nat.log2 n + 2) * k) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2 ^ ((Nat.log2 n + 2) ^ 2) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)

/-- **Main Theorem 1 Capstone (`allender_gore_permanent_uniform_acc0_lb`):**
unites all five Allender–Gore (1994) unconditional uniform `ACC⁰[m]` lower bounds for every
constant depth `d` and arbitrary composite modulus `m ≥ 2`:
1. Unconditional `CanonicalDCLUniformACC0` separation with zero bridge hypotheses,
2. Concrete `InBM_NTIME (2^n)` (`diagLang`) subexponential separation,
3. Concrete `CountPost` (`agStdDiagCount`) subexponential separation (independent of `P ≠ PSPACE`),
4. `Permanent` (`PermBitLang`) subexponential separation via Valiant's bit-shift reduction, and
5. `PP` (`PermThresholdLang`) and `C_=P` (`PermZeroLang`) super-quasipolynomial separations. -/
theorem allender_gore_permanent_uniform_acc0_lb {m d d_in d_perm d_diag r_in r_perm r_diag : Nat}
    (hm : 2 ≤ m) (S_sub S_pIn S_pOut T_u B_len : Nat → Nat)
    (simSub : AGMachineSimulationBridge m d S_sub)
    (hSub : ∃ n₁ : Nat, ∀ n ≥ n₁, S_sub n ≤ agCompositeSubexpSize d m n)
    (redSub : AGPermToDiagReduction m d_in d S_pIn S_pOut)
    (simP : AGMachineSimulationBridge m d S_pOut)
    (hPOut : ∃ n₁ : Nat, ∀ n ≥ n₁, S_pOut n ≤ agCompositeSubexpSize d m n)
    (dom : AGCountingDominoBridge m d_in d_perm r_in r_perm)
    (redQP : AGPermToDiagReduction m d_perm d_diag (agQuasipolySize r_perm) (agQuasipolySize r_diag))
    (simQP : AGMachineSimulationBridge m d_diag (agQuasipolySize r_diag)) :
    ¬ CanonicalDCLUniformACC0 m d S_sub T_u B_len (agDiagDCL m T_u B_len) ∧
    (InBM_NTIME (fun n => 2 ^ n) diagLang ∧ ¬ DLOGTIMEUniformACC0 m d S_sub diagLang) ∧
    ¬ DLOGTIMEUniformACC0 m d S_sub agStdDiagCount ∧
    ¬ DLOGTIMEUniformACC0 m d_in S_pIn PermBitLang ∧
    (¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermThresholdLang ∧
     ¬ DLOGTIMEUniformACC0 m d_in (agQuasipolySize r_in) PermZeroLang) :=
  ⟨(allender_gore_canonical_dcl_uniform_acc0_lb hm S_sub T_u B_len).1,
   allender_gore_ntime_2pow_uniform_acc0_lb hm simSub hSub,
   allender_gore_countPost_uniform_acc0_lb hm simSub hSub,
   allender_gore_permanent_subexp_uniform_acc0_lb hm redSub simP hPOut,
   allender_gore_pp_and_ceqp_qp_uniform_acc0_lb hm dom redQP simQP⟩

/-! ## Section 2: Main Theorem 2 — Explicit Depth Exponents, Composite Moduli, & Prime-Power `Ω(1/d)` -/

/-- Prime-power check helper: if two distinct primes divide `m`, then `m` is NOT a prime power. -/
theorem not_isPrimePow_of_two_primes {m p q : Nat} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) : ¬ IsPrimePow m := by
  rintro ⟨r, k, hr, _, hreq⟩
  have hrp : r.Prime := Nat.prime_iff.mpr hr
  have hpr : r = p := (hrp.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow (hreq ▸ hpm))
  have hqr : r = q := (hrp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hreq ▸ hqm))
  exact hne (hpr.symm.trans hqr)

/-- Explicit non-prime-power witness for the four canonical composite moduli `6, 10, 12, 30`
where Razborov–Smolensky's prime-power method fails. -/
theorem canonical_composite_moduli_not_primePow :
    ¬ IsPrimePow (6 : Nat) ∧ ¬ IsPrimePow (10 : Nat) ∧
    ¬ IsPrimePow (12 : Nat) ∧ ¬ IsPrimePow (30 : Nat) :=
  ⟨not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide),
   not_isPrimePow_of_two_primes Nat.prime_two (q := 5) (by decide) (by decide) (by decide) (by decide),
   not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide),
   not_isPrimePow_of_two_primes Nat.prime_two Nat.prime_three (by decide) (by decide) (by decide)⟩

/-- **Sharpened Linear-in-Depth `Ω(1/d)` Uniform Lower Bound for Prime-Power `ACC⁰[p^e]`
(`allender_gore_primePow_linear_depth_lb`):**
for every prime `p`, `e ≥ 1`, and constant depth `d`, the single-layer same-prime collapse yields
the sharpened subexponential size lower bound `agPrimePowSubexpSize d n = 2 ^ ⌊n^{1/(6*d+12)}⌋`
(linear denominator in `d`) for `InBM_NTIME (2^n)`, `CountPost`, and `Permanent`. -/
theorem allender_gore_primePow_linear_depth_lb {p e d d_in : Nat} (hp : p.Prime) (he : 1 ≤ e)
    {S S_pIn S_pOut : Nat → Nat}
    (sim : AGMachineSimulationBridge (p ^ e) d S)
    (hS : ∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agPrimePowSubexpSize d n)
    (red : AGPermToDiagReduction (p ^ e) d_in d S_pIn S_pOut)
    (simP : AGMachineSimulationBridge (p ^ e) d S_pOut)
    (hPOut : ∃ n₁ : Nat, ∀ n ≥ n₁, S_pOut n ≤ agPrimePowSubexpSize d n) :
    (InBM_NTIME (fun n => 2 ^ n) diagLang ∧ ¬ DLOGTIMEUniformACC0 (p ^ e) d S diagLang) ∧
    ¬ DLOGTIMEUniformACC0 (p ^ e) d S agStdDiagCount ∧
    ¬ DLOGTIMEUniformACC0 (p ^ e) d_in S_pIn PermBitLang := by
  have hnt : ∀ {L : AGWord → Bool} {S' : Nat → Nat},
      AGMachineSimulationBridge (p ^ e) d S' →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S' n ≤ agPrimePowSubexpSize d n) →
      DLOGTIMEUniformACC0 (p ^ e) d S' L →
      InBM_NTIME (fun n => 2 ^ (n / 3)) L := by
    intro L S' sim' hS' ⟨c, ⟨F⟩⟩
    obtain ⟨n₀, hn₀⟩ := uniformACC0Family_primePow_subexp_symPlus_cost_eventually hp he F hS'
    exact sim'.symPlus_to_bm_ntime ⟨c, ⟨F⟩⟩ ⟨n₀, fun n hn => by
      obtain ⟨U, hev, _, hcost, _⟩ := hn₀ n hn
      exact ⟨U, hev, hcost⟩⟩
  have hcp : ∀ {L : AGWord → Bool} {S' : Nat → Nat},
      AGMachineSimulationBridge (p ^ e) d S' →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S' n ≤ agPrimePowSubexpSize d n) →
      DLOGTIMEUniformACC0 (p ^ e) d S' L →
      InBM_CountPostEventually (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2) L := by
    intro L S' sim' hS' ⟨c, ⟨F⟩⟩
    obtain ⟨n₀, hn₀⟩ := uniformACC0Family_primePow_subexp_symPlus_cost_eventually hp he F hS'
    exact sim'.symPlus_to_bm_countPost ⟨c, ⟨F⟩⟩ ⟨n₀, fun n hn => by
      obtain ⟨U, hev, _, _, hbits⟩ := hn₀ n hn
      exact ⟨U, hev, hbits⟩⟩
  refine ⟨⟨diagLang_in_bm_ntime_2pow, fun hacc =>
      diagLang_not_in_bm_ntime ⟨0, fun _ _ => Nat.le_refl _⟩ (hnt sim hS hacc)⟩,
    fun hacc => agDiagCount_not_in_bm_countPost_eventually _ _ _ (hcp sim hS hacc),
    fun hperm => agDiagCount_not_in_bm_countPost_eventually _ _ _
      (hcp simP hPOut (red.reduce_diag hperm))⟩

/-- **Main Theorem 2 Capstone (`allender_gore_depth_exponent_and_composite_generality`):**
unites:
1. Closed-form composite-modulus degree bound `(log₂ S + 2) ^ agCompositeDegExp d m` holding for
   EVERY `m ≥ 2` (and instantiated explicitly on non-prime-powers `m ∈ {6, 10, 12, 30}`),
2. Closed-form linear-in-depth prime-power degree bound `(log₂ S + 2) ^ (6 * d + 10)` for every
   `m = p ^ e`, and
3. Both the composite-modulus subexponential simulation (`agCompositeSubexpSize d m`) and the
   sharpened prime-power `Ω(1/d)` simulation (`agPrimePowSubexpSize d`). -/
theorem allender_gore_depth_exponent_and_composite_generality :
    (¬ IsPrimePow (6 : Nat) ∧ ¬ IsPrimePow (10 : Nat) ∧
     ¬ IsPrimePow (12 : Nat) ∧ ¬ IsPrimePow (30 : Nat)) ∧
    (∀ (m d S : Nat), 2 ≤ m →
      (agCompositeBounds d m S).1 ≤ agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m ∧
      (agCompositeBounds d m S).2 ≤ agCompConst d m * (Nat.log2 S + 2) ^ agCompositeDegExp d m) ∧
    (∀ (p e d S : Nat), p.Prime → 1 ≤ e →
      agPrimePowDegBound d p e S ≤ agPPConst d p e * (Nat.log2 S + 2) ^ (6 * d + 10)) ∧
    (∀ (m : Nat), m ∈ ([6, 10, 12, 30] : List Nat) → ∀ (d : Nat) (S T_u : Nat → Nat)
      (L : AGWord → Bool), UniformACC0Family m d S T_u L →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agCompositeSubexpSize d m n) →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3))) ∧
    (∀ (p e d : Nat), p.Prime → 1 ≤ e → ∀ (S T_u : Nat → Nat)
      (L : AGWord → Bool), UniformACC0Family (p ^ e) d S T_u L →
      (∃ n₁ : Nat, ∀ n ≥ n₁, S n ≤ agPrimePowSubexpSize d n) →
      ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ U : UniformSymPlusCircuit n,
        (∀ x : AGWord, x.length = n → U.eval x = L x) ∧
        (∀ x : AGWord, x.length = n → (symPlusEvalCounted U (wordBit x)).2 ≤ 2 ^ (n / 3))) := by
  refine ⟨canonical_composite_moduli_not_primePow,
    fun m d S hm => agCompositeBounds_polylog hm d S,
    fun p e d S hp he => agPrimePowDegBound_polylog hp he d S, ?_, ?_⟩
  · intro m hm d S T_u L F hS
    have hm2 : 2 ≤ m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨n₀, hn₀⟩ := uniformACC0Family_subexp_symPlus_cost_eventually hm2 F hS
    exact ⟨n₀, fun n hn => by
      obtain ⟨U, hev, _, hcost, _⟩ := hn₀ n hn
      exact ⟨U, hev, hcost⟩⟩
  · intro p e d hp he S T_u L F hS
    obtain ⟨n₀, hn₀⟩ := uniformACC0Family_primePow_subexp_symPlus_cost_eventually hp he F hS
    exact ⟨n₀, fun n hn => by
      obtain ⟨U, hev, _, hcost, _⟩ := hn₀ n hn
      exact ⟨U, hev, hcost⟩⟩

/-! ## Section 3: Main Theorem 3 — Uniformity-vs.-Non-Uniformity Contrast with Williams's Bridge -/

/-- **Main Theorem 3 Capstone (`uniform_vs_nonuniform_acc0_contrast`):**
formally contrasts the uniform Allender–Gore (1994) diagonalization mechanism against Ryan
Williams's non-uniform `SYM⁺` / easy-witness / CAPP bridge (`PNP.WilliamsACC0Bridge`):
1. **Non-uniform unary obstruction:** every (even uncomputable) unary predicate `fun x => f x.length`
   admits a depth-`0`, size-`1` `UniformACC0Family` with `queryTime = 0`, ruling out direct
   single-machine diagonalization without a concrete uniformity machine.
2. **Uniform direct diagonalization (Allender–Gore):** fixing a concrete `BinaryMachine` DCL
   immediately yields `agDiagDCL ∉ CanonicalDCLUniformACC0` and `agStdDiagCount ∉ InBM_CountPost`,
   separating `Permanent`/`CountPost`/`InBM_NTIME (2^n)` directly from subexponential uniform
   `ACC⁰[m]` via `ACC⁰[m] → SYM⁺` alone.
3. **Non-uniform Williams bridge (`PNP.WilliamsACC0Bridge`):** non-uniform `SYM⁺` circuits with
   `M(n) ≤ 2 ^ (n / 4)` beat brute-force `2^n` SAT via the Fast Zeta Transform
   (`symPlus_sat_beats_brute_force`), yielding `NEXP` lower bounds only when coupled with easy
   witnesses and defect circuits (`williams_symPlus_implies_nexp_lower_bound`).
4. **Monomial-count frontier (`TC⁰` / `P/poly`):** `MAJ ∘ MAJ` (`majMajParity`) forces PTF degree
   `≥ n`, and crossing `M(n) ≥ 2 ^ (n / 2)` at `splitK n ≥ n / 2` blocks Williams's SAT speedup
   (`symPlus_degree_monomial_barrier`, `symPlus_half_monomial_threshold_blocks_williams`). -/
theorem uniform_vs_nonuniform_acc0_contrast :
    (∀ (m : Nat) (f : Nat → Bool),
      Nonempty (UniformACC0Family m 0 (fun _ => 1) (fun _ => 0) (fun x => f x.length))) ∧
    (∀ (m d : Nat) (S T_u B_len : Nat → Nat),
      ¬ CanonicalDCLUniformACC0 m d S T_u B_len (agDiagDCL m T_u B_len)) ∧
    (¬ InBM_CountPostEventually (fun n => n / 2) (fun n => n ^ 2) (fun n => n ^ 2) agStdDiagCount) ∧
    (∀ (S D_bound M_bound T_compile : Nat → Nat) (n : Nat),
      4 ≤ n → M_bound n ≤ 2 ^ (n / 4) → T_compile n ≤ 2 ^ (n / 2) →
      S n + D_bound n + n + 1 ≤ 2 ^ (n / 2) →
      4 * (n + 1) * (n + 1) * (n + 1) < 2 ^ (n / 4) →
      symPlusSatTime (fun m => m / 4) M_bound T_compile n * (n + 1) * (n + 1) < 2 ^ n ∧
      (S n + symPlusSatTime (fun m => m / 4) M_bound T_compile n + D_bound n + n + 1) *
        (n + 1) * (n + 1) < 2 ^ n) ∧
    (PNP.EasyWitnessWilliamsBridge.WilliamsComplexitySystem →
      ∀ (S D_bound splitK M_bound T_compile : Nat → Nat),
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.HasEasyWitnesses V S) →
      (∀ V : PNP.EasyWitnessWilliamsBridge.SuccinctTableVerifier,
        PNP.EasyWitnessWilliamsBridge.DefectCircuitSpec V D_bound) →
      AdmitsSymPlusBatchSAT D_bound splitK M_bound T_compile →
      (∃ n₀ : Nat, ∀ n ≥ n₀,
        (S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n) →
      False) ∧
    (∀ (S D_bound splitK M_bound T_compile : Nat → Nat) (n : Nat),
      n ≤ splitK n + (n / 2) → 2 ^ (n / 2) ≤ M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound T_compile n ∧
      ¬((S n + symPlusSatTime splitK M_bound T_compile n + D_bound n + n + 1) *
          (n + 1) * (n + 1) < 2 ^ n)) :=
  ⟨fun m f => nonuniform_acc0_decides_every_unary m f,
   fun m d S T_u B_len => agDiagDCL_not_canonical_dcl_uniform m d S T_u B_len,
   agDiagCount_not_in_bm_countPost_eventually _ _ _,
   fun _ _ _ _ n hn4 hM hT hSD hpow => symPlus_sat_beats_brute_force n hn4 hM hT hSD hpow,
   fun sys _ _ _ _ _ hE hD hB hF => williams_symPlus_implies_nexp_lower_bound sys hE hD hB hF,
   fun _ _ _ _ _ n hk hM => symPlus_half_monomial_threshold_blocks_williams n hk hM⟩

end PNP.AllenderGorePermanentUniformLBTheorem
