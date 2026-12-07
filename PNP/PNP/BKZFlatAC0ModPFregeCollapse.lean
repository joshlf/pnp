/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKZTodaCollapseBoundedArith
import PNP.ModularFregeCore
import PNP.ModularFregeTranslation
import PNP.ModularFregeParisWilkie
import PNP.ModularFregeSeparations
import PNP.ModularFregeHierarchy
import PNP.AC0ModPFregeCountingCore
import PNP.AC0ModPFregeCountingSeparations
import PNP.AlgebraicProofCore

/-!
# BKZ Paris–Wilkie Translation, Flat Depth-`3` `AC⁰[p]`-Frege Collapse, and Lower-Bound Equivalence

This module formalizes the propositional proof-complexity half of Buss–Kołodziejczyk–Zdanowski
(*Collapsing Modular Counting in Bounded Arithmetic and Constant Depth Propositional Proofs*,
*Trans. AMS* 367(11):7517–7563, 2015), building directly on `PNP.BKZTodaCollapseBoundedArith`,
`PNP.ModularFregeCore`, `PNP.ModularFregeSeparations`, `PNP.ModularFregeHierarchy`,
`PNP.AC0ModPFregeCountingCore`, and `PNP.AlgebraicProofCore`:

1. **Section 1 — Flat / Shallow-Depth `AC⁰[p]`-Frege & Quasipolynomial Simulation Framework:**
   - Defines flat terms (`IsFlatTerm D`, depth `≤ 1`), flat depth-`2` `MOD_p ∘ AND_{≤ D}` formulas
     (`IsFlatDepth2ModP D`, directly inhabited by `polyToFlatModPCircuit`), and flat depth-`3`
     `AC⁰[p]` formulas (`IsFlatDepth3ModP D`, matching BKZ's depth-`3` `MOD_p` of small `∧`/`∨`
     terms and depth-`3` combinations of flat `MOD_p` gates).
   - Packages `flatAC0ModPFregeSystem p hp := ac0ModPFregeSystem p 3 hp` alongside the exact
     quasipolynomial growth function `qpolyBound c S := (S + 2) ^ ((Nat.log 2 (S + 2) + 1) ^ c)`,
     quasipolynomial simulation (`QuasiPSimulates`), and super-quasipolynomial / super-polynomial
     lower-bound predicates (`HasSuperQuasipolyLB`, `HasSuperPolyLB`).
   - Proves the elementary asymptotic closure theorem `qpolyBound_comp_poly_le` (`qpoly(poly(M))
     ≤ qpoly(M)` for sufficiently large `M`) and derives the **Unconditional Lower-Bound Transfer
     Theorem (`bkz_super_qpoly_flat_implies_super_poly_all_depths`)**: whenever a shallow system
     quasipolynomially simulates every constant-depth `AC⁰[p]`-Frege system, super-quasipolynomial
     lower bounds on the shallow system imply super-polynomial lower bounds for *all* constant
     depths `d`.
2. **Section 2 — Constructive Depth-`3` `AC0ModPFregeRefutation` Compiler (`bkz_compile_to_flat_depth3_refutation`):**
   - Given *any* depth-`d` `AC0ModPFregeRefutation p hp cnf d`, *any* depth-`≤ 2` flat translation
     `tr : FlatTranslationSpec p n hp cnf`, and local depth-`3` gate-compatibility derivations
     (`LocalFlatGateWitnesses`), constructs a genuine kernel-checked `AC0ModPFregeRefutation p hp
     cnf 3` (with `ax`, `constFalseL`, `constTrueR`, `struct`, `cut`, `negL`, and `negR` compiled
     unconditionally in `1` step each, and `andL`/`andR`/`orL`/`orR`/`hyp`/`modP*` compiled via
     `AC0ModPTraceState.appendDeriv` + `pushCutWithCtx`) with an explicit closed-form polynomial
     size bound in `π.symbolSize`, `M`, and `G`.
3. **Section 3 — BKZ Quasipolynomial Depth Collapse & Paris–Wilkie `BKZArithProof` Bridge:**
   - Proves unconditionally (`bkz_proof_formulas_quasipoly_flat`) that at `r = Nat.log 2 (S + 2) + 2`,
     every formula appearing in a depth-`d`, size-`S` `AC⁰[p]`-Frege refutation compiles via
     `flatRandCircuit` to a depth-`≤ 2` `MOD_p ∘ AND_{≤ D}` formula (`D = (r * (p - 1)) ^ d`) with
     simultaneous pointwise error `≤ 1 / 4` across all proof formulas.
   - States explicitly and honestly the BKZ propositional `sWPHP`/gate-witness realizability
     hypothesis (`BKZQuasipolyGateRealizability p d`) capturing the propositional internalization
     of Jeřábek's `sWPHP` seed-error elimination inside depth-`3` `AC⁰[p]`-Frege, and proves
     `bkz_quasipoly_depth_collapse`: under `BKZQuasipolyGateRealizability p d`, depth-`3` flat
     `AC⁰[p]`-Frege quasipolynomially simulates depth-`d` `AC⁰[p]`-Frege.
   - Extends `ModularFregeSeparations.v0ModP_translates_to_ac0ModPFrege` to `BKZArithProof p`
     (`bkz_paris_wilkie_sWPHP_sound`, `bkz_paris_wilkie_v0ModP_bridge`): every `BKZArithProof p`
     derivation with no `sWPHP` cuts compiles directly to polynomial-size constant-depth
     `AC⁰[p]`-Frege, and every `sWPHP` instance translates to a tautological `AC0ModPFormula p n`
     of polynomial size and constant depth (`pwTranslateModP_bkzSWPHP_taut`).
4. **Section 4 — Depth-`2` Algebraic (`NS_{𝔽_p}` / `PC_{𝔽_p}`) Boundary & Lower-Bound Equivalence:**
   - Connects flat depth-`2` `MOD_p` formulas to `AlgNSRefutation (ZMod p)` and `PCProof (ZMod p)`
     from `PNP.AlgebraicProofCore`, links directly to `PNP.AC0ModPFregeCountingCore` (`Count_p^N`
     depth-`1` refutations and `QMatchTreeDeriv` height lower bounds on `Count_q^N`), and proves
     the sharp two-way **Lower-Bound Equivalence Theorem (`bkz_depth3_lb_equivalence`)**.

## Scope Notes

- Sections 1, 2, 4, the pointwise Razborov–Smolensky quasipolynomial flattening of Section 3, and
  the unconditional lower-bound transfer are 100% unconditional over `[propext, Quot.sound,
  Classical.choice]`.
- The full propositional elimination of randomized `OR`/`AND` hash-error disjunctions inside
  depth-`3` `AC⁰[p]`-Frege via propositional `sWPHP` axioms (BKZ 2015, §§5–6) is explicitly
  isolated in `BKZQuasipolyGateRealizability p d` rather than assumed silently.
-/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKZFlatAC0ModPFregeCollapse

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeSeparations
open PNP.ModularFregeHierarchy
open PNP.ModularCountingPrinciplesCore
open PNP.AC0ModPFregeCountingCore
open PNP.AlgebraicProofCore
open PNP.BKZModularApproximateCountingCore
open PNP.BKZTodaCollapseBoundedArith

/-! ## Section 1: Flat / Shallow-Depth `AC⁰[p]`-Frege & Quasipolynomial Simulation Framework -/

/-- A literal in `AC0ModPFormula p n`: a variable, negated variable, or Boolean constant. -/
inductive IsModPLiteral {p n : Nat} : AC0ModPFormula p n → Prop where
  | var (i : Fin n) : IsModPLiteral (.var i)
  | negVar (i : Fin n) : IsModPLiteral (.neg (.var i))
  | const (b : Bool) : IsModPLiteral (.const b)

/-- Every literal has depth `0`. -/
theorem isModPLiteral_depth {p n : Nat} {φ : AC0ModPFormula p n} (h : IsModPLiteral φ) :
    φ.depth = 0 := by
  cases h <;> rfl

/-- Flat width-`≤ D` conjunction or disjunction term (`depth ≤ 1`, fan-in `≤ D`). -/
inductive IsFlatTerm (D : Nat) {p n : Nat} : AC0ModPFormula p n → Prop where
  | ofLit {φ : AC0ModPFormula p n} : IsModPLiteral φ → IsFlatTerm D φ
  | bigAnd {ls : List (AC0ModPFormula p n)} :
      ls.length ≤ D → (∀ l ∈ ls, IsModPLiteral l) → IsFlatTerm D (.bigAnd ls)
  | bigOr {ls : List (AC0ModPFormula p n)} :
      ls.length ≤ D → (∀ l ∈ ls, IsModPLiteral l) → IsFlatTerm D (.bigOr ls)

/-- Every `IsFlatTerm D` formula has depth `≤ 1`. -/
theorem isFlatTerm_depth_le {D p n : Nat} {φ : AC0ModPFormula p n} (h : IsFlatTerm D φ) :
    φ.depth ≤ 1 := by
  cases h with
  | ofLit hl => rw [isModPLiteral_depth hl]; exact Nat.zero_le 1
  | bigAnd _ hls =>
      dsimp only [AC0ModPCircuit.depth]
      have h0 : AC0ModPCircuit.depth.listMaxDepth _ ≤ 0 :=
        AC0ModPCircuit.listMaxDepth_le 0 _ fun c hc => by rw [isModPLiteral_depth (hls c hc)]
      omega
  | bigOr _ hls =>
      dsimp only [AC0ModPCircuit.depth]
      have h0 : AC0ModPCircuit.depth.listMaxDepth _ ≤ 0 :=
        AC0ModPCircuit.listMaxDepth_le 0 _ fun c hc => by rw [isModPLiteral_depth (hls c hc)]
      omega

/-- Flat depth-`2` `MOD_p` formula: a `modPGate` (or its negation) applied to `IsFlatTerm D`
terms, or a flat term directly. -/
inductive IsFlatDepth2ModP (D : Nat) {p n : Nat} : AC0ModPFormula p n → Prop where
  | term {φ : AC0ModPFormula p n} : IsFlatTerm D φ → IsFlatDepth2ModP D φ
  | neg {φ : AC0ModPFormula p n} : IsFlatDepth2ModP D φ → IsFlatDepth2ModP D (.neg φ)
  | modP (r : Fin p) {ts : List (AC0ModPFormula p n)} :
      (∀ t ∈ ts, IsFlatTerm D t) → IsFlatDepth2ModP D (.modPGate r ts)

/-- Every `IsFlatDepth2ModP D` formula has depth `≤ 2`. -/
theorem isFlatDepth2ModP_depth_le {D p n : Nat} {φ : AC0ModPFormula p n}
    (h : IsFlatDepth2ModP D φ) : φ.depth ≤ 2 := by
  induction h with
  | term ht => exact Nat.le_trans (isFlatTerm_depth_le ht) (by decide)
  | neg _ ih => exact ih
  | modP _ hts =>
      dsimp only [AC0ModPCircuit.depth]
      have h1 : AC0ModPCircuit.depth.listMaxDepth _ ≤ 1 :=
        AC0ModPCircuit.listMaxDepth_le 1 _ fun t ht => isFlatTerm_depth_le (hts t ht)
      omega

/-- Every compiled polynomial `polyToFlatModPCircuit hp r₀ D P` is a flat depth-`2` `MOD_p`
formula of width `≤ D`. -/
theorem polyToFlatModPCircuit_isFlatDepth2 {p n : Nat} (hp : 0 < p) (r₀ : Fin p) (D : Nat)
    (P : MultilinearPoly (ZMod p) n) :
    IsFlatDepth2ModP D (polyToFlatModPCircuit hp r₀ D P) := by
  dsimp only [polyToFlatModPCircuit]
  apply IsFlatDepth2ModP.modP
  intro t ht
  obtain ⟨S, hS, hrep⟩ := List.mem_flatMap.mp ht
  rw [List.eq_of_mem_replicate hrep]
  dsimp only [monomialConjCircuit]
  apply IsFlatTerm.bigAnd
  · rw [List.length_map, filter_finRange_length]
    exact (mem_finSubsetsLe n D S).mp hS
  · intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact IsModPLiteral.var i

/-- Flat depth-`3` `AC⁰[p]` formula: a depth-`≤ 3` formula built from `IsFlatDepth2ModP D`
components via `neg`, `bigOr`, `bigAnd`, or `modPGate` (capturing BKZ's shallow depth-`3`
`AC⁰[p]`-Frege normal form). -/
inductive IsFlatDepth3ModP (D : Nat) {p n : Nat} : AC0ModPFormula p n → Prop where
  | ofDepth2 {φ : AC0ModPFormula p n} : IsFlatDepth2ModP D φ → IsFlatDepth3ModP D φ
  | neg {φ : AC0ModPFormula p n} : IsFlatDepth3ModP D φ → IsFlatDepth3ModP D (.neg φ)
  | bigOr {fs : List (AC0ModPFormula p n)} :
      (∀ f ∈ fs, IsFlatDepth2ModP D f) → IsFlatDepth3ModP D (.bigOr fs)
  | bigAnd {fs : List (AC0ModPFormula p n)} :
      (∀ f ∈ fs, IsFlatDepth2ModP D f) → IsFlatDepth3ModP D (.bigAnd fs)
  | modP (r : Fin p) {fs : List (AC0ModPFormula p n)} :
      (∀ f ∈ fs, IsFlatDepth2ModP D f) → IsFlatDepth3ModP D (.modPGate r fs)

/-- Every `IsFlatDepth3ModP D` formula has depth `≤ 3`. -/
theorem isFlatDepth3ModP_depth_le {D p n : Nat} {φ : AC0ModPFormula p n}
    (h : IsFlatDepth3ModP D φ) : φ.depth ≤ 3 := by
  induction h with
  | ofDepth2 h2 => exact Nat.le_trans (isFlatDepth2ModP_depth_le h2) (by decide)
  | neg _ ih => exact ih
  | bigOr hfs =>
      dsimp only [AC0ModPCircuit.depth]
      have h2 : AC0ModPCircuit.depth.listMaxDepth _ ≤ 2 :=
        AC0ModPCircuit.listMaxDepth_le 2 _ fun f hf => isFlatDepth2ModP_depth_le (hfs f hf)
      omega
  | bigAnd hfs =>
      dsimp only [AC0ModPCircuit.depth]
      have h2 : AC0ModPCircuit.depth.listMaxDepth _ ≤ 2 :=
        AC0ModPCircuit.listMaxDepth_le 2 _ fun f hf => isFlatDepth2ModP_depth_le (hfs f hf)
      omega
  | modP _ hfs =>
      dsimp only [AC0ModPCircuit.depth]
      have h2 : AC0ModPCircuit.depth.listMaxDepth _ ≤ 2 :=
        AC0ModPCircuit.listMaxDepth_le 2 _ fun f hf => isFlatDepth2ModP_depth_le (hfs f hf)
      omega

/-- Flat depth-`3` `AC⁰[p]`-Frege packaged as a `CNFProofSystem`, reusing `ac0ModPFregeSystem p 3 hp`
directly. -/
abbrev flatAC0ModPFregeSystem (p : Nat) (hp : 0 < p) : CNFProofSystem :=
  ac0ModPFregeSystem p 3 hp

/-- Explicit quasipolynomial growth bound `qpolyBound c S := (S + 2) ^ ((Nat.log 2 (S + 2) + 1) ^ c)`. -/
def qpolyBound (c S : Nat) : Nat :=
  (S + 2) ^ ((Nat.log 2 (S + 2) + 1) ^ c)

/-- Monotonicity of `qpolyBound` in the exponent parameter `c`. -/
theorem qpolyBound_mono_c {c₁ c₂ S : Nat} (hc : c₁ ≤ c₂) :
    qpolyBound c₁ S ≤ qpolyBound c₂ S := by
  dsimp only [qpolyBound]
  exact Nat.pow_le_pow_right (by omega : 1 ≤ S + 2)
    (Nat.pow_le_pow_right (by omega : 1 ≤ Nat.log 2 (S + 2) + 1) hc)

/-- Monotonicity of `qpolyBound` in the argument `S`. -/
theorem qpolyBound_mono_S {c S₁ S₂ : Nat} (hS : S₁ ≤ S₂) :
    qpolyBound c S₁ ≤ qpolyBound c S₂ := by
  dsimp only [qpolyBound]
  have hbase : S₁ + 2 ≤ S₂ + 2 := by omega
  have hlog : Nat.log 2 (S₁ + 2) ≤ Nat.log 2 (S₂ + 2) := Nat.log_mono_right hbase
  have hexp : (Nat.log 2 (S₁ + 2) + 1) ^ c ≤ (Nat.log 2 (S₂ + 2) + 1) ^ c :=
    Nat.pow_le_pow_left (by omega) c
  calc (S₁ + 2) ^ ((Nat.log 2 (S₁ + 2) + 1) ^ c)
        ≤ (S₂ + 2) ^ ((Nat.log 2 (S₁ + 2) + 1) ^ c) := Nat.pow_le_pow_left hbase _
    _ ≤ (S₂ + 2) ^ ((Nat.log 2 (S₂ + 2) + 1) ^ c) := Nat.pow_le_pow_right (by omega) hexp

/-- **Quasipolynomial Simulation (`QuasiPSimulates S₁ S₂`):** proof system `S₁` simulates `S₂`
with quasipolynomial size overhead `qpolyBound c (S₂.size π + cnfSize cnf + n)`. -/
def QuasiPSimulates (S₁ S₂ : CNFProofSystem) : Prop :=
  ∃ c : Nat, ∀ {n : Nat} {cnf : CNF n} (π : S₂.Proof cnf),
    ∃ p1 : S₁.Proof cnf, S₁.size p1 ≤ qpolyBound c (S₂.size π + cnfSize cnf + n)

/-- **Super-Quasipolynomial Lower Bound (`HasSuperQuasipolyLB Sys fam`):** for every exponent `c`,
every sufficiently large instance in `fam` requires `Sys`-proofs of size strictly exceeding
`qpolyBound c (cnfSize + n)`. -/
def HasSuperQuasipolyLB (Sys : CNFProofSystem) (fam : Nat → Σ n : Nat, CNF n) : Prop :=
  ∀ c : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ π : Sys.Proof (fam k).2,
    qpolyBound c (cnfSize (fam k).2 + (fam k).1) < Sys.size π

/-- **Super-Polynomial Lower Bound (`HasSuperPolyLB Sys fam`):** for every constant `C` and degree
`e`, every sufficiently large instance in `fam` requires `Sys`-proofs of size strictly exceeding
`C * (cnfSize + n + 2) ^ e`. -/
def HasSuperPolyLB (Sys : CNFProofSystem) (fam : Nat → Σ n : Nat, CNF n) : Prop :=
  ∀ C e : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, ∀ π : Sys.Proof (fam k).2,
    C * (cnfSize (fam k).2 + (fam k).1 + 2) ^ e < Sys.size π

/-- **Asymptotic Quasipolynomial-of-Polynomial Closure (`qpolyBound_comp_poly_le`):**
for any `C, e, c : Nat`, there exists a threshold `M₀` such that for all `M ≥ M₀`,
`qpolyBound c (C * (M + 2) ^ e + M) ≤ qpolyBound (c + 2) M`. -/
theorem qpolyBound_comp_poly_le (C e c : Nat) :
    ∃ M₀ : Nat, ∀ M ≥ M₀, qpolyBound c (C * (M + 2) ^ e + M) ≤ qpolyBound (c + 2) M := by
  let K := e + 2
  let L₀ := max (C + 2) (K * (K + 1) ^ c + 1)
  refine ⟨2 ^ L₀, fun M hM => ?_⟩
  have hM2 : 2 ≤ M + 2 := by omega
  have hL_ge : L₀ ≤ Nat.log 2 (M + 2) := by
    have hpow : 2 ^ L₀ ≤ M + 2 := by omega
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : M + 2 ≠ 0)).mpr hpow
  set L := Nat.log 2 (M + 2) + 1
  have hL_gt : L₀ < L := by omega
  have hC_le : C + 2 ≤ M + 2 := by
    have h1 : C + 2 ≤ L₀ := le_max_left _ _
    have h2 : L₀ ≤ 2 ^ L₀ := Nat.lt_two_pow_self.le
    omega
  have hpoly_le : C * (M + 2) ^ e + M + 2 ≤ (M + 2) ^ K := by
    have hM_le : M + 2 ≤ (M + 2) ^ (e + 1) := by
      calc M + 2 = (M + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (M + 2) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : C * (M + 2) ^ e + (M + 2) ≤ (C + 1) * (M + 2) ^ (e + 1) := by
      have he1 : (M + 2) ^ e ≤ (M + 2) ^ (e + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ e)
      calc C * (M + 2) ^ e + (M + 2)
            ≤ C * (M + 2) ^ (e + 1) + (M + 2) ^ (e + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left C he1) hM_le
        _ = (C + 1) * (M + 2) ^ (e + 1) := by rw [Nat.add_mul, Nat.one_mul]
    calc C * (M + 2) ^ e + M + 2
          = C * (M + 2) ^ e + (M + 2) := by omega
      _ ≤ (C + 1) * (M + 2) ^ (e + 1) := h1
      _ ≤ (M + 2) * (M + 2) ^ (e + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (M + 2) ^ K := by dsimp only [K]; rw [← pow_succ']
  have hlog_M : M + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M + 2)
  have hlog_pow : C * (M + 2) ^ e + M + 2 < 2 ^ (K * L) := by
    calc C * (M + 2) ^ e + M + 2
          ≤ (M + 2) ^ K := hpoly_le
      _ < (2 ^ L) ^ K := Nat.pow_lt_pow_left hlog_M (by dsimp only [K]; omega)
      _ = 2 ^ (K * L) := by rw [← pow_mul, Nat.mul_comm]
  have hlog_bound : Nat.log 2 (C * (M + 2) ^ e + M + 2) + 1 ≤ K * L := by
    have hlt : Nat.log 2 (C * (M + 2) ^ e + M + 2) < K * L :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlog_pow
    omega
  have hexp_le : K * (Nat.log 2 (C * (M + 2) ^ e + M + 2) + 1) ^ c ≤ L ^ (c + 2) := by
    have hKL_pow : (K * L) ^ c = K ^ c * L ^ c := Nat.mul_pow K L c
    have hK_le : K * (K + 1) ^ c ≤ L := by
      have h1 : K * (K + 1) ^ c + 1 ≤ L₀ := le_max_right _ _
      omega
    have hKc : K ^ c ≤ (K + 1) ^ c := Nat.pow_le_pow_left (Nat.le_succ K) c
    have h1 : K * (Nat.log 2 (C * (M + 2) ^ e + M + 2) + 1) ^ c ≤ K * (K * L) ^ c :=
      Nat.mul_le_mul_left K (Nat.pow_le_pow_left hlog_bound c)
    have h2 : K * (K * L) ^ c ≤ L * L ^ c := by
      rw [hKL_pow, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left K hKc) hK_le)
    have h3 : L * L ^ c = L ^ (c + 1) := by rw [pow_succ']
    have h4 : L ^ (c + 1) ≤ L ^ (c + 2) :=
      Nat.pow_le_pow_right (by dsimp only [L]; omega) (Nat.le_succ _)
    exact Nat.le_trans h1 (Nat.le_trans h2 (h3 ▸ h4))
  dsimp only [qpolyBound]
  calc (C * (M + 2) ^ e + M + 2) ^ ((Nat.log 2 (C * (M + 2) ^ e + M + 2) + 1) ^ c)
        ≤ ((M + 2) ^ K) ^ ((Nat.log 2 (C * (M + 2) ^ e + M + 2) + 1) ^ c) :=
          Nat.pow_le_pow_left hpoly_le _
    _ = (M + 2) ^ (K * (Nat.log 2 (C * (M + 2) ^ e + M + 2) + 1) ^ c) := by rw [← pow_mul]
    _ ≤ (M + 2) ^ (L ^ (c + 2)) := Nat.pow_le_pow_right (by omega) hexp_le

/-- **Unconditional Proof-Complexity Lower-Bound Transfer (`bkz_super_qpoly_flat_implies_super_poly_all_depths`):**
if a shallow proof system `S_flat` quasipolynomially simulates a proof system `S_d`, and an
unbounded CNF family `fam` has a super-quasipolynomial lower bound in `S_flat`, then `fam`
unconditionally has a super-polynomial lower bound in `S_d`. -/
theorem bkz_super_qpoly_flat_implies_super_poly_all_depths
    {S_flat S_d : CNFProofSystem} {fam : Nat → Σ n : Nat, CNF n}
    (hunb : ∀ B : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, B ≤ cnfSize (fam k).2 + (fam k).1)
    (hsim : QuasiPSimulates S_flat S_d)
    (hlb : HasSuperQuasipolyLB S_flat fam) :
    HasSuperPolyLB S_d fam := by
  obtain ⟨c, hqsim⟩ := hsim
  intro C e
  obtain ⟨M₀, hM₀⟩ := qpolyBound_comp_poly_le C e c
  obtain ⟨k₁, hk₁⟩ := hunb M₀
  obtain ⟨k₂, hk₂⟩ := hlb (c + 2)
  refine ⟨max k₁ k₂, fun k hk π => ?_⟩
  by_contra hle
  have hpi_le : S_d.size π ≤ C * (cnfSize (fam k).2 + (fam k).1 + 2) ^ e := Nat.le_of_not_lt hle
  obtain ⟨p1, hp1⟩ := hqsim π
  set M := cnfSize (fam k).2 + (fam k).1
  have hM_ge : M₀ ≤ M := hk₁ k (le_trans (le_max_left _ _) hk)
  have harg : S_d.size π + cnfSize (fam k).2 + (fam k).1 ≤ C * (M + 2) ^ e + M := by omega
  have hq1 : S_flat.size p1 ≤ qpolyBound (c + 2) M :=
    Nat.le_trans hp1 (Nat.le_trans (qpolyBound_mono_S harg) (hM₀ M hM_ge))
  have hgt := hk₂ k (le_trans (le_max_right _ _) hk) p1
  exact Nat.not_lt_of_ge hq1 hgt

/-! ## Section 2: Constructive Depth-`3` `AC0ModPFregeRefutation` Compiler -/

/-- A flat depth-`≤ 2` formula translation preserving constants and negation. -/
structure FlatTranslationSpec (p n : Nat) (hp : 0 < p) (cnf : CNF n) where
  tr : AC0ModPFormula p n → AC0ModPFormula p n
  depth_le : ∀ φ, (tr φ).depth ≤ 2
  tr_false : tr (.const false) = .const false
  tr_true : tr (.const true) = .const true
  tr_neg : ∀ φ, tr (.neg φ) = .neg (tr φ)

/-- Lift a `FlatTranslationSpec` pointwise to sequents. -/
def seqMapFlat {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf) (S : AC0ModPSequent p n) : AC0ModPSequent p n :=
  ⟨S.lhs.map T.tr, S.rhs.map T.tr⟩

/-- Every translated sequent `seqMapFlat T S` has depth `≤ 2` (and hence `≤ 3`). -/
theorem seqMapFlat_depth_le {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf) (S : AC0ModPSequent p n) :
    (seqMapFlat T S).depth ≤ 3 := by
  have h2 : (seqMapFlat T S).depth ≤ 2 :=
    seq_depth_le_of_mem
      (fun x hx => by obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hx; exact T.depth_le φ)
      (fun y hy => by obtain ⟨ψ, _, rfl⟩ := List.mem_map.mp hy; exact T.depth_le ψ)
  omega

/-- Local depth-`3` gate-compatibility witnesses for all non-structural rules occurring in `steps`.
All structural rules (`ax`, `constFalseL`, `constTrueR`, `struct`, `cut`, `negL`, `negR`) are
compiled unconditionally without witnesses. -/
structure LocalFlatGateWitnesses (p n : Nat) (hp : 0 < p) (cnf : CNF n)
    (T : FlatTranslationSpec p n hp cnf) (steps : List (AC0ModPFregeStep p n)) (G : Nat) where
  hypW : ∀ c, AC0ModPFregeStep.hyp c ∈ steps → c ∈ cnf →
    { D : AC0ModPFregeDerivation p hp cnf 3 ⟨[], [T.tr (clauseToAC0ModP c)]⟩ // D.symbolSize ≤ G }
  andLW : ∀ i k fs l r, AC0ModPFregeStep.andL i k fs l r ∈ steps → k < fs.length →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[T.tr (.bigAnd fs)], [T.tr (fs.getD k (.const true))]⟩ // D.symbolSize ≤ G }
  andRW : ∀ ks fs l r, AC0ModPFregeStep.andR ks fs l r ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3 ⟨fs.map T.tr, [T.tr (.bigAnd fs)]⟩ // D.symbolSize ≤ G }
  orLW : ∀ ks fs l r, AC0ModPFregeStep.orL ks fs l r ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3 ⟨[T.tr (.bigOr fs)], fs.map T.tr⟩ // D.symbolSize ≤ G }
  orRW : ∀ i k fs l r, AC0ModPFregeStep.orR i k fs l r ∈ steps → k < fs.length →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[T.tr (fs.getD k (.const false))], [T.tr (.bigOr fs)]⟩ // D.symbolSize ≤ G }
  modPEmptyTrueW : AC0ModPFregeStep.modPEmptyTrue ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3 ⟨[], [T.tr (.modPGate ⟨0, hp⟩ [])]⟩ // D.symbolSize ≤ G }
  modPEmptyFalseW : ∀ r, AC0ModPFregeStep.modPEmptyFalse r ∈ steps → r.val ≠ 0 →
    { D : AC0ModPFregeDerivation p hp cnf 3 ⟨[T.tr (.modPGate r [])], []⟩ // D.symbolSize ≤ G }
  modPStepTrueInW : ∀ r f fs, AC0ModPFregeStep.modPStepTrueIn r f fs ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[T.tr f, T.tr (.modPGate (prevMod hp r) fs)], [T.tr (.modPGate r (f :: fs))]⟩ //
      D.symbolSize ≤ G }
  modPStepTrueOutW : ∀ r f fs, AC0ModPFregeStep.modPStepTrueOut r f fs ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[T.tr f, T.tr (.modPGate r (f :: fs))], [T.tr (.modPGate (prevMod hp r) fs)]⟩ //
      D.symbolSize ≤ G }
  modPStepFalseInW : ∀ r f fs, AC0ModPFregeStep.modPStepFalseIn r f fs ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[T.tr (.modPGate r fs)], [T.tr f, T.tr (.modPGate r (f :: fs))]⟩ //
      D.symbolSize ≤ G }
  modPStepFalseOutW : ∀ r f fs, AC0ModPFregeStep.modPStepFalseOut r f fs ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[T.tr (.modPGate r (f :: fs))], [T.tr f, T.tr (.modPGate r fs)]⟩ //
      D.symbolSize ≤ G }
  modPUniqueW : ∀ r₁ r₂ fs, AC0ModPFregeStep.modPUnique r₁ r₂ fs ∈ steps → r₁ ≠ r₂ →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[T.tr (.modPGate r₁ fs), T.tr (.modPGate r₂ fs)], []⟩ // D.symbolSize ≤ G }
  modPExhaustW : ∀ fs, AC0ModPFregeStep.modPExhaust fs ∈ steps →
    { D : AC0ModPFregeDerivation p hp cnf 3
        ⟨[], ((List.finRange p).map (fun r => .modPGate r fs)).map T.tr⟩ // D.symbolSize ≤ G }

/-- Helper: depth bound for an arbitrary sequent whose formulas all have depth `≤ 2`. -/
private theorem flat_seq_depth_le_3 {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (_T : FlatTranslationSpec p n hp cnf) (Γ Δ : List (AC0ModPFormula p n))
    (hΓ : ∀ x ∈ Γ, x.depth ≤ 2) (hΔ : ∀ y ∈ Δ, y.depth ≤ 2) :
    (AC0ModPSequent.mk Γ Δ).depth ≤ 3 :=
  Nat.le_trans (seq_depth_le_of_mem hΓ hΔ) (by decide)

/-- Helper: size bound on `listSumSize (xs.map tr)` when every `tr φ` has size `≤ M`. -/
private theorem listSumSize_map_le {p n : Nat} (tr : AC0ModPFormula p n → AC0ModPFormula p n)
    (M : Nat) : ∀ (xs : List (AC0ModPFormula p n)),
      (∀ x ∈ xs, (tr x).size ≤ M) →
      AC0ModPCircuit.size.listSumSize (xs.map tr) ≤ xs.length * M
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      rw [List.map_cons]
      dsimp only [AC0ModPCircuit.size.listSumSize, List.length_cons]
      have hx := h x List.mem_cons_self
      have hxs := listSumSize_map_le tr M xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Helper: `List.zip` commutes with `List.map`. -/
private theorem zip_map_eq {α β γ δ : Type*} (f : α → γ) (g : β → δ) :
    ∀ (xs : List α) (ys : List β),
      (xs.map f).zip (ys.map g) = (xs.zip ys).map (fun x => (f x.1, g x.2))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simp [zip_map_eq f g xs ys]

/-- Helper: `xs.length ≤ listSumSize xs` since every formula has `size ≥ 1`. -/
private theorem length_le_listSumSize {p n : Nat} :
    ∀ xs : List (AC0ModPFormula p n), xs.length ≤ AC0ModPCircuit.size.listSumSize xs
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [List.length_cons, AC0ModPCircuit.size.listSumSize]
      have hx := x.size_pos
      have hxs := length_le_listSumSize xs
      omega

/-- Helper: arithmetic step bound for `cutFoldAndR` and `cutFoldOrL` (kept outside the recursive
definition so the kernel never unfolds arithmetic proof terms during recursion checking). -/
private theorem cutFold_step_arith {M s₀ s₁ s₂ k fsz seqSz : Nat}
    (hfsz : fsz ≤ M) (hseq : seqSz ≤ (k + 1) * M)
    (hstep : s₁ ≤ s₀ + 3 * (fsz + seqSz + 4))
    (hrec : s₂ ≤ s₁ + k * (3 * (M + (k + 1) * M + 4))) :
    s₂ ≤ s₀ + (k + 1) * (3 * (M + (k + 1 + 1) * M + 4)) := by
  have h1 : 3 * (fsz + seqSz + 4) ≤ 3 * (M + (k + 1) * M + 4) :=
    Nat.mul_le_mul_left 3 (by omega)
  have hkM : (k + 1) * M ≤ (k + 1 + 1) * M := Nat.mul_le_mul_right M (Nat.le_succ _)
  have h2 : 3 * (M + (k + 1) * M + 4) ≤ 3 * (M + (k + 1 + 1) * M + 4) :=
    Nat.mul_le_mul_left 3 (by omega)
  have h3 : k * (3 * (M + (k + 1) * M + 4)) ≤ k * (3 * (M + (k + 1 + 1) * M + 4)) :=
    Nat.mul_le_mul_left k h2
  have hmul : (k + 1) * (3 * (M + (k + 1 + 1) * M + 4)) =
      k * (3 * (M + (k + 1 + 1) * M + 4)) + 3 * (M + (k + 1 + 1) * M + 4) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Helper: list size of `xs ++ l` plus `target :: r` when `l, r, target` fit in `M` and every
`g ∈ xs` has size `≤ M`. -/
private theorem cutFold_seq_size_le {p n M : Nat}
    (xs l r : List (AC0ModPFormula p n)) (target : AC0ModPFormula p n)
    (hlSz : AC0ModPCircuit.size.listSumSize l + AC0ModPCircuit.size.listSumSize r + target.size + 1 ≤ M)
    (hxs : ∀ g ∈ xs, g.size ≤ M) :
    (AC0ModPSequent.mk (xs ++ l) (target :: r)).size ≤ (xs.length + 1) * M ∧
    (AC0ModPSequent.mk (target :: l) (xs ++ r)).size ≤ (xs.length + 1) * M := by
  have hsum_xs : AC0ModPCircuit.size.listSumSize xs ≤ xs.length * M := by
    induction xs with
    | nil => simp [AC0ModPCircuit.size.listSumSize]
    | cons a as iha =>
        dsimp only [AC0ModPCircuit.size.listSumSize, List.length_cons]
        have ha := hxs a List.mem_cons_self
        have has := iha fun g hg => hxs g (List.mem_cons_of_mem _ hg)
        rw [Nat.add_mul, Nat.one_mul]; omega
  have happ : ∀ (l₁ l₂ : List (AC0ModPFormula p n)),
      AC0ModPCircuit.size.listSumSize (l₁ ++ l₂) =
      AC0ModPCircuit.size.listSumSize l₁ + AC0ModPCircuit.size.listSumSize l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [AC0ModPCircuit.size.listSumSize]
    | cons a as iha =>
        simp only [List.cons_append, AC0ModPCircuit.size.listSumSize, iha, Nat.add_assoc]
  constructor
  · dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
    rw [happ, Nat.add_mul, Nat.one_mul]; omega
  · dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
    rw [happ, Nat.add_mul, Nat.one_mul]; omega

/-- Recursive cut folder for `andR`: eliminates `fs` from the LHS of `⟨fs ++ l, target :: r⟩`
using already-derived indices for `⟨l, f :: r⟩`. -/
private def cutFoldAndR {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf)
    (l r : List (AC0ModPFormula p n)) (target : AC0ModPFormula p n)
    (hl : ∀ x ∈ l, x.depth ≤ 2) (hr : ∀ y ∈ r, y.depth ≤ 2) (ht : target.depth ≤ 2)
    (M : Nat) (hlSz : AC0ModPCircuit.size.listSumSize l + AC0ModPCircuit.size.listSumSize r + target.size + 1 ≤ M) :
    ∀ (fs : List (AC0ModPFormula p n)) (ks : List Nat)
      (st : AC0ModPTraceState p n hp cnf 3) (accIdx : Nat),
      ks.length = fs.length →
      (∀ f ∈ fs, f.depth ≤ 2 ∧ f.size ≤ M) →
      (∀ q ∈ ks.zip fs, ac0ModPGet (ac0ModPRun hp [] st.steps) q.1 = some ⟨l, q.2 :: r⟩) →
      ac0ModPGet (ac0ModPRun hp [] st.steps) accIdx = some ⟨fs ++ l, target :: r⟩ →
      { out : AC0ModPTraceState p n hp cnf 3 × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨l, target :: r⟩ ∧
        out.1.sumSize ≤ st.sumSize + fs.length * (3 * (M + (fs.length + 1) * M + 4)) ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S }
  | [], [], st, accIdx, _, _, _, hacc =>
      ⟨(st, accIdx), hacc, by simp, fun _ _ h => h⟩
  | _ :: _, [], _, _, hlen, _, _, _ => by cases hlen
  | [], _ :: _, _, _, hlen, _, _, _ => by cases hlen
  | f :: fs, k :: ks, st, accIdx, hlen, hf, hzip, hacc =>
      have hk : ac0ModPGet (ac0ModPRun hp [] st.steps) k = some ⟨l, f :: r⟩ :=
        hzip (k, f) List.mem_cons_self
      have hfd : f.depth ≤ 2 := (hf f List.mem_cons_self).1
      have hfsz : f.size ≤ M := (hf f List.mem_cons_self).2
      have hfsd : ∀ x ∈ fs ++ l, x.depth ≤ 2 := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact (hf x (List.mem_cons_of_mem _ h1)).1
        · exact hl x h2
      have hd1 : (AC0ModPSequent.mk (fs ++ l) (f :: target :: r)).depth ≤ 3 :=
        flat_seq_depth_le_3 T _ _ hfsd (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hfd
          · rcases List.mem_cons.mp hy' with rfl | hy''
            · exact ht
            · exact hr y hy'')
      have hd2 : (AC0ModPSequent.mk (f :: (fs ++ l)) (target :: r)).depth ≤ 3 :=
        flat_seq_depth_le_3 T _ _ (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hfd
          · exact hfsd x hx') (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ht
          · exact hr y hy')
      have hd3 : (AC0ModPSequent.mk (fs ++ l) (target :: r)).depth ≤ 3 :=
        flat_seq_depth_le_3 T _ _ hfsd (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ht
          · exact hr y hy')
      let step := st.pushCutWithCtx k accIdx l (f :: r) (f :: (fs ++ l)) (target :: r)
        f (fs ++ l) (target :: r) hk hacc
        (fun x hx => List.mem_append_right _ hx)
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'))
        (fun x hx => hx) (fun y hy => hy) hd1 hd2 hd3
      let recOut := cutFoldAndR T l r target hl hr ht M hlSz fs ks step.1.1 step.1.2
        (Nat.succ.inj hlen)
        (fun g hg => hf g (List.mem_cons_of_mem _ hg))
        (fun q hq => step.2.2.2 q.1 _ (hzip q (List.mem_cons_of_mem _ hq)))
        step.2.1
      ⟨recOut.1, recOut.2.1,
        cutFold_step_arith hfsz
          (cutFold_seq_size_le fs l r target hlSz (fun g hg => (hf g (List.mem_cons_of_mem _ hg)).2)).1
          step.2.2.1 recOut.2.2.1,
        fun i S hi => recOut.2.2.2 i S (step.2.2.2 i S hi)⟩

/-- Recursive cut folder for `orL`: eliminates `fs` from the RHS of `⟨target :: l, fs ++ r⟩`
using already-derived indices for `⟨f :: l, r⟩`. -/
private def cutFoldOrL {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf)
    (l r : List (AC0ModPFormula p n)) (target : AC0ModPFormula p n)
    (hl : ∀ x ∈ l, x.depth ≤ 2) (hr : ∀ y ∈ r, y.depth ≤ 2) (ht : target.depth ≤ 2)
    (M : Nat) (hlSz : AC0ModPCircuit.size.listSumSize l + AC0ModPCircuit.size.listSumSize r + target.size + 1 ≤ M) :
    ∀ (fs : List (AC0ModPFormula p n)) (ks : List Nat)
      (st : AC0ModPTraceState p n hp cnf 3) (accIdx : Nat),
      ks.length = fs.length →
      (∀ f ∈ fs, f.depth ≤ 2 ∧ f.size ≤ M) →
      (∀ q ∈ ks.zip fs, ac0ModPGet (ac0ModPRun hp [] st.steps) q.1 = some ⟨q.2 :: l, r⟩) →
      ac0ModPGet (ac0ModPRun hp [] st.steps) accIdx = some ⟨target :: l, fs ++ r⟩ →
      { out : AC0ModPTraceState p n hp cnf 3 × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some ⟨target :: l, r⟩ ∧
        out.1.sumSize ≤ st.sumSize + fs.length * (3 * (M + (fs.length + 1) * M + 4)) ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S }
  | [], [], st, accIdx, _, _, _, hacc =>
      ⟨(st, accIdx), hacc, by simp, fun _ _ h => h⟩
  | _ :: _, [], _, _, hlen, _, _, _ => by cases hlen
  | [], _ :: _, _, _, hlen, _, _, _ => by cases hlen
  | f :: fs, k :: ks, st, accIdx, hlen, hf, hzip, hacc =>
      have hk : ac0ModPGet (ac0ModPRun hp [] st.steps) k = some ⟨f :: l, r⟩ :=
        hzip (k, f) List.mem_cons_self
      have hfd : f.depth ≤ 2 := (hf f List.mem_cons_self).1
      have hfsz : f.size ≤ M := (hf f List.mem_cons_self).2
      have hfsd : ∀ y ∈ fs ++ r, y.depth ≤ 2 := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact (hf y (List.mem_cons_of_mem _ h1)).1
        · exact hr y h2
      have htl : ∀ x ∈ target :: l, x.depth ≤ 2 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ht
        · exact hl x hx'
      have hd1 : (AC0ModPSequent.mk (target :: l) (f :: (fs ++ r))).depth ≤ 3 :=
        flat_seq_depth_le_3 T _ _ htl (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hfd
          · exact hfsd y hy')
      have hd2 : (AC0ModPSequent.mk (f :: target :: l) (fs ++ r)).depth ≤ 3 :=
        flat_seq_depth_le_3 T _ _ (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hfd
          · exact htl x hx') hfsd
      have hd3 : (AC0ModPSequent.mk (target :: l) (fs ++ r)).depth ≤ 3 :=
        flat_seq_depth_le_3 T _ _ htl hfsd
      let step := st.pushCutWithCtx accIdx k (target :: l) (f :: (fs ++ r)) (f :: l) r
        f (target :: l) (fs ++ r) hacc hk
        (fun x hx => hx) (fun y hy => hy)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
        (fun y hy => List.mem_append_right _ hy) hd1 hd2 hd3
      let recOut := cutFoldOrL T l r target hl hr ht M hlSz fs ks step.1.1 step.1.2
        (Nat.succ.inj hlen)
        (fun g hg => hf g (List.mem_cons_of_mem _ hg))
        (fun q hq => step.2.2.2 q.1 _ (hzip q (List.mem_cons_of_mem _ hq)))
        step.2.1
      ⟨recOut.1, recOut.2.1,
        cutFold_step_arith hfsz
          (cutFold_seq_size_le fs l r target hlSz (fun g hg => (hf g (List.mem_cons_of_mem _ hg)).2)).2
          step.2.2.1 recOut.2.2.1,
        fun i S hi => recOut.2.2.2 i S (step.2.2.2 i S hi)⟩

/-- Helper: bound on the translated sequent size in terms of `B` and `M`. -/
private theorem seqMapFlat_size_le_BM {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf) {M B : Nat}
    (hM_tr : ∀ φ, (T.tr φ).size ≤ M) {S : AC0ModPSequent p n} (hS : S.size ≤ B) :
    (seqMapFlat T S).size ≤ B * M + 1 := by
  dsimp only [seqMapFlat, AC0ModPSequent.size] at *
  have h1 := listSumSize_map_le T.tr M S.lhs fun x _ => hM_tr x
  have h2 := listSumSize_map_le T.tr M S.rhs fun y _ => hM_tr y
  have hl1 := length_le_listSumSize S.lhs
  have hl2 := length_le_listSumSize S.rhs
  have hsum : AC0ModPCircuit.size.listSumSize (S.lhs.map T.tr) +
        AC0ModPCircuit.size.listSumSize (S.rhs.map T.tr) ≤ B * M := by
    calc AC0ModPCircuit.size.listSumSize (S.lhs.map T.tr) +
          AC0ModPCircuit.size.listSumSize (S.rhs.map T.tr)
        ≤ S.lhs.length * M + S.rhs.length * M := Nat.add_le_add h1 h2
      _ = (S.lhs.length + S.rhs.length) * M := (Nat.add_mul _ _ _).symm
      _ ≤ B * M := Nat.mul_le_mul_right M (by omega)
  omega

/-- Helper: `B * M + 1 ≤ 6 * (B + 2) ^ 3 * (M + 4)`. -/
private theorem compile_BM_le (B M : Nat) : B * M + 1 ≤ 6 * (B + 2) ^ 3 * (M + 4) := by
  have hB2_le_B3 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB1 : B ≤ (B + 2) ^ 3 := by
    have : B + 2 ≤ (B + 2) ^ 2 := by
      have h : B + 2 ≤ (B + 2) * (B + 2) := Nat.le_mul_of_pos_right _ (by omega)
      rwa [← sq] at h
    omega
  have h1 : B * M ≤ (B + 2) ^ 3 * (M + 4) := Nat.mul_le_mul hB1 (by omega)
  have h2 : 1 ≤ (B + 2) ^ 3 * (M + 4) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have h6 : 6 * (B + 2) ^ 3 * (M + 4) = 6 * ((B + 2) ^ 3 * (M + 4)) := by ring
  omega

/-- Helper: `3 * (M + (B * M + 1) + 4) ≤ 6 * (B + 2) ^ 3 * (M + 4)`. -/
private theorem compile_cut_le (B M : Nat) :
    3 * (M + (B * M + 1) + 4) ≤ 6 * (B + 2) ^ 3 * (M + 4) := by
  have hB2_le_B3 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB1 : B + 2 ≤ (B + 2) ^ 3 := by
    have : B + 2 ≤ (B + 2) ^ 2 := by
      have h : B + 2 ≤ (B + 2) * (B + 2) := Nat.le_mul_of_pos_right _ (by omega)
      rwa [← sq] at h
    omega
  calc 3 * (M + (B * M + 1) + 4)
        ≤ 3 * ((B + 2) * (M + 4)) := by
          apply Nat.mul_le_mul_left 3
          have : (B + 2) * (M + 4) = B * M + 4 * B + 2 * M + 8 := by ring
          omega
    _ ≤ 3 * ((B + 2) ^ 3 * (M + 4)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hB1)
    _ ≤ 6 * (B + 2) ^ 3 * (M + 4) := by ring_nf; omega

/-- Helper: `2 ≤ 6 * (B + 2) ^ 3 * (M + 4)`. -/
private theorem compile_pos6B3 (B M : Nat) : 2 ≤ 6 * (B + 2) ^ 3 * (M + 4) := by
  have h1 : 1 ≤ (B + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (B + 2) ^ 3 * (M + 4) := Nat.mul_pos h1 (by omega)
  have h3 : 6 * (B + 2) ^ 3 * (M + 4) = 6 * ((B + 2) ^ 3 * (M + 4)) := by ring
  omega

/-- Helper: arithmetic bound for `cutFoldAndR` / `cutFoldOrL` inside `compileOneStepFlat`. -/
private theorem compile_fold_arith (B M k : Nat) (hk : k ≤ B) :
    k * (3 * (((B + 1) * M + 1) + (k + 1) * ((B + 1) * M + 1) + 4)) + (B * M + 1) ≤
      6 * (B + 2) ^ 3 * (M + 4) := by
  have hB2_le_B3 : (B + 2) ^ 2 ≤ (B + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hstep1 : ((B + 1) * M + 1) + (k + 1) * ((B + 1) * M + 1) + 4 ≤ (B + 2) ^ 2 * (M + 4) := by
    have heq : ((B + 1) * M + 1) + (k + 1) * ((B + 1) * M + 1) =
        (k + 2) * (B + 1) * M + (k + 2) := by ring
    rw [heq]
    have h1 : (k + 2) * (B + 1) ≤ (B + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (k + 2) * (B + 1) * M ≤ (B + 2) ^ 2 * M := Nat.mul_le_mul_right M h1
    have h3 : (k + 2) + 4 ≤ (B + 2) ^ 2 * 4 := by
      have hB2 : B + 2 ≤ (B + 2) ^ 2 := by
        rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h4 : (B + 2) ^ 2 * M + (B + 2) ^ 2 * 4 = (B + 2) ^ 2 * (M + 4) := by ring
    omega
  have hstep2 : k * (3 * (((B + 1) * M + 1) + (k + 1) * ((B + 1) * M + 1) + 4)) ≤
      3 * (B + 2) ^ 3 * (M + 4) := by
    calc k * (3 * (((B + 1) * M + 1) + (k + 1) * ((B + 1) * M + 1) + 4))
          ≤ (B + 2) * (3 * ((B + 2) ^ 2 * (M + 4))) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 3 hstep1)
      _ = 3 * (B + 2) ^ 3 * (M + 4) := by ring
  have hBM3 : B * M + 1 ≤ 3 * (B + 2) ^ 3 * (M + 4) := by
    have hB1 : B ≤ (B + 2) ^ 3 := by
      have : B + 2 ≤ (B + 2) ^ 2 := by
        have h : B + 2 ≤ (B + 2) * (B + 2) := Nat.le_mul_of_pos_right _ (by omega)
        rwa [← sq] at h
      omega
    have h1 : B * M ≤ (B + 2) ^ 3 * (M + 4) := Nat.mul_le_mul hB1 (by omega)
    have h2 : 1 ≤ (B + 2) ^ 3 * (M + 4) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have h3 : 3 * (B + 2) ^ 3 * (M + 4) = 3 * ((B + 2) ^ 3 * (M + 4)) := by ring
    omega
  have hsum6 : 3 * (B + 2) ^ 3 * (M + 4) + 3 * (B + 2) ^ 3 * (M + 4) =
      6 * (B + 2) ^ 3 * (M + 4) := by ring
  omega

/-- Helper: compile a single `andR` step into `AC0ModPTraceState p n hp cnf 3`. -/
private def compileAndRStep {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf)
    (allSteps : List (AC0ModPFregeStep p n)) (G M B : Nat)
    (hW : LocalFlatGateWitnesses p n hp cnf T allSteps G)
    (hM_tr : ∀ φ, (T.tr φ).size ≤ M)
    (st : AC0ModPTraceState p n hp cnf 3)
    (prev : List (AC0ModPSequent p n)) (idxMap : Nat → Nat)
    (hmap : ∀ i S, ac0ModPGet prev i = some S →
      ac0ModPGet (ac0ModPRun hp [] st.steps) (idxMap i) = some (seqMapFlat T S))
    (ks : List Nat) (fs l r : List (AC0ModPFormula p n))
    (hsmem : AC0ModPFregeStep.andR ks fs l r ∈ allSteps)
    (hval : (AC0ModPFregeStep.andR ks fs l r).isValid hp cnf prev = true)
    (hszB : ((AC0ModPFregeStep.andR ks fs l r).sequent hp).size ≤ B) :
    { out : AC0ModPTraceState p n hp cnf 3 × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some (seqMapFlat T ((AC0ModPFregeStep.andR ks fs l r).sequent hp)) ∧
      out.1.sumSize ≤ st.sumSize + G + 6 * (B + 2) ^ 3 * (M + 4) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } := by
  dsimp only [AC0ModPFregeStep.isValid] at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
  let w := hW.andRW ks fs l r hsmem
  let r1 := st.appendDeriv w.1
  let accW := r1.1.1.push (.struct r1.1.2 (fs.map T.tr ++ l.map T.tr) (T.tr (.bigAnd fs) :: r.map T.tr)) (by
    dsimp only [AC0ModPFregeStep.isValid]
    rw [r1.2.1]
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true (fun x hx => List.mem_append_left _ hx),
      decide_eq_true (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self)⟩)
    (flat_seq_depth_le_3 T (fs.map T.tr ++ l.map T.tr) (T.tr (.bigAnd fs) :: r.map T.tr)
      (fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1; exact T.depth_le a
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2; exact T.depth_le a)
      (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact T.depth_le _
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy'; exact T.depth_le b))
  have hB_ge : fs.length + l.length + r.length + 1 ≤ B := by
    dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
      AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hszB
    have h1 := length_le_listSumSize fs
    have h2 := length_le_listSumSize l
    have h3 := length_le_listSumSize r
    omega
  let M' := (B + 1) * M + 1
  have hlSz : AC0ModPCircuit.size.listSumSize (l.map T.tr) +
      AC0ModPCircuit.size.listSumSize (r.map T.tr) + (T.tr (.bigAnd fs)).size + 1 ≤ M' := by
    have h1 := listSumSize_map_le T.tr M l fun x _ => hM_tr x
    have h2 := listSumSize_map_le T.tr M r fun y _ => hM_tr y
    have h3 := hM_tr (.bigAnd fs)
    dsimp only [M']
    have hsum : l.length * M + r.length * M + M = (l.length + r.length + 1) * M := by ring
    have hle : (l.length + r.length + 1) * M ≤ (B + 1) * M :=
      Nat.mul_le_mul_right M (by omega)
    omega
  let folded := cutFoldAndR T (l.map T.tr) (r.map T.tr) (T.tr (.bigAnd fs))
    (fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact T.depth_le a)
    (fun y hy => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact T.depth_le b)
    (T.depth_le _) M' hlSz (fs.map T.tr) (ks.map idxMap) accW.1.1 accW.1.2
    (by rw [List.length_map, List.length_map, hval.1])
    (fun f hf => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
      refine ⟨T.depth_le a, ?_⟩
      have := hM_tr a
      dsimp only [M']
      exact Nat.le_trans this (Nat.le_trans (Nat.le_mul_of_pos_left M (by omega)) (Nat.le_succ _)))
    (fun q hq => by
      rw [zip_map_eq, List.mem_map] at hq
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
      have hv := hval.2 (a, b) hab
      have hm := hmap a ⟨l, b :: r⟩ hv
      exact accW.2.2.2.2 _ _ (r1.2.2.2 _ _ hm))
    accW.2.2.1
  refine ⟨folded.1, folded.2.1, ?_, fun i S hi => folded.2.2.2 i S (accW.2.2.2.2 i S (r1.2.2.2 i S hi))⟩
  have hr1 := r1.2.2.1
  have hw := w.2
  have haccW := accW.2.2.2.1
  have hfold := folded.2.2.1
  have hacc_sz : (AC0ModPSequent.mk (fs.map T.tr ++ l.map T.tr) (T.tr (.bigAnd fs) :: r.map T.tr)).size ≤
      B * M + 1 := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
    rw [← List.map_append]
    have h1 := listSumSize_map_le T.tr M (fs ++ l) fun x _ => hM_tr x
    have h2 := listSumSize_map_le T.tr M r fun y _ => hM_tr y
    have h3 := hM_tr (.bigAnd fs)
    rw [List.length_append] at h1
    have hmul : (fs.length + l.length) * M + (M + r.length * M) =
        (fs.length + l.length + r.length + 1) * M := by ring
    have hle := Nat.mul_le_mul_right M hB_ge
    omega
  have hfold_bd := compile_fold_arith B M fs.length (by omega)
  have hlen_m : (fs.map T.tr).length = fs.length := List.length_map T.tr
  have hfold' : folded.1.1.sumSize ≤ accW.1.1.sumSize +
      fs.length * (3 * (M' + (fs.length + 1) * M' + 4)) := hlen_m ▸ hfold
  dsimp only [AC0ModPFregeStep.sequent] at haccW
  dsimp only [M'] at hfold'
  omega

/-- Helper: compile a single `orL` step into `AC0ModPTraceState p n hp cnf 3`. -/
private def compileOrLStep {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf)
    (allSteps : List (AC0ModPFregeStep p n)) (G M B : Nat)
    (hW : LocalFlatGateWitnesses p n hp cnf T allSteps G)
    (hM_tr : ∀ φ, (T.tr φ).size ≤ M)
    (st : AC0ModPTraceState p n hp cnf 3)
    (prev : List (AC0ModPSequent p n)) (idxMap : Nat → Nat)
    (hmap : ∀ i S, ac0ModPGet prev i = some S →
      ac0ModPGet (ac0ModPRun hp [] st.steps) (idxMap i) = some (seqMapFlat T S))
    (ks : List Nat) (fs l r : List (AC0ModPFormula p n))
    (hsmem : AC0ModPFregeStep.orL ks fs l r ∈ allSteps)
    (hval : (AC0ModPFregeStep.orL ks fs l r).isValid hp cnf prev = true)
    (hszB : ((AC0ModPFregeStep.orL ks fs l r).sequent hp).size ≤ B) :
    { out : AC0ModPTraceState p n hp cnf 3 × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some (seqMapFlat T ((AC0ModPFregeStep.orL ks fs l r).sequent hp)) ∧
      out.1.sumSize ≤ st.sumSize + G + 6 * (B + 2) ^ 3 * (M + 4) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } := by
  dsimp only [AC0ModPFregeStep.isValid] at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hval
  let w := hW.orLW ks fs l r hsmem
  let r1 := st.appendDeriv w.1
  let accW := r1.1.1.push (.struct r1.1.2 (T.tr (.bigOr fs) :: l.map T.tr) (fs.map T.tr ++ r.map T.tr)) (by
    dsimp only [AC0ModPFregeStep.isValid]
    rw [r1.2.1]
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self),
      decide_eq_true (fun y hy => List.mem_append_left _ hy)⟩)
    (flat_seq_depth_le_3 T (T.tr (.bigOr fs) :: l.map T.tr) (fs.map T.tr ++ r.map T.tr)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact T.depth_le _
        · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx'; exact T.depth_le a)
      (fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h1; exact T.depth_le b
        · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h2; exact T.depth_le b))
  have hB_ge : fs.length + l.length + r.length + 1 ≤ B := by
    dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
      AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hszB
    have h1 := length_le_listSumSize fs
    have h2 := length_le_listSumSize l
    have h3 := length_le_listSumSize r
    omega
  let M' := (B + 1) * M + 1
  have hlSz : AC0ModPCircuit.size.listSumSize (l.map T.tr) +
      AC0ModPCircuit.size.listSumSize (r.map T.tr) + (T.tr (.bigOr fs)).size + 1 ≤ M' := by
    have h1 := listSumSize_map_le T.tr M l fun x _ => hM_tr x
    have h2 := listSumSize_map_le T.tr M r fun y _ => hM_tr y
    have h3 := hM_tr (.bigOr fs)
    dsimp only [M']
    have hsum : l.length * M + r.length * M + M = (l.length + r.length + 1) * M := by ring
    have hle : (l.length + r.length + 1) * M ≤ (B + 1) * M :=
      Nat.mul_le_mul_right M (by omega)
    omega
  let folded := cutFoldOrL T (l.map T.tr) (r.map T.tr) (T.tr (.bigOr fs))
    (fun x hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact T.depth_le a)
    (fun y hy => by obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact T.depth_le b)
    (T.depth_le _) M' hlSz (fs.map T.tr) (ks.map idxMap) accW.1.1 accW.1.2
    (by rw [List.length_map, List.length_map, hval.1])
    (fun f hf => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
      refine ⟨T.depth_le a, ?_⟩
      have := hM_tr a
      dsimp only [M']
      exact Nat.le_trans this (Nat.le_trans (Nat.le_mul_of_pos_left M (by omega)) (Nat.le_succ _)))
    (fun q hq => by
      rw [zip_map_eq, List.mem_map] at hq
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
      have hv := hval.2 (a, b) hab
      have hm := hmap a ⟨b :: l, r⟩ hv
      exact accW.2.2.2.2 _ _ (r1.2.2.2 _ _ hm))
    accW.2.2.1
  refine ⟨folded.1, folded.2.1, ?_, fun i S hi => folded.2.2.2 i S (accW.2.2.2.2 i S (r1.2.2.2 i S hi))⟩
  have hr1 := r1.2.2.1
  have hw := w.2
  have haccW := accW.2.2.2.1
  have hfold := folded.2.2.1
  have hacc_sz : (AC0ModPSequent.mk (T.tr (.bigOr fs) :: l.map T.tr) (fs.map T.tr ++ r.map T.tr)).size ≤
      B * M + 1 := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
    rw [← List.map_append]
    have h1 := listSumSize_map_le T.tr M l fun x _ => hM_tr x
    have h2 := listSumSize_map_le T.tr M (fs ++ r) fun y _ => hM_tr y
    have h3 := hM_tr (.bigOr fs)
    rw [List.length_append] at h2
    have hmul : (M + l.length * M) + (fs.length + r.length) * M =
        (fs.length + l.length + r.length + 1) * M := by ring
    have hle := Nat.mul_le_mul_right M hB_ge
    omega
  have hfold_bd := compile_fold_arith B M fs.length (by omega)
  have hlen_m : (fs.map T.tr).length = fs.length := List.length_map T.tr
  have hfold' : folded.1.1.sumSize ≤ accW.1.1.sumSize +
      fs.length * (3 * (M' + (fs.length + 1) * M' + 4)) := hlen_m ▸ hfold
  dsimp only [AC0ModPFregeStep.sequent] at haccW
  dsimp only [M'] at hfold'
  omega

/-- Helper: compile a single `AC0ModPFregeStep` into `AC0ModPTraceState p n hp cnf 3`. -/
private def compileOneStepFlat {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf)
    (allSteps : List (AC0ModPFregeStep p n)) (G M B : Nat)
    (hW : LocalFlatGateWitnesses p n hp cnf T allSteps G)
    (hM_tr : ∀ φ, (T.tr φ).size ≤ M)
    (st : AC0ModPTraceState p n hp cnf 3)
    (prev : List (AC0ModPSequent p n)) (idxMap : Nat → Nat)
    (hmap : ∀ i S, ac0ModPGet prev i = some S →
      ac0ModPGet (ac0ModPRun hp [] st.steps) (idxMap i) = some (seqMapFlat T S))
    (s : AC0ModPFregeStep p n) (hsmem : s ∈ allSteps)
    (hval : s.isValid hp cnf prev = true)
    (hszB : (s.sequent hp).size ≤ B) :
    { out : AC0ModPTraceState p n hp cnf 3 × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some (seqMapFlat T (s.sequent hp)) ∧
      out.1.sumSize ≤ st.sumSize + G + 6 * (B + 2) ^ 3 * (M + 4) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } := by
  cases s with
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hval
      let w := hW.hypW c hsmem hc
      let r := st.appendDeriv w.1
      refine ⟨r.1, r.2.1, ?_, r.2.2.2⟩
      have := r.2.2.1; have := w.2; omega
  | ax φ =>
      let r := st.push (.ax (T.tr φ)) rfl (seqMapFlat_depth_le T ⟨[φ], [φ]⟩)
      refine ⟨r.1, r.2.2.1, ?_, r.2.2.2.2⟩
      have h1 := seqMapFlat_size_le_BM T hM_tr hszB
      have h2 := r.2.2.2.1
      have h3 := compile_BM_le B M
      simp only [AC0ModPFregeStep.sequent, seqMapFlat, List.map_cons, List.map_nil] at h1 h2
      omega
  | constFalseL =>
      let r := st.push .constFalseL rfl (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
        AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth])
      refine ⟨r.1, ?_, ?_, r.2.2.2.2⟩
      · simpa [AC0ModPFregeStep.sequent, seqMapFlat, T.tr_false] using r.2.2.1
      · have h2 := r.2.2.2.1
        have h3 := compile_pos6B3 B M
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at h2
        omega
  | constTrueR =>
      let r := st.push .constTrueR rfl (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
        AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth])
      refine ⟨r.1, ?_, ?_, r.2.2.2.2⟩
      · simpa [AC0ModPFregeStep.sequent, seqMapFlat, T.tr_true] using r.2.2.1
      · have h2 := r.2.2.2.1
        have h3 := compile_pos6B3 B M
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at h2
        omega
  | struct idx l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      cases hget : ac0ModPGet prev idx with
      | none => rw [hget] at hval; cases hval
      | some S =>
          rw [hget] at hval
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hm := hmap idx S hget
          let res := st.push (.struct (idxMap idx) (l.map T.tr) (r.map T.tr)) (by
            dsimp only [AC0ModPFregeStep.isValid]
            rw [hm]
            simp only [Bool.and_eq_true, seqMapFlat]
            exact ⟨decide_eq_true (fun φ hφ => by
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ
                exact List.mem_map_of_mem (hval.1 a ha)),
              decide_eq_true (fun ψ hψ => by
                obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hψ
                exact List.mem_map_of_mem (hval.2 b hb))⟩) (seqMapFlat_depth_le T ⟨l, r⟩)
          refine ⟨res.1, res.2.2.1, ?_, res.2.2.2.2⟩
          have h1 := seqMapFlat_size_le_BM T hM_tr hszB
          have h2 := res.2.2.2.1
          have h3 := compile_BM_le B M
          dsimp only [AC0ModPFregeStep.sequent, seqMapFlat] at h1 h2
          omega
  | cut i j φ l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      cases hgi : ac0ModPGet prev i with
      | none => rw [hgi] at hval; cases hval
      | some S1 =>
          cases hgj : ac0ModPGet prev j with
          | none => rw [hgi, hgj] at hval; cases hval
          | some S2 =>
              rw [hgi, hgj] at hval
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
              have hmi := hmap i S1 hgi
              have hmj := hmap j S2 hgj
              let res := st.push (.cut (idxMap i) (idxMap j) (T.tr φ) (l.map T.tr) (r.map T.tr)) (by
                dsimp only [AC0ModPFregeStep.isValid]
                rw [hmi, hmj]
                simp [seqMapFlat, hval.1.1.1, hval.1.1.2, hval.1.2, hval.2])
                (seqMapFlat_depth_le T ⟨l, r⟩)
              refine ⟨res.1, res.2.2.1, ?_, res.2.2.2.2⟩
              have h1 := seqMapFlat_size_le_BM T hM_tr hszB
              have h2 := res.2.2.2.1
              have h3 := compile_BM_le B M
              dsimp only [AC0ModPFregeStep.sequent, seqMapFlat] at h1 h2
              omega
  | negL i φ l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      have hgi : ac0ModPGet prev i = some ⟨l, φ :: r⟩ := of_decide_eq_true hval
      have hmi := hmap i ⟨l, φ :: r⟩ hgi
      let res := st.push (.negL (idxMap i) (T.tr φ) (l.map T.tr) (r.map T.tr)) (by
        dsimp only [AC0ModPFregeStep.isValid]
        rw [hmi]
        simp [seqMapFlat]) (by
        have h := seqMapFlat_depth_le T ⟨.neg φ :: l, r⟩
        simpa [AC0ModPFregeStep.sequent, seqMapFlat, T.tr_neg] using h)
      refine ⟨res.1, ?_, ?_, res.2.2.2.2⟩
      · simpa [AC0ModPFregeStep.sequent, seqMapFlat, T.tr_neg] using res.2.2.1
      · have h1 := seqMapFlat_size_le_BM T hM_tr hszB
        have h2 := res.2.2.2.1
        have h3 := compile_BM_le B M
        simp only [AC0ModPFregeStep.sequent, seqMapFlat, List.map_cons, T.tr_neg] at h1 h2
        omega
  | negR i φ l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      have hgi : ac0ModPGet prev i = some ⟨φ :: l, r⟩ := of_decide_eq_true hval
      have hmi := hmap i ⟨φ :: l, r⟩ hgi
      let res := st.push (.negR (idxMap i) (T.tr φ) (l.map T.tr) (r.map T.tr)) (by
        dsimp only [AC0ModPFregeStep.isValid]
        rw [hmi]
        simp [seqMapFlat]) (by
        have h := seqMapFlat_depth_le T ⟨l, .neg φ :: r⟩
        simpa [AC0ModPFregeStep.sequent, seqMapFlat, T.tr_neg] using h)
      refine ⟨res.1, ?_, ?_, res.2.2.2.2⟩
      · simpa [AC0ModPFregeStep.sequent, seqMapFlat, T.tr_neg] using res.2.2.1
      · have h1 := seqMapFlat_size_le_BM T hM_tr hszB
        have h2 := res.2.2.2.1
        have h3 := compile_BM_le B M
        simp only [AC0ModPFregeStep.sequent, seqMapFlat, List.map_cons, T.tr_neg] at h1 h2
        omega
  | andL i k fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have hmi := hmap i ⟨fs.getD k (.const true) :: l, r⟩ hval.2
      let w := hW.andLW i k fs l r hsmem hval.1
      let r1 := st.appendDeriv w.1
      have hmi' := r1.2.2.2 (idxMap i) _ hmi
      let cutF := T.tr (fs.getD k (.const true))
      let res := r1.1.1.pushCutWithCtx r1.1.2 (idxMap i)
        [T.tr (.bigAnd fs)] [cutF] (cutF :: l.map T.tr) (r.map T.tr)
        cutF (T.tr (.bigAnd fs) :: l.map T.tr) (r.map T.tr)
        r1.2.1 hmi'
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
        (fun y hy => hy)
        (seqMapFlat_depth_le T ⟨.bigAnd fs :: l, fs.getD k (.const true) :: r⟩)
        (seqMapFlat_depth_le T ⟨fs.getD k (.const true) :: .bigAnd fs :: l, r⟩)
        (seqMapFlat_depth_le T ⟨.bigAnd fs :: l, r⟩)
      refine ⟨res.1, res.2.1, ?_, fun j S hj => res.2.2.2 j S (r1.2.2.2 j S hj)⟩
      have h1 := seqMapFlat_size_le_BM T hM_tr hszB
      have hcf : cutF.size ≤ M := hM_tr _
      have hr1 := r1.2.2.1
      have hw := w.2
      have hres := res.2.2.1
      have hcut := compile_cut_le B M
      simp only [AC0ModPFregeStep.sequent, seqMapFlat, List.map_cons] at h1 hres
      omega
  | orR i k fs l r =>
      dsimp only [AC0ModPFregeStep.isValid] at hval
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
      have hmi := hmap i ⟨l, fs.getD k (.const false) :: r⟩ hval.2
      let w := hW.orRW i k fs l r hsmem hval.1
      let r1 := st.appendDeriv w.1
      have hmi' := r1.2.2.2 (idxMap i) _ hmi
      let cutF := T.tr (fs.getD k (.const false))
      let res := r1.1.1.pushCutWithCtx (idxMap i) r1.1.2
        (l.map T.tr) (cutF :: r.map T.tr) [cutF] [T.tr (.bigOr fs)]
        cutF (l.map T.tr) (T.tr (.bigOr fs) :: r.map T.tr)
        hmi' r1.2.1
        (fun x hx => hx)
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy'))
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (fun y hy => by rw [List.mem_singleton.mp hy]; exact List.mem_cons_self)
        (seqMapFlat_depth_le T ⟨l, fs.getD k (.const false) :: .bigOr fs :: r⟩)
        (seqMapFlat_depth_le T ⟨fs.getD k (.const false) :: l, .bigOr fs :: r⟩)
        (seqMapFlat_depth_le T ⟨l, .bigOr fs :: r⟩)
      refine ⟨res.1, res.2.1, ?_, fun j S hj => res.2.2.2 j S (r1.2.2.2 j S hj)⟩
      have h1 := seqMapFlat_size_le_BM T hM_tr hszB
      have hcf : cutF.size ≤ M := hM_tr _
      have hr1 := r1.2.2.1
      have hw := w.2
      have hres := res.2.2.1
      have hcut := compile_cut_le B M
      simp only [AC0ModPFregeStep.sequent, seqMapFlat, List.map_cons] at h1 hres
      omega
  | andR ks fs l r =>
      exact compileAndRStep T allSteps G M B hW hM_tr st prev idxMap hmap ks fs l r hsmem hval hszB
  | orL ks fs l r =>
      exact compileOrLStep T allSteps G M B hW hM_tr st prev idxMap hmap ks fs l r hsmem hval hszB
  | modPEmptyTrue =>
      let w := hW.modPEmptyTrueW hsmem
      let r := st.appendDeriv w.1
      refine ⟨r.1, r.2.1, ?_, r.2.2.2⟩
      have := r.2.2.1; have := w.2; omega
  | modPEmptyFalse r₀ =>
      have hr0 : r₀.val ≠ 0 := of_decide_eq_true hval
      let w := hW.modPEmptyFalseW r₀ hsmem hr0
      let res := st.appendDeriv w.1
      refine ⟨res.1, res.2.1, ?_, res.2.2.2⟩
      have := res.2.2.1; have := w.2; omega
  | modPStepTrueIn r₀ f fs =>
      let w := hW.modPStepTrueInW r₀ f fs hsmem
      let res := st.appendDeriv w.1
      refine ⟨res.1, res.2.1, ?_, res.2.2.2⟩
      have := res.2.2.1; have := w.2; omega
  | modPStepTrueOut r₀ f fs =>
      let w := hW.modPStepTrueOutW r₀ f fs hsmem
      let res := st.appendDeriv w.1
      refine ⟨res.1, res.2.1, ?_, res.2.2.2⟩
      have := res.2.2.1; have := w.2; omega
  | modPStepFalseIn r₀ f fs =>
      let w := hW.modPStepFalseInW r₀ f fs hsmem
      let res := st.appendDeriv w.1
      refine ⟨res.1, res.2.1, ?_, res.2.2.2⟩
      have := res.2.2.1; have := w.2; omega
  | modPStepFalseOut r₀ f fs =>
      let w := hW.modPStepFalseOutW r₀ f fs hsmem
      let res := st.appendDeriv w.1
      refine ⟨res.1, res.2.1, ?_, res.2.2.2⟩
      have := res.2.2.1; have := w.2; omega
  | modPUnique r₁ r₂ fs =>
      have hne : r₁ ≠ r₂ := of_decide_eq_true hval
      let w := hW.modPUniqueW r₁ r₂ fs hsmem hne
      let res := st.appendDeriv w.1
      refine ⟨res.1, res.2.1, ?_, res.2.2.2⟩
      have := res.2.2.1; have := w.2; omega
  | modPExhaust fs =>
      let w := hW.modPExhaustW fs hsmem
      let res := st.appendDeriv w.1
      refine ⟨res.1, res.2.1, ?_, res.2.2.2⟩
      have := res.2.2.1; have := w.2; omega

/-- Helper: arithmetic step for `compileStepListFlat`. -/
private theorem compileStepListFlat_arith {a b c k G R : Nat}
    (h1 : b ≤ a + G + R) (h2 : c ≤ b + k * (G + R)) :
    c ≤ a + (k + 1) * (G + R) := by
  have hmul : (k + 1) * (G + R) = k * (G + R) + (G + R) := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Helper: updated index-map invariant after appending one compiled step. -/
private theorem compileStepListFlat_hmap' {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf)
    (st st' : AC0ModPTraceState p n hp cnf 3) (idx' : Nat)
    (prev : List (AC0ModPSequent p n)) (idxMap : Nat → Nat)
    (s : AC0ModPFregeStep p n)
    (hmap : ∀ i S, ac0ModPGet prev i = some S →
      ac0ModPGet (ac0ModPRun hp [] st.steps) (idxMap i) = some (seqMapFlat T S))
    (hget' : ac0ModPGet (ac0ModPRun hp [] st'.steps) idx' = some (seqMapFlat T (s.sequent hp)))
    (hpres' : ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
      ac0ModPGet (ac0ModPRun hp [] st'.steps) i = some S) :
    ∀ i S, ac0ModPGet (prev ++ [s.sequent hp]) i = some S →
      ac0ModPGet (ac0ModPRun hp [] st'.steps) (if i = prev.length then idx' else idxMap i) =
        some (seqMapFlat T S) := by
  intro i S hi
  dsimp only [ac0ModPGet] at hi
  by_cases heq : i = prev.length
  · subst heq
    simp only [↓reduceIte]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
    cases hi
    exact hget'
  · simp only [heq, ↓reduceIte]
    have hlt : i < prev.length := by
      by_contra hge
      have hgt : prev.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm heq)
      rw [List.getElem?_append_right (Nat.le_of_lt hgt)] at hi
      have hge1 : 1 ≤ i - prev.length := by omega
      have hnone := List.getElem?_eq_none (l := [s.sequent hp]) (by simpa using hge1)
      rw [hnone] at hi
      cases hi
    rw [List.getElem?_append_left hlt] at hi
    exact hpres' _ _ (hmap i S hi)

/-- Helper: compile an arbitrary list of valid steps `ss` into `AC0ModPTraceState p n hp cnf 3`. -/
private def compileStepListFlat {p n : Nat} {hp : 0 < p} {cnf : CNF n}
    (T : FlatTranslationSpec p n hp cnf)
    (allSteps : List (AC0ModPFregeStep p n)) (G M B : Nat)
    (hW : LocalFlatGateWitnesses p n hp cnf T allSteps G)
    (hM_tr : ∀ φ, (T.tr φ).size ≤ M) :
    ∀ (ss : List (AC0ModPFregeStep p n))
      (st : AC0ModPTraceState p n hp cnf 3)
      (prev : List (AC0ModPSequent p n)) (idxMap : Nat → Nat),
      (∀ i S, ac0ModPGet prev i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) (idxMap i) = some (seqMapFlat T S)) →
      (∀ s ∈ ss, s ∈ allSteps) →
      ac0ModPStepsValid hp cnf prev ss = true →
      (∀ s ∈ ss, (s.sequent hp).size ≤ B) →
      { out : AC0ModPTraceState p n hp cnf 3 × (Nat → Nat) //
        (∀ i S, ac0ModPGet (ac0ModPRun hp prev ss) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) (out.2 i) = some (seqMapFlat T S)) ∧
        out.1.sumSize ≤ st.sumSize + ss.length * (G + 6 * (B + 2) ^ 3 * (M + 4)) }
  | [], st, _, idxMap, hmap, _, _, _ =>
      ⟨(st, idxMap), hmap, by simp⟩
  | s :: ss, st, prev, idxMap, hmap, hmem, hval, hsz =>
      have hval' : s.isValid hp cnf prev = true ∧
          ac0ModPStepsValid hp cnf (prev ++ [s.sequent hp]) ss = true := by
        simpa only [ac0ModPStepsValid, Bool.and_eq_true] using hval
      match compileOneStepFlat T allSteps G M B hW hM_tr st prev idxMap hmap s
          (hmem s List.mem_cons_self) hval'.1 (hsz s List.mem_cons_self) with
      | ⟨(st', idx'), hget', hsz', hpres'⟩ =>
          match compileStepListFlat T allSteps G M B hW hM_tr ss st'
              (prev ++ [s.sequent hp]) (fun i => if i = prev.length then idx' else idxMap i)
              (compileStepListFlat_hmap' T st st' idx' prev idxMap s hmap hget' hpres')
              (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hval'.2
              (fun x hx => hsz x (List.mem_cons_of_mem _ hx)) with
          | ⟨out, hmap_out, hsz_out⟩ =>
              ⟨out, hmap_out, compileStepListFlat_arith hsz' hsz_out⟩

/-- Helper: every step sequent size in a derivation is bounded by `π.symbolSize`. -/
private theorem step_sequent_size_le_symbolSize {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {target : AC0ModPSequent p n} (π : AC0ModPFregeDerivation p hp cnf d target) :
    ∀ s ∈ π.steps, (s.sequent hp).size ≤ π.symbolSize := by
  have hmem_run : ∀ (prev : List (AC0ModPSequent p n)) (ss : List (AC0ModPFregeStep p n))
      (s : AC0ModPFregeStep p n), s ∈ ss → s.sequent hp ∈ ac0ModPRun hp prev ss := by
    intro prev ss s hs
    induction ss generalizing prev with
    | nil => cases hs
    | cons a as ih =>
        dsimp only [ac0ModPRun]
        rcases List.mem_cons.mp hs with rfl | has
        · have hsub : ∀ (p0 : List (AC0ModPSequent p n)) (xs : List (AC0ModPFregeStep p n))
              (S : AC0ModPSequent p n), S ∈ p0 → S ∈ ac0ModPRun hp p0 xs := by
            intro p0 xs S hS
            induction xs generalizing p0 with
            | nil => exact hS
            | cons b bs ihb => exact ihb _ (List.mem_append_left _ hS)
          exact hsub _ as _ (List.mem_append_right _ List.mem_cons_self)
        · exact ih _ has
  have hfold_ge : ∀ (xs : List (AC0ModPSequent p n)) (init : Nat) (S : AC0ModPSequent p n),
      S ∈ xs → S.size ≤ xs.foldl (fun acc T => acc + T.size) init := by
    intro xs
    induction xs with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
        intro init S hS
        dsimp only [List.foldl_cons]
        rcases List.mem_cons.mp hS with rfl | has
        · have hmono : ∀ (ys : List (AC0ModPSequent p n)) (k : Nat),
              k ≤ ys.foldl (fun acc T => acc + T.size) k := by
            intro ys
            induction ys with
            | nil => intro k; exact Nat.le_refl k
            | cons b bs ihb =>
                intro k
                dsimp only [List.foldl_cons]
                exact Nat.le_trans (Nat.le_add_right k b.size) (ihb _)
          exact Nat.le_trans (Nat.le_add_left S.size init) (hmono as _)
        · exact ih _ S has
  intro s hs
  dsimp only [AC0ModPFregeDerivation.symbolSize]
  have h1 := hfold_ge (ac0ModPRun hp [] π.steps) 0 (s.sequent hp) (hmem_run [] π.steps s hs)
  omega

/-- Helper: step count of a derivation equals `π.steps.length`. -/
theorem stepCount_eq_length {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {target : AC0ModPSequent p n} (π : AC0ModPFregeDerivation p hp cnf d target) :
    π.stepCount = π.steps.length := rfl

/-- **Constructive Depth-`3` Flat `AC⁰[p]`-Frege Compilation Theorem
(`bkz_compile_to_flat_depth3_refutation`):**
given *any* depth-`d` `AC0ModPFregeRefutation p hp cnf d` `π`, *any* depth-`≤ 2` translation
`T : FlatTranslationSpec p n hp cnf` with `∀ φ, (T.tr φ).size ≤ M`, and `LocalFlatGateWitnesses`
of size `≤ G` for the non-structural gates in `π.steps`, constructs a genuine kernel-checked
depth-`3` `AC0ModPFregeRefutation p hp cnf 3` of explicit symbol size
`≤ π.stepCount * (G + 6 * (π.symbolSize + 2) ^ 3 * (M + 4)) + 2`. -/
def bkz_compile_to_flat_depth3_refutation {p n d G M : Nat} (hp : 0 < p) {cnf : CNF n}
    (π : AC0ModPFregeRefutation p hp cnf d)
    (T : FlatTranslationSpec p n hp cnf)
    (hM_tr : ∀ φ, (T.tr φ).size ≤ M)
    (hW : LocalFlatGateWitnesses p n hp cnf T π.steps G) :
    { π₃ : AC0ModPFregeRefutation p hp cnf 3 //
      π₃.symbolSize ≤ π.stepCount * (G + 6 * (π.symbolSize + 2) ^ 3 * (M + 4)) + 2 } :=
  match compileStepListFlat T π.steps G M π.symbolSize hW hM_tr
      π.steps (AC0ModPTraceState.empty hp cnf 3) [] (fun _ => 0)
      (fun _ _ h => by simp [ac0ModPGet] at h)
      (fun _ hs => hs) π.valid (step_sequent_size_le_symbolSize π) with
  | ⟨(compSt, compMap), hcompMap, hcompSz⟩ =>
      have hlast_get : ac0ModPGet (ac0ModPRun hp [] π.steps) (π.steps.length - 1) = some ⟨[], []⟩ :=
        π.getElem?_last
      have hbot : ac0ModPGet (ac0ModPRun hp [] compSt.steps) (compMap (π.steps.length - 1)) =
          some ⟨[], []⟩ := by
        have h := hcompMap (π.steps.length - 1) ⟨[], []⟩ hlast_get
        simpa [seqMapFlat] using h
      let fin := compSt.push (.struct (compMap (π.steps.length - 1)) [] []) (by
        dsimp only [AC0ModPFregeStep.isValid]
        rw [hbot]
        simp) (by simp [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth])
      let π₃ : AC0ModPFregeRefutation p hp cnf 3 :=
        { steps := fin.1.1.steps
          valid := fin.1.1.valid
          nonempty := by
            have hget := fin.2.2.1
            intro hemp
            rw [hemp] at hget
            simp [ac0ModPGet, ac0ModPRun] at hget
          last_eq := by
            have hget := fin.2.2.1
            have hlen : fin.1.2 = compSt.steps.length := fin.2.1
            have hfin_len : fin.1.1.steps.length = compSt.steps.length + 1 := by
              dsimp only [fin, AC0ModPTraceState.push]
              simp
            rw [List.getD_eq_getElem?_getD, hfin_len, Nat.add_sub_cancel]
            dsimp only [ac0ModPGet] at hget
            rw [hlen] at hget
            rw [hget]
            rfl
          depth_le := fin.1.1.depth_le }
      ⟨π₃, by
        have h1 : π₃.symbolSize = fin.1.1.sumSize + 1 := rfl
        have h2 : fin.1.1.sumSize = compSt.sumSize + 1 := fin.2.2.2.1
        have h3 : compSt.sumSize ≤ π.steps.length * (G + 6 * (π.symbolSize + 2) ^ 3 * (M + 4)) := by
          simpa [AC0ModPTraceState.empty, AC0ModPTraceState.sumSize, ac0ModPRun] using hcompSz
        dsimp only [AC0ModPFregeDerivation.stepCount]
        omega⟩

/-! ## Section 3: BKZ Quasipolynomial Depth Collapse & Paris–Wilkie `BKZArithProof` Bridge -/

/-- Collect all formulas appearing in a list of sequents. -/
def sequentsFormulas {p n : Nat} : List (AC0ModPSequent p n) → List (AC0ModPFormula p n)
  | [] => []
  | S :: Ss => S.lhs ++ S.rhs ++ sequentsFormulas Ss

/-- Total circuit size of `sequentsFormulas Ss` is bounded by the sum of sequent sizes in `Ss`. -/
theorem listSumSize_sequentsFormulas_le {p n : Nat} :
    ∀ (Ss : List (AC0ModPSequent p n)),
      AC0ModPCircuit.size.listSumSize (sequentsFormulas Ss) ≤
        Ss.foldl (fun acc S => acc + S.size) 0 := by
  have happ : ∀ (l₁ l₂ : List (AC0ModPFormula p n)),
      AC0ModPCircuit.size.listSumSize (l₁ ++ l₂) =
      AC0ModPCircuit.size.listSumSize l₁ + AC0ModPCircuit.size.listSumSize l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [AC0ModPCircuit.size.listSumSize]
    | cons a as ih =>
        simp only [List.cons_append, AC0ModPCircuit.size.listSumSize, ih, Nat.add_assoc]
  have hfold_add : ∀ (xs : List (AC0ModPSequent p n)) (k : Nat),
      xs.foldl (fun acc S => acc + S.size) k = k + xs.foldl (fun acc S => acc + S.size) 0 := by
    intro xs
    induction xs with
    | nil => intro k; simp
    | cons a as ih =>
        intro k
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (k + a.size), ih a.size, Nat.add_assoc]
  intro Ss
  induction Ss with
  | nil => simp [sequentsFormulas, AC0ModPCircuit.size.listSumSize]
  | cons S Ss ih =>
      simp only [sequentsFormulas, List.foldl_cons, Nat.zero_add, happ]
      rw [hfold_add Ss S.size]
      have hSsz : S.size = AC0ModPCircuit.size.listSumSize S.lhs +
          AC0ModPCircuit.size.listSumSize S.rhs + 1 := rfl
      omega

/-- Every formula in `sequentsFormulas (ac0ModPRun hp [] π.steps)` has depth `≤ d`. -/
theorem sequentsFormulas_depth_le {p n d : Nat} {hp : 0 < p} {cnf : CNF n}
    {target : AC0ModPSequent p n} (π : AC0ModPFregeDerivation p hp cnf d target) :
    ∀ φ ∈ sequentsFormulas (ac0ModPRun hp [] π.steps), φ.depth ≤ d := by
  have haux : ∀ (Ss : List (AC0ModPSequent p n)) (init : Nat),
      Ss.foldl (fun acc S => max acc S.depth) init ≤ d →
      ∀ φ ∈ sequentsFormulas Ss, φ.depth ≤ d := by
    intro Ss
    induction Ss with
    | nil => intro _ _ _ h; cases h
    | cons S Ss ih =>
        intro init hbd φ hφ
        simp only [List.foldl_cons] at hbd
        have hS_le : S.depth ≤ d := by
          have hmono : ∀ (xs : List (AC0ModPSequent p n)) (k : Nat),
              k ≤ xs.foldl (fun acc T => max acc T.depth) k := by
            intro xs
            induction xs with
            | nil => intro k; exact Nat.le_refl k
            | cons b bs ihb =>
                intro k
                dsimp only [List.foldl_cons]
                exact Nat.le_trans (Nat.le_max_left k b.depth) (ihb _)
          exact Nat.le_trans (Nat.le_max_right init S.depth) (Nat.le_trans (hmono Ss _) hbd)
        dsimp only [sequentsFormulas] at hφ
        rcases List.mem_append.mp hφ with h1 | h2
        · rcases List.mem_append.mp h1 with hL | hR
          · exact Nat.le_trans (mem_depth_le_seq (Or.inl hL)) hS_le
          · exact Nat.le_trans (mem_depth_le_seq (Or.inr hR)) hS_le
        · exact ih _ hbd φ h2
  exact haux (ac0ModPRun hp [] π.steps) 0 π.depth_le

/-- **Unconditional Quasipolynomial Flattening of All Proof Formulas (`bkz_proof_formulas_quasipoly_flat`):**
for any prime `p`, depth-`d` `AC0ModPFregeRefutation p hp cnf d` `π` of size `S = π.symbolSize`,
setting `r = Nat.log 2 (S + 2) + 2` and `Fs = sequentsFormulas (ac0ModPRun hp [] π.steps)`:
1. Every formula `φ ∈ Fs` compiles under any seed to a flat depth-`≤ 2` `MOD_p ∘ AND_{≤ D}`
   circuit (`D = (r * (p - 1)) ^ d`) of size `≤ 1 + p * (D + 1) * (n + 1) ^ D` (`IsFlatDepth2ModP D`),
2. For *every* fixed Boolean assignment `x : Fin n → Bool`, the simultaneous error probability
   over `CircuitSeedList p r Fs` that *any* formula in `π` differs from its flat polynomial is at
   most `1 / 2` (`2 * |bad| ≤ |Seed|`, in fact `≤ S / p^r`). -/
theorem bkz_proof_formulas_quasipoly_flat {p n d : Nat} [Fact p.Prime] {cnf : CNF n}
    (π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf d) :
    let S := π.symbolSize
    let r := Nat.log 2 (S + 2) + 2
    let D := (r * (p - 1)) ^ d
    let Fs := sequentsFormulas (ac0ModPRun (Fact.out : p.Prime).pos [] π.steps)
    (∀ φ ∈ Fs, ∀ ω : CircuitSeed p r φ,
      (flatRandCircuit (p := p) r φ ω).depth ≤ 2 ∧
      IsFlatDepth2ModP D (flatRandCircuit (p := p) r φ ω) ∧
      (flatRandCircuit (p := p) r φ ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
    (∀ x : Fin n → Bool,
      2 * (Finset.univ.filter fun ωs : CircuitSeedList p r Fs =>
        ∃ j : Fin Fs.length,
          MultilinearPoly.eval (randCircuitPolyAt (p := p) r Fs ωs j)
            (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing ((Fs[j.val]'j.isLt).eval x)).card ≤
      Fintype.card (CircuitSeedList p r Fs)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set S := π.symbolSize
  set r := Nat.log 2 (S + 2) + 2
  have hr : 1 ≤ r := by omega
  have hbase : 1 ≤ r * (p - 1) := Nat.mul_pos hr (Nat.le_sub_of_add_le hp2)
  set D := (r * (p - 1)) ^ d
  set Fs := sequentsFormulas (ac0ModPRun hp_pos [] π.steps)
  refine ⟨fun φ hφ ω => ?_, fun x => ?_⟩
  · have hφd : φ.depth ≤ d := sequentsFormulas_depth_le π φ hφ
    have hDle : (r * (p - 1)) ^ φ.depth ≤ D := Nat.pow_le_pow_right hbase hφd
    have hcol := bkz_circuit_prob_flat_collapse (p := p) hr φ
    refine ⟨hcol.1 ω, ?_, ?_⟩
    · have hflat2 := polyToFlatModPCircuit_isFlatDepth2 hp_pos ⟨1, hp2⟩
        ((r * (p - 1)) ^ φ.depth) (randCircuitPoly (p := p) r φ ω)
      -- Weaken width bound `(r * (p - 1)) ^ φ.depth ≤ D`
      have hweak : ∀ {D₁ D₂ : Nat} {ψ : AC0ModPFormula p n},
          D₁ ≤ D₂ → IsFlatDepth2ModP D₁ ψ → IsFlatDepth2ModP D₂ ψ := by
        intro D₁ D₂ ψ hle h1
        induction h1 with
        | term ht =>
            apply IsFlatDepth2ModP.term
            cases ht with
            | ofLit hl => exact IsFlatTerm.ofLit hl
            | bigAnd hl hls => exact IsFlatTerm.bigAnd (Nat.le_trans hl hle) hls
            | bigOr hl hls => exact IsFlatTerm.bigOr (Nat.le_trans hl hle) hls
        | neg _ ih => exact IsFlatDepth2ModP.neg ih
        | modP r₀ hts =>
            apply IsFlatDepth2ModP.modP
            intro t ht
            cases hts t ht with
            | ofLit hl => exact IsFlatTerm.ofLit hl
            | bigAnd hl hls => exact IsFlatTerm.bigAnd (Nat.le_trans hl hle) hls
            | bigOr hl hls => exact IsFlatTerm.bigOr (Nat.le_trans hl hle) hls
      exact hweak hDle hflat2
    · have hsz := hcol.2.1 ω
      have hpow : (n + 1) ^ ((r * (p - 1)) ^ φ.depth) ≤ (n + 1) ^ D :=
        Nat.pow_le_pow_right (Nat.succ_pos n) hDle
      have hmul : p * ((r * (p - 1)) ^ φ.depth + 1) * (n + 1) ^ ((r * (p - 1)) ^ φ.depth) ≤
          p * (D + 1) * (n + 1) ^ D :=
        Nat.mul_le_mul (Nat.mul_le_mul_left p (Nat.succ_le_succ hDle)) hpow
      exact Nat.le_trans hsz (Nat.add_le_add_left hmul 1)
  · have hfam := bkz_family_pointwise_smolensky (p := p) hr Fs x
    have hsumFs : AC0ModPCircuit.size.listSumSize Fs ≤ S := by
      have h1 := listSumSize_sequentsFormulas_le (ac0ModPRun hp_pos [] π.steps)
      dsimp only [S, Fs, AC0ModPFregeDerivation.symbolSize] at *
      omega
    have h2S : 2 * S ≤ p ^ r := by
      have hlt : S + 2 < 2 ^ (Nat.log 2 (S + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (S + 2)
      have h2pow : 2 * (S + 2) ≤ 2 ^ r := by
        have : 2 ^ r = 2 * 2 ^ (Nat.log 2 (S + 2) + 1) := by
          dsimp only [r]
          rw [pow_succ']
        omega
      have h2p : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp2 r
      omega
    have hmul : S * (2 * (Finset.univ.filter fun ωs : CircuitSeedList p r Fs =>
        ∃ j : Fin Fs.length,
          MultilinearPoly.eval (randCircuitPolyAt (p := p) r Fs ωs j)
            (MultilinearPoly.boolVecToRing x) ≠
          MultilinearPoly.boolToRing ((Fs[j.val]'j.isLt).eval x)).card) ≤
        S * Fintype.card (CircuitSeedList p r Fs) := by
      calc S * (2 * _)
            = (2 * S) * _ := by ring
        _ ≤ p ^ r * _ := Nat.mul_le_mul_right _ h2S
        _ ≤ AC0ModPCircuit.size.listSumSize Fs * Fintype.card (CircuitSeedList p r Fs) := hfam
        _ ≤ S * Fintype.card (CircuitSeedList p r Fs) := Nat.mul_le_mul_right _ hsumFs
    have hSpos : 0 < S := by
      dsimp only [S, AC0ModPFregeDerivation.symbolSize]; omega
    exact Nat.le_of_mul_le_mul_left hmul hSpos

/-- **Explicit BKZ Propositional Gate-Witness / `sWPHP` Realizability Hypothesis
(`BKZQuasipolyGateRealizability p d`):**
honestly states the BKZ (2015, §§5–6) propositional internalization step: for prime `p` and
constant depth `d`, there exists an exponent `c` such that every depth-`d` `AC⁰[p]`-Frege
refutation `π` of `cnf` admits a depth-`≤ 2` flat translation `T` and local depth-`3`
gate-compatibility witnesses of size and step-overhead bounded so that
`π.stepCount * (G + 6 * (π.symbolSize + 2)^3 * (M + 4)) + 1 ≤ qpolyBound c (π.symbolSize + cnfSize cnf + n)`. -/
def BKZQuasipolyGateRealizability (p d : Nat) [Fact p.Prime] : Prop :=
  ∃ c : Nat, ∀ {n : Nat} {cnf : CNF n}
    (π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf d),
    ∃ (T : FlatTranslationSpec p n (Fact.out : p.Prime).pos cnf) (G M : Nat),
      (∀ φ, (T.tr φ).size ≤ M) ∧
      Nonempty (LocalFlatGateWitnesses p n (Fact.out : p.Prime).pos cnf T π.steps G) ∧
      π.stepCount * (G + 6 * (π.symbolSize + 2) ^ 3 * (M + 4)) + 2 ≤
        qpolyBound c (π.symbolSize + cnfSize cnf + n)

/-- **BKZ Quasipolynomial Depth-Collapse Simulation (`bkz_quasipoly_depth_collapse`):**
under `BKZQuasipolyGateRealizability p d`, flat depth-`3` `AC⁰[p]`-Frege
(`flatAC0ModPFregeSystem p hp`) quasipolynomially simulates depth-`d` `AC⁰[p]`-Frege
(`ac0ModPFregeSystem p d hp`) via the constructive compiler `bkz_compile_to_flat_depth3_refutation`. -/
theorem bkz_quasipoly_depth_collapse (p d : Nat) [Fact p.Prime]
    (hreal : BKZQuasipolyGateRealizability p d) :
    QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
      (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) := by
  obtain ⟨c, hc⟩ := hreal
  refine ⟨c, fun {n cnf} π => ?_⟩
  obtain ⟨T, G, M, hM, ⟨hW⟩, hbd⟩ := hc π
  let res := bkz_compile_to_flat_depth3_refutation (Fact.out : p.Prime).pos π T hM hW
  exact ⟨res.1, Nat.le_trans res.2 hbd⟩

/-- **BKZ Paris–Wilkie Translation of `sWPHP` Axioms (`pwTranslateModP_bkzSWPHP_taut`):**
every `sWPHP` axiom instance `bkzSWPHPForm p x y y₂ a b φ` (under `BKZSWPHPFresh`) translates via
`pwTranslateModP` into a constant-depth polynomial-size `AC0ModPFormula p n` that is a Boolean
tautology on all words of length `n`. -/
theorem pwTranslateModP_bkzSWPHP_taut {p x y y₂ : Nat} (hp : 0 < p) {a b : NumTerm}
    {φ : SigmaB0ModPForm p} (hf : BKZSWPHPFresh x y y₂ a b φ) (n B : Nat) (hB : n + 2 ≤ B)
    (ρ : Nat → Nat) (hρ : ∀ z, ρ z ≤ B) :
    let ψ := bkzSWPHPForm p x y y₂ a b φ
    (pwTranslateModP hp n ρ ψ).depth ≤ ψ.qdepth ∧
    (pwTranslateModP hp n ρ ψ).size ≤ B ^ ψ.sizeExp ∧
    ∀ (w : Word) (hw : w.length = n), (pwTranslateModP hp n ρ ψ).eval (wordToFin w hw) = true := by
  refine ⟨pwTranslateModP_depth_le hp n _ ρ, pwTranslateModP_size_le_pow hp n _ B hB ρ hρ,
    fun w hw => ?_⟩
  rw [eval_pwTranslateModP hp n w hw _ ρ]
  exact satSigmaB0ModP_bkzSWPHPForm hf ρ (singleStr w)

/-- **BKZ Paris–Wilkie Bridge (`bkz_paris_wilkie_v0ModP_bridge`):**
combines `ModularFregeSeparations.v0ModP_translates_to_ac0ModPFrege` (compiling every `V0ModPProof`
into polynomial-size constant-depth `AC⁰[p]`-Frege) with `BKZArithProof` soundness and
`pwTranslateModP_bkzSWPHP_taut` for every `sWPHP` instance. -/
theorem bkz_paris_wilkie_v0ModP_bridge {p : Nat} (hp : 0 < p) :
    (∀ {φ : SigmaB0ModPForm p} (π : V0ModPProof p [] [φ]) (n : Nat),
      ∃ D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound π)
        { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) φ] },
        D.symbolSize ≤ (p + n + 2) ^ (v0EnvMult π * v0SizeExp π)) ∧
    (∀ {φ : SigmaB0ModPForm p}, BKZArithProof p [] [φ] → ∀ (n : Nat) (w : Word) (hw : w.length = n),
      (pwTranslateModP hp n (fun _ => 0) φ).eval (wordToFin w hw) = true) := by
  refine ⟨fun π n => ⟨(v0ModP_translates_to_ac0ModPFrege hp π n).1,
    (v0ModP_translates_to_ac0ModPFrege hp π n).2⟩, fun π n w hw => ?_⟩
  rw [eval_pwTranslateModP hp n w hw _ (fun _ => 0)]
  obtain ⟨δ, hδ, ht⟩ := bkzArith_sound hp π (fun _ => 0) (singleStr w) (fun _ h => by cases h)
  rw [List.mem_singleton.mp hδ] at ht
  exact ht

/-! ## Section 4: Depth-`2` Algebraic (`NS_{𝔽_p}` / `PC_{𝔽_p}`) Boundary & Lower-Bound Equivalence -/

/-- **Depth-`2` Algebraic (`NS_{𝔽_p}` / `PC_{𝔽_p}`) Boundary (`bkz_depth2_algNS_boundary`):**
connects flat depth-`2` `MOD_p` formulas with `AlgNSRefutation (ZMod p)` and `PCProof (ZMod p)` on
`Count_m^N`:
1. Every `MultilinearPoly (ZMod p) n` of degree `≤ D` compiles to an exact `IsFlatDepth2ModP D`
   formula of depth `≤ 2` and size `≤ 1 + p * (D + 1) * (n + 1) ^ D`;
2. Whenever `p ∣ m` and `p ∤ S.numV`, `Count_m^N` admits degree-`≤ 1` `AlgNS` and `PC` refutations
   over `ZMod p` AND polynomial-size depth-`1` (hence flat depth-`≤ 3`) `AC⁰[p]`-Frege refutations;
3. For distinct primes `p ≠ q`, `k`-evaluated `QMatchTreeDeriv` trees over `AC⁰ + Count_p` on
   `Count_q^N` still require `Ω(N / q²)` height via `bikpp_ac0_plus_countP_on_countQ_height_lb`. -/
theorem bkz_depth2_algNS_boundary (p : Nat) [Fact p.Prime] :
    (∀ (n D : Nat) (r₀ : Fin p) (P : MultilinearPoly (ZMod p) n), P.degLe D →
      let F := polyToFlatModPCircuit (Fact.out : p.Prime).pos r₀ D P
      IsFlatDepth2ModP D F ∧ F.depth ≤ 2 ∧ F.size ≤ 1 + p * (D + 1) * (n + 1) ^ D ∧
      ∀ x : Fin n → Bool,
        F.eval x = decide (MultilinearPoly.eval P (MultilinearPoly.boolVecToRing x) = (r₀.val : ZMod p))) ∧
    (∀ {m Δ : Nat} (S : UniformCountSpec m),
      (∀ v : Fin S.numV, (S.inc v).length ≤ Δ) → p ∣ m → ¬ (p ∣ S.numV) →
      ∃ π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos (countCNF S) 3,
        π.symbolSize ≤ S.numV * (500 * p * p * (Δ + 12) ^ 3) +
          6000 * p ^ 3 * (m * S.numE + S.numV * Δ + S.numV + p + 12) ^ 4) ∧
    (∀ (q N h : Nat) [Fact q.Prime], p ≠ q → ¬ (q ∣ N) →
      35 * 30804 * q ^ 2 ≤ N →
      QMatchTreeDeriv p q N h (.leaf false) →
      ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨fun n D r₀ P hdeg =>
      ⟨polyToFlatModPCircuit_isFlatDepth2 hp_pos r₀ D P,
       polyToFlatModPCircuit_depth_le hp_pos r₀ D P,
       polyToFlatModPCircuit_size_le hp_pos r₀ D P,
       polyToFlatModPCircuit_eval hp_pos r₀ D P hdeg⟩,
    fun S hΔ hpm hpN => ?_,
    fun q N h _ hne hndiv hN D =>
      bikpp_ac0_plus_countP_on_countQ_height_lb (p := p) (q := q) hne hndiv hN D⟩
  have h1 := countCNF_ac0ModPFrege_poly_refutation (p := p) (d := 3) hp2 (by decide : 1 ≤ 3)
    hpm S hΔ hpN
  exact ⟨h1.1, h1.2⟩

/-- **Sharp Proof-Complexity Lower-Bound Equivalence (`bkz_depth3_lb_equivalence`):**
for every prime `p` and every unbounded CNF family `fam`:
1. (**Upward monotonicity, unconditional:**) if `fam` has a super-quasipolynomial lower bound for
   `AC⁰[p]`-Frege at *any* depth `d ≥ 3`, then it has a super-quasipolynomial lower bound for
   flat depth-`3` `AC⁰[p]`-Frege (`flatAC0ModPFregeSystem p hp`).
2. (**Downward BKZ collapse transfer, unconditional given quasipolynomial collapse:**) if flat
   depth-`3` `AC⁰[p]`-Frege quasipolynomially simulates every constant-depth `AC⁰[p]`-Frege system
   (in particular whenever `∀ d, BKZQuasipolyGateRealizability p d` holds), then a
   super-quasipolynomial lower bound for flat depth-`3` `AC⁰[p]`-Frege **already implies**
   super-polynomial lower bounds for **all** constant-depth `AC⁰[p]`-Frege systems
   `ac0ModPFregeSystem p d hp` (`∀ d : Nat`). -/
theorem bkz_depth3_lb_equivalence (p : Nat) [Fact p.Prime]
    (fam : Nat → Σ n : Nat, CNF n)
    (hunb : ∀ B : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, B ≤ cnfSize (fam k).2 + (fam k).1) :
    ((∃ d ≥ 3, HasSuperQuasipolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam) →
      HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam) ∧
    ((∀ d : Nat, QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
        (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) →
      HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam →
      ∀ d : Nat, HasSuperPolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam) ∧
    ((∀ d : Nat, BKZQuasipolyGateRealizability p d) →
      HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam →
      ∀ d : Nat, HasSuperPolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, hd, hlb⟩ c
    obtain ⟨k₀, hk₀⟩ := hlb c
    refine ⟨k₀, fun k hk π₃ => ?_⟩
    let πd : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos (fam k).2 d := π₃.weakenDepth hd
    have hgt := hk₀ k hk πd
    have heq : (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos).size π₃ = πd.symbolSize :=
      (AC0ModPFregeDerivation.weakenDepth_symbolSize π₃ hd).symm
    rwa [heq]
  · intro hsim hlb d
    exact bkz_super_qpoly_flat_implies_super_poly_all_depths hunb (hsim d) hlb
  · intro hreal hlb d
    exact bkz_super_qpoly_flat_implies_super_poly_all_depths hunb
      (bkz_quasipoly_depth_collapse p d (hreal d)) hlb

/-- **Flat `AC⁰[p]`-Frege Collapse Synthesis (`bkz_flat_frege_collapse_synthesis`):**
master bundle for `BKZFlatAC0ModPFregeCollapse` combining quasipolynomial flattening of proof
formulas, constructive depth-`3` compilation, Paris–Wilkie translation of `V⁰(p) + sWPHP`,
depth-`2` algebraic `Count_m^N` boundary, and the sharp depth-`3` lower-bound equivalence. -/
theorem bkz_flat_frege_collapse_synthesis (p : Nat) [Fact p.Prime] :
    (∀ {n d : Nat} {cnf : CNF n}
      (π : AC0ModPFregeRefutation p (Fact.out : p.Prime).pos cnf d),
      let S := π.symbolSize
      let r := Nat.log 2 (S + 2) + 2
      let D := (r * (p - 1)) ^ d
      let Fs := sequentsFormulas (ac0ModPRun (Fact.out : p.Prime).pos [] π.steps)
      (∀ φ ∈ Fs, ∀ ω : CircuitSeed p r φ,
        (flatRandCircuit (p := p) r φ ω).depth ≤ 2 ∧
        IsFlatDepth2ModP D (flatRandCircuit (p := p) r φ ω)) ∧
      (∀ x : Fin n → Bool,
        2 * (Finset.univ.filter fun ωs : CircuitSeedList p r Fs =>
          ∃ j : Fin Fs.length,
            MultilinearPoly.eval (randCircuitPolyAt (p := p) r Fs ωs j)
              (MultilinearPoly.boolVecToRing x) ≠
            MultilinearPoly.boolToRing ((Fs[j.val]'j.isLt).eval x)).card ≤
        Fintype.card (CircuitSeedList p r Fs))) ∧
    (∀ d : Nat, BKZQuasipolyGateRealizability p d →
      QuasiPSimulates (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos)
        (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos)) ∧
    (∀ (fam : Nat → Σ n : Nat, CNF n),
      (∀ B : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀, B ≤ cnfSize (fam k).2 + (fam k).1) →
      (∀ d : Nat, BKZQuasipolyGateRealizability p d) →
      HasSuperQuasipolyLB (flatAC0ModPFregeSystem p (Fact.out : p.Prime).pos) fam →
      ∀ d : Nat, HasSuperPolyLB (ac0ModPFregeSystem p d (Fact.out : p.Prime).pos) fam) :=
  ⟨fun π =>
      ⟨fun φ hφ ω => ⟨(bkz_proof_formulas_quasipoly_flat (p := p) π).1 φ hφ ω |>.1,
        (bkz_proof_formulas_quasipoly_flat (p := p) π).1 φ hφ ω |>.2.1⟩,
       (bkz_proof_formulas_quasipoly_flat (p := p) π).2⟩,
   fun d hreal => bkz_quasipoly_depth_collapse p d hreal,
   fun fam hunb hreal hlb d => (bkz_depth3_lb_equivalence p fam hunb).2.2 hreal hlb d⟩

end PNP.BKZFlatAC0ModPFregeCollapse

