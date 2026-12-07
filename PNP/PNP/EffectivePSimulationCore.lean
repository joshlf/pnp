/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OptimalProofSystems
import PNP.PolyTimeTransducerBridge
import PNP.ProofAutomatabilityCore
import PNP.FinitisticConsistencyAndRefCore

/-!
# Effectively Polynomial Simulations (`EffectivePSimulationCore`)

This module formalizes Pitassi and Santhanam's (*ICS 2010*, pp. 370–382) framework of
**effectively polynomial simulations** (`EffPSim` / `EffSim`) alongside parameter-free effective
simulations (`EffPSim0` / `EffSim0`) over clocked `BinaryMachine` Cook–Reckhow propositional proof
verifiers (`PNP.OptimalProofSystems.CookReckhowVerifier`), connecting directly to standard
Cook–Reckhow `p`-simulation (`OptimalProofSystems.pSimulates`), Krajíček–Pudlák proof-size
simulation (`OptimalProofSystems.optimalSimulates`), and length-indexed proof relations
(`PNP.FinitisticConsistencyAndRefCore.ProofRel`).

## Main Components

1. **Polynomial-Time Word-Pair & Budget Infrastructure (Section 1):**
   - Unary budget word `unaryOnes m := List.replicate m true`, length-bound extraction from
     `CorePolyTimeFn` via `corePolyTimeFn_iff_polyTimeBlockMap`, and polynomial arithmetic helpers
     for composing polynomial bounds cleanly.
2. **Parameter-Free & Size-Parameterized Effective Simulations (Section 2):**
   - `EffPSim0Via U V f` / `EffPSim0 U V` and `EffSim0Via U V f` / `EffSim0 U V`: parameter-free
     effective (`p`-)simulation via a polynomial-time truth-preserving formula transformation
     `f : Word → Word` (`coSatWord x = coSatWord (f x)`).
   - `EffPSimVia U V f` / `EffPSim U V` and `EffSimVia U V f` / `EffSim U V`: Pitassi–Santhanam
     size-parameterized effective (`p`-)simulation via a polynomial-time transformation
     `f : (F, 1^m) ↦ f(F, 1^m)` (encoded via `pairProof x (unaryOnes m)`) preserving unsatisfiability
     (`coSatWord x = coSatWord (f (pairProof x u))`, hence `unSatWord ↔ coSatWord` on encoded
     propositional formulas) with polynomial output size `|f(F, 1^m)| ≤ poly(|F| + m)` and
     polynomial proof-size / `p`-time proof translation whenever `|π| ≤ m`.
3. **Algebraic Preorder & Strict-Relaxation Hierarchy (Section 3):**
   - Reflexivity and transitivity (`effPSim0_refl`, `effPSim0_trans`, `effPSim_refl`, `effPSim_trans`,
     `effSim0_refl`, `effSim0_trans`, `effSim_refl`, `effSim_trans`) via explicit polynomial-budget
     padding on composed reductions.
   - Strict relaxation chain:
     `pSimulates → EffPSim0 → EffPSim → EffSim` (`pSim_implies_effPSim`, `effPSim_implies_effSim`)
     and `optimalSimulates → EffSim0 → EffSim`.
4. **Constructive Wrapper Verifiers, Polynomial Boundedness, and Lower-Bound Transfer (Section 4):**
   - Explicit sound and complete `CookReckhowVerifier` wrappers `wrapEffVerifier0 U f` (exact iff
     `effPSim0Via_iff_wrap0_pSimulates`, `effSim0Via_iff_wrap0_optimalSimulates`) and
     `wrapEffVerifier U f` (`effPSimVia_implies_wrap_pSimulates`,
     `effSimVia_implies_wrap_optimalSimulates`).
   - Invariance of polynomial boundedness (`effPSim_preserves_polyBounded`,
     `effSim_preserves_polyBounded`) and transfer of super-polynomial proof-size lower bounds across
     transformed formula families (`effPSim_transfers_superpoly_lb`).
5. **Exact Optimality Equivalence (Section 5):**
   - `IsUniformEffPOptimal U` / `IsUniformEffOptimal U` (uniform poly-time reduction `f`) and
     `IsEffPOptimal U` / `IsEffOptimal U` (per-system `f_V`).
   - Exact constructive optimality equivalences `effPOptimal_iff_pOptimal` and
     `effOptimal_iff_optimal`: a uniformly effectively `p`-optimal (resp. optimal) proof system
     exists **if and only if** a standard `p`-optimal (resp. optimal) proof system exists, via
     `wrapEffVerifier`.
   - For per-system `IsEffPOptimal U`: `isPOptimal_implies_isEffPOptimal`, exact equivalence
     `isEffPOptimal_iff_isPOptimal_of_wrapClosed` under wrapper closure, and connection to
     `CoNP_Q4_Model` and `OptimalIn VerifierAdm`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.EffectivePSimulation

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.ProofAutomatabilityCore
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel

/-! ## Section 1: Unary Budget Encoding, Length Bounds, and Polynomial Helpers -/

section Helpers

/-- Canonical unary budget word `1^m` of bit-length `m`. -/
def unaryOnes (m : Nat) : Word :=
  List.replicate m true

/-- Exact bit-length of `unaryOnes m`. -/
@[simp] theorem unaryOnes_length (m : Nat) : (unaryOnes m).length = m :=
  List.length_replicate

/-- Every `CorePolyTimeFn f` admits an explicit polynomial output-length bound
`(f x).length ≤ c * (x.length + 1) ^ k`. -/
theorem corePolyTimeFn_length_bound {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  obtain ⟨_, c, k, _, hlen, _⟩ := (corePolyTimeFn_iff_polyTimeBlockMap f).mp hf
  exact ⟨c, k, hlen⟩

/-- Extracting the first component of `unpackPairProof z` (or `[]` on malformed words). -/
def pairFst (z : Word) : Word :=
  match unpackPairProof z with
  | none => []
  | some p => p.1

/-- Extracting the second component of `unpackPairProof z` (or `[]` on malformed words). -/
def pairSnd (z : Word) : Word :=
  match unpackPairProof z with
  | none => []
  | some p => p.2

/-- `pairFst` on `pairProof x u` recovers `x`. -/
@[simp] theorem pairFst_pairProof (x u : Word) : pairFst (pairProof x u) = x := by
  simp [pairFst, unpackPairProof_pairProof]

/-- `pairSnd` on `pairProof x u` recovers `u`. -/
@[simp] theorem pairSnd_pairProof (x u : Word) : pairSnd (pairProof x u) = u := by
  simp [pairSnd, unpackPairProof_pairProof]

/-- `pairFst` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_pairFst : CorePolyTimeFn pairFst :=
  core_unpackPair_fst core_id

/-- `pairSnd` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_pairSnd : CorePolyTimeFn pairSnd :=
  core_unpackPair_snd core_id

/-- Replacing each bit of `f x` by `true` yields `unaryOnes (f x).length` in `CorePolyTimeFn`. -/
theorem core_unaryOnes_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryOnes (f x).length) := by
  have h := core_unaryLenMul hf (core_const [true])
  refine h.of_eq fun x => ?_
  simp [unaryOnes]

/-- Polynomial budget `unaryOnes (c * ((f x).length + 1) ^ k)` is `CorePolyTimeFn` whenever `f` is. -/
theorem core_unaryPolyBudget_of {f : Word → Word} (hf : CorePolyTimeFn f) (c k : Nat) :
    CorePolyTimeFn (fun x => unaryOnes (c * ((f x).length + 1) ^ k)) :=
  core_comp (core_polyBudget c k) hf

/-- Length upper bound for `pairProof x u`:
`(pairProof x u).length + 1 ≤ 2 * (x.length + u.length + 1)`. -/
theorem pairProof_length_add_one_le (x u : Word) :
    (pairProof x u).length + 1 ≤ 2 * (x.length + u.length + 1) := by
  simp only [pairProof_length]
  omega

/-- Nested pair length upper bound:
`(pairProof (pairProof x u) π).length + 1 ≤ 5 * (x.length + u.length + 1)`
whenever `π.length ≤ u.length`. -/
theorem nested_pairProof_length_le {x u π : Word} (hπ : π.length ≤ u.length) :
    (pairProof (pairProof x u) π).length + 1 ≤ 5 * (x.length + u.length + 1) := by
  simp only [pairProof_length]
  omega

/-- Auxiliary polynomial identity: `a * (b * X) ^ k = (a * b ^ k) * X ^ k`. -/
theorem mul_mul_pow_eq (a b X k : Nat) : a * (b * X) ^ k = (a * b ^ k) * X ^ k := by
  rw [Nat.mul_pow, Nat.mul_assoc]

/-- Auxiliary polynomial bound: for `1 ≤ X` and `y ≤ c * X ^ k`, we have
`y + 1 ≤ (c + 1) * X ^ k`. -/
theorem add_one_le_succ_mul_pow {y c X k : Nat} (hX : 1 ≤ X) (hy : y ≤ c * X ^ k) :
    y + 1 ≤ (c + 1) * X ^ k := by
  have h1 : 1 ≤ X ^ k := Nat.one_le_pow k X hX
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Composing a polynomial bound `a + b + 1` where `a ≤ c₁ * X ^ k₁` and `b ≤ c₂ * X ^ k₂`
under `1 ≤ X`. -/
theorem sum_poly_add_one_le {a b c₁ k₁ c₂ k₂ X : Nat} (hX : 1 ≤ X)
    (ha : a ≤ c₁ * X ^ k₁) (hb : b ≤ c₂ * X ^ k₂) :
    a + b + 1 ≤ (c₁ + c₂ + 1) * X ^ (k₁ + k₂) := by
  have h1 : X ^ k₁ ≤ X ^ (k₁ + k₂) := Nat.pow_le_pow_right hX (Nat.le_add_right k₁ k₂)
  have h2 : X ^ k₂ ≤ X ^ (k₁ + k₂) := Nat.pow_le_pow_right hX (Nat.le_add_left k₂ k₁)
  have h3 : 1 ≤ X ^ (k₁ + k₂) := Nat.one_le_pow _ X hX
  have ha' : a ≤ c₁ * X ^ (k₁ + k₂) := Nat.le_trans ha (Nat.mul_le_mul_left c₁ h1)
  have hb' : b ≤ c₂ * X ^ (k₁ + k₂) := Nat.le_trans hb (Nat.mul_le_mul_left c₂ h2)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Reconstruct `pf = pairProof u π` from `unpackPairProof pf = some (u, π)`. -/
theorem pairProof_eq_of_unpackPairProof {pf u π : Word}
    (h : unpackPairProof pf = some (u, π)) : pf = pairProof u π := by
  rcases hp : parseUnary pf with _ | ⟨n, rest⟩
  · simp [unpackPairProof, hp] at h
  · simp only [unpackPairProof, hp, bind, Option.bind] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hulen : (rest.take n).length = n := by simp [‹n ≤ rest.length›]
      have hpf := parseUnary_sound hp
      calc pf = unary n ++ rest := hpf
        _ = unary (rest.take n).length ++ (rest.take n ++ rest.drop n) := by
            rw [hulen, List.take_append_drop]
        _ = pairProof (rest.take n) (rest.drop n) := by
            simp [pairProof, List.append_assoc]
    · cases h

end Helpers

/-! ## Section 2: Parameter-Free and Size-Parameterized Effective Simulations -/

section Definitions

/-- **Witnessed parameter-free effective `p`-simulation via `f` (`EffPSim0Via U V f`):**
`f : Word → Word` is a polynomial-time truth-preserving formula transformation (independent of the
proof-size bound) and a polynomial-time proof translator `g` maps any `V`-proof `π` of `x` to a
`U`-proof of `f x`. -/
def EffPSim0Via (U V : CookReckhowVerifier) (f : Word → Word) : Prop :=
  CorePolyTimeFn f ∧
    (∀ x : Word, coSatWord x = coSatWord (f x)) ∧
    ∃ g : Word → Word, CorePolyTimeFn g ∧
      ∀ x π : Word, V.accepts x π = true → U.accepts (f x) (g (pairProof x π)) = true

/-- **Parameter-free effective `p`-simulation (`EffPSim0 U V`):**
there exists a formula-only polynomial-time transformation `f` witnessing `EffPSim0Via U V f`. -/
def EffPSim0 (U V : CookReckhowVerifier) : Prop :=
  ∃ f : Word → Word, EffPSim0Via U V f

/-- **Witnessed parameter-free effective simulation via `f` (`EffSim0Via U V f`):**
non-uniform proof-size counterpart of `EffPSim0Via`. -/
def EffSim0Via (U V : CookReckhowVerifier) (f : Word → Word) : Prop :=
  CorePolyTimeFn f ∧
    (∀ x : Word, coSatWord x = coSatWord (f x)) ∧
    ∃ c k : Nat, ∀ x π : Word, V.accepts x π = true →
      ∃ π' : Word, π'.length ≤ c * (x.length + π.length + 1) ^ k ∧
        U.accepts (f x) π' = true

/-- **Parameter-free effective simulation (`EffSim0 U V`):**
there exists a formula-only polynomial-time transformation `f` witnessing `EffSim0Via U V f`. -/
def EffSim0 (U V : CookReckhowVerifier) : Prop :=
  ∃ f : Word → Word, EffSim0Via U V f

/-- **Witnessed Pitassi–Santhanam effective `p`-simulation via `f` (`EffPSimVia U V f`):**
for a fixed polynomial-time truth-preserving size-parameterized transformation
`f : (F, 1^m) ↦ f(F, 1^m)` (coded as `f (pairProof x u)`), a polynomial-time proof translator `g`
maps any `V`-proof `π` of `x` with `|π| ≤ |u|` to a `U`-proof of `f (pairProof x u)`. -/
def EffPSimVia (U V : CookReckhowVerifier) (f : Word → Word) : Prop :=
  CorePolyTimeFn f ∧
    (∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))) ∧
    ∃ g : Word → Word, CorePolyTimeFn g ∧
      ∀ x π u : Word, π.length ≤ u.length → V.accepts x π = true →
        U.accepts (f (pairProof x u)) (g (pairProof (pairProof x u) π)) = true

/-- **Pitassi–Santhanam (2010) size-parameterized effective `p`-simulation (`EffPSim U V`):**
there exists a polynomial-time truth-preserving size-parameterized formula transformation
`f : (F, 1^m) ↦ f(F, 1^m)` witnessing `EffPSimVia U V f`. -/
def EffPSim (U V : CookReckhowVerifier) : Prop :=
  ∃ f : Word → Word, EffPSimVia U V f

/-- **Witnessed Pitassi–Santhanam effective simulation via `f` (`EffSimVia U V f`):**
size-bounded (non-uniform proof-translation) version of `EffPSimVia`, matching Pitassi–Santhanam
(2010): whenever `x` has a `V`-proof of length `≤ |u|`, `f (pairProof x u)` has a `U`-proof of
length bounded by `c * (|x| + |u| + 1) ^ k`. -/
def EffSimVia (U V : CookReckhowVerifier) (f : Word → Word) : Prop :=
  CorePolyTimeFn f ∧
    (∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))) ∧
    ∃ c k : Nat, ∀ x u : Word,
      (∃ π : Word, π.length ≤ u.length ∧ V.accepts x π = true) →
      ∃ π' : Word, π'.length ≤ c * (x.length + u.length + 1) ^ k ∧
        U.accepts (f (pairProof x u)) π' = true

/-- **Pitassi–Santhanam (2010) size-parameterized effective simulation (`EffSim U V`):**
there exists a polynomial-time truth-preserving size-parameterized formula transformation `f`
witnessing `EffSimVia U V f`. -/
def EffSim (U V : CookReckhowVerifier) : Prop :=
  ∃ f : Word → Word, EffSimVia U V f

/-- Every `EffPSimVia U V f` automatically preserves unsatisfiability on canonical encoded formulas,
satisfies explicit polynomial output-size bounds `|f(x, 1^m)| ≤ cf * (|x| + m + 1) ^ kf`, and
yields explicit polynomial `U`-proof size bounds whenever `minSize_V(x) ≤ m`. -/
theorem effPSimVia_explicit_bounds {U V : CookReckhowVerifier} {f : Word → Word}
    (h : EffPSimVia U V f) :
    (∀ {n : Nat} (φ : FiniteSearch.Formula n) (m : Nat),
      unSatWord (encodeFormula φ) = true ↔
        coSatWord (f (pairProof (encodeFormula φ) (unaryOnes m))) = true) ∧
    (∃ cf kf : Nat, ∀ (x : Word) (m : Nat),
      (f (pairProof x (unaryOnes m))).length ≤ cf * (x.length + m + 1) ^ kf) ∧
    (∃ cg kg : Nat, ∀ (x : Word) (m : Nat),
      (∃ π : Word, π.length ≤ m ∧ V.accepts x π = true) →
      ∃ π' : Word, π'.length ≤ cg * (x.length + m + 1) ^ kg ∧
        U.accepts (f (pairProof x (unaryOnes m))) π' = true) := by
  obtain ⟨hf, hcorr, g, hg, hsim⟩ := h
  obtain ⟨cf, kf, hflen⟩ := corePolyTimeFn_length_bound hf
  obtain ⟨cg, kg, hglen⟩ := corePolyTimeFn_length_bound hg
  refine ⟨fun φ m => ?_, ⟨cf * 2 ^ kf, kf, fun x m => ?_⟩,
    ⟨cg * 5 ^ kg, kg, fun x m ⟨π, hπ, hacc⟩ => ?_⟩⟩
  · rw [unSatWord_eq_coSatWord_of_encodeFormula, hcorr]
  · have h1 := hflen (pairProof x (unaryOnes m))
    have h2 : (pairProof x (unaryOnes m)).length + 1 ≤ 2 * (x.length + m + 1) := by
      simpa [unaryOnes_length] using pairProof_length_add_one_le x (unaryOnes m)
    calc (f (pairProof x (unaryOnes m))).length
        ≤ cf * ((pairProof x (unaryOnes m)).length + 1) ^ kf := h1
      _ ≤ cf * (2 * (x.length + m + 1)) ^ kf :=
          Nat.mul_le_mul_left cf (Nat.pow_le_pow_left h2 kf)
      _ = (cf * 2 ^ kf) * (x.length + m + 1) ^ kf := mul_mul_pow_eq cf 2 _ kf
  · refine ⟨g (pairProof (pairProof x (unaryOnes m)) π), ?_,
      hsim x π (unaryOnes m) (by simpa [unaryOnes_length] using hπ) hacc⟩
    have h1 := hglen (pairProof (pairProof x (unaryOnes m)) π)
    have h2 : (pairProof (pairProof x (unaryOnes m)) π).length + 1 ≤ 5 * (x.length + m + 1) := by
      simpa [unaryOnes_length] using
        nested_pairProof_length_le (x := x) (u := unaryOnes m) (π := π)
          (by simpa [unaryOnes_length] using hπ)
    calc (g (pairProof (pairProof x (unaryOnes m)) π)).length
        ≤ cg * ((pairProof (pairProof x (unaryOnes m)) π).length + 1) ^ kg := h1
      _ ≤ cg * (5 * (x.length + m + 1)) ^ kg :=
          Nat.mul_le_mul_left cg (Nat.pow_le_pow_left h2 kg)
      _ = (cg * 5 ^ kg) * (x.length + m + 1) ^ kg := mul_mul_pow_eq cg 5 _ kg

/-- Witnessed parameter-free effective `p`-simulation implies witnessed parameter-free effective
simulation. -/
theorem effPSim0Via_implies_effSim0Via {U V : CookReckhowVerifier} {f : Word → Word}
    (h : EffPSim0Via U V f) : EffSim0Via U V f := by
  obtain ⟨hf, hcorr, g, hg, hsim⟩ := h
  obtain ⟨cg, kg, hglen⟩ := corePolyTimeFn_length_bound hg
  refine ⟨hf, hcorr, cg * 2 ^ kg, kg, fun x π hacc => ⟨g (pairProof x π), ?_, hsim x π hacc⟩⟩
  have h1 := hglen (pairProof x π)
  have h2 := pairProof_length_add_one_le x π
  calc (g (pairProof x π)).length
      ≤ cg * ((pairProof x π).length + 1) ^ kg := h1
    _ ≤ cg * (2 * (x.length + π.length + 1)) ^ kg :=
        Nat.mul_le_mul_left cg (Nat.pow_le_pow_left h2 kg)
    _ = (cg * 2 ^ kg) * (x.length + π.length + 1) ^ kg := mul_mul_pow_eq cg 2 _ kg

/-- Parameter-free effective `p`-simulation implies parameter-free effective simulation. -/
theorem effPSim0_implies_effSim0 {U V : CookReckhowVerifier} (h : EffPSim0 U V) : EffSim0 U V := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, effPSim0Via_implies_effSim0Via hf⟩

/-- Witnessed effective `p`-simulation implies witnessed size-bounded effective simulation. -/
theorem effPSimVia_implies_effSimVia {U V : CookReckhowVerifier} {f : Word → Word}
    (h : EffPSimVia U V f) : EffSimVia U V f := by
  obtain ⟨hf, hcorr, g, hg, hsim⟩ := h
  obtain ⟨cg, kg, hglen⟩ := corePolyTimeFn_length_bound hg
  refine ⟨hf, hcorr, cg * 5 ^ kg, kg, fun x u ⟨π, hπ, hacc⟩ => ?_⟩
  refine ⟨g (pairProof (pairProof x u) π), ?_, hsim x π u hπ hacc⟩
  have h1 := hglen (pairProof (pairProof x u) π)
  have h2 := nested_pairProof_length_le (x := x) hπ
  calc (g (pairProof (pairProof x u) π)).length
      ≤ cg * ((pairProof (pairProof x u) π).length + 1) ^ kg := h1
    _ ≤ cg * (5 * (x.length + u.length + 1)) ^ kg :=
        Nat.mul_le_mul_left cg (Nat.pow_le_pow_left h2 kg)
    _ = (cg * 5 ^ kg) * (x.length + u.length + 1) ^ kg := mul_mul_pow_eq cg 5 _ kg

/-- Effective `p`-simulation implies size-bounded effective simulation. -/
theorem effPSim_implies_effSim {U V : CookReckhowVerifier} (h : EffPSim U V) : EffSim U V := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, effPSimVia_implies_effSimVia hf⟩

end Definitions

/-! ## Section 3: Algebraic Preorder and Strict-Relaxation Hierarchy -/

section Preorder

/-- Standard Cook–Reckhow `p`-simulation implies parameter-free effective `p`-simulation
witnessed by the identity reduction. -/
theorem pSim_implies_effPSim0Via_id {U V : CookReckhowVerifier}
    (h : OptimalProofSystems.pSimulates U V) : EffPSim0Via U V id := by
  obtain ⟨g, hgBM, hsim⟩ := h
  exact ⟨core_id, fun _ => rfl, g, (corePolyTimeFn_iff_polyTimeBlockMap g).mpr hgBM, hsim⟩

/-- Standard Cook–Reckhow `p`-simulation implies parameter-free effective `p`-simulation. -/
theorem pSim_implies_effPSim0 {U V : CookReckhowVerifier}
    (h : OptimalProofSystems.pSimulates U V) : EffPSim0 U V :=
  ⟨id, pSim_implies_effPSim0Via_id h⟩

/-- Lifting a parameter-free effective `p`-simulation via `f` to a size-parameterized one via
`z ↦ f (pairFst z)`. -/
theorem effPSim0Via_implies_effPSimVia {U V : CookReckhowVerifier} {f : Word → Word}
    (h : EffPSim0Via U V f) : EffPSimVia U V (fun z => f (pairFst z)) := by
  obtain ⟨hf, hcorr, g, hg, hsim⟩ := h
  let g' : Word → Word := fun z => g (pairProof (pairFst (pairFst z)) (pairSnd z))
  have hg' : CorePolyTimeFn g' :=
    core_comp hg (core_pairProof_of (core_comp core_pairFst core_pairFst) core_pairSnd)
  refine ⟨core_comp hf core_pairFst, fun x u => by simp [hcorr x], g', hg',
    fun x π u _ hacc => ?_⟩
  simpa [g'] using hsim x π hacc

/-- Parameter-free effective `p`-simulation implies size-parameterized effective `p`-simulation. -/
theorem effPSim0_implies_effPSim {U V : CookReckhowVerifier} (h : EffPSim0 U V) : EffPSim U V := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun z => f (pairFst z), effPSim0Via_implies_effPSimVia hf⟩

/-- **Strict relaxation:** standard Cook–Reckhow `p`-simulation implies Pitassi–Santhanam
effective `p`-simulation. -/
theorem pSim_implies_effPSim {U V : CookReckhowVerifier}
    (h : OptimalProofSystems.pSimulates U V) : EffPSim U V :=
  effPSim0_implies_effPSim (pSim_implies_effPSim0 h)

/-- Standard proof-size simulation (`optimalSimulates`) implies parameter-free effective
simulation (`EffSim0`). -/
theorem optimalSimulates_implies_effSim0 {U V : CookReckhowVerifier}
    (h : optimalSimulates U V) : EffSim0 U V :=
  ⟨id, core_id, fun _ => rfl, h⟩

/-- Lifting a parameter-free effective simulation via `f` to a size-parameterized one via
`z ↦ f (pairFst z)`. -/
theorem effSim0Via_implies_effSimVia {U V : CookReckhowVerifier} {f : Word → Word}
    (h : EffSim0Via U V f) : EffSimVia U V (fun z => f (pairFst z)) := by
  obtain ⟨hf, hcorr, c, k, hsim⟩ := h
  refine ⟨core_comp hf core_pairFst, fun x u => by simpa using hcorr x, c, k,
    fun x u ⟨π, hπ, hacc⟩ => ?_⟩
  obtain ⟨π', hlen, hacc'⟩ := hsim x π hacc
  refine ⟨π', Nat.le_trans hlen (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)), ?_⟩
  simpa using hacc'

/-- Parameter-free effective simulation (`EffSim0`) implies size-parameterized effective
simulation (`EffSim`). -/
theorem effSim0_implies_effSim {U V : CookReckhowVerifier} (h : EffSim0 U V) : EffSim U V := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun z => f (pairFst z), effSim0Via_implies_effSimVia hf⟩

/-- Standard proof-size simulation implies Pitassi–Santhanam effective simulation. -/
theorem optimalSimulates_implies_effSim {U V : CookReckhowVerifier}
    (h : optimalSimulates U V) : EffSim U V :=
  effSim0_implies_effSim (optimalSimulates_implies_effSim0 h)

/-- Reflexivity of `EffPSim0`. -/
theorem effPSim0_refl (U : CookReckhowVerifier) : EffPSim0 U U :=
  pSim_implies_effPSim0 (pSimulates_refl U)

/-- Reflexivity of `EffPSim`. -/
theorem effPSim_refl (U : CookReckhowVerifier) : EffPSim U U :=
  pSim_implies_effPSim (pSimulates_refl U)

/-- Reflexivity of `EffSim0`. -/
theorem effSim0_refl (U : CookReckhowVerifier) : EffSim0 U U :=
  optimalSimulates_implies_effSim0 (pSimulates_imp_optimalSimulates (pSimulates_refl U))

/-- Reflexivity of `EffSim`. -/
theorem effSim_refl (U : CookReckhowVerifier) : EffSim U U :=
  effPSim_implies_effSim (effPSim_refl U)

/-- Transitivity of parameter-free effective `p`-simulation (`EffPSim0`). -/
theorem effPSim0_trans {U V W : CookReckhowVerifier}
    (hUV : EffPSim0 U V) (hVW : EffPSim0 V W) : EffPSim0 U W := by
  obtain ⟨f₁, hf₁, hcorr₁, g₁, hg₁, hsim₁⟩ := hUV
  obtain ⟨f₂, hf₂, hcorr₂, g₂, hg₂, hsim₂⟩ := hVW
  let f : Word → Word := fun x => f₁ (f₂ x)
  let g : Word → Word := fun z => g₁ (pairProof (f₂ (pairFst z)) (g₂ z))
  have hf : CorePolyTimeFn f := core_comp hf₁ hf₂
  have hg : CorePolyTimeFn g :=
    core_comp hg₁ (core_pairProof_of (core_comp hf₂ core_pairFst) hg₂)
  refine ⟨f, hf, fun x => (hcorr₂ x).trans (hcorr₁ (f₂ x)), g, hg, fun x π hacc => ?_⟩
  have hV := hsim₂ x π hacc
  simpa [f, g] using hsim₁ (f₂ x) (g₂ (pairProof x π)) hV

/-- Transitivity of parameter-free effective simulation (`EffSim0`). -/
theorem effSim0_trans {U V W : CookReckhowVerifier}
    (hUV : EffSim0 U V) (hVW : EffSim0 V W) : EffSim0 U W := by
  obtain ⟨f₁, hf₁, hcorr₁, c₁, k₁, hsim₁⟩ := hUV
  obtain ⟨f₂, hf₂, hcorr₂, c₂, k₂, hsim₂⟩ := hVW
  obtain ⟨cf₂, kf₂, hflen₂⟩ := corePolyTimeFn_length_bound hf₂
  let C := cf₂ + c₂ + 1
  let K := kf₂ + k₂
  refine ⟨fun x => f₁ (f₂ x), core_comp hf₁ hf₂,
    fun x => (hcorr₂ x).trans (hcorr₁ (f₂ x)), c₁ * C ^ k₁, K * k₁, fun x π hacc => ?_⟩
  obtain ⟨pf1, hpf1_len, hpf1_acc⟩ := hsim₂ x π hacc
  obtain ⟨pf2, hpf2_len, hpf2_acc⟩ := hsim₁ (f₂ x) pf1 hpf1_acc
  refine ⟨pf2, ?_, hpf2_acc⟩
  have hX : 1 ≤ x.length + π.length + 1 := Nat.succ_pos _
  have hf2_le : (f₂ x).length ≤ cf₂ * (x.length + π.length + 1) ^ kf₂ :=
    Nat.le_trans (hflen₂ x) (Nat.mul_le_mul_left cf₂ (Nat.pow_le_pow_left (by omega) kf₂))
  have hsum : (f₂ x).length + pf1.length + 1 ≤ C * (x.length + π.length + 1) ^ K :=
    sum_poly_add_one_le hX hf2_le hpf1_len
  have hpow := Nat.pow_le_pow_left hsum k₁
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc pf2.length ≤ c₁ * ((f₂ x).length + pf1.length + 1) ^ k₁ := hpf2_len
    _ ≤ c₁ * (C ^ k₁ * (x.length + π.length + 1) ^ (K * k₁)) := Nat.mul_le_mul_left c₁ hpow
    _ = (c₁ * C ^ k₁) * (x.length + π.length + 1) ^ (K * k₁) := (Nat.mul_assoc _ _ _).symm

/-- **Transitivity of Pitassi–Santhanam size-parameterized effective `p`-simulation
(`effPSim_trans`):** composing `(f₁, g₁)` and `(f₂, g₂)` pads the intermediate budget parameter
with the polynomial upper bound on `|g₂((x, u), π)|`, keeping both the composed formula translator
and proof translator polynomial-time computable in `CorePolyTimeFn`. -/
theorem effPSim_trans {U V W : CookReckhowVerifier}
    (hUV : EffPSim U V) (hVW : EffPSim V W) : EffPSim U W := by
  obtain ⟨f₁, hf₁, hcorr₁, g₁, hg₁, hsim₁⟩ := hUV
  obtain ⟨f₂, hf₂, hcorr₂, g₂, hg₂, hsim₂⟩ := hVW
  obtain ⟨cg₂, kg₂, hglen₂⟩ := corePolyTimeFn_length_bound hg₂
  let cPad := cg₂ * 5 ^ kg₂
  let uPad : Word → Word := fun z => unaryOnes (cPad * (z.length + 1) ^ kg₂)
  have huPad : CorePolyTimeFn uPad := core_polyBudget cPad kg₂
  let f : Word → Word := fun z => f₁ (pairProof (f₂ z) (uPad z))
  let g : Word → Word := fun w =>
    g₁ (pairProof (pairProof (f₂ (pairFst w)) (uPad (pairFst w))) (g₂ w))
  have hf : CorePolyTimeFn f := core_comp hf₁ (core_pairProof_of hf₂ huPad)
  have hg : CorePolyTimeFn g :=
    core_comp hg₁ (core_pairProof_of
      (core_pairProof_of (core_comp hf₂ core_pairFst) (core_comp huPad core_pairFst)) hg₂)
  refine ⟨f, hf, fun x u => ?_, g, hg, fun x π u hπ hacc => ?_⟩
  · calc coSatWord x = coSatWord (f₂ (pairProof x u)) := hcorr₂ x u
      _ = coSatWord (f₁ (pairProof (f₂ (pairProof x u)) (uPad (pairProof x u)))) :=
          hcorr₁ (f₂ (pairProof x u)) (uPad (pairProof x u))
  · have hV : V.accepts (f₂ (pairProof x u)) (g₂ (pairProof (pairProof x u) π)) = true :=
      hsim₂ x π u hπ hacc
    have hlen_g₂ : (g₂ (pairProof (pairProof x u) π)).length ≤ (uPad (pairProof x u)).length := by
      have h1 := hglen₂ (pairProof (pairProof x u) π)
      have h2 : (pairProof (pairProof x u) π).length + 1 ≤ 5 * ((pairProof x u).length + 1) := by
        simp only [pairProof_length]
        omega
      have h3 : cg₂ * ((pairProof (pairProof x u) π).length + 1) ^ kg₂ ≤
          cPad * ((pairProof x u).length + 1) ^ kg₂ := by
        calc cg₂ * ((pairProof (pairProof x u) π).length + 1) ^ kg₂
            ≤ cg₂ * (5 * ((pairProof x u).length + 1)) ^ kg₂ :=
              Nat.mul_le_mul_left cg₂ (Nat.pow_le_pow_left h2 kg₂)
          _ = cPad * ((pairProof x u).length + 1) ^ kg₂ :=
              mul_mul_pow_eq cg₂ 5 _ kg₂
      simpa [uPad, unaryOnes_length] using Nat.le_trans h1 h3
    have hU := hsim₁ (f₂ (pairProof x u)) (g₂ (pairProof (pairProof x u) π))
      (uPad (pairProof x u)) hlen_g₂ hV
    simpa [f, g] using hU

/-- **Transitivity of size-bounded Pitassi–Santhanam effective simulation (`effSim_trans`).** -/
theorem effSim_trans {U V W : CookReckhowVerifier}
    (hUV : EffSim U V) (hVW : EffSim V W) : EffSim U W := by
  obtain ⟨f₁, hf₁, hcorr₁, c₁, k₁, hsim₁⟩ := hUV
  obtain ⟨f₂, hf₂, hcorr₂, c₂, k₂, hsim₂⟩ := hVW
  obtain ⟨cf₂, kf₂, hflen₂⟩ := corePolyTimeFn_length_bound hf₂
  let uPad : Word → Word := fun z => unaryOnes (c₂ * (z.length + 1) ^ k₂)
  have huPad : CorePolyTimeFn uPad := core_polyBudget c₂ k₂
  let f : Word → Word := fun z => f₁ (pairProof (f₂ z) (uPad z))
  have hf : CorePolyTimeFn f := core_comp hf₁ (core_pairProof_of hf₂ huPad)
  let cF := cf₂ * 2 ^ kf₂
  let cU := c₂ * 2 ^ k₂
  let C := cF + cU + 1
  let K := kf₂ + k₂
  refine ⟨f, hf, fun x u => ?_, c₁ * C ^ k₁, K * k₁, fun x u hex => ?_⟩
  · calc coSatWord x = coSatWord (f₂ (pairProof x u)) := hcorr₂ x u
      _ = coSatWord (f₁ (pairProof (f₂ (pairProof x u)) (uPad (pairProof x u)))) :=
          hcorr₁ (f₂ (pairProof x u)) (uPad (pairProof x u))
  · obtain ⟨pf1, hpf1_len, hpf1_acc⟩ := hsim₂ x u hex
    have hlen_u : pf1.length ≤ (uPad (pairProof x u)).length := by
      have hxu : x.length + u.length + 1 ≤ (pairProof x u).length + 1 := by
        simp only [pairProof_length]; omega
      have hpow := Nat.pow_le_pow_left hxu k₂
      simpa [uPad, unaryOnes_length] using Nat.le_trans hpf1_len (Nat.mul_le_mul_left c₂ hpow)
    obtain ⟨pf2, hpf2_len, hpf2_acc⟩ := hsim₁ (f₂ (pairProof x u)) (uPad (pairProof x u))
      ⟨pf1, hlen_u, hpf1_acc⟩
    refine ⟨pf2, ?_, hpf2_acc⟩
    have hX : 1 ≤ x.length + u.length + 1 := Nat.succ_pos _
    have hpair : (pairProof x u).length + 1 ≤ 2 * (x.length + u.length + 1) :=
      pairProof_length_add_one_le x u
    have hf₂_bd : (f₂ (pairProof x u)).length ≤ cF * (x.length + u.length + 1) ^ kf₂ := by
      calc (f₂ (pairProof x u)).length
          ≤ cf₂ * ((pairProof x u).length + 1) ^ kf₂ := hflen₂ (pairProof x u)
        _ ≤ cf₂ * (2 * (x.length + u.length + 1)) ^ kf₂ :=
            Nat.mul_le_mul_left cf₂ (Nat.pow_le_pow_left hpair kf₂)
        _ = cF * (x.length + u.length + 1) ^ kf₂ := mul_mul_pow_eq cf₂ 2 _ kf₂
    have hu_bd : (uPad (pairProof x u)).length ≤ cU * (x.length + u.length + 1) ^ k₂ := by
      simp only [uPad, unaryOnes_length]
      calc c₂ * ((pairProof x u).length + 1) ^ k₂
          ≤ c₂ * (2 * (x.length + u.length + 1)) ^ k₂ :=
            Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hpair k₂)
        _ = cU * (x.length + u.length + 1) ^ k₂ := mul_mul_pow_eq c₂ 2 _ k₂
    have hsum : (f₂ (pairProof x u)).length + (uPad (pairProof x u)).length + 1 ≤
        C * (x.length + u.length + 1) ^ K := sum_poly_add_one_le hX hf₂_bd hu_bd
    have hpow := Nat.pow_le_pow_left hsum k₁
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc pf2.length
        ≤ c₁ * ((f₂ (pairProof x u)).length + (uPad (pairProof x u)).length + 1) ^ k₁ := hpf2_len
      _ ≤ c₁ * (C ^ k₁ * (x.length + u.length + 1) ^ (K * k₁)) := Nat.mul_le_mul_left c₁ hpow
      _ = (c₁ * C ^ k₁) * (x.length + u.length + 1) ^ (K * k₁) := (Nat.mul_assoc _ _ _).symm

end Preorder

/-! ## Section 4: Constructive Wrapper Verifiers, Polynomial Boundedness, and Lower-Bound Transfer -/

section WrapperAndTransfer

private def wrap0AccFn (U : CookReckhowVerifier) (f : Word → Word) (z : Word) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, π) => U.accepts (f x) π

private theorem core_wrap0_acc (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) : CorePolyTimeFn (fun z => [wrap0AccFn U f z]) := by
  have hOk : CorePolyTimeFn (fun z => [(unpackPairProof z).isSome]) := core_unpackPair_ok core_id
  have hRunU := core_runTotalBMProgBool U.total
    (core_pairProof_of (core_comp hf core_pairFst) core_pairSnd)
  refine (core_ite hOk hRunU (core_const [false])).of_eq fun z => ?_
  have hopt : unpackPairProof z = none ∨ ∃ x π, unpackPairProof z = some (x, π) := by
    cases unpackPairProof z with
    | none => exact Or.inl rfl
    | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
  rcases hopt with hz | ⟨x, π, hz⟩
  · simp [wrap0AccFn, pairFst, pairSnd, hz]
  · simp only [wrap0AccFn, pairFst, pairSnd, hz, ClockedVerifierFor.accepts, Option.isSome_some,
      List.head?_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, and_true]
    cases BinaryMachine.evaluate U.prog (pairProof (f x) π)
      (U.c * ((pairProof (f x) π).length + 1) ^ U.k) with
    | none => rfl
    | some b => cases b <;> rfl

private noncomputable def wrap0Decider (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) : BMDeciderWitness (wrap0AccFn U f) :=
  bmTransducerBool_to_bmDecider
    (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_wrap0_acc U f hf)))

/-- **Parameter-free wrapper verifier (`wrapEffVerifier0`):**
given any sound and complete `CookReckhowVerifier U` and any polynomial-time truth-preserving
formula transformation `f : Word → Word`, constructs a sound and complete `CookReckhowVerifier`
accepting `(x, π)` iff `U.accepts (f x) π = true`. -/
noncomputable def wrapEffVerifier0 (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x : Word, coSatWord x = coSatWord (f x)) :
    CookReckhowVerifier :=
  let wd := wrap0Decider U f hf
  { prog := wd.prog
    c := wd.coeff
    k := wd.deg
    total := fun z => ⟨wrap0AccFn U f z, wd.spec z⟩
    sound := fun x pf hacc => by
      rw [wd.spec (pairProof x pf)] at hacc
      have h1 : wrap0AccFn U f (pairProof x pf) = true := Option.some.inj hacc
      simp only [wrap0AccFn, unpackPairProof_pairProof] at h1
      rw [hcorr x]
      exact U.accepts_sound h1
    complete := fun x hx => by
      have hx' : coSatWord (f x) = true := by rw [← hcorr x]; exact hx
      obtain ⟨π, hπ⟩ := U.accepts_complete hx'
      refine ⟨π, ?_⟩
      rw [wd.spec (pairProof x π)]
      simp only [wrap0AccFn, unpackPairProof_pairProof, hπ] }

/-- Exact acceptance characterization of `wrapEffVerifier0 U f hf hcorr`. -/
@[simp] theorem wrapEffVerifier0_accepts (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x : Word, coSatWord x = coSatWord (f x)) (x π : Word) :
    (wrapEffVerifier0 U f hf hcorr).accepts x π = U.accepts (f x) π := by
  change (BinaryMachine.evaluate (wrap0Decider U f hf).prog (pairProof x π)
    ((wrap0Decider U f hf).coeff * ((pairProof x π).length + 1) ^ (wrap0Decider U f hf).deg) ==
      some true) = U.accepts (f x) π
  rw [(wrap0Decider U f hf).spec (pairProof x π)]
  simp only [wrap0AccFn, unpackPairProof_pairProof]
  cases U.accepts (f x) π <;> rfl

/-- **Exact factorization of parameter-free effective `p`-simulation:**
`EffPSim0Via U V f` holds if and only if `wrapEffVerifier0 U f hf hcorr` standardly `p`-simulates `V`. -/
theorem effPSim0Via_iff_wrap0_pSimulates (U V : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x : Word, coSatWord x = coSatWord (f x)) :
    EffPSim0Via U V f ↔ OptimalProofSystems.pSimulates (wrapEffVerifier0 U f hf hcorr) V := by
  constructor
  · rintro ⟨_, _, g, hg, hsim⟩
    refine ⟨g, (corePolyTimeFn_iff_polyTimeBlockMap g).mp hg, fun x π hacc => ?_⟩
    rw [wrapEffVerifier0_accepts]
    exact hsim x π hacc
  · rintro ⟨g, hgBM, hsim⟩
    refine ⟨hf, hcorr, g, (corePolyTimeFn_iff_polyTimeBlockMap g).mpr hgBM, fun x π hacc => ?_⟩
    have h := hsim x π hacc
    rwa [wrapEffVerifier0_accepts] at h

/-- **Exact factorization of parameter-free effective simulation:**
`EffSim0Via U V f` holds if and only if `wrapEffVerifier0 U f hf hcorr` standardly simulates `V`
(`optimalSimulates`). -/
theorem effSim0Via_iff_wrap0_optimalSimulates (U V : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x : Word, coSatWord x = coSatWord (f x)) :
    EffSim0Via U V f ↔ optimalSimulates (wrapEffVerifier0 U f hf hcorr) V := by
  constructor
  · rintro ⟨_, _, c, k, hsim⟩
    refine ⟨c, k, fun x π hacc => ?_⟩
    obtain ⟨π', hlen, hacc'⟩ := hsim x π hacc
    exact ⟨π', hlen, by rw [wrapEffVerifier0_accepts]; exact hacc'⟩
  · rintro ⟨c, k, hsim⟩
    refine ⟨hf, hcorr, c, k, fun x π hacc => ?_⟩
    obtain ⟨π', hlen, hacc'⟩ := hsim x π hacc
    rw [wrapEffVerifier0_accepts] at hacc'
    exact ⟨π', hlen, hacc'⟩

private def wrapAccFn (U : CookReckhowVerifier) (f : Word → Word) (z : Word) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pf) =>
      match unpackPairProof pf with
      | none => false
      | some (u, π) => U.accepts (f (pairProof x u)) π

private theorem core_wrap_acc (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) : CorePolyTimeFn (fun z => [wrapAccFn U f z]) := by
  have hX : CorePolyTimeFn pairFst := core_pairFst
  have hPf : CorePolyTimeFn pairSnd := core_pairSnd
  have hU : CorePolyTimeFn (fun z => pairFst (pairSnd z)) := core_comp core_pairFst hPf
  have hPi : CorePolyTimeFn (fun z => pairSnd (pairSnd z)) := core_comp core_pairSnd hPf
  have hOk1 : CorePolyTimeFn (fun z => [(unpackPairProof z).isSome]) := core_unpackPair_ok core_id
  have hOk2 : CorePolyTimeFn (fun z => [(unpackPairProof (pairSnd z)).isSome]) :=
    core_unpackPair_ok hPf
  have hRunU := core_runTotalBMProgBool U.total
    (core_pairProof_of (core_comp hf (core_pairProof_of hX hU)) hPi)
  refine (core_ite hOk1 (core_ite hOk2 hRunU (core_const [false])) (core_const [false])).of_eq
    fun z => ?_
  have hopt1 : unpackPairProof z = none ∨ ∃ x pf, unpackPairProof z = some (x, pf) := by
    cases unpackPairProof z with
    | none => exact Or.inl rfl
    | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
  rcases hopt1 with hz | ⟨x, pf, hz⟩
  · simp [wrapAccFn, pairFst, pairSnd, hz]
  · have hopt2 : unpackPairProof pf = none ∨ ∃ u π, unpackPairProof pf = some (u, π) := by
      cases unpackPairProof pf with
      | none => exact Or.inl rfl
      | some q => exact Or.inr ⟨q.1, q.2, rfl⟩
    rcases hopt2 with hp | ⟨u, π, hp⟩
    · simp [wrapAccFn, pairFst, pairSnd, hz, hp]
    · simp only [wrapAccFn, pairFst, pairSnd, hz, hp, ClockedVerifierFor.accepts,
        Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq,
        and_true]
      cases BinaryMachine.evaluate U.prog (pairProof (f (pairProof x u)) π)
        (U.c * ((pairProof (f (pairProof x u)) π).length + 1) ^ U.k) with
      | none => rfl
      | some b => cases b <;> rfl

private noncomputable def wrapDecider (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) : BMDeciderWitness (wrapAccFn U f) :=
  bmTransducerBool_to_bmDecider
    (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_wrap_acc U f hf)))

/-- **Constructive size-parameterized wrapper verifier (`wrapEffVerifier`):**
given any sound and complete `CookReckhowVerifier U` and any polynomial-time truth-preserving
size-parameterized transformation `f : (x, u) ↦ f(pairProof x u)`, constructs a sound and
complete `CookReckhowVerifier` that accepts `(x, pf)` iff `pf = pairProof u π` and
`U.accepts (f (pairProof x u)) π = true`. -/
noncomputable def wrapEffVerifier (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))) :
    CookReckhowVerifier :=
  let wd := wrapDecider U f hf
  { prog := wd.prog
    c := wd.coeff
    k := wd.deg
    total := fun z => ⟨wrapAccFn U f z, wd.spec z⟩
    sound := fun x pf hacc => by
      rw [wd.spec (pairProof x pf)] at hacc
      have h1 : wrapAccFn U f (pairProof x pf) = true := Option.some.inj hacc
      simp only [wrapAccFn, unpackPairProof_pairProof] at h1
      rcases hp : unpackPairProof pf with _ | ⟨u, π⟩
      · simp [hp] at h1
      · simp only [hp] at h1
        rw [hcorr x u]
        exact U.accepts_sound h1
    complete := fun x hx => by
      have hx' : coSatWord (f (pairProof x [])) = true := by rw [← hcorr x []]; exact hx
      obtain ⟨π, hπ⟩ := U.accepts_complete hx'
      refine ⟨pairProof [] π, ?_⟩
      rw [wd.spec (pairProof x (pairProof [] π))]
      simp only [wrapAccFn, unpackPairProof_pairProof, hπ] }

/-- Exact acceptance characterization of `wrapEffVerifier U f hf hcorr`. -/
@[simp] theorem wrapEffVerifier_accepts (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)))
    (x pf : Word) :
    (wrapEffVerifier U f hf hcorr).accepts x pf =
      match unpackPairProof pf with
      | none => false
      | some (u, π) => U.accepts (f (pairProof x u)) π := by
  change (BinaryMachine.evaluate (wrapDecider U f hf).prog (pairProof x pf)
    ((wrapDecider U f hf).coeff * ((pairProof x pf).length + 1) ^ (wrapDecider U f hf).deg) ==
      some true) = _
  rw [(wrapDecider U f hf).spec (pairProof x pf)]
  simp only [wrapAccFn, unpackPairProof_pairProof]
  cases unpackPairProof pf with
  | none => rfl
  | some p => dsimp only; cases U.accepts (f (pairProof x p.1)) p.2 <;> rfl

/-- Acceptance of `wrapEffVerifier` on a paired proof `pairProof u π`. -/
@[simp] theorem wrapEffVerifier_accepts_pair (U : CookReckhowVerifier) (f : Word → Word)
    (hf : CorePolyTimeFn f) (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)))
    (x u π : Word) :
    (wrapEffVerifier U f hf hcorr).accepts x (pairProof u π) =
      U.accepts (f (pairProof x u)) π := by
  simp [wrapEffVerifier_accepts, unpackPairProof_pairProof]

/-- **Constructive wrapper upgrade (`effPSimVia_implies_wrap_pSimulates`):**
whenever `U` effectively `p`-simulates `V` via `f`, the wrapped verifier `wrapEffVerifier U f`
standardly `p`-simulates `V`. -/
theorem effPSimVia_implies_wrap_pSimulates {U V : CookReckhowVerifier} {f : Word → Word}
    (hf : CorePolyTimeFn f) (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)))
    (h : EffPSimVia U V f) :
    OptimalProofSystems.pSimulates (wrapEffVerifier U f hf hcorr) V := by
  obtain ⟨_, _, g, hg, hsim⟩ := h
  let gWrap : Word → Word := fun z =>
    let u := unaryOnes (pairSnd z).length
    pairProof u (g (pairProof (pairProof (pairFst z) u) (pairSnd z)))
  have hu : CorePolyTimeFn (fun z => unaryOnes (pairSnd z).length) :=
    core_unaryOnes_of core_pairSnd
  have hgWrap : CorePolyTimeFn gWrap :=
    core_pairProof_of hu
      (core_comp hg (core_pairProof_of (core_pairProof_of core_pairFst hu) core_pairSnd))
  refine ⟨gWrap, (corePolyTimeFn_iff_polyTimeBlockMap gWrap).mp hgWrap, fun x π hacc => ?_⟩
  dsimp only [gWrap]
  simp only [pairFst_pairProof, pairSnd_pairProof, wrapEffVerifier_accepts_pair]
  exact hsim x π (unaryOnes π.length) (by simp [unaryOnes_length]) hacc

/-- Size-bounded wrapper upgrade: whenever `U` effectively simulates `V` via `f`, the wrapped
verifier `wrapEffVerifier U f` standardly simulates `V` (`optimalSimulates`). -/
theorem effSimVia_implies_wrap_optimalSimulates {U V : CookReckhowVerifier} {f : Word → Word}
    (hf : CorePolyTimeFn f) (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)))
    (h : EffSimVia U V f) :
    optimalSimulates (wrapEffVerifier U f hf hcorr) V := by
  obtain ⟨_, _, c, k, hsim⟩ := h
  refine ⟨c + 2, k + 1, fun x π hacc => ?_⟩
  obtain ⟨π', hπ'_len, hπ'_acc⟩ := hsim x (unaryOnes π.length) ⟨π, by simp [unaryOnes_length], hacc⟩
  refine ⟨pairProof (unaryOnes π.length) π', ?_, ?_⟩
  · have hX : 1 ≤ x.length + π.length + 1 := Nat.succ_pos _
    have h1 : (x.length + π.length + 1) ^ k ≤ (x.length + π.length + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right hX (Nat.le_succ k)
    have h2 : x.length + π.length + 1 ≤ (x.length + π.length + 1) ^ (k + 1) := by
      calc x.length + π.length + 1 = (x.length + π.length + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (x.length + π.length + 1) ^ (k + 1) := Nat.pow_le_pow_right hX (Nat.succ_pos k)
    have hπ'' : π'.length ≤ c * (x.length + π.length + 1) ^ (k + 1) := by
      rw [unaryOnes_length] at hπ'_len
      exact Nat.le_trans hπ'_len (Nat.mul_le_mul_left c h1)
    simp only [pairProof_length, unaryOnes_length]
    rw [Nat.add_mul]
    omega
  · simpa [wrapEffVerifier_accepts_pair] using hπ'_acc

/-- **Polynomial-boundedness preservation (`effSim_preserves_polyBounded`):**
if `U` effectively simulates `V` via `f` and `V` is polynomially bounded (`PolyBoundedProofs V`),
then:
1. the wrapped verifier `wrapEffVerifier U f` is polynomially bounded;
2. `coSatWord` admits a polynomially bounded Cook–Reckhow verifier (equivalently `InNP coSatWord`);
3. `U` itself has polynomial-size proofs on the polynomial-time transformed family
   `x ↦ f (pairProof x (unaryOnes (cp * (x.length + 1) ^ kp)))`. -/
theorem effSim_preserves_polyBounded {U V : CookReckhowVerifier} {f : Word → Word}
    (hf : CorePolyTimeFn f) (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)))
    (hSim : EffSimVia U V f) (hV : PolyBoundedProofs V) :
    PolyBoundedProofs (wrapEffVerifier U f hf hcorr) ∧
    (∃ W : CookReckhowVerifier, PolyBoundedProofs W) ∧
    (∃ (cp kp cU kU : Nat), ∀ x : Word, coSatWord x = true →
      ∃ π' : Word, π'.length ≤ cU * (x.length + 1) ^ kU ∧
        U.accepts (f (pairProof x (unaryOnes (cp * (x.length + 1) ^ kp)))) π' = true) := by
  have hWrapPB : PolyBoundedProofs (wrapEffVerifier U f hf hcorr) :=
    optimalSimulates_preserves_polyBounded
      (effSimVia_implies_wrap_optimalSimulates hf hcorr hSim) hV
  obtain ⟨_, _, c, k, hU⟩ := hSim
  obtain ⟨cp, kp, hVp⟩ := hV
  refine ⟨hWrapPB, ⟨wrapEffVerifier U f hf hcorr, hWrapPB⟩,
    cp, kp, c * (cp + 1) ^ k, (kp + 1) * k, fun x hx => ?_⟩
  obtain ⟨π, hπ_len, hπ_acc⟩ := hVp x hx
  let u := unaryOnes (cp * (x.length + 1) ^ kp)
  obtain ⟨π', hπ'_len, hπ'_acc⟩ := hU x u ⟨π, by simpa [u, unaryOnes_length] using hπ_len, hπ_acc⟩
  refine ⟨π', ?_, hπ'_acc⟩
  have hX : 1 ≤ x.length + 1 := Nat.succ_pos _
  have h1 : x.length + 1 ≤ (x.length + 1) ^ (kp + 1) := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ (kp + 1) := Nat.pow_le_pow_right hX (Nat.succ_pos kp)
  have h2 : (x.length + 1) ^ kp ≤ (x.length + 1) ^ (kp + 1) :=
    Nat.pow_le_pow_right hX (Nat.le_succ kp)
  have hsum : x.length + u.length + 1 ≤ (cp + 1) * (x.length + 1) ^ (kp + 1) := by
    have hu : u.length ≤ cp * (x.length + 1) ^ (kp + 1) := by
      simpa [u, unaryOnes_length] using Nat.mul_le_mul_left cp h2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow := Nat.pow_le_pow_left hsum k
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc π'.length
      ≤ c * (x.length + u.length + 1) ^ k := hπ'_len
    _ ≤ c * ((cp + 1) ^ k * (x.length + 1) ^ ((kp + 1) * k)) := Nat.mul_le_mul_left c hpow
    _ = (c * (cp + 1) ^ k) * (x.length + 1) ^ ((kp + 1) * k) := (Nat.mul_assoc _ _ _).symm

/-- **Polynomial-boundedness preservation under `EffPSim` (`effPSim_preserves_polyBounded`):**
if `EffPSim U V` and `PolyBoundedProofs V`, then there exists a polynomially bounded
`CookReckhowVerifier` (and `SATCertificate.InNP coSatWord`), and `U` has polynomial-size proofs
on a polynomial-time truth-preserving image of `coSatWord`. -/
theorem effPSim_preserves_polyBounded {U V : CookReckhowVerifier}
    (hSim : EffPSim U V) (hV : PolyBoundedProofs V) :
    (∃ W : CookReckhowVerifier, PolyBoundedProofs W) ∧
    SATCertificate.InNP coSatWord ∧
    (∃ (r : Word → Word) (cU kU : Nat), CorePolyTimeFn r ∧
      (∀ x : Word, coSatWord x = coSatWord (r x)) ∧
      ∀ x : Word, coSatWord x = true →
        ∃ π' : Word, π'.length ≤ cU * (x.length + 1) ^ kU ∧ U.accepts (r x) π' = true) := by
  obtain ⟨f, hVia⟩ := hSim
  have hSimVia := effPSimVia_implies_effSimVia hVia
  obtain ⟨hf, hcorr, _⟩ := hVia
  obtain ⟨_, hEx, cp, kp, cU, kU, hImg⟩ := effSim_preserves_polyBounded hf hcorr hSimVia hV
  let r : Word → Word := fun x => f (pairProof x (unaryOnes (cp * (x.length + 1) ^ kp)))
  have hr : CorePolyTimeFn r :=
    core_comp hf (core_pairProof_of core_id (core_polyBudget cp kp))
  exact ⟨hEx, (inNP_coSatWord_iff_exists_polyBounded_verifier).mpr hEx,
    r, cU, kU, hr, fun x => hcorr x _, hImg⟩

/-- **Super-polynomial lower-bound transfer (`effPSim_transfers_superpoly_lb`):**
if `U` effectively simulates `V` via `f` (`EffSimVia U V f`, in particular `EffPSimVia U V f`),
then any family of unsatisfiable words `F : Nat → Word` having polynomial-size `V`-proofs yields
a polynomial-time-computable truth-preserving transformed family
`n ↦ f (pairProof (F n) (unaryOnes (cV * ((F n).length + 1) ^ kV)))` with polynomial-size
`U`-proofs; contrapositively, super-polynomial lower bounds for `U` on transformed families
transfer back to super-polynomial lower bounds for `V` on `F`, and global super-polynomial
lower bounds (`¬ ∃ W, PolyBoundedProofs W`) exclude `PolyBoundedProofs V`. -/
theorem effPSim_transfers_superpoly_lb {U V : CookReckhowVerifier} {f : Word → Word}
    (hSim : EffSimVia U V f) (F : Nat → Word) :
    ((∃ cV kV : Nat, ∀ n : Nat,
        ∃ π : Word, π.length ≤ cV * ((F n).length + 1) ^ kV ∧ V.accepts (F n) π = true) →
      ∃ cV kV cU kU : Nat, ∀ n : Nat,
        let G := f (pairProof (F n) (unaryOnes (cV * ((F n).length + 1) ^ kV)))
        coSatWord G = coSatWord (F n) ∧
        ∃ π' : Word, π'.length ≤ cU * ((F n).length + 1) ^ kU ∧ U.accepts G π' = true) ∧
    ((∀ cV kV cU kU : Nat, ∃ n : Nat,
        ∀ π' : Word, π'.length ≤ cU * ((F n).length + 1) ^ kU →
          U.accepts (f (pairProof (F n) (unaryOnes (cV * ((F n).length + 1) ^ kV)))) π' = false) →
      ∀ cV kV : Nat, ∃ n : Nat,
        ∀ π : Word, π.length ≤ cV * ((F n).length + 1) ^ kV → V.accepts (F n) π = false) := by
  obtain ⟨_, hcorr, c, k, hU⟩ := hSim
  have hFwd : (∃ cV kV : Nat, ∀ n : Nat,
        ∃ π : Word, π.length ≤ cV * ((F n).length + 1) ^ kV ∧ V.accepts (F n) π = true) →
      ∃ cV kV cU kU : Nat, ∀ n : Nat,
        let G := f (pairProof (F n) (unaryOnes (cV * ((F n).length + 1) ^ kV)))
        coSatWord G = coSatWord (F n) ∧
        ∃ π' : Word, π'.length ≤ cU * ((F n).length + 1) ^ kU ∧ U.accepts G π' = true := by
    rintro ⟨cV, kV, hVF⟩
    refine ⟨cV, kV, c * (cV + 1) ^ k, (kV + 1) * k, fun n => ?_⟩
    obtain ⟨π, hπ_len, hπ_acc⟩ := hVF n
    let u := unaryOnes (cV * ((F n).length + 1) ^ kV)
    obtain ⟨π', hπ'_len, hπ'_acc⟩ := hU (F n) u
      ⟨π, by simpa [u, unaryOnes_length] using hπ_len, hπ_acc⟩
    refine ⟨(hcorr (F n) u).symm, π', ?_, hπ'_acc⟩
    have hX : 1 ≤ (F n).length + 1 := Nat.succ_pos _
    have h1 : (F n).length + 1 ≤ ((F n).length + 1) ^ (kV + 1) := by
      calc (F n).length + 1 = ((F n).length + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ ((F n).length + 1) ^ (kV + 1) := Nat.pow_le_pow_right hX (Nat.succ_pos kV)
    have h2 : ((F n).length + 1) ^ kV ≤ ((F n).length + 1) ^ (kV + 1) :=
      Nat.pow_le_pow_right hX (Nat.le_succ kV)
    have hsum : (F n).length + u.length + 1 ≤ (cV + 1) * ((F n).length + 1) ^ (kV + 1) := by
      have hu : u.length ≤ cV * ((F n).length + 1) ^ (kV + 1) := by
        simpa [u, unaryOnes_length] using Nat.mul_le_mul_left cV h2
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpow := Nat.pow_le_pow_left hsum k
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc π'.length
        ≤ c * ((F n).length + u.length + 1) ^ k := hπ'_len
      _ ≤ c * ((cV + 1) ^ k * ((F n).length + 1) ^ ((kV + 1) * k)) := Nat.mul_le_mul_left c hpow
      _ = (c * (cV + 1) ^ k) * ((F n).length + 1) ^ ((kV + 1) * k) := (Nat.mul_assoc _ _ _).symm
  refine ⟨hFwd, fun hLB cV kV => ?_⟩
  by_contra hAll
  have hEx : ∀ n : Nat,
      ∃ π : Word, π.length ≤ cV * ((F n).length + 1) ^ kV ∧ V.accepts (F n) π = true := by
    intro n
    by_contra hNone
    apply hAll
    refine ⟨n, fun π hlen => ?_⟩
    cases hacc : V.accepts (F n) π with
    | false => rfl
    | true => exact False.elim (hNone ⟨π, hlen, hacc⟩)
  obtain ⟨cV', kV', cU, kU, hG⟩ := hFwd ⟨cV, kV, hEx⟩
  obtain ⟨n, hNo⟩ := hLB cV' kV' cU kU
  obtain ⟨_, π', hlen', hacc'⟩ := hG n
  have hFalse := hNo π' hlen'
  rw [hacc'] at hFalse
  cases hFalse

end WrapperAndTransfer

/-! ## Section 5: Exact Optimality Equivalence (`effPOptimal_iff_pOptimal`) -/

section OptimalityEquivalence

/-- **Uniformly effectively `p`-optimal proof system (`IsUniformEffPOptimal U`):**
there exists a single polynomial-time truth-preserving size-parameterized reduction `f` through
which `U` effectively `p`-simulates every `CookReckhowVerifier V`. -/
def IsUniformEffPOptimal (U : CookReckhowVerifier) : Prop :=
  ∃ f : Word → Word, ∀ V : CookReckhowVerifier, EffPSimVia U V f

/-- **Uniformly effectively optimal proof system (`IsUniformEffOptimal U`):**
size-bounded (non-uniform proof-translation) version of `IsUniformEffPOptimal`. -/
def IsUniformEffOptimal (U : CookReckhowVerifier) : Prop :=
  ∃ f : Word → Word, ∀ V : CookReckhowVerifier, EffSimVia U V f

/-- **Per-system effectively `p`-optimal proof system (`IsEffPOptimal U`):**
`U` effectively `p`-simulates every `CookReckhowVerifier V` (with reduction `f_V` possibly
depending on `V`). -/
def IsEffPOptimal (U : CookReckhowVerifier) : Prop :=
  ∀ V : CookReckhowVerifier, EffPSim U V

/-- **Per-system effectively optimal proof system (`IsEffOptimal U`):**
`U` effectively simulates every `CookReckhowVerifier V` (with reduction `f_V` possibly depending
on `V`). -/
def IsEffOptimal (U : CookReckhowVerifier) : Prop :=
  ∀ V : CookReckhowVerifier, EffSim U V

/-- Every `p`-optimal proof system is uniformly effectively `p`-optimal (via `pairFst`). -/
theorem isPOptimal_implies_isUniformEffPOptimal {U : CookReckhowVerifier}
    (hU : IsPOptimalProofSystem U) : IsUniformEffPOptimal U :=
  ⟨pairFst, fun V => effPSim0Via_implies_effPSimVia (pSim_implies_effPSim0Via_id (hU V))⟩

/-- Every optimal proof system is uniformly effectively optimal (via `pairFst`). -/
theorem isOptimal_implies_isUniformEffOptimal {U : CookReckhowVerifier}
    (hU : IsOptimalProofSystem U) : IsUniformEffOptimal U :=
  ⟨pairFst, fun V => effSim0Via_implies_effSimVia ⟨core_id, fun _ => rfl, hU V⟩⟩

/-- Uniform effective `p`-optimality implies per-system effective `p`-optimality. -/
theorem isUniformEffPOptimal_implies_isEffPOptimal {U : CookReckhowVerifier}
    (hU : IsUniformEffPOptimal U) : IsEffPOptimal U := by
  obtain ⟨f, hf⟩ := hU
  exact fun V => ⟨f, hf V⟩

/-- Standard `p`-optimality implies per-system effective `p`-optimality. -/
theorem isPOptimal_implies_isEffPOptimal {U : CookReckhowVerifier}
    (hU : IsPOptimalProofSystem U) : IsEffPOptimal U :=
  isUniformEffPOptimal_implies_isEffPOptimal (isPOptimal_implies_isUniformEffPOptimal hU)

/-- **Constructive conversion of a uniformly effectively `p`-optimal proof system into a
standard `p`-optimal proof system (`wrap_of_isUniformEffPOptimal`):**
wrapping `U` with its poly-time reduction `f` yields an explicit `CookReckhowVerifier` satisfying
`IsPOptimalProofSystem`. -/
theorem wrap_of_isUniformEffPOptimal {U : CookReckhowVerifier}
    (hU : IsUniformEffPOptimal U) : ∃ U' : CookReckhowVerifier, IsPOptimalProofSystem U' := by
  obtain ⟨f, hAll⟩ := hU
  have hBase := hAll truthTableVerifier
  obtain ⟨hf, hcorr, _⟩ := hBase
  exact ⟨wrapEffVerifier U f hf hcorr,
    fun V => effPSimVia_implies_wrap_pSimulates hf hcorr (hAll V)⟩

/-- **Constructive conversion of a uniformly effectively optimal proof system into a standard
optimal proof system (`wrap_of_isUniformEffOptimal`).** -/
theorem wrap_of_isUniformEffOptimal {U : CookReckhowVerifier}
    (hU : IsUniformEffOptimal U) : ∃ U' : CookReckhowVerifier, IsOptimalProofSystem U' := by
  obtain ⟨f, hAll⟩ := hU
  have hBase := hAll truthTableVerifier
  obtain ⟨hf, hcorr, _⟩ := hBase
  exact ⟨wrapEffVerifier U f hf hcorr,
    fun V => effSimVia_implies_wrap_optimalSimulates hf hcorr (hAll V)⟩

/-- **Exact Optimality Equivalence (`effPOptimal_iff_pOptimal`):**
a uniformly effectively `p`-optimal proof system exists **if and only if** a standard Cook–Reckhow
`p`-optimal proof system exists (explicitly converting via `wrapEffVerifier` in the forward
direction and the trivial projection `pairFst` in the reverse direction). -/
theorem effPOptimal_iff_pOptimal :
    (∃ U : CookReckhowVerifier, IsUniformEffPOptimal U) ↔
      (∃ U' : CookReckhowVerifier, IsPOptimalProofSystem U') :=
  ⟨fun ⟨_, hU⟩ => wrap_of_isUniformEffPOptimal hU,
   fun ⟨U', hU'⟩ => ⟨U', isPOptimal_implies_isUniformEffPOptimal hU'⟩⟩

/-- **Exact Size-Optimality Equivalence (`effOptimal_iff_optimal`):**
a uniformly effectively optimal proof system exists **if and only if** a standard Krajíček–Pudlák
optimal proof system exists (`IsOptimalProofSystem`, equivalently `OptimalIn VerifierAdm`). -/
theorem effOptimal_iff_optimal :
    (∃ U : CookReckhowVerifier, IsUniformEffOptimal U) ↔
      (∃ U' : CookReckhowVerifier, IsOptimalProofSystem U') :=
  ⟨fun ⟨_, hU⟩ => wrap_of_isUniformEffOptimal hU,
   fun ⟨U', hU'⟩ => ⟨U', isOptimal_implies_isUniformEffOptimal hU'⟩⟩

/-- **Wrapper-Closed Per-System Optimality Equivalence (`isEffPOptimal_iff_isPOptimal_of_wrapClosed`):**
if a proof system `U` `p`-simulates every truth-preserving effective wrapper `wrapEffVerifier U f`
(for example, a proof system closed under polynomial-time truth-preserving reductions), then
per-system effective `p`-optimality `IsEffPOptimal U` is equivalent to standard `p`-optimality
`IsPOptimalProofSystem U`. -/
theorem isEffPOptimal_iff_isPOptimal_of_wrapClosed {U : CookReckhowVerifier}
    (hClosed : ∀ (f : Word → Word) (hf : CorePolyTimeFn f)
      (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))),
      OptimalProofSystems.pSimulates U (wrapEffVerifier U f hf hcorr)) :
    IsEffPOptimal U ↔ IsPOptimalProofSystem U := by
  constructor
  · intro hEff V
    obtain ⟨f, hVia⟩ := hEff V
    have hf : CorePolyTimeFn f := hVia.1
    have hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)) := hVia.2.1
    have hW : OptimalProofSystems.pSimulates (wrapEffVerifier U f hf hcorr) V :=
      effPSimVia_implies_wrap_pSimulates hf hcorr hVia
    have hUW : OptimalProofSystems.pSimulates U (wrapEffVerifier U f hf hcorr) :=
      hClosed f hf hcorr
    obtain ⟨g₁, hg₁BM, hsim₁⟩ := hUW
    obtain ⟨g₂, hg₂BM, hsim₂⟩ := hW
    have hg₁ := (corePolyTimeFn_iff_polyTimeBlockMap g₁).mpr hg₁BM
    have hg₂ := (corePolyTimeFn_iff_polyTimeBlockMap g₂).mpr hg₂BM
    let g : Word → Word := fun z => g₁ (pairProof (pairFst z) (g₂ z))
    have hg : CorePolyTimeFn g := core_comp hg₁ (core_pairProof_of core_pairFst hg₂)
    refine ⟨g, (corePolyTimeFn_iff_polyTimeBlockMap g).mp hg, fun x π hacc => ?_⟩
    have h1 := hsim₂ x π hacc
    simpa [g] using hsim₁ x (g₂ (pairProof x π)) h1
  · exact isPOptimal_implies_isEffPOptimal

/-- Any uniformly effectively optimal proof system yields `CoNP_Q4_Model` and an optimal proof
relation in `VerifierAdm`. -/
theorem effOptimal_implies_coNP_Q4 {U : CookReckhowVerifier} (hU : IsUniformEffOptimal U) :
    CoNP_Q4_Model ∧ ∃ U' : CookReckhowVerifier, OptimalIn VerifierAdm (ofVerifier U') := by
  obtain ⟨U', hU'⟩ := wrap_of_isUniformEffOptimal hU
  exact ⟨optimal_proofSystem_implies_coNP_Q4 U' hU',
    ⟨U', (isOptimalProofSystem_iff_optimalIn U').mp hU'⟩⟩

end OptimalityEquivalence

end PNP.EffectivePSimulation
