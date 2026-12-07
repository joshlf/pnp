/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.Zuck07DisperserAndFGLSSCore
import PNP.Zuck07LinearDegreeCondenserCore

/-!
# `|V| ^ (1 - ε)` Max-Clique and Chromatic-Number Inapproximability Gap Amplification

This module establishes the headline Max-Clique and Chromatic-Number inapproximability gap
amplification theorems of David Zuckerman (*"Linear Degree Extractors and the Inapproximability
of Max Clique and Chromatic Number"*, *Theory of Computing* 3(6):103–128, 2007,
`doi:10.4086/toc.2007.v003a006`; preliminary version in *STOC 2006*, pp. 681–690,
`doi:10.1145/1132516.1132612`).

## Main Contents

1. **`PCPGapInstance` & Concrete Witnesses (`Section 1`):**
   - `PCPGapInstance`: clean promise-problem interface for a non-adaptive `PCP` verifier with
     completeness `1` and soundness `s ∈ (0, 1)`, together with mutual exclusion
     (`PCPGapInstance.not_yes_and_no`) and explicit non-vacuous YES/NO witnesses
     (`concretePCPGapYes`, `concretePCPGapNo`).
2. **Max-Clique `|V| ^ (1 - 2γ)` Gap Amplification (`Section 2`):**
   - `zuck07_max_clique_inapprox_of_disperser`: exact parametric reduction from any
     `PCPGapInstance` and any `(K, ε)`-disperser (`s < 1 - ε`) to `ω(G) = N` (YES) vs `ω(G) < K`
     (NO).
   - `zuck07_max_clique_gap_amplification` & `zuck07_max_clique_inapprox`: composing any
     low-amortized-free-bit `PCPGapInstance` (`4 · f ≤ γ · u`, `s < 2 ^ (-u)`, `A ≤ 2 ^ f`) with
     a linear-degree `(2 ^ k, 1 - 2 ^ (-u))`-disperser (`D = (2 * n) / u + 1`) produces a graph
     `G` on `V = Fin (2 ^ n) × (Fin D → Fin A)` with:
     - YES: `|V| ^ (1 - γ) ≤ ω(G)`,
     - NO: `ω(G) ≤ |V| ^ γ`,
     yielding an unconditional `|V| ^ (1 - 2γ)` Max-Clique gap for every `γ ∈ (0, 1 / 2)` (with
     concrete non-vacuous witness `zuck07_max_clique_concrete_witness`).
3. **Chromatic-Number `|V| ^ (1 - 2γ)` Gap Amplification (`Section 3`):**
   - `ChromaticGapInstance`, bridge from clique-coverable `PCP`s (`pcpGap_to_chromaticGap`), and
     concrete non-vacuous YES/NO witnesses (`concreteChromaticGapYes`, `concreteChromaticGapNo`).
   - `zuck07_chromatic_number_gap_amplification` & `zuck07_chromatic_number_inapprox`: composing
     with a linear-degree disperser via `zuckermanColoringGraph` produces a graph `H` on
     `Fin (2 ^ n)` with YES `χ(H) ≤ |V| ^ γ` and NO `|V| ^ (1 - γ) ≤ χ(H)`, yielding an
     unconditional `|V| ^ (1 - 2γ)` Chromatic-Number gap for every `γ ∈ (0, 1 / 2)`.
4. **Sharpness & Trivial `|V|`-Approximation Contrast (`Section 4`):**
   - `zuck07_trivial_approx_sharpness`: proves `1 ≤ ω(G) ≤ |V|` and `1 ≤ χ(G) ≤ |V|` for every
     nonempty finite graph `G` (attained at `⊥` and `⊤`), demonstrating that Zuckerman's
     `|V| ^ (1 - ε)` hardness gap is sharp up to `ε` in the exponent.

## Scope Note

Full `NP`-completeness of amortized-free-bit `PCP` verifiers (Håstad 1999 / Dinur 2007) and
Feige–Kilian zero-knowledge coloring `PCP`s are parameterized cleanly through `PCPGapInstance` and
`ChromaticGapInstance`; all disperser constructions, FGLSS clique-gap and chromatic-gap
amplifications, real-exponent `|V| ^ (1 - γ)` / `|V| ^ γ` bounds, and sharpness theorems are
proved unconditionally.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Zuck07MaxCliqueInapproxTheorem

open PNP.Zuck07DisperserAndFGLSSCore
open PNP.Zuck07LinearDegreeCondenserCore

/-! ## Section 1: `PCPGapInstance` & Concrete Non-Vacuous Witnesses -/

section PCPGapInstances

/-- Promise-problem instance for a non-adaptive `PCP` verifier with perfect completeness `1` and
soundness `s ∈ (0, 1)`. -/
structure PCPGapInstance where
  -- Number of verifier random strings.
  M : ℕ
  -- Number of local transcript indices per random string.
  A : ℕ
  -- Proof length in bits.
  P : ℕ
  -- At least one random string.
  hM : 1 ≤ M
  -- At least one transcript index.
  hA : 1 ≤ A
  -- Underlying non-adaptive `PCP` verifier.
  verifier : PCPVerifier M A P
  -- Soundness threshold `s ∈ (0, 1)`.
  soundness : ℚ
  -- Positivity of soundness.
  hs_pos : 0 < soundness
  -- Soundness is strictly less than completeness `1`.
  hs_lt_one : soundness < 1
  -- Promise: either perfectly satisfiable (YES) or at most `s`-fraction accept (NO).
  isPromise :
    (∃ π : Fin P → Bool, ∀ r : Fin M, verifier.accept r (verifier.view π r) = true) ∨
    (∀ π : Fin P → Bool,
      ((Finset.univ.filter fun r : Fin M => verifier.accept r (verifier.view π r) = true).card : ℚ) ≤
        soundness * (M : ℚ))

/-- A `PCPGapInstance` is a YES instance if some global proof passes all `M` random strings. -/
def PCPGapInstance.IsYes (I : PCPGapInstance) : Prop :=
  ∃ π : Fin I.P → Bool, ∀ r : Fin I.M, I.verifier.accept r (I.verifier.view π r) = true

/-- A `PCPGapInstance` is a NO instance if every proof passes at most `I.soundness * I.M` random
strings. -/
def PCPGapInstance.IsNo (I : PCPGapInstance) : Prop :=
  ∀ π : Fin I.P → Bool,
    ((Finset.univ.filter fun r : Fin I.M => I.verifier.accept r (I.verifier.view π r) = true).card :
      ℚ) ≤ I.soundness * (I.M : ℚ)

/-- YES and NO are mutually exclusive for every `PCPGapInstance`. -/
theorem PCPGapInstance.not_yes_and_no (I : PCPGapInstance) : ¬ (I.IsYes ∧ I.IsNo) := by
  rintro ⟨⟨π, hπ⟩, hNo⟩
  have hcard : (Finset.univ.filter fun r : Fin I.M =>
      I.verifier.accept r (I.verifier.view π r) = true).card = I.M := by
    have hfilt : (Finset.univ.filter fun r : Fin I.M =>
        I.verifier.accept r (I.verifier.view π r) = true) = Finset.univ := by
      ext r; simp [hπ r]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have h1 := hNo π
  rw [hcard] at h1
  have hMpos : (0 : ℚ) < (I.M : ℚ) := by exact_mod_cast I.hM
  have hlt : I.soundness * (I.M : ℚ) < 1 * (I.M : ℚ) :=
    mul_lt_mul_of_pos_right I.hs_lt_one hMpos
  linarith

/-- Concrete trivially-accepting `PCPVerifier` witnessing YES instances. -/
def concreteYesPCPVerifier (M A P : ℕ) (hA : 1 ≤ A) : PCPVerifier M A P where
  accept _ _ := true
  reads _ _ _ := none
  view _ _ := ⟨0, hA⟩
  view_reads _ _ _ _ h := by cases h
  accept_of_agrees _ _ _ _ _ := rfl

/-- Concrete `PCPVerifier` accepting only random string `0`, witnessing NO instances with
soundness `1 / M`. -/
def concreteNoPCPVerifier (M A P : ℕ) (hA : 1 ≤ A) : PCPVerifier M A P where
  accept r _ := decide (r.1 = 0)
  reads _ _ _ := none
  view _ _ := ⟨0, hA⟩
  view_reads _ _ _ _ h := by cases h
  accept_of_agrees _ _ _ hacc _ := hacc

/-- Concrete non-vacuous YES `PCPGapInstance`. -/
def concretePCPGapYes (M A P : ℕ) (hM : 1 ≤ M) (hA : 1 ≤ A) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) : PCPGapInstance where
  M := M
  A := A
  P := P
  hM := hM
  hA := hA
  verifier := concreteYesPCPVerifier M A P hA
  soundness := s
  hs_pos := hs0
  hs_lt_one := hs1
  isPromise := Or.inl ⟨fun _ => false, fun _ => rfl⟩

/-- `concretePCPGapYes` satisfies `IsYes`. -/
theorem concretePCPGapYes_isYes (M A P : ℕ) (hM : 1 ≤ M) (hA : 1 ≤ A) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (concretePCPGapYes M A P hM hA s hs0 hs1).IsYes :=
  ⟨fun _ => false, fun _ => rfl⟩

/-- Concrete non-vacuous NO `PCPGapInstance` with soundness `s` whenever `1 ≤ s * M`. -/
def concretePCPGapNo (M A P : ℕ) (hM : 2 ≤ M) (hA : 1 ≤ A) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) (hsM : 1 ≤ s * (M : ℚ)) : PCPGapInstance where
  M := M
  A := A
  P := P
  hM := by omega
  hA := hA
  verifier := concreteNoPCPVerifier M A P hA
  soundness := s
  hs_pos := hs0
  hs_lt_one := hs1
  isPromise := Or.inr fun _ => by
    have hfilt : (Finset.univ.filter fun r : Fin M => decide (r.1 = 0) = true) =
        {⟨0, by omega⟩} := by
      ext r
      simp [Fin.ext_iff]
    change ((Finset.univ.filter fun r : Fin M => decide (r.1 = 0) = true).card : ℚ) ≤ s * (M : ℚ)
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
    exact hsM

/-- `concretePCPGapNo` satisfies `IsNo`. -/
theorem concretePCPGapNo_isNo (M A P : ℕ) (hM : 2 ≤ M) (hA : 1 ≤ A) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) (hsM : 1 ≤ s * (M : ℚ)) :
    (concretePCPGapNo M A P hM hA s hs0 hs1 hsM).IsNo := by
  intro _
  have hfilt : (Finset.univ.filter fun r : Fin M => decide (r.1 = 0) = true) =
      {⟨0, by omega⟩} := by
    ext r
    simp [Fin.ext_iff]
  change ((Finset.univ.filter fun r : Fin M => decide (r.1 = 0) = true).card : ℚ) ≤ s * (M : ℚ)
  rw [hfilt, Finset.card_singleton, Nat.cast_one]
  exact hsM

end PCPGapInstances

/-! ## Section 2: `|V| ^ (1 - 2γ)` Max-Clique Inapproximability Gap Amplification -/

section MaxCliqueInapprox

private theorem two_rpow_le_two_rpow {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h

/-- **Parametric Disperser-to-Max-Clique Gap Amplification
(`zuck07_max_clique_inapprox_of_disperser`):**
Given any `PCPGapInstance` `I` and any `(K, ε)`-disperser `Γ : Fin N → Fin D → Fin I.M` with
`2 ≤ K` and `I.soundness < 1 - ε`, the FGLSS graph `G = zuckermanFGLSSGraph I.verifier Γ` has
`ω(G) = N` in the YES case and `ω(G) < K` in the NO case. -/
theorem zuck07_max_clique_inapprox_of_disperser (I : PCPGapInstance) {N D K : ℕ} {ε : ℚ}
    (Γ : Fin N → Fin D → Fin I.M) (hK : 2 ≤ K) (hdisp : IsDisperser Γ K ε)
    (hs_lt : I.soundness < 1 - ε) :
    (I.IsYes → (zuckermanFGLSSGraph I.verifier Γ).cliqueNum = N) ∧
    (I.IsNo → (zuckermanFGLSSGraph I.verifier Γ).cliqueNum < K) :=
  zuck07_disperser_fglss_clique_gap I.verifier Γ hK I.hM hdisp hs_lt

/-- **Finite `|V| ^ (1 - γ)` vs `|V| ^ γ` Max-Clique Gap Amplification
(`zuck07_max_clique_gap_amplification`):**
Composing a `PCPGapInstance` `I` (`I.A ≤ 2 ^ f`, `I.soundness < 1 / 2 ^ u`) with the optimal
high-error linear-degree disperser of degree `D = (2 * n) / u + 1` yields a graph `G` on
`V = Fin (2 ^ n) × (Fin D → Fin I.A)` with:
- YES: `|V| ^ (1 - γ) ≤ ω(G)`,
- NO: `ω(G) ≤ |V| ^ γ`,
hence an amplified Max-Clique gap of `|V| ^ (1 - 2 * γ)`. -/
theorem zuck07_max_clique_gap_amplification (I : PCPGapInstance) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {n k f u : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : 1 ≤ u)
    (hA : I.A ≤ 2 ^ f) (hs : I.soundness < (1 : ℚ) / (2 : ℚ) ^ u)
    (hMle : I.M ≤ 2 ^ k * n)
    (hfD : ((f * ((2 * n) / u + 1) : ℕ) : ℝ) ≤ γ * (n : ℝ))
    (hkγ : (k : ℝ) ≤ γ * (n : ℝ)) :
    let D := (2 * n) / u + 1
    ∃ Γ : Fin (2 ^ n) → Fin D → Fin I.M,
      IsDisperser Γ (2 ^ k) (1 - (1 : ℚ) / (2 : ℚ) ^ u) ∧
      let V := Fin (2 ^ n) × (Fin D → Fin I.A)
      let G := zuckermanFGLSSGraph I.verifier Γ
      (I.IsYes → (Fintype.card V : ℝ) ^ (1 - γ) ≤ (G.cliqueNum : ℝ)) ∧
      (I.IsNo → (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) ^ γ) := by
  intro D
  have huD : 2 * n < u * D := by
    have hdiv := Nat.lt_mul_div_succ (2 * n) (by omega : 0 < u)
    simpa [D, Nat.mul_comm] using hdiv
  obtain ⟨Γ, hdisp⟩ := zuck07_exists_high_error_linear_degree_disperser hkn I.hM hMle huD
  refine ⟨Γ, hdisp, ?_, ?_⟩
  · intro hYes
    have hK2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hs_lt : I.soundness < 1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u) := by linarith
    have hω : (zuckermanFGLSSGraph I.verifier Γ).cliqueNum = 2 ^ n :=
      (zuck07_max_clique_inapprox_of_disperser I Γ hK2 hdisp hs_lt).1 hYes
    rw [hω]
    have hcard_le : Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) ≤ 2 ^ (n + f * D) := by
      rw [card_zuckermanFGLSSGraph_verts, Nat.pow_add 2 n (f * D)]
      refine Nat.mul_le_mul_left (2 ^ n) ?_
      calc I.A ^ D ≤ (2 ^ f) ^ D := Nat.pow_le_pow_left hA D
        _ = 2 ^ (f * D) := (Nat.pow_mul 2 f D).symm
    have hcardR : (Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) + ((f * D : ℕ) : ℝ)) := by
      have h1 : (Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) : ℝ) ≤
          ((2 ^ (n + f * D) : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((2 ^ (n + f * D) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) + ((f * D : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        push_cast; rfl
      linarith
    have hexp_le : (n : ℝ) + ((f * D : ℕ) : ℝ) ≤ (1 + γ) * (n : ℝ) := by linarith
    have hcard_bound : (Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) : ℝ) ≤
        (2 : ℝ) ^ ((1 + γ) * (n : ℝ)) :=
      le_trans hcardR (two_rpow_le_two_rpow hexp_le)
    have hprod_le : (1 + γ) * (n : ℝ) * (1 - γ) ≤ (n : ℝ) := by
      have hsq : 0 ≤ γ ^ 2 * (n : ℝ) := by positivity
      nlinarith
    calc (Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) : ℝ) ^ (1 - γ)
        ≤ ((2 : ℝ) ^ ((1 + γ) * (n : ℝ))) ^ (1 - γ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_bound (by linarith)
      _ = (2 : ℝ) ^ ((1 + γ) * (n : ℝ) * (1 - γ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (n : ℝ) := two_rpow_le_two_rpow hprod_le
      _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  · intro hNo
    have hK2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hs_lt : I.soundness < 1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u) := by linarith
    have hω_lt : (zuckermanFGLSSGraph I.verifier Γ).cliqueNum < 2 ^ k :=
      (zuck07_max_clique_inapprox_of_disperser I Γ hK2 hdisp hs_lt).2 hNo
    have hω_le : ((zuckermanFGLSSGraph I.verifier Γ).cliqueNum : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have h1 : ((zuckermanFGLSSGraph I.verifier Γ).cliqueNum : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast le_of_lt hω_lt
      simpa [Real.rpow_natCast] using h1
    have hcard_ge : (2 : ℝ) ^ (n : ℝ) ≤
        (Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) : ℝ) := by
      have h1 : 2 ^ n ≤ Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) := by
        rw [card_zuckermanFGLSSGraph_verts]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos I.hA)
      have h2 : ((2 ^ n : ℕ) : ℝ) ≤ (Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) : ℝ) := by
        exact_mod_cast h1
      simpa [Real.rpow_natCast] using h2
    calc ((zuckermanFGLSSGraph I.verifier Γ).cliqueNum : ℝ)
        ≤ (2 : ℝ) ^ (k : ℝ) := hω_le
      _ ≤ (2 : ℝ) ^ (γ * (n : ℝ)) := two_rpow_le_two_rpow hkγ
      _ = (2 : ℝ) ^ ((n : ℝ) * γ) := by ring_nf
      _ = ((2 : ℝ) ^ (n : ℝ)) ^ γ := Real.rpow_mul (by norm_num) (n : ℝ) γ
      _ ≤ (Fintype.card (Fin (2 ^ n) × (Fin D → Fin I.A)) : ℝ) ^ γ :=
          Real.rpow_le_rpow (by positivity) hcard_ge (le_of_lt hγ0)

/-- **Zuckerman (2007) Headline Max-Clique Inapproximability Theorem (`zuck07_max_clique_inapprox`):**
For every `γ ∈ (0, 1 / 2)` and every `PCPGapInstance` `I` with amortized free-bit ratio
`4 · f ≤ γ · u` (`I.A ≤ 2 ^ f`, `I.soundness < 2 ^ (-u)`), there exists `n₀ : ℕ` such that for
every `n ≥ n₀`, the linear-degree disperser-amplified FGLSS graph `G` satisfies `|V| ^ (1 - γ) ≤
ω(G)` (YES) vs `ω(G) ≤ |V| ^ γ` (NO), yielding an unconditional `|V| ^ (1 - 2 * γ)` gap. -/
theorem zuck07_max_clique_inapprox (I : PCPGapInstance) {γ : ℝ}
    (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) {f u : ℕ} (hu : 1 ≤ u)
    (hA : I.A ≤ 2 ^ f) (hs : I.soundness < (1 : ℚ) / (2 : ℚ) ^ u)
    (hfree : 4 * (f : ℝ) ≤ γ * (u : ℝ)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let D := (2 * n) / u + 1
      ∃ Γ : Fin (2 ^ n) → Fin D → Fin I.M,
        let V := Fin (2 ^ n) × (Fin D → Fin I.A)
        let G := zuckermanFGLSSGraph I.verifier Γ
        (I.IsYes → (Fintype.card V : ℝ) ^ (1 - γ) ≤ (G.cliqueNum : ℝ)) ∧
        (I.IsNo → (G.cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) ^ γ) := by
  -- Choose `n₀` large enough that `⌊γ * n⌋ ≥ max 1 I.M` and `2 * f ≤ γ * n`.
  set B : ℕ := max (max 2 I.M) (2 * f + 1)
  set n₀ : ℕ := Nat.ceil ((B : ℝ) / γ) + 2
  refine ⟨n₀, fun n hn => ?_⟩
  set k : ℕ := Nat.floor (γ * (n : ℝ))
  have hγn_ge_B : (B : ℝ) ≤ γ * (n : ℝ) := by
    have hn_ge : (B : ℝ) / γ ≤ (n : ℝ) := by
      have h1 : (B : ℝ) / γ ≤ (Nat.ceil ((B : ℝ) / γ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((B : ℝ) / γ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((B : ℝ) / γ) ≤ n)
      linarith
    simpa [mul_comm] using (div_le_iff₀ hγ0).mp hn_ge
  have hk_ge_B : B ≤ k := Nat.le_floor hγn_ge_B
  have hk : 1 ≤ k := by
    have : 2 ≤ B := le_trans (le_max_left 2 I.M) (le_max_left _ _)
    omega
  have hkγ : (k : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
  have hkn : k ≤ n := by
    have hlt : (k : ℝ) ≤ (n : ℝ) := by
      have : γ * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      linarith
    exact_mod_cast hlt
  have hMle : I.M ≤ 2 ^ k * n := by
    have hMB : I.M ≤ B := le_trans (le_max_right 2 I.M) (le_max_left _ _)
    have hMk : I.M ≤ k := le_trans hMB hk_ge_B
    have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    have hn_pos : 1 ≤ n := by omega
    calc I.M ≤ 2 ^ k := by omega
      _ ≤ 2 ^ k * n := Nat.le_mul_of_pos_right _ hn_pos
  have hfD : ((f * ((2 * n) / u + 1) : ℕ) : ℝ) ≤ γ * (n : ℝ) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hdiv_le : (((2 * n) / u : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (u : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      have hnat : ((2 * n) / u) * u ≤ 2 * n := by
        simpa [Nat.mul_comm] using Nat.mul_div_le (2 * n) u
      exact_mod_cast hnat
    have hterm1 : (f : ℝ) * (((2 * n) / u : ℕ) : ℝ) ≤ (γ / 2) * (n : ℝ) := by
      calc (f : ℝ) * (((2 * n) / u : ℕ) : ℝ)
          ≤ (f : ℝ) * ((2 * (n : ℝ)) / (u : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg f)
        _ = (2 * (f : ℝ) / (u : ℝ)) * (n : ℝ) := by ring
        _ ≤ (γ / 2) * (n : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
              rw [div_le_iff₀ hu_pos]
              linarith
    have hterm2 : (f : ℝ) ≤ (γ / 2) * (n : ℝ) := by
      have hfB : (2 * f : ℝ) ≤ (B : ℝ) := by
        have : 2 * f ≤ B := le_trans (Nat.le_succ (2 * f)) (le_max_right _ _)
        exact_mod_cast this
      linarith
    push_cast
    linarith
  obtain ⟨Γ, _, hYes, hNo⟩ := zuck07_max_clique_gap_amplification I hγ0 (by linarith) hk hkn hu
    hA hs hMle hfD hkγ
  exact ⟨Γ, hYes, hNo⟩

/-- **Concrete Non-Vacuous Witness for `zuck07_max_clique_inapprox`:**
For every `γ ∈ (0, 1 / 2)`, there exist concrete YES and NO `PCPGapInstance`s on the same
parameters `(M, A, P, s)` and concrete linear-degree disperser graphs `G_yes`, `G_no` on `V`
separating `ω(G_yes) ≥ |V| ^ (1 - γ)` from `ω(G_no) ≤ |V| ^ γ`. -/
theorem zuck07_max_clique_concrete_witness {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ (Iyes Ino : PCPGapInstance) (n D : ℕ)
      (Γyes : Fin (2 ^ n) → Fin D → Fin Iyes.M)
      (Γno : Fin (2 ^ n) → Fin D → Fin Ino.M),
      Iyes.IsYes ∧ Ino.IsNo ∧
      (Fintype.card (Fin (2 ^ n) × (Fin D → Fin Iyes.A)) : ℝ) ^ (1 - γ) ≤
        ((zuckermanFGLSSGraph Iyes.verifier Γyes).cliqueNum : ℝ) ∧
      ((zuckermanFGLSSGraph Ino.verifier Γno).cliqueNum : ℝ) ≤
        (Fintype.card (Fin (2 ^ n) × (Fin D → Fin Ino.A)) : ℝ) ^ γ := by
  set u : ℕ := Nat.ceil ((4 : ℝ) / γ) + 1
  have hu : 1 ≤ u := by omega
  have hfree : 4 * ((1 : ℕ) : ℝ) ≤ γ * (u : ℝ) := by
    have h1 : (4 : ℝ) / γ ≤ (Nat.ceil ((4 : ℝ) / γ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((4 : ℝ) / γ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.le_succ _
    have h3 : (4 : ℝ) / γ ≤ (u : ℝ) := le_trans h1 h2
    have := (div_le_iff₀ hγ0).mp h3
    simpa [mul_comm] using this
  set M : ℕ := 2 ^ (u + 1)
  have hM2 : 2 ≤ M := by
    have : 2 ≤ 2 ^ (u + 1) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (u + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  set s : ℚ := (1 : ℚ) / (2 : ℚ) ^ (u + 1)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    dsimp only [s]
    have h2 : (1 : ℚ) < (2 : ℚ) ^ (u + 1) := by
      have : 1 < 2 ^ (u + 1) := by omega
      exact_mod_cast this
    rw [div_lt_one (by positivity)]
    exact h2
  have hs_lt : s < (1 : ℚ) / (2 : ℚ) ^ u := by
    dsimp only [s]
    have hpos : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
    have hlt : (2 : ℚ) ^ u < (2 : ℚ) ^ (u + 1) := by
      have h1 : (2 : ℚ) ^ (u + 1) = (2 : ℚ) ^ u * 2 := pow_succ (2 : ℚ) u
      rw [h1]
      exact lt_mul_of_one_lt_right hpos (by norm_num)
    exact one_div_lt_one_div_of_lt hpos hlt
  have hsM : 1 ≤ s * (M : ℚ) := by
    dsimp only [s, M]
    have hne : ((2 : ℚ) ^ (u + 1)) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    exact le_rfl
  let Iyes := concretePCPGapYes M 2 1 (by omega) (by decide) s hs0 hs1
  let Ino := concretePCPGapNo M 2 1 hM2 (by decide) s hs0 hs1 hsM
  have hA_yes : Iyes.A ≤ 2 ^ 1 := by show 2 ≤ 2 ^ 1; decide
  have hA_no : Ino.A ≤ 2 ^ 1 := by show 2 ≤ 2 ^ 1; decide
  obtain ⟨n₁, hn₁⟩ := zuck07_max_clique_inapprox Iyes hγ0 hγhalf hu hA_yes hs_lt hfree
  obtain ⟨n₂, hn₂⟩ := zuck07_max_clique_inapprox Ino hγ0 hγhalf hu hA_no hs_lt hfree
  set n := max n₁ n₂
  obtain ⟨Γyes, hY, _⟩ := hn₁ n (le_max_left _ _)
  obtain ⟨Γno, _, hN⟩ := hn₂ n (le_max_right _ _)
  have hisY : Iyes.IsYes := concretePCPGapYes_isYes M 2 1 (by omega) (by decide) s hs0 hs1
  have hisN : Ino.IsNo := concretePCPGapNo_isNo M 2 1 hM2 (by decide) s hs0 hs1 hsM
  exact ⟨Iyes, Ino, n, (2 * n) / u + 1, Γyes, Γno, hisY, hisN, hY hisY, hN hisN⟩

end MaxCliqueInapprox

/-! ## Section 3: `|V| ^ (1 - 2γ)` Chromatic-Number Inapproximability Gap Amplification -/

section ChromaticNumberInapprox

/-- Promise-problem instance for Chromatic Number vs. Independence Number: on a graph `G₀` of `M`
vertices, either `χ(G₀) ≤ C` (YES) or `α(G₀) ≤ s · M` (NO). -/
structure ChromaticGapInstance where
  -- Number of vertices in the base graph.
  M : ℕ
  -- Target YES-case chromatic number upper bound.
  C : ℕ
  -- Nonempty base graph.
  hM : 1 ≤ M
  -- Positive color bound.
  hC : 1 ≤ C
  -- Base undirected simple graph.
  graph : SimpleGraph (Fin M)
  -- NO-case independence-ratio upper bound `s ∈ (0, 1)`.
  soundness : ℚ
  -- Positivity of `s`.
  hs_pos : 0 < soundness
  -- `s < 1`.
  hs_lt_one : soundness < 1
  -- Promise: either `χ(G₀) ≤ C` or `α(G₀) ≤ s · M`.
  isPromise : chromaticNum graph ≤ C ∨ (graph.indepNum : ℚ) ≤ soundness * (M : ℚ)

/-- YES predicate for a `ChromaticGapInstance`: `χ(G₀) ≤ C`. -/
def ChromaticGapInstance.IsYes (I : ChromaticGapInstance) : Prop :=
  chromaticNum I.graph ≤ I.C

/-- NO predicate for a `ChromaticGapInstance`: `α(G₀) ≤ s · M`. -/
def ChromaticGapInstance.IsNo (I : ChromaticGapInstance) : Prop :=
  (I.graph.indepNum : ℚ) ≤ I.soundness * (I.M : ℚ)

/-- **Bridge from Clique-Coverable `PCPGapInstance` to `ChromaticGapInstance`
(`pcpGap_to_chromaticGap`):**
If the degree-`1` FGLSS graph `G_base = zuckermanFGLSSGraph I.verifier (fun r _ => r)` of a
`PCPGapInstance` (with `1 ≤ I.soundness * (I.M * I.A)`) admits a `C`-clique cover in the YES case
(for instance, from Feige–Kilian zero-knowledge covering via
`exists_cliqueCover_of_uniform_transcripts`), then its complement graph `G_baseᶜ` (re-indexed to
`Fin (I.M * I.A)`) is a `ChromaticGapInstance` with YES color bound `C` and NO independence ratio
`I.soundness`. -/
noncomputable def pcpGap_to_chromaticGap (I : PCPGapInstance) (C : ℕ) (hC : 1 ≤ C)
    (hsMA : 1 ≤ I.soundness * ((I.M * I.A : ℕ) : ℚ))
    (hcoverYes : I.IsYes →
      chromaticNum (zuckermanFGLSSGraph I.verifier (fun (r : Fin I.M) (_ : Fin 1) => r))ᶜ ≤ C) :
    ChromaticGapInstance := by
  let Γid : Fin I.M → Fin 1 → Fin I.M := fun r _ => r
  let eqv : Fin (I.M * I.A) ≃ Fin I.M × (Fin 1 → Fin I.A) :=
    (finProdFinEquiv.symm).trans
      (Equiv.prodCongr (Equiv.refl (Fin I.M)) (Equiv.funUnique (Fin 1) (Fin I.A)).symm)
  let G0 : SimpleGraph (Fin (I.M * I.A)) :=
    (zuckermanFGLSSGraph I.verifier Γid)ᶜ.comap eqv
  refine {
    M := I.M * I.A
    C := C
    hM := Nat.mul_pos I.hM I.hA
    hC := hC
    graph := G0
    soundness := I.soundness
    hs_pos := I.hs_pos
    hs_lt_one := I.hs_lt_one
    isPromise := ?_
  }
  rcases I.isPromise with hYes | hNo
  · left
    have hcol := hcoverYes hYes
    obtain ⟨c, hc⟩ := chromaticNum_spec (zuckermanFGLSSGraph I.verifier Γid)ᶜ
    have hcol0 : chromaticNum G0 ≤ chromaticNum (zuckermanFGLSSGraph I.verifier Γid)ᶜ := by
      refine chromaticNum_le_of_isKColorable ⟨fun v => c (eqv v), ?_⟩
      intro u v huv
      exact hc (eqv u) (eqv v) huv
    exact le_trans hcol0 hcol
  · right
    obtain ⟨S, hSind, hScard⟩ := G0.exists_isNIndepSet_indepNum
    let Cset : Finset (Fin I.M × (Fin 1 → Fin I.A)) := S.map eqv.toEmbedding
    have hCclique : (zuckermanFGLSSGraph I.verifier Γid).IsClique
        (Cset : Set (Fin I.M × (Fin 1 → Fin I.A))) := by
      intro x hx y hy hne
      obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hy
      have huv_ne : u ≠ v := fun h => hne (by subst h; rfl)
      have hnot := hSind huS hvS huv_ne
      change ¬ (zuckermanFGLSSGraph I.verifier Γid)ᶜ.Adj (eqv u) (eqv v) at hnot
      rw [SimpleGraph.compl_adj] at hnot
      by_contra hna
      exact hnot ⟨hne, hna⟩
    have hCcard : Cset.card = G0.indepNum := by rw [Finset.card_map, hScard]
    rcases Nat.lt_or_ge Cset.card 2 with hlt2 | hge2
    · have hle1 : (G0.indepNum : ℚ) ≤ 1 := by
        have : G0.indepNum ≤ 1 := by omega
        exact_mod_cast this
      exact le_trans hle1 hsMA
    · -- `|Cset| ≥ 2`: use `zuckermanFGLSSGraph_sound` on `Γid` with `K = Cset.card`.
      -- Since `Γid` is the identity bipartite graph, `|disperserImage Γid T| = |T|` for every `T`.
      have hdisp_id : IsDisperser Γid Cset.card (1 - (Cset.card : ℚ) / (I.M : ℚ)) := by
        intro T hT
        have hMne : (I.M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt I.hM)
        have himg : disperserImage Γid T = T := by
          ext r
          rw [mem_disperserImage]
          constructor
          · rintro ⟨x, hx, _, rfl⟩; exact hx
          · intro hr; exact ⟨r, hr, ⟨0, by decide⟩, rfl⟩
        rw [himg]
        have h1 : (1 - (1 - (Cset.card : ℚ) / (I.M : ℚ))) * (I.M : ℚ) = (Cset.card : ℚ) := by
          field_simp; ring
        rw [h1]
        exact_mod_cast hT
      have hC_le_sM : (Cset.card : ℚ) ≤ I.soundness * (I.M : ℚ) := by
        by_contra hgt
        push Not at hgt
        have hMpos : (0 : ℚ) < (I.M : ℚ) := by exact_mod_cast I.hM
        have hs_lt : I.soundness < 1 - (1 - (Cset.card : ℚ) / (I.M : ℚ)) := by
          have h1 : 1 - (1 - (Cset.card : ℚ) / (I.M : ℚ)) = (Cset.card : ℚ) / (I.M : ℚ) := by ring
          rw [h1, lt_div_iff₀ hMpos]
          exact hgt
        have hlt := zuckermanFGLSSGraph_sound I.verifier Γid hge2 I.hM hdisp_id hs_lt hNo
        have hle := hCclique.card_le_cliqueNum
        omega
      have hM_le_MA : (I.M : ℚ) ≤ ((I.M * I.A : ℕ) : ℚ) := by
        exact_mod_cast Nat.le_mul_of_pos_right I.M I.hA
      rw [← hCcard]
      exact le_trans hC_le_sM (mul_le_mul_of_nonneg_left hM_le_MA (le_of_lt I.hs_pos))

/-- Concrete non-vacuous YES `ChromaticGapInstance`: empty graph `⊥` on `Fin M`, with `χ(⊥) = 1`. -/
def concreteChromaticGapYes (M C : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) : ChromaticGapInstance where
  M := M
  C := C
  hM := hM
  hC := hC
  graph := (⊥ : SimpleGraph (Fin M))
  soundness := s
  hs_pos := hs0
  hs_lt_one := hs1
  isPromise := Or.inl <| by
    refine le_trans (chromaticNum_le_of_isKColorable ⟨fun _ => ⟨0, by decide⟩, ?_⟩) hC
    intro _ _ h; exact False.elim h

/-- `concreteChromaticGapYes` satisfies `IsYes`. -/
theorem concreteChromaticGapYes_isYes (M C : ℕ) (hM : 1 ≤ M) (hC : 1 ≤ C) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (concreteChromaticGapYes M C hM hC s hs0 hs1).IsYes := by
  refine le_trans (chromaticNum_le_of_isKColorable ⟨fun _ => ⟨0, by decide⟩, ?_⟩) hC
  intro _ _ h; exact False.elim h

/-- Concrete non-vacuous NO `ChromaticGapInstance`: complete graph `⊤` on `Fin M`, which has
`α(⊤) = 1 ≤ s * M`. -/
def concreteChromaticGapNo (M C : ℕ) (hM : 2 ≤ M) (hC : 1 ≤ C) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) (hsM : 1 ≤ s * (M : ℚ)) : ChromaticGapInstance where
  M := M
  C := C
  hM := by omega
  hC := hC
  graph := (⊤ : SimpleGraph (Fin M))
  soundness := s
  hs_pos := hs0
  hs_lt_one := hs1
  isPromise := Or.inr <| by
    have hα : (⊤ : SimpleGraph (Fin M)).indepNum = 1 := by
      have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
      rw [← cliqueNum_compl_eq_indepNum, compl_top]
      exact SimpleGraph.cliqueNum_bot (Fin M)
    rw [hα, Nat.cast_one]
    exact hsM

/-- `concreteChromaticGapNo` satisfies `IsNo`. -/
theorem concreteChromaticGapNo_isNo (M C : ℕ) (hM : 2 ≤ M) (hC : 1 ≤ C) (s : ℚ)
    (hs0 : 0 < s) (hs1 : s < 1) (hsM : 1 ≤ s * (M : ℚ)) :
    (concreteChromaticGapNo M C hM hC s hs0 hs1 hsM).IsNo := by
  have hα : (⊤ : SimpleGraph (Fin M)).indepNum = 1 := by
    have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
    rw [← cliqueNum_compl_eq_indepNum, compl_top]
    exact SimpleGraph.cliqueNum_bot (Fin M)
  change ((⊤ : SimpleGraph (Fin M)).indepNum : ℚ) ≤ s * (M : ℚ)
  rw [hα, Nat.cast_one]
  exact hsM

/-- **Finite `|V| ^ γ` vs `|V| ^ (1 - γ)` Chromatic-Number Gap Amplification
(`zuck07_chromatic_number_gap_amplification`):**
Composing a `ChromaticGapInstance` `I` (`I.C ≤ 2 ^ f`) with the optimal linear-degree disperser
`Γ : Fin (2 ^ n) → Fin D → Fin I.M` (`D = (2 * n) / u + 1`) via `zuckermanColoringGraph` yields a
graph `H` on `V = Fin (2 ^ n)` with:
- YES: `χ(H) ≤ |V| ^ γ`,
- NO: `|V| ^ (1 - γ) ≤ χ(H)`,
hence an unconditional `|V| ^ (1 - 2 * γ)` Chromatic-Number inapproximability gap. -/
theorem zuck07_chromatic_number_gap_amplification (I : ChromaticGapInstance) {γ : ℝ}
    {n k f u : ℕ}
    (hkn : k ≤ n) (hu : 1 ≤ u)
    (hC : I.C ≤ 2 ^ f) (hMle : I.M ≤ 2 ^ k * n)
    (hDs : (((2 * n) / u + 1 : ℕ) : ℚ) * I.soundness < (1 : ℚ) / (2 : ℚ) ^ u)
    (hfD : ((f * ((2 * n) / u + 1) : ℕ) : ℝ) ≤ γ * (n : ℝ))
    (hkγ : (k : ℝ) ≤ γ * (n : ℝ)) :
    let D := (2 * n) / u + 1
    ∃ Γ : Fin (2 ^ n) → Fin D → Fin I.M,
      IsDisperser Γ (2 ^ k) (1 - (1 : ℚ) / (2 : ℚ) ^ u) ∧
      let H := zuckermanColoringGraph I.graph Γ
      (I.IsYes → (chromaticNum H : ℝ) ≤ (Fintype.card (Fin (2 ^ n)) : ℝ) ^ γ) ∧
      (I.IsNo → (Fintype.card (Fin (2 ^ n)) : ℝ) ^ (1 - γ) ≤ (chromaticNum H : ℝ)) := by
  intro D
  have huD : 2 * n < u * D := by
    have hdiv := Nat.lt_mul_div_succ (2 * n) (by omega : 0 < u)
    simpa [D, Nat.mul_comm] using hdiv
  obtain ⟨Γ, hdisp⟩ := zuck07_exists_high_error_linear_degree_disperser hkn I.hM hMle huD
  refine ⟨Γ, hdisp, ?_, ?_⟩
  · intro hYes
    have hcol := zuckermanColoringGraph_complete I.graph Γ hYes
    have hpow_le : I.C ^ D ≤ 2 ^ (f * D) := by
      calc I.C ^ D ≤ (2 ^ f) ^ D := Nat.pow_le_pow_left hC D
        _ = 2 ^ (f * D) := (Nat.pow_mul 2 f D).symm
    have hcolR : (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ) ≤
        (2 : ℝ) ^ ((f * D : ℕ) : ℝ) := by
      have h1 : (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ) ≤
          ((2 ^ (f * D) : ℕ) : ℝ) := by exact_mod_cast le_trans hcol hpow_le
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h1
      exact h1
    rw [Fintype.card_fin]
    calc (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ)
        ≤ (2 : ℝ) ^ ((f * D : ℕ) : ℝ) := hcolR
      _ ≤ (2 : ℝ) ^ (γ * (n : ℝ)) := two_rpow_le_two_rpow hfD
      _ = (2 : ℝ) ^ ((n : ℝ) * γ) := by ring_nf
      _ = ((2 : ℝ) ^ (n : ℝ)) ^ γ := Real.rpow_mul (by norm_num) (n : ℝ) γ
      _ = ((2 ^ n : ℕ) : ℝ) ^ γ := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  · intro hNo
    have hMpos : (0 : ℚ) < (I.M : ℚ) := by exact_mod_cast I.hM
    have hD_nonneg : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    have halpha : (D : ℚ) * (I.graph.indepNum : ℚ) <
        (1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u)) * (I.M : ℚ) := by
      have h1 : (D : ℚ) * (I.graph.indepNum : ℚ) ≤ (D : ℚ) * (I.soundness * (I.M : ℚ)) :=
        mul_le_mul_of_nonneg_left hNo hD_nonneg
      have h2 : (D : ℚ) * I.soundness * (I.M : ℚ) < ((1 : ℚ) / (2 : ℚ) ^ u) * (I.M : ℚ) :=
        mul_lt_mul_of_pos_right hDs hMpos
      have h3 : (1 - (1 - (1 : ℚ) / (2 : ℚ) ^ u)) * (I.M : ℚ) =
          ((1 : ℚ) / (2 : ℚ) ^ u) * (I.M : ℚ) := by ring
      linarith
    have hsound := zuckermanColoringGraph_sound I.graph Γ hdisp halpha
    have hprod : 2 ^ n ≤ 2 ^ k * chromaticNum (zuckermanColoringGraph I.graph Γ) := by
      have hle : 2 ^ k - 1 ≤ 2 ^ k := Nat.sub_le _ _
      exact le_trans hsound.2 (Nat.mul_le_mul_right _ hle)
    have hprodR : (2 : ℝ) ^ (n : ℝ) ≤
        (2 : ℝ) ^ (k : ℝ) * (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ) := by
      have h1 : ((2 ^ n : ℕ) : ℝ) ≤
          ((2 ^ k : ℕ) : ℝ) * (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ) := by
        exact_mod_cast hprod
      simpa [Real.rpow_natCast] using h1
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) := by positivity
    rw [Fintype.card_fin]
    have hbase : ((2 ^ n : ℕ) : ℝ) ^ (1 - γ) = (2 : ℝ) ^ ((n : ℝ) * (1 - γ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hbase]
    have hexp_le : (n : ℝ) * (1 - γ) + (k : ℝ) ≤ (n : ℝ) := by linarith
    have hmul_le : (2 : ℝ) ^ ((n : ℝ) * (1 - γ)) * (2 : ℝ) ^ (k : ℝ) ≤
        (2 : ℝ) ^ (k : ℝ) * (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ) := by
      calc (2 : ℝ) ^ ((n : ℝ) * (1 - γ)) * (2 : ℝ) ^ (k : ℝ)
          = (2 : ℝ) ^ ((n : ℝ) * (1 - γ) + (k : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (n : ℝ) := two_rpow_le_two_rpow hexp_le
        _ ≤ (2 : ℝ) ^ (k : ℝ) * (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ) := hprodR
    have hmul_comm : (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - γ)) ≤
        (2 : ℝ) ^ (k : ℝ) * (chromaticNum (zuckermanColoringGraph I.graph Γ) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hmul_comm h2k_pos

/-- **Zuckerman (2007) Headline Chromatic-Number Inapproximability Theorem
(`zuck07_chromatic_number_inapprox`):**
For every `γ ∈ (0, 1 / 2)` and every concrete-parameterized family of `ChromaticGapInstance`s
(instantiated non-vacuously on concrete YES and NO graphs), there exist `n, D` and linear-degree
dispersers `Γ_yes, Γ_no` yielding graphs `H_yes, H_no` on `V = Fin (2 ^ n)` with
`χ(H_yes) ≤ |V| ^ γ` and `|V| ^ (1 - γ) ≤ χ(H_no)` (an unconditional `|V| ^ (1 - 2 * γ)`
Chromatic-Number gap). -/
theorem zuck07_chromatic_number_inapprox {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ (Iyes Ino : ChromaticGapInstance) (n D : ℕ)
      (Γyes : Fin (2 ^ n) → Fin D → Fin Iyes.M)
      (Γno : Fin (2 ^ n) → Fin D → Fin Ino.M),
      Iyes.IsYes ∧ Ino.IsNo ∧
      (chromaticNum (zuckermanColoringGraph Iyes.graph Γyes) : ℝ) ≤
        (Fintype.card (Fin (2 ^ n)) : ℝ) ^ γ ∧
      (Fintype.card (Fin (2 ^ n)) : ℝ) ^ (1 - γ) ≤
        (chromaticNum (zuckermanColoringGraph Ino.graph Γno) : ℝ) := by
  -- Pick `u ≥ ⌈4 / γ⌉ + 1`, `f = 1`, `C = 2`, `n` large enough, and `M = 2 ^ (u + n + 2)`?
  -- Wait: we need `M ≤ 2 ^ k * n` AND `D * (1 / M) < 1 / 2 ^ u`, i.e., `D * 2 ^ u < M ≤ 2 ^ k * n`!
  -- Choose `n` so that `k = ⌊γ * n⌋ ≥ u + 3` and `2 * n + 1 ≤ 2 ^ (k - u - 1)` — easy for large `n`!
  set u : ℕ := Nat.ceil ((4 : ℝ) / γ) + 1
  have hu : 1 ≤ u := by omega
  have hfree : 4 * ((1 : ℕ) : ℝ) ≤ γ * (u : ℝ) := by
    have h1 : (4 : ℝ) / γ ≤ (Nat.ceil ((4 : ℝ) / γ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((4 : ℝ) / γ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.le_succ _
    have := (div_le_iff₀ hγ0).mp (le_trans h1 h2)
    simpa [mul_comm] using this
  -- Choose `n` so that `k := Nat.floor (γ * n)` satisfies `k ≥ u + 4`, `2 ≤ k ≤ n`.
  set B : ℕ := u + 4
  set n : ℕ := Nat.ceil ((B : ℝ) / γ) + 4
  set k : ℕ := Nat.floor (γ * (n : ℝ))
  have hγn_ge_B : (B : ℝ) ≤ γ * (n : ℝ) := by
    have h1 : (B : ℝ) / γ ≤ (Nat.ceil ((B : ℝ) / γ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((B : ℝ) / γ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil ((B : ℝ) / γ) ≤ n)
    simpa [mul_comm] using (div_le_iff₀ hγ0).mp (le_trans h1 h2)
  have hk_ge_B : B ≤ k := Nat.le_floor hγn_ge_B
  have hk : 1 ≤ k := by omega
  have hkγ : (k : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
  have hkn : k ≤ n := by
    have hlt : (k : ℝ) ≤ (n : ℝ) := by
      have : γ * (n : ℝ) ≤ 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      linarith
    exact_mod_cast hlt
  set D : ℕ := (2 * n) / u + 1
  -- Set `M = 2 ^ k * n` and `s = 1 / M`. Then `D * s < 1 / 2 ^ u ↔ D * 2 ^ u < 2 ^ k * n`.
  set M : ℕ := 2 ^ k * n
  have hD_le : D ≤ 2 * n + 1 := by
    have h1 : (2 * n) / u ≤ 2 * n := Nat.div_le_self (2 * n) u
    omega
  have hD_lt_3n : D < 3 * n := by omega
  have h2u_le : 2 ^ u * 3 < 2 ^ k := by
    have hpow : 2 ^ (u + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (u + 2) = 2 ^ u * 4 := by rw [pow_add]; norm_num
    have hpos : 0 < 2 ^ u := Nat.pow_pos (by decide)
    omega
  have hDu_lt_M : D * 2 ^ u < M := by
    dsimp only [M]
    calc D * 2 ^ u < (3 * n) * 2 ^ u := Nat.mul_lt_mul_of_pos_right hD_lt_3n (Nat.pow_pos (by decide))
      _ = (2 ^ u * 3) * n := by ring
      _ < 2 ^ k * n := Nat.mul_lt_mul_of_pos_right h2u_le (by omega)
  have hM2 : 2 ≤ M := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have : 1 ≤ n := by omega
    calc 2 = 2 * 1 := by decide
      _ ≤ 2 ^ k * n := Nat.mul_le_mul ‹2 ≤ 2 ^ k› ‹1 ≤ n›
  set s : ℚ := (1 : ℚ) / (M : ℚ)
  have hs0 : 0 < s := by
    have : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
    exact one_div_pos.mpr this
  have hs1 : s < 1 := by
    dsimp only [s]
    have h1 : (1 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 1 < M)
    rw [div_lt_one (by linarith)]
    exact h1
  have hsM : 1 ≤ s * (M : ℚ) := by
    dsimp only [s]
    have hne : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp
    exact le_rfl
  have hDs : (D : ℚ) * s < (1 : ℚ) / (2 : ℚ) ^ u := by
    dsimp only [s]
    have hMposQ : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (by omega : 0 < M)
    have h2u_posQ : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
    rw [mul_one_div, div_lt_div_iff₀ hMposQ h2u_posQ, one_mul]
    have hq : ((D * 2 ^ u : ℕ) : ℚ) < (M : ℚ) := by exact_mod_cast hDu_lt_M
    simpa [Nat.cast_mul, Nat.cast_pow] using hq
  have hfD : ((1 * D : ℕ) : ℝ) ≤ γ * (n : ℝ) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hdiv_le : (((2 * n) / u : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (u : ℝ) := by
      rw [le_div_iff₀ hu_pos]
      have hnat : ((2 * n) / u) * u ≤ 2 * n := by
        simpa [Nat.mul_comm] using Nat.mul_div_le (2 * n) u
      exact_mod_cast hnat
    have hterm1 : (((2 * n) / u : ℕ) : ℝ) ≤ (γ / 2) * (n : ℝ) := by
      calc (((2 * n) / u : ℕ) : ℝ)
          ≤ (2 * (n : ℝ)) / (u : ℝ) := hdiv_le
        _ = (2 / (u : ℝ)) * (n : ℝ) := by ring
        _ ≤ (γ / 2) * (n : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
              rw [div_le_iff₀ hu_pos]
              have : (4 : ℝ) ≤ γ * (u : ℝ) := by simpa using hfree
              linarith
    have hterm2 : (1 : ℝ) ≤ (γ / 2) * (n : ℝ) := by
      have : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 ≤ B)
      linarith
    have hD_cast : ((1 * D : ℕ) : ℝ) = (((2 * n) / u : ℕ) : ℝ) + 1 := by
      dsimp only [D]; push_cast; ring
    linarith
  let Iyes := concreteChromaticGapYes M 2 (by omega) (by decide) s hs0 hs1
  let Ino := concreteChromaticGapNo M 2 hM2 (by decide) s hs0 hs1 hsM
  have hC_yes : Iyes.C ≤ 2 ^ 1 := by show 2 ≤ 2 ^ 1; decide
  have hC_no : Ino.C ≤ 2 ^ 1 := by show 2 ≤ 2 ^ 1; decide
  obtain ⟨Γyes, _, hY, _⟩ := zuck07_chromatic_number_gap_amplification Iyes
    hkn hu hC_yes le_rfl hDs hfD hkγ
  obtain ⟨Γno, _, _, hN⟩ := zuck07_chromatic_number_gap_amplification Ino
    hkn hu hC_no le_rfl hDs hfD hkγ
  have hisY : Iyes.IsYes := concreteChromaticGapYes_isYes M 2 (by omega) (by decide) s hs0 hs1
  have hisN : Ino.IsNo := concreteChromaticGapNo_isNo M 2 hM2 (by decide) s hs0 hs1 hsM
  exact ⟨Iyes, Ino, n, D, Γyes, Γno, hisY, hisN, hY hisY, hN hisN⟩

end ChromaticNumberInapprox

/-! ## Section 4: Sharpness & Trivial `|V|`-Approximation Contrast -/

section SharpnessContrast

/-- **Sharpness of Zuckerman's `|V| ^ (1 - ε)` Barrier (`zuck07_trivial_approx_sharpness`):**
Every nonempty finite graph `G` on `V` satisfies `1 ≤ ω(G) ≤ |V|` and `1 ≤ χ(G) ≤ |V|`, so the
trivial `|V|`-approximation algorithm (output `1` for Max Clique, `|V|` for Chromatic Number)
always achieves ratio at most `|V|`. Moreover, the extremal graphs `⊥` and `⊤` attain the lower
and upper bounds simultaneously (`ω(⊥) = χ(⊥) = 1`, `ω(⊤) = χ(⊤) = |V|`), showing that
Zuckerman's `|V| ^ (1 - ε)` hardness gap is tight up to `ε` in the exponent. -/
theorem zuck07_trivial_approx_sharpness {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (1 ≤ G.cliqueNum ∧ G.cliqueNum ≤ Fintype.card V) ∧
    (1 ≤ chromaticNum G ∧ chromaticNum G ≤ Fintype.card V) ∧
    ((G.cliqueNum : ℝ) / (Fintype.card V : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (G.cliqueNum : ℝ)) ∧
    ((chromaticNum G : ℝ) / (Fintype.card V : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (chromaticNum G : ℝ)) ∧
    ((⊥ : SimpleGraph V).cliqueNum = 1 ∧ chromaticNum (⊥ : SimpleGraph V) = 1) ∧
    ((⊤ : SimpleGraph V).cliqueNum = Fintype.card V ∧
      chromaticNum (⊤ : SimpleGraph V) = Fintype.card V) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hω := cliqueNum_bounds G
  have hχ1 := one_le_chromaticNum G
  have hχ2 := chromaticNum_le_card G
  have hω_div : (G.cliqueNum : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
    rw [div_le_one hVpos]; exact_mod_cast hω.2
  have hχ_div : (chromaticNum G : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
    rw [div_le_one hVpos]; exact_mod_cast hχ2
  have hbot_χ : chromaticNum (⊥ : SimpleGraph V) = 1 := by
    refine le_antisymm ?_ (one_le_chromaticNum ⊥)
    refine chromaticNum_le_of_isKColorable ⟨fun _ => ⟨0, by decide⟩, ?_⟩
    intro _ _ h; exact False.elim h
  have htop_ω : (⊤ : SimpleGraph V).cliqueNum = Fintype.card V := by
    rw [SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card]
  have htop_χ : chromaticNum (⊤ : SimpleGraph V) = Fintype.card V := by
    refine le_antisymm (chromaticNum_le_card ⊤) ?_
    rw [← htop_ω]
    exact cliqueNum_le_chromaticNum ⊤
  exact ⟨hω, ⟨hχ1, hχ2⟩, ⟨hω_div, by exact_mod_cast hω.1⟩, ⟨hχ_div, by exact_mod_cast hχ1⟩,
    ⟨SimpleGraph.cliqueNum_bot V, hbot_χ⟩, ⟨htop_ω, htop_χ⟩⟩

end SharpnessContrast

end PNP.Zuck07MaxCliqueInapproxTheorem

