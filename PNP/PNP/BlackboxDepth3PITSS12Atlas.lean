/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.SS12PolyTimeBlackboxPITAndSharpnessTheorem
import PNP.KS07DeterministicDepth3PITTheorem
import PNP.KS01DeterministicSparsePITTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Unified Atlas: Field-Independent Black-Box PIT for Depth-3 Circuits (Saxena–Seshadhri 2012)

This atlas module packages the complete formalization of Nitin Saxena and C. Seshadhri (2012),
*"Blackbox Identity Testing for Bounded Top-Fanin Depth-3 Circuits: The Field Doesn't Matter"*,
*SIAM Journal on Computing* **41**(5):1285–1298, `doi:10.1137/10848232`, and connects it
directly to five live modules in the repository:

1. **White-Box vs. Black-Box Depth-3 PIT (`PNP.KS07DeterministicDepth3PITTheorem`):**
   - `ks07ToAffSPSCircuit` translates every `PNP.KS07Depth3.Depth3Circuit` of degree `≤ d`
     into an `AffSPSCircuit` with identical polynomial semantics (`ks07ToAffSPSCircuit_evalPoly`).
   - `ss12_blackbox_decides_ks07_circuit` proves that our pure black-box tester
     `ss12AffBlackboxPIT` decides every `PNP.KS07Depth3.Depth3Circuit` (`k ≥ 1`) with no
     rank certificate, no simplicity assumption, no minimality assumption, and polynomial
     query complexity `≤ |S_y|^k · |S_t|^k`, strictly beating the quasipolynomial
     `d^{O(log d)}` rank-certificate grid bound (`ss12_bridge_ks07_whitebox_vs_blackbox`).
2. **Sparse / `ΠΣ` vs. Bounded Top-Fanin `ΣΠΣ(k, d)` PIT (`PNP.KS01DeterministicSparsePITTheorem`):**
   - `ss12_bridge_ks01_sparse_vs_depth3` pairs Klivans–Spielman's hitting set for products
     of linear forms and its unconditional `Nat.choose n d` sparsity-necessity lower bound on
     general dense degree-`≤ d` polynomials with Saxena–Seshadhri's polynomial-size hitting
     set for bounded-fanin `ΣΠΣ(k, d)` circuits, including direct agreement on single product
     gates (`k = 1`).
3. **Finite-State Query-Table Recognition (`PNP.FiniteAutomata`):**
   - `ss12_bridge_finite_automata_grid_evaluation` encodes finite hitting-set query tables over
     an alphabet `𝔽` as regular languages recognized by explicit compiled DFAs
     (`wordDFA`, `compile_accepts`, `decideWord_iff`, `list_language_regular`), contrasting
     finite-state lookup of a fixed hitting-set table with the algebraic field-independent
     completeness guarantee.
4. **Alternating / `PSPACE` Evaluation vs. Deterministic Black-Box PIT (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - `ss12_bridge_cks_aptime_pspace` connects Chandra–Kozen–Stockmeyer's alternating
     logarithmic-space circuit value evaluation (`cvpATM_eval`, `cvp_space_bound`) and
     `Σ_k ⊆ APTIME ⊆ PSPACE` simulation (`sigma_in_dspace`) with polynomial-size black-box
     depth-3 PIT (`ss12_polytime_blackbox_depth3_pit`, `ss12_aff_polytime_blackbox_depth3_pit`).
5. **Complexity Barriers and Derandomization Duality (`PNP.GrandBarrierSynthesis`):**
   - `ss12_bridge_grand_barrier_synthesis` unites the four-barrier synthesis
     (`four_barrier_and_escape_route_synthesis`: relativization vs. white-box
     non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect
     diagonalization ceilings, and Williams' algorithmic circuit lower-bound framework) with
     Saxena–Seshadhri's unconditional field-independent black-box PIT and sharpness witnesses.
-/

namespace PNP.SS12BlackboxPIT

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.KS01IsolatingWeightCore
open PNP.CKSAlternatingTimeVsSpaceCore

/-! ## Section 1: Bridge 1 — White-Box vs. Black-Box Depth-3 PIT (`KS07DeterministicDepth3PITTheorem`) -/

/-- Translate a Kayal–Saxena affine linear form `PNP.KS07Depth3.LinForm` into an `AffLinForm`
in the Saxena–Seshadhri circuit model, preserving both linear coefficients and constant term. -/
def ks07LinFormToAff {F : Type} {n : ℕ} (ℓ : PNP.KS07Depth3.LinForm F n) : AffLinForm F n where
  const := ℓ.const
  coeffs := ℓ.coeffs

/-- `ks07LinFormToAff` preserves the denoted multivariate polynomial identically. -/
theorem ks07LinFormToAff_toPoly {F : Type} [Field F] {n : ℕ}
    (ℓ : PNP.KS07Depth3.LinForm F n) :
    (ks07LinFormToAff ℓ).toPoly = ℓ.toPoly := by
  unfold ks07LinFormToAff AffLinForm.toPoly PNP.KS07Depth3.LinForm.toPoly
  exact add_comm _ _

/-- Translate any Kayal–Saxena depth-3 circuit `C : PNP.KS07Depth3.Depth3Circuit F n k` satisfying
the syntactic degree bound `C.DegreeLE d` into an `AffSPSCircuit F n k d`. -/
def ks07ToAffSPSCircuit {F : Type} {n k d : ℕ}
    (C : PNP.KS07Depth3.Depth3Circuit F n k) (hd : C.DegreeLE d) :
    AffSPSCircuit F n k d where
  gates := fun i =>
    { scalar := (C i).coeff
      factors := (C i).forms.map ks07LinFormToAff
      length_le := by
        rw [List.length_map]
        exact hd i }

/-- `ks07ToAffSPSCircuit` preserves the computed multivariate polynomial identically. -/
theorem ks07ToAffSPSCircuit_evalPoly {F : Type} [Field F] {n k d : ℕ}
    (C : PNP.KS07Depth3.Depth3Circuit F n k) (hd : C.DegreeLE d) :
    (ks07ToAffSPSCircuit C hd).evalPoly = C.evalPoly := by
  unfold ks07ToAffSPSCircuit AffSPSCircuit.evalPoly AffProdGate.toPoly
    PNP.KS07Depth3.Depth3Circuit.evalPoly PNP.KS07Depth3.MulGate.toPoly
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  rw [List.map_map]
  congr 1
  refine List.map_congr_left (fun ℓ _ => ?_)
  exact ks07LinFormToAff_toPoly ℓ

/-- **Direct Black-Box PIT for Every Kayal–Saxena Depth-3 Circuit:**
For every field `F` with decidable equality, every `k ≥ 1`, every `Depth3Circuit F n k` of
syntactic degree at most `d` — with NO rank certificate, NO simplicity hypothesis, and NO
minimality hypothesis — the pure black-box tester `ss12AffBlackboxPIT` evaluating only the
circuit's direct black-box function `C.evalAt` on `ss12AffHittingSet n k S_y S_t` decides
`C.evalPoly = 0` whenever `d + 1 < S_y.card` and `d * n < S_t.card`, using at most
`|S_y|^k · |S_t|^k` black-box queries. -/
theorem ss12_blackbox_decides_ks07_circuit {F : Type} [Field F] [DecidableEq F]
    {n k d : ℕ} (hk : 1 ≤ k) (C : PNP.KS07Depth3.Depth3Circuit F n k) (hd : C.DegreeLE d)
    (S_y S_t : Finset F) (hSy : d + 1 < S_y.card) (hSt : d * n < S_t.card) :
    (ss12AffBlackboxPIT n k S_y S_t (fun a => C.evalAt a) = true ↔ C.evalPoly = 0) ∧
    (ss12AffHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k := by
  have hmain := ss12_aff_polytime_blackbox_depth3_pit hk (ks07ToAffSPSCircuit C hd) S_y S_t hSy hSt
  have heval_eq : (fun a => MvPolynomial.eval a (ks07ToAffSPSCircuit C hd).evalPoly) =
      (fun a => C.evalAt a) := by
    funext a
    rw [ks07ToAffSPSCircuit_evalPoly, PNP.KS07Depth3.Depth3Circuit.eval_evalPoly]
  rw [heval_eq, AffSPSCircuit.IsZero, ks07ToAffSPSCircuit_evalPoly] at hmain
  exact hmain

/-- **Bridge 1 (`KS07DeterministicDepth3PITTheorem` vs. Saxena–Seshadhri 2012):**
Directly contrasts white-box rank-certificate PIT with field-independent black-box PIT:
1. Every `PNP.KS07Depth3.Depth3Circuit F n k` (`k ≥ 1`, degree `≤ d`) is decided in pure
   black-box mode by `ss12AffBlackboxPIT` with query count `≤ |S_y|^k · |S_t|^k` (no rank
   certificate, no simplicity, no minimality).
2. Kayal–Saxena's white-box `ks07IsZero` requires a valid `RankCert`, and even on simple
   minimal `ΣΠΣ(3, d)` identities its grid cost carries the quasipolynomial exponent
   `3 * Nat.log 2 d + 5` (`ks07_pit_three_cost`).
3. For `k = 2`, Kayal–Saxena's white-box unique-factorization test `ks2IsZero` runs in
   `O(n d²)` white-box operations (`ks2_pit_sound_and_complete`, `ks2OpsCount_le`).
4. For every fixed `k ≥ 2`, `c ≥ 1`, `1 ≤ n ≤ d^c`, and `d ≥ 2^(c + 2)`, Saxena–Seshadhri's
   polynomial hitting-set bound strictly beats the quasipolynomial `d^{k^3 · ⌊log₂ d⌋}` bound. -/
theorem ss12_bridge_ks07_whitebox_vs_blackbox {F : Type} [Field F] [DecidableEq F] :
    (∀ {n k d : ℕ}, 1 ≤ k → ∀ (C : PNP.KS07Depth3.Depth3Circuit F n k), C.DegreeLE d →
      ∀ (S_y S_t : Finset F), d + 1 < S_y.card → d * n < S_t.card →
        (ss12AffBlackboxPIT n k S_y S_t (fun a => C.evalAt a) = true ↔ C.evalPoly = 0) ∧
        (ss12AffHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k) ∧
    (∀ {n d : ℕ} (C : PNP.KS07Depth3.Depth3Circuit F n 3) (S : Finset F),
      C.DegreeLE d → d < S.card → C.IsSimple → C.IsMinimal →
        ∃ cert : PNP.KS07Depth3.RankCert F n 3,
          PNP.KS07Depth3.Depth3Circuit.ks07IsZero C S cert = true ∧
          PNP.KS07Depth3.Depth3Circuit.ks07OpsCount C S cert ≤
            S.card ^ (3 * Nat.log 2 d + 5) *
              (3 * (d * (2 * (3 * Nat.log 2 d + 5) + 1) + 1))) ∧
    (∀ {n d : ℕ} (C : PNP.KS07Depth3.Depth3Circuit F n 2),
      (PNP.KS07Depth3.Depth3Circuit.ks2IsZero C = true ↔ C.evalPoly = 0) ∧
      PNP.KS07Depth3.Depth3Circuit.ks2OpsCount n d ≤ 4 * (n + 2) * (d + 1) ^ 2) ∧
    (∀ {n k d c : ℕ}, 2 ≤ k → 1 ≤ c → 1 ≤ n → n ≤ d ^ c → 2 ^ (c + 2) ≤ d →
      (d + 1) ^ k * (d * (n - 1) + 1) ^ k < (d + 1) ^ (k ^ 3 * Nat.log 2 d)) :=
  ⟨fun hk C hd S_y S_t hSy hSt => ss12_blackbox_decides_ks07_circuit hk C hd S_y S_t hSy hSt,
   fun C S hd hS hSim hM =>
     PNP.KS07Depth3.Depth3Circuit.ks07_pit_three_cost C S _ hd hS hSim hM,
   fun C => ⟨PNP.KS07Depth3.Depth3Circuit.ks2_pit_sound_and_complete C,
     PNP.KS07Depth3.Depth3Circuit.ks2OpsCount_le _ _⟩,
   fun hk hc hn1 hnc hd => ss12_beats_quasipoly_exponent hk hc hn1 hnc hd⟩

/-! ## Section 2: Bridge 2 — Sparse / `ΠΣ` vs. Bounded-Fanin Depth-3 PIT (`KS01DeterministicSparsePITTheorem`) -/

/-- Every homogeneous linear form `LinForm 𝔽 n` has total degree at most `1`, matching the
`IsTotalDegLe · 1` precondition of Klivans–Spielman's product-of-linear-forms hitting set. -/
theorem linForm_isTotalDegLe_one {𝔽 : Type*} [Field 𝔽] {n : ℕ} (ℓ : LinForm 𝔽 n) :
    IsTotalDegLe ℓ.toPoly 1 := by
  unfold IsTotalDegLe LinForm.toPoly
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro i _
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have hC : (MvPolynomial.C (ℓ.coeffs i) : MvPolynomial (Fin n) 𝔽).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hX : (MvPolynomial.X i : MvPolynomial (Fin n) 𝔽).totalDegree ≤ 1 := by
    rw [MvPolynomial.X]
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
  omega

/-- **Single-Gate Overlap (`k = 1`):**
For a single nonzero homogeneous product gate `g : ProdGate 𝔽 n d`, both Klivans–Spielman's
`ΠΣ` hitting set (`ks01ProdHittingSet n 1 (n + 1) d S`) and Saxena–Seshadhri's `k = 1` hitting
set (`ss12HomogHittingSet n 1 S_y S_t`, size `≤ |S_y| · |S_t|`) hit `g.toPoly`. -/
theorem ss12_ks01_single_gate_agreement {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {n d : ℕ} (g : ProdGate 𝔽 n d) (hg : g.toPoly ≠ 0)
    (S_ks01 S_y S_t : Finset 𝔽)
    (hks01 : PNP.KS01DeterministicSparsePITTheorem.ks01ProdUniDegBound n 1 (n + 1) d < S_ks01.card)
    (hSy : d < S_y.card) (hSt : d * (n - 1) < S_t.card) :
    (∃ a ∈ PNP.KS01DeterministicSparsePITTheorem.ks01ProdHittingSet n 1 (n + 1) d S_ks01,
      MvPolynomial.eval a g.toPoly ≠ 0) ∧
    (∃ a ∈ ss12HomogHittingSet n 1 S_y S_t, MvPolynomial.eval a g.toPoly ≠ 0) := by
  constructor
  · have hsc_ne : g.scalar ≠ 0 := by
      intro h0
      apply hg
      unfold ProdGate.toPoly
      rw [h0, map_zero, zero_mul]
    have hprod_ne : (∏ j : Fin d, (g.factors j).toPoly) ≠ 0 := by
      intro h0
      apply hg
      unfold ProdGate.toPoly
      rw [h0, mul_zero]
    obtain ⟨a, ha, hev⟩ :=
      PNP.KS01DeterministicSparsePITTheorem.ks01_product_of_linear_forms_hitting_set
        hprod_ne (fun j => linForm_isTotalDegLe_one (g.factors j)) hks01
    refine ⟨a, ha, ?_⟩
    unfold ProdGate.toPoly
    rw [map_mul, MvPolynomial.eval_C]
    exact mul_ne_zero hsc_ne hev
  · let C : SPSCircuit 𝔽 n 1 d := { gates := fun _ => g }
    have hC_eval : C.evalPoly = g.toPoly := by
      unfold C SPSCircuit.evalPoly
      rw [Fin.sum_univ_one]
    have hC_ne : ¬ C.IsZero := by
      rw [SPSCircuit.IsZero, hC_eval]
      exact hg
    obtain ⟨a, ha, hev⟩ := ss12_homog_hitting_set_complete C hC_ne S_y S_t hSy hSt
    rw [hC_eval] at hev
    exact ⟨a, ha, hev⟩

/-- **Bridge 2 (`KS01DeterministicSparsePITTheorem` vs. Saxena–Seshadhri 2012):**
Connects Klivans–Spielman's sparse / product-of-sparse black-box PIT and unconditional dense
lower bound with Saxena–Seshadhri's bounded-top-fanin depth-3 black-box PIT:
1. Single homogeneous product gates (`ΠΣ`) are hit by both `ks01ProdHittingSet` and
   `ss12HomogHittingSet` (`k = 1`).
2. Bounded-fanin `ΣΠΣ(k, d)` sums of `k` product gates are hit by `ss12HomogHittingSet` of
   polynomial size `≤ (n · d + 1)^(2k)` (when `|S_y| = d + 1`, `|S_t| = d · (n - 1) + 1`,
   `n ≥ 1`), even when expanded into exponentially many monomials.
3. Unconditionally, any candidate hitting set `H` of size `< Nat.choose n d` misses some
   nonzero degree-`≤ d` polynomial (`dense_totalDeg_vanishing_poly_exists`), proving that
   structural restriction (sparsity in KS01, or bounded top fan-in `k` in SS12) is necessary
   for polynomial-size black-box hitting sets. -/
theorem ss12_bridge_ks01_sparse_vs_depth3 {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] :
    (∀ {n d : ℕ} (g : ProdGate 𝔽 n d), g.toPoly ≠ 0 →
      ∀ (S_ks01 S_y S_t : Finset 𝔽),
        PNP.KS01DeterministicSparsePITTheorem.ks01ProdUniDegBound n 1 (n + 1) d < S_ks01.card →
        d < S_y.card → d * (n - 1) < S_t.card →
        (∃ a ∈ PNP.KS01DeterministicSparsePITTheorem.ks01ProdHittingSet n 1 (n + 1) d S_ks01,
          MvPolynomial.eval a g.toPoly ≠ 0) ∧
        (∃ a ∈ ss12HomogHittingSet n 1 S_y S_t, MvPolynomial.eval a g.toPoly ≠ 0)) ∧
    (∀ {n k d : ℕ} (C : SPSCircuit 𝔽 n k d) (S_y S_t : Finset 𝔽),
      1 ≤ n → S_y.card = d + 1 → S_t.card = d * (n - 1) + 1 →
      (ss12HomogBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true ↔
        C.IsZero) ∧
      (ss12HomogHittingSet n k S_y S_t).card ≤ (n * d + 1) ^ (2 * k)) ∧
    (∀ {n d : ℕ} (H : Finset (Fin n → 𝔽)), H.card < Nat.choose n d →
      ∃ P : MvPolynomial (Fin n) 𝔽,
        P ≠ 0 ∧ IsTotalDegLe P d ∧
        ∀ a ∈ H, MvPolynomial.eval a P = 0) := by
  refine ⟨fun g hg S_ks01 S_y S_t hks hSy hSt =>
      ss12_ks01_single_gate_agreement g hg S_ks01 S_y S_t hks hSy hSt,
    fun C S_y S_t hn hSy hSt => ?_,
    fun H hlt => PNP.KS01DeterministicSparsePITTheorem.dense_totalDeg_vanishing_poly_exists H hlt⟩
  have hpit := ss12_polytime_blackbox_depth3_pit C S_y S_t (by omega) (by omega)
  refine ⟨hpit.1, ?_⟩
  refine le_trans hpit.2 ?_
  rw [hSy, hSt]
  exact ss12_homog_hitting_set_poly_bound hn

/-! ## Section 3: Bridge 3 — Finite-State Query-Table Recognition (`FiniteAutomata`) -/

/-- Encode the explicit list of black-box hitting-set query vectors for `ss12HomogBlackboxPITList`
as a list of length-`n` words over the field alphabet `𝔽`. -/
def ss12HomogQueryWords {𝔽 : Type*} [Semiring 𝔽]
    (n k : ℕ) (L_y L_t : List 𝔽) : List (List 𝔽) :=
  (ss12FinTupleList L_y k).flatMap fun y =>
    (ss12FinTupleList L_t k).map fun t =>
      List.ofFn (ss12CurveEvalPoint n k y t)

/-- Membership characterization for `ss12HomogQueryWords`: a word `w : List 𝔽` appears in the
query table if and only if `w = List.ofFn (ss12CurveEvalPoint n k y t)` for some grid tuples
`y` in `L_y` and `t` in `L_t`. -/
theorem mem_ss12HomogQueryWords_iff {𝔽 : Type*} [Semiring 𝔽]
    {n k : ℕ} {L_y L_t : List 𝔽} {w : List 𝔽} :
    w ∈ ss12HomogQueryWords n k L_y L_t ↔
      ∃ y t : Fin k → 𝔽,
        (∀ j : Fin k, y j ∈ L_y) ∧ (∀ j : Fin k, t j ∈ L_t) ∧
          List.ofFn (ss12CurveEvalPoint n k y t) = w := by
  unfold ss12HomogQueryWords
  simp only [List.mem_flatMap, List.mem_map, mem_ss12FinTupleList_iff]
  constructor
  · rintro ⟨y, hy, t, ht, rfl⟩
    exact ⟨y, t, hy, ht, rfl⟩
  · rintro ⟨y, t, hy, ht, rfl⟩
    exact ⟨y, hy, t, ht, rfl⟩

/-- **Bridge 3 (`FiniteAutomata` Query-Table Regularity vs. Black-Box PIT Completeness):**
For any field `𝔽` with decidable equality and coordinate lists `L_y, L_t : List 𝔽`:
1. The finite hitting-set query table `ss12HomogQueryWords n k L_y L_t` is a regular language
   over `𝔽` (`list_language_regular`), with an executable compiled DFA decider
   `PNP.FiniteAutomata.decideWord` accepting a word `w` iff `w` is one of the curve query
   points (`decideWord_iff`).
2. Whenever `d < L_y.toFinset.card` and `d * (n - 1) < L_t.toFinset.card`, evaluating any
   homogeneous `ΣΠΣ(k, d)` circuit `C` over the exact points accepted by that DFA decides
   `C.IsZero` with zero error (`ss12HomogBlackboxPITList_eq_finset` +
   `ss12_polytime_blackbox_depth3_pit`). -/
theorem ss12_bridge_finite_automata_grid_evaluation {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽]
    (n k d : ℕ) (L_y L_t : List 𝔽)
    (hLy : d < L_y.toFinset.card) (hLt : d * (n - 1) < L_t.toFinset.card) :
    Language.IsRegular ({w | w ∈ ss12HomogQueryWords n k L_y L_t} : Language 𝔽) ∧
    (∀ w : List 𝔽,
      PNP.FiniteAutomata.decideWord (ss12HomogQueryWords n k L_y L_t) w = true ↔
        w ∈ ss12HomogQueryWords n k L_y L_t) ∧
    (∀ C : SPSCircuit 𝔽 n k d,
      ss12HomogBlackboxPITList n k L_y L_t (fun a => MvPolynomial.eval a C.evalPoly) = true ↔
        C.IsZero) := by
  refine ⟨PNP.FiniteAutomata.list_language_regular (ss12HomogQueryWords n k L_y L_t),
    fun w => PNP.FiniteAutomata.decideWord_iff (ss12HomogQueryWords n k L_y L_t) w,
    fun C => ?_⟩
  rw [ss12HomogBlackboxPITList_eq_finset]
  exact (ss12_polytime_blackbox_depth3_pit C L_y.toFinset L_t.toFinset hLy hLt).1

/-! ## Section 4: Bridge 4 — Alternating / `PSPACE` Evaluation vs. Black-Box PIT (`CKSAPTimeEqPSPACETheorem`) -/

/-- **Bridge 4 (`CKSAPTimeEqPSPACETheorem` vs. Saxena–Seshadhri 2012):**
Pairs Chandra–Kozen–Stockmeyer's alternating-time / `PSPACE` circuit and quantifier evaluation
theorems with Saxena–Seshadhri's deterministic polynomial-size black-box depth-3 PIT:
1. General Boolean circuit evaluation (`CVP`) is decided by an alternating Turing machine in
   logarithmic space (`cvpATM_eval`, `cvp_space_bound`).
2. Bounded-alternation `Σ_k` quantified predicates collapse into deterministic polynomial space
   via depth-first path replay (`sigma_in_dspace`).
3. In contrast to general circuit equivalence / quantified verification, bounded-top-fanin
   arithmetic depth-3 identity testing (`ΣΠΣ(k, d)`) over every field `𝔽` admits an explicit
   deterministic black-box hitting set of polynomial size `≤ (n · d + 1)^(2k)` (homogeneous)
   and `≤ (n · d + 2)^(2k)` (affine, `k ≥ 1`) with no alternation and no `log d` exponent. -/
theorem ss12_bridge_cks_aptime_pspace {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] :
    (∀ (gs : List PNP.CKSAPTimeEqPSPACETheorem.Gate),
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed gs →
      (∀ (g : ℕ), g < gs.length → ∀ t, g + 1 ≤ t → ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).eval t (g, b) =
          (PNP.CKSAPTimeEqPSPACETheorem.cval gs g == b)) ∧
      (∀ (g₀ : ℕ) (b₀ : Bool),
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM gs).SpaceBound
          (fun c => Nat.size c.1 + 1) (Nat.size g₀ + 1) (g₀, b₀))) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    (∀ {n k d : ℕ} (C : SPSCircuit 𝔽 n k d) (S_y S_t : Finset 𝔽),
      1 ≤ n → S_y.card = d + 1 → S_t.card = d * (n - 1) + 1 →
      (ss12HomogBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true ↔
        C.IsZero) ∧
      (ss12HomogHittingSet n k S_y S_t).card ≤ (n * d + 1) ^ (2 * k)) ∧
    (∀ {n k d : ℕ}, 1 ≤ n → 1 ≤ k → ∀ (C : AffSPSCircuit 𝔽 n k d) (S_y S_t : Finset 𝔽),
      S_y.card = d + 2 → S_t.card = d * n + 1 →
      (ss12AffBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true ↔
        C.IsZero) ∧
      (ss12AffHittingSet n k S_y S_t).card ≤ (n * d + 2) ^ (2 * k)) := by
  refine ⟨fun gs hwf =>
      ⟨PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval gs hwf,
       fun g₀ b₀ => PNP.CKSAPTimeEqPSPACETheorem.cvp_space_bound gs hwf g₀ b₀⟩,
    fun m V k ex => PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex,
    fun C S_y S_t hn hSy hSt => ?_,
    fun hn hk C S_y S_t hSy hSt => ?_⟩
  · have hpit := ss12_polytime_blackbox_depth3_pit C S_y S_t (by omega) (by omega)
    refine ⟨hpit.1, le_trans hpit.2 ?_⟩
    rw [hSy, hSt]
    exact ss12_homog_hitting_set_poly_bound hn
  · have hpit := ss12_aff_polytime_blackbox_depth3_pit hk C S_y S_t (by omega) (by omega)
    refine ⟨hpit.1, le_trans hpit.2 ?_⟩
    rw [hSy, hSt]
    exact ss12_aff_hitting_set_poly_bound hn

/-! ## Section 5: Bridge 5 — Complexity Barriers Synthesis (`GrandBarrierSynthesis`) -/

/-- **Bridge 5 (`GrandBarrierSynthesis` vs. Saxena–Seshadhri 2012):**
Unites the repository's four-barrier synthesis (`four_barrier_and_escape_route_synthesis`:
relativization vs. white-box non-extensionality, Razborov–Rudich natural proofs vs.
anti-largeness, indirect-diagonalization ceilings, and Williams' algorithmic lower-bound
framework) with Saxena–Seshadhri's unconditional field-independent black-box PIT and its
sharpness and characteristic-2 witnesses. -/
theorem ss12_bridge_grand_barrier_synthesis [Entailment.Consistent Peano] :
    -- (1) Razborov–Rudich Natural Proofs barrier (extracted from `four_barrier_and_escape_route_synthesis`):
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (2) Williams algorithmic lower-bound principle (`four_barrier_and_escape_route_synthesis`):
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    -- (3) Unconditional white-box non-extensionality (`four_barrier_and_escape_route_synthesis`):
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : SATCertificate.Word) (m T : Nat) (w : SATCertificate.Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : SATCertificate.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    -- (4) Saxena–Seshadhri (2012) unconditional field-independent `n → 2k` variable reduction:
    (∀ {𝔽 : Type} [Field 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d),
      ¬ C.IsZero → ss12CurveMap 𝔽 n k C.evalPoly ≠ 0) ∧
    -- (5) Characteristic-2 Frobenius perturbation witness (`2k = 6` variables for all `d = 2^m`):
    (∀ m : ℕ,
      ¬ (char2FrobeniusPerturbCircuit m).IsZero ∧
      ss12CurveMap (ZMod 2) 3 3 (char2FrobeniusPerturbCircuit m).evalPoly ≠ 0) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hbar.2.1.1, hbar.2.2.2.1, hbar.1.2,
    fun C hC => ss12_homog_curve_preserves_nonzero C hC,
    fun m => ⟨(ss12_char2_witness.{0} m).1, (ss12_char2_witness.{0} m).2.1⟩⟩

/-! ## Section 6: Master Unified Atlas Theorem -/

/-- **Master Unified Atlas Theorem (`blackbox_depth3_pit_ss12_atlas`):**
Unifies the entire Saxena–Seshadhri (2012) formalization (`doi:10.1137/10848232`) in a single
top-level theorem covering:
1. **Field-Independent Variable Reduction (`n → 2k`):** unconditional non-vanishing and exact
   individual degree bounds for homogeneous and affine `ΣΠΣ(k, d)` circuits over every field.
2. **Polynomial-Time Black-Box Depth-3 PIT & Quasipolynomial Domination:** complete hitting sets
   of size `≤ (n · d + 1)^(2k)` (homogeneous) and `≤ (n · d + 2)^(2k)` (affine, `k ≥ 1`),
   strictly dominating `d^{k^3 · ⌊log₂ d⌋}` for every fixed `k ≥ 2` and sufficiently large `d`.
3. **Sharpness, Characteristic-2, and Concrete `decide` Witnesses:** failure of 1-variable
   diagonalization (`x₀ - x₁`), exact curve-count sharpness (`x₀ x₂ - x₁²` vanishes on `1` curve
   and survives on `2` curves), grid-size sharpness (`∏_{a ∈ S} (x₀ - a)`), characteristic-2
   Frobenius perturbation family in `6` variables, and `decide`-verified black-box evaluations
   over `ZMod 7` and `ZMod 11`.
4. **Live Public `PNP` Bridges:** direct black-box decision of `PNP.KS07Depth3.Depth3Circuit`
   without rank certificates, Klivans–Spielman `KS01` single-gate agreement and dense lower
   bound contrast, `FiniteAutomata` query-table regularity, `CKS` `APTIME = PSPACE` contrast,
   and `GrandBarrierSynthesis` barrier integration. -/
theorem blackbox_depth3_pit_ss12_atlas [Entailment.Consistent Peano] :
    -- Pillar 1: Field-independent `n → 2k` variable reduction over arbitrary fields:
    (∀ {𝔽 : Type} [Field 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d), ¬ C.IsZero →
      ss12CurveMap 𝔽 n k C.evalPoly ≠ 0 ∧
      (∀ j : Fin k, (ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inl j) ≤ d) ∧
      (∀ j : Fin k, (ss12CurveMap 𝔽 n k C.evalPoly).degreeOf (Sum.inr j) ≤ d * (n - 1))) ∧
    -- Pillar 2: Polynomial-time black-box PIT and strict quasipolynomial domination:
    ((∀ {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] {n k d : ℕ} (C : SPSCircuit 𝔽 n k d)
        (S_y S_t : Finset 𝔽), d < S_y.card → d * (n - 1) < S_t.card →
        (ss12HomogBlackboxPIT n k S_y S_t (fun a => MvPolynomial.eval a C.evalPoly) = true ↔
          C.IsZero) ∧
        (ss12HomogHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k) ∧
      (∀ {n k d c : ℕ}, 2 ≤ k → 1 ≤ c → 1 ≤ n → n ≤ d ^ c → 2 ^ (c + 2) ≤ d →
        (d + 1) ^ k * (d * (n - 1) + 1) ^ k < (d + 1) ^ (k ^ 3 * Nat.log 2 d))) ∧
    -- Pillar 3: Sharpness, characteristic-2, and executable `decide` witnesses:
    ((∀ (𝔽 : Type) [Field 𝔽],
        ¬ (detCircuit2 𝔽).IsZero ∧
        ss12CurveMap 𝔽 3 1 (detCircuit2 𝔽).evalPoly = 0 ∧
        ss12CurveMap 𝔽 3 2 (detCircuit2 𝔽).evalPoly ≠ 0) ∧
      (∀ (𝔽 : Type) [Field 𝔽] (S : Finset 𝔽),
        ¬ (vanishingGridCircuit S).IsZero ∧
        ∀ x : Fin 1 → 𝔽, x 0 ∈ S → MvPolynomial.eval x (vanishingGridCircuit S).evalPoly = 0) ∧
      (∀ m : ℕ,
        ¬ (char2FrobeniusPerturbCircuit m).IsZero ∧
        ss12CurveMap (ZMod 2) 3 3 (char2FrobeniusPerturbCircuit m).evalPoly ≠ 0) ∧
      (ss12HomogBlackboxPITList 3 2 ([0, 1, 2] : List (ZMod 7)) ([0, 1, 2, 3, 4] : List (ZMod 7))
          (fun a => a 0 * a 2 - a 1 ^ 2) = false ∧
        ss12HomogBlackboxPITList 3 2 ([0, 1, 2] : List (ZMod 7)) ([0, 1, 2, 3, 4] : List (ZMod 7))
          (fun a => a 0 * a 2 - a 0 * a 2) = true ∧
        ss12HomogBlackboxPITList 3 2 ([0, 1, 2] : List (ZMod 11)) ([0, 1, 2, 3, 4] : List (ZMod 11))
          (fun a => a 0 * a 2 - a 1 ^ 2) = false)) ∧
    -- Pillar 4: Direct KS07 black-box bridge + KS01 + FiniteAutomata + CKS + GrandBarrierSynthesis:
    ((∀ {F : Type} [Field F] [DecidableEq F] {n k d : ℕ}, 1 ≤ k →
        ∀ (C : PNP.KS07Depth3.Depth3Circuit F n k), C.DegreeLE d →
        ∀ (S_y S_t : Finset F), d + 1 < S_y.card → d * n < S_t.card →
        (ss12AffBlackboxPIT n k S_y S_t (fun a => C.evalAt a) = true ↔ C.evalPoly = 0) ∧
        (ss12AffHittingSet n k S_y S_t).card ≤ S_y.card ^ k * S_t.card ^ k) ∧
      (∀ {F : Type} [Field F] {n d : ℕ} (H : Finset (Fin n → F)), H.card < Nat.choose n d →
        ∃ P : MvPolynomial (Fin n) F,
          P ≠ 0 ∧ IsTotalDegLe P d ∧
          ∀ a ∈ H, MvPolynomial.eval a P = 0) ∧
      (∀ {F : Type} [Field F] [DecidableEq F] (n k : ℕ) (L_y L_t : List F),
        Language.IsRegular ({w | w ∈ ss12HomogQueryWords n k L_y L_t} : Language F)) ∧
      (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  ⟨fun C hC => (ss12_field_independent_var_reduction).1 C hC,
   ⟨fun C S_y S_t hSy hSt => ss12_polytime_blackbox_depth3_pit C S_y S_t hSy hSt,
    fun hk hc hn1 hnc hd => ss12_beats_quasipoly_exponent hk hc hn1 hnc hd⟩,
   ⟨fun 𝔽 _ => ss12_single_curve_fails_k2 𝔽,
    fun _ _ S => ss12_grid_size_sharp S,
    fun m => ⟨(ss12_char2_witness.{0} m).1, (ss12_char2_witness.{0} m).2.1⟩,
    ⟨ss12_decide_witness_det_zmod7, ss12_decide_witness_zero_zmod7,
      ss12_decide_witness_det_zmod11⟩⟩,
   ⟨fun hk C hd S_y S_t hSy hSt => ss12_blackbox_decides_ks07_circuit hk C hd S_y S_t hSy hSt,
    fun H hlt => PNP.KS01DeterministicSparsePITTheorem.dense_totalDeg_vanishing_poly_exists H hlt,
    fun n k L_y L_t => PNP.FiniteAutomata.list_language_regular (ss12HomogQueryWords n k L_y L_t),
    fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1,
    ss12_bridge_grand_barrier_synthesis.2.1⟩⟩

end PNP.SS12BlackboxPIT
