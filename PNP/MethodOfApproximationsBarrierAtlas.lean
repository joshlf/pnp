/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovApproxBarrierVsMonotoneEscape
import PNP.NaturalProofsBarrier

/-!
# Atlas: The Limits of Razborov's Method of Approximations

This module assembles the formalization of Alexander A. Razborov, *On the method of
approximations* (*Proceedings of the Twenty-First Annual ACM Symposium on Theory of Computing*,
STOC 1989, pp. 167–176, `doi:10.1145/73007.73023`) into a single statement and connects it with
two other barriers already formalized in this library.

1. **Razborov's distance (`rho`):** `rho 𝓜 f` is the least number of legitimate error sets that
   cover `f ∆ A` for some legitimate set `A`. It is well defined for every model and function
   because of the quadratic covering barrier, and it satisfies
   - `rho 𝓜 f ≤ C.size` for every De Morgan circuit `C` computing `f` (`rho_le_size`), and
   - `rho 𝓜 f ≤ 208 * (n + 1) ^ 2` for every non-monotone model `𝓜` (`rho_le_quadratic`).

2. **A concrete non-exact model (`literalModel`):** The legitimate sets are the constants and the
   `2 * n` literals, `⊓` always returns `∅`, and `⊔` always returns the cube. It satisfies every
   hypothesis of the barrier and is far from exact (`literalModel_meetErr_univ`), so the
   barrier is not vacuous.

3. **Grand synthesis (`method_of_approximations_barrier_atlas`):** One conjunction recording
   - covering and distributional soundness of the method,
   - almost-submodularity of the distributional distance and the four-term averaging inequality,
   - the linear distributional barriers `(16 * n + 8) * ε` and `(8 * n + 4) * ε`
     (complement-closed models),
   - the quadratic covering barrier `208 * (n + 1) ^ 2`,
   - the resulting limits on what distributional certificates can prove,
   - the collapse of exact non-monotone models and the escape available to monotone models,
   - the superpolynomial monotone `CLIQUE` lower bound of Razborov and Alon–Boppana, and
   - the Razborov–Rudich natural-proofs barrier
     (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`).

## Scope

- The distributional barrier, the minimax step, the greedy cover, the sampling argument, and the
  approximate threshold circuit are all proved here or in the three companion modules; the only
  external analytic input is Sion's minimax theorem from Mathlib.
- Error sets are symmetric differences `(A ∩ B) ∆ (A ⊓ B)` and `(A ∪ B) ∆ (A ⊔ B)`, one per gate.
  Razborov's paper separates the one-sided errors `(A ∩ B) \ (A ⊓ B)` and `(A ⊓ B) \ (A ∩ B)`.
  Each symmetric-difference error set is the union of its two one-sided parts, so a cover by
  `t` symmetric-difference error sets yields a cover by at most `2 * t` one-sided error sets, and
  the quadratic upper bound transfers to the one-sided count with an extra factor `2`.
- The constants `16 * n + 8`, `8 * n + 4`, and `208 * (n + 1) ^ 2` come from the specific proofs
  formalized here and are not claimed to be optimal.
- Circuits are De Morgan circuits over `{∧, ∨}` with literal inputs; a circuit over
  `{∧, ∨, ¬}` can be converted to this form with at most a factor `2` blowup in size.
-/

open scoped symmDiff
open PNP.RazborovApproximationModelCore PNP.RazborovSymmetricAndArbitraryBarrier
open PNP.RazborovApproxBarrierVsMonotoneEscape

namespace PNP.MethodOfApproximationsBarrierAtlas

variable {n : ℕ}

/-! ## Razborov's distance -/

/-- Some number of error sets always suffices, by the quadratic covering barrier. -/
theorem exists_intCoverable (𝓜 : ApproxModel n) (f : Finset (Point n)) :
    ∃ t, IntCoverable 𝓜 f t :=
  ⟨_, razborov_1989_method_of_approx_quadratic_barrier 𝓜 f⟩

open Classical in
/-- Razborov's distance `ρ(f, 𝓜)`: the least number of legitimate error sets covering `f ∆ A`
for some legitimate set `A`. -/
noncomputable def rho (𝓜 : ApproxModel n) (f : Finset (Point n)) : ℕ :=
  Nat.find (exists_intCoverable 𝓜 f)

/-- `f` is within `rho 𝓜 f` error sets of the model. -/
theorem intCoverable_rho (𝓜 : ApproxModel n) (f : Finset (Point n)) :
    IntCoverable 𝓜 f (rho 𝓜 f) := by
  classical
  exact Nat.find_spec (exists_intCoverable 𝓜 f)

/-- `rho 𝓜 f` is at most any number of error sets that suffices. -/
theorem rho_le_of_intCoverable {𝓜 : ApproxModel n} {f : Finset (Point n)} {t : ℕ}
    (h : IntCoverable 𝓜 f t) : rho 𝓜 f ≤ t := by
  classical
  exact Nat.find_min' (exists_intCoverable 𝓜 f) h

/-- **Razborov's distance is a circuit lower bound:** `rho 𝓜 f ≤ C.size` for every De Morgan
circuit `C` computing `f`. -/
theorem rho_le_size (𝓜 : ApproxModel n) {f : Finset (Point n)} (C : Circuit n)
    (hC : C.eval = f) : rho 𝓜 f ≤ C.size :=
  rho_le_of_intCoverable (approx_method_lower_bound 𝓜 C hC)

/-- **Razborov's distance is at most quadratic:** `rho 𝓜 f ≤ 208 * (n + 1) ^ 2` for every
non-monotone approximation model and every Boolean function. -/
theorem rho_le_quadratic (𝓜 : ApproxModel n) (f : Finset (Point n)) :
    rho 𝓜 f ≤ 208 * (n + 1) ^ 2 :=
  rho_le_of_intCoverable (razborov_1989_method_of_approx_quadratic_barrier 𝓜 f)

/-- Legitimate sets have distance `0`. -/
theorem rho_eq_zero_of_mem {𝓜 : ApproxModel n} {f : Finset (Point n)} (hf : f ∈ 𝓜.sets) :
    rho 𝓜 f = 0 :=
  Nat.eq_zero_of_le_zero (rho_le_of_intCoverable (intCoverable_of_mem hf))

/-- The distributional distance is at most `rho 𝓜 f` times any error budget. -/
theorem approxDist_le_rho_mul (𝓜 : ApproxModel n) (f : Finset (Point n)) {w : Point n → ℝ}
    (hw : ∀ x, 0 ≤ w x) {ε : ℝ} (hε : ErrBound 𝓜 w ε) :
    approxDist 𝓜 w f ≤ rho 𝓜 f * ε :=
  (intCoverable_rho 𝓜 f).approxDist_le_mul hw hε

/-! ## A concrete non-exact model -/

/-- The legitimate sets of `literalModel`: the two constants and all `2 * n` literals. -/
def literalSets (n : ℕ) : Finset (Finset (Point n)) :=
  insert ∅ (insert Finset.univ ((Finset.univ : Finset (Fin n × Bool)).image (fun p => «lit» p.1 p.2)))

/-- A deliberately crude non-monotone model: `⊓` always returns `∅` and `⊔` always returns the
whole cube. -/
def literalModel (n : ℕ) : ApproxModel n where
  sets := literalSets n
  meet _ _ := ∅
  join _ _ := Finset.univ
  empty_mem := Finset.mem_insert_self _ _
  univ_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  lit_mem i b := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ (i, b))))
  meet_mem _ _ _ _ := Finset.mem_insert_self _ _
  join_mem _ _ _ _ := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- `literalModel` is far from exact: approximating `univ ∧ univ` errs everywhere. -/
theorem literalModel_meetErr_univ :
    meetErr (literalModel n) Finset.univ Finset.univ = Finset.univ := by
  simp [meetErr, literalModel]

/-- The barrier applies to `literalModel`: every function is within `208 * (n + 1) ^ 2` of its
error sets. -/
theorem literalModel_rho_le (f : Finset (Point n)) :
    rho (literalModel n) f ≤ 208 * (n + 1) ^ 2 :=
  rho_le_quadratic _ f

/-! ## Grand synthesis -/

/-- **The method of approximations, its soundness, and its limits.** -/
theorem method_of_approximations_barrier_atlas :
    -- (1) Covering soundness: Razborov's distance lower-bounds De Morgan circuit size.
    (∀ (n : ℕ) (𝓜 : ApproxModel n) (C : Circuit n) (f : Finset (Point n)),
      C.eval = f → IntCoverable 𝓜 f C.size ∧ rho 𝓜 f ≤ C.size) ∧
    -- (2) Distributional soundness.
    (∀ (n : ℕ) (𝓜 : ApproxModel n) (C : Circuit n) (f : Finset (Point n)) (w : Point n → ℝ)
      (ε : ℝ), C.eval = f → (∀ x, 0 ≤ w x) → ErrBound 𝓜 w ε →
        approxDist 𝓜 w f ≤ C.size * ε) ∧
    -- (3) Almost-submodularity of the distributional distance.
    (∀ (n : ℕ) (𝓜 : ApproxModel n) (w : Point n → ℝ) (ε : ℝ), (∀ x, 0 ≤ w x) →
      ErrBound 𝓜 w ε → AlmostSubmodular (approxDist 𝓜 w) ε) ∧
    -- (4) The four-term averaging inequality for almost-submodular measures.
    (∀ (n : ℕ) (ν : Finset (Point n) → ℝ) (ε : ℝ), AlmostSubmodular ν ε →
      ∀ f : Finset (Point n), Fintype.card (Finset (Point n)) * (ν f + ν fᶜ) ≤
        4 * ∑ h : Finset (Point n), ν h + 8 * ε * Fintype.card (Finset (Point n))) ∧
    -- (5) Linear distributional barriers (arbitrary and complement-closed models).
    (∀ (n : ℕ) (𝓜 : ApproxModel n) (w : Point n → ℝ) (ε : ℝ), (∀ x, 0 ≤ w x) →
      ErrBound 𝓜 w ε → ∀ f, approxDist 𝓜 w f ≤ (16 * n + 8) * ε) ∧
    (∀ (n : ℕ) (𝓜 : ApproxModel n), (∀ A ∈ 𝓜.sets, Aᶜ ∈ 𝓜.sets) →
      ∀ (w : Point n → ℝ) (ε : ℝ), (∀ x, 0 ≤ w x) → ErrBound 𝓜 w ε →
        ∀ f, approxDist 𝓜 w f ≤ (8 * n + 4) * ε) ∧
    -- (6) Quadratic covering barrier.
    (∀ (n : ℕ) (𝓜 : ApproxModel n) (f : Finset (Point n)),
      IntCoverable 𝓜 f (208 * (n + 1) ^ 2) ∧ rho 𝓜 f ≤ 208 * (n + 1) ^ 2) ∧
    -- (7) Distributional certificates are sound but certify fewer than `16 * n + 8` gates.
    (∀ (n : ℕ) (𝓜 : ApproxModel n) (f : Finset (Point n)) (s : ℕ), DistCertifies 𝓜 f s →
      (∀ C : Circuit n, C.eval = f → s < C.size) ∧ s < 16 * n + 8) ∧
    -- (8) Exact non-monotone models are complete; exact monotone models escape.
    (∀ (n : ℕ) (𝓜 : ApproxModel n), (∀ E, IsErrorSet 𝓜 E → E = ∅) → ∀ f, f ∈ 𝓜.sets) ∧
    (∀ (n : ℕ) (hn : 0 < n), (∀ A ∈ (upModel n).sets, ∀ B ∈ (upModel n).sets,
      (A ∩ B) ∆ (upModel n).meet A B = ∅ ∧ (A ∪ B) ∆ (upModel n).join A B = ∅) ∧
      ∀ A ∈ (upModel n).sets, 1 ≤ («lit» (⟨0, hn⟩ : Fin n) false ∆ A).card) ∧
    -- (9) Superpolynomial monotone lower bounds for `CLIQUE` versus colorings.
    (∀ A d : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ k : ℕ, k ≤ m ∧
      ∀ C : PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit (m * m),
        PNP.MonotoneKWAndRazborovBarrier.SeparatesCliqueColoring m k C → A * m ^ d < C.size) ∧
    -- (10) The Razborov–Rudich natural-proofs barrier.
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ 𝓜 C _ hC => ⟨approx_method_lower_bound 𝓜 C hC, rho_le_size 𝓜 C hC⟩
  · exact fun _ 𝓜 C _ _ _ hC hw hε => approx_method_distributional_lower_bound 𝓜 C hC hw hε
  · exact fun _ 𝓜 _ _ hw hε => approxDist_almostSubmodular 𝓜 hw hε
  · exact fun _ _ _ hν f => almostSubmodular_pointwise_le_avg hν f
  · exact fun _ 𝓜 _ _ hw hε f => razborov_1989_distributional_barrier 𝓜 hw hε f
  · exact fun _ 𝓜 hc _ _ hw hε f => razborov_1989_symmetric_distributional_barrier 𝓜 hc hw hε f
  · exact fun _ 𝓜 f =>
      ⟨razborov_1989_method_of_approx_quadratic_barrier 𝓜 f, rho_le_quadratic 𝓜 f⟩
  · exact fun _ _ _ _ h => ⟨h.lt_size, distCertifies_lt h⟩
  · exact fun _ 𝓜 hex f => exact_model_collapse 𝓜 hex f
  · exact fun _ hn => monotone_escape hn
  · exact PNP.MonotoneKWAndRazborovBarrier.razborov_alon_boppana_superpoly
  · exact fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P

end PNP.MethodOfApproximationsBarrierAtlas
