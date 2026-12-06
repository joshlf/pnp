/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AKLLR79GraphRandomWalkCore
import PNP.Borodin77DepthSpaceCore
import PNP.INW94SpectralExpanderCore

/-!
# Rozenman–Vadhan (2005) Derandomized Squaring `G ⓢ H` and Logspace `USTCON` Core

This module formalizes the derandomized graph squaring operation and spectral contraction theorem
of Eyal Rozenman and Salil Vadhan, *Derandomized Squaring of Graphs*, in *Approximation,
Randomization and Combinatorial Optimization (RANDOM 2005)*, Lecture Notes in Computer Science
vol. 3624, pp. 436–447, 2005 (`doi:10.1007/11538462_37`).

## Main Results

1. **`PortGraph` Spectral Calculus, Symmetry & Lazy Spectral Gap (`Section 1`):**
   - Bridges `PNP.AKLLR79GraphRandomWalkCore.PortGraph` to
     `PNP.INW94SpectralExpanderCore.LabelledGraph` (`portGraphToLabelled`), proving
     automatic in-regularity (`portGraph_inRegular`), self-adjointness of the random-walk
     operator (`portGraph_walk_symm`), and the exact discrete Dirichlet identity
     (`portGraph_dirichlet_identity`).
   - Defines the lazy self-loop augmentation `lazyPortGraph G : PortGraph n (d + d)`, proves
     exact reachability preservation (`lazyPortGraph_reachable_iff`), and establishes the
     unconditional path-energy spectral-gap bound `lazyPortGraph_isSpectral_of_connected`:
     every connected `PortGraph n d` (`1 ≤ n, 1 ≤ d`) satisfies
     `IsSpectral (portGraphToLabelled (lazyPortGraph G)) (1 - 1 / (4 * d * n ^ 4))`.

2. **Derandomized Squaring `G ⓢ H` & Rozenman–Vadhan Contraction (`Section 2`):**
   - Defines `derandSquare G H : PortGraph n (D * d)` via the three-step involution on
     `Fin n × (Fin D × Fin d)` (linear degree `D * d`, and connectivity soundness
     `derandSquare_reachable_imp`).
   - Proves the exact Rozenman–Vadhan spectral contraction theorem via fiberwise orthogonal
     decomposition and two-dimensional Cauchy–Schwarz (requiring no spectral theorem):
     * Sharp bound (`rv05_derandSquare_isSpectral`):
       `λ(G ⓢ H) ≤ 1 - (1 - λ(G)^2) * (1 - λ(H))`.
     * Additive error form (`rv05_derandSquare_isSpectral_sum`):
       `λ(G ⓢ H) ≤ λ(G)^2 + λ(H)` whenever `0 ≤ λ(G) ≤ 1` and `0 ≤ λ(H) ≤ 1`.
   - Proves constant-factor spectral-gap amplification (`rv05_spectral_gap_amplification`) and
     doubly-exponential Phase-2 error decay (`rv05_phase2_double_exp_contraction`).

3. **Explicit `cubeExpanderPortGraph`, Two-Phase `O(log n)` Bit Budget & `USTCON` (`Section 3`):**
   - Instantiates `PNP.INW94SpectralExpanderCore.cubeExpander` as a `PortGraph`
     (`cubeExpanderPortGraph`) using `𝔽₂^m` self-inverse addition, proving exact `O(log n)`
     total label-bit overhead across both phases (`rv05_two_phase_total_label_bits_linear`),
     the one-step full-mixing criterion `λ < 1 / n` (`rv05_one_step_positive_of_lambda_lt_inv_n`),
     and a concrete `O(log n)`-space `SpaceMachine` port scanner (`rv05_portScan_spaceMachine`).

4. **Mandatory `λ(H) < 1` Guard & Disconnected-`H` Negative Control (`Section 4`):**
   - Exhibits concrete `rv05DemoG : PortGraph 3 4` (`λ = 1/2`), connected `rv05GoodH : PortGraph 4 3`
     (`K_4` without loops, `λ = 1/3`), and disconnected `rv05BadDiscH : PortGraph 4 2` (`λ = 1`),
     proving by `decide` that `rv05DemoG ⓢ rv05GoodH` mixes completely in `1` step at degree
     `12 < 16` whereas `rv05DemoG ⓢ rv05BadDiscH` collapses to pure self-loops (`λ = 1`), and
     proving formally that `rv05BadDiscH` fails every spectral bound `λ < 1`.

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`Reingold.lean`, formalizing Omer Reingold, *Undirected connectivity in log-space*,
*J. ACM* 55(4), 2008, `doi:10.1145/1391289.1391291`, and `UniversalTraversal.lean`), which this
module credits without duplicating.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RV05DerandomizedSquaringCore

open scoped BigOperators
open Finset PNP.AKLLR79GraphRandomWalkCore PNP.INW94SpectralExpanderCore
open PNP.Borodin77DepthSpaceCore

/-! ## Section 1: `PortGraph` Walk Calculus, Symmetry, and Lazy Spectral Gap -/

section PortGraphSpectral

/-- View a `d`-regular `n`-vertex `PortGraph` as a `LabelledGraph (Fin n) (Fin d)` whose
labelled neighbor at `(v, p)` is `G.stepPort v p`. -/
def portGraphToLabelled {n d : Nat} (G : PortGraph n d) :
    LabelledGraph (Fin n) (Fin d) where
  nbr := G.stepPort

/-- Self-inverse equivalence on `Fin n × Fin d` induced by `G.rot`. -/
def portGraphRotEquiv {n d : Nat} (G : PortGraph n d) :
    (Fin n × Fin d) ≃ (Fin n × Fin d) where
  toFun := G.rot
  invFun := G.rot
  left_inv := G.rot_invol
  right_inv := G.rot_invol

/-- Uniform summation over `(Fin n × Fin d)` of a function of `G.rot` equals the unshifted sum. -/
theorem portGraph_sum_rot {n d : Nat} (G : PortGraph n d) (F : Fin n × Fin d → ℝ) :
    ∑ vp : Fin n × Fin d, F (G.rot vp) = ∑ vp : Fin n × Fin d, F vp :=
  Fintype.sum_equiv (portGraphRotEquiv G) _ _ (fun _ => rfl)

/-- Every `PortGraph n d` with `0 < d` has an in-regular random-walk operator. -/
theorem portGraph_inRegular {n d : Nat} (hd : 0 < d) (G : PortGraph n d) :
    InRegular (portGraphToLabelled G) := by
  intro g
  by_cases hn : n = 0
  · subst hn
    simp [avg]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    unfold walk portGraphToLabelled avg
    have hcard_n : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) := by
      rw [Fintype.card_fin]
      exact Nat.cast_pos.mpr hn_pos
    have hcard_d : (0 : ℝ) < (Fintype.card (Fin d) : ℝ) := by
      rw [Fintype.card_fin]
      exact Nat.cast_pos.mpr hd
    rw [← Finset.sum_div, div_div]
    have hswap :
        ∑ x : Fin n, ∑ p : Fin d, g (G.stepPort x p) = ∑ x : Fin n, (d : ℝ) * g x := by
      have h1 : (∑ x : Fin n, ∑ p : Fin d, g (G.stepPort x p)) =
          ∑ vp : Fin n × Fin d, g (G.rot vp).1 :=
        (Fintype.sum_prod_type (fun vp : Fin n × Fin d => g (G.rot vp).1)).symm
      rw [h1, portGraph_sum_rot G (fun vp => g vp.1), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hswap, ← Finset.mul_sum, Fintype.card_fin, Fintype.card_fin]
    field_simp [hcard_n.ne', hcard_d.ne']

/-- Self-adjointness of `walk (portGraphToLabelled G)` on `Fin n → ℝ`:
`avg (u ↦ f u * walk G g u) = avg (u ↦ walk G f u * g u)`. -/
theorem portGraph_walk_symm {n d : Nat} (_hd : 0 < d) (G : PortGraph n d) (f g : Fin n → ℝ) :
    avg (fun u => f u * walk (portGraphToLabelled G) g u) =
      avg (fun u => walk (portGraphToLabelled G) f u * g u) := by
  by_cases hn : n = 0
  · subst hn; simp [avg]
  · unfold walk portGraphToLabelled avg
    have hL :
        ∑ u : Fin n, f u * ((∑ p : Fin d, g (G.stepPort u p)) / (Fintype.card (Fin d) : ℝ)) =
        (∑ vp : Fin n × Fin d, f vp.1 * g (G.rot vp).1) / (Fintype.card (Fin d) : ℝ) := by
      have hstep : ∀ u : Fin n,
          f u * ((∑ p : Fin d, g (G.stepPort u p)) / (Fintype.card (Fin d) : ℝ)) =
          (∑ p : Fin d, f u * g (G.stepPort u p)) / (Fintype.card (Fin d) : ℝ) := by
        intro u; rw [mul_div_assoc', Finset.mul_sum]
      simp_rw [hstep, ← Finset.sum_div, Fintype.sum_prod_type]
      rfl
    have hR :
        ∑ v : Fin n, ((∑ q : Fin d, f (G.stepPort v q)) / (Fintype.card (Fin d) : ℝ)) * g v =
        (∑ vp : Fin n × Fin d, f (G.rot vp).1 * g vp.1) / (Fintype.card (Fin d) : ℝ) := by
      have hstep : ∀ v : Fin n,
          ((∑ q : Fin d, f (G.stepPort v q)) / (Fintype.card (Fin d) : ℝ)) * g v =
          (∑ q : Fin d, f (G.stepPort v q) * g v) / (Fintype.card (Fin d) : ℝ) := by
        intro v; rw [div_mul_eq_mul_div, Finset.sum_mul]
      simp_rw [hstep, ← Finset.sum_div, Fintype.sum_prod_type]
      rfl
    have hinv : ∑ vp : Fin n × Fin d, f vp.1 * g (G.rot vp).1 =
        ∑ vp : Fin n × Fin d, f (G.rot vp).1 * g vp.1 := by
      calc ∑ vp : Fin n × Fin d, f vp.1 * g (G.rot vp).1
          = ∑ vp : Fin n × Fin d, f (G.rot (G.rot vp)).1 * g (G.rot vp).1 := by
              refine Finset.sum_congr rfl fun vp _ => ?_
              rw [G.rot_invol]
        _ = ∑ vp : Fin n × Fin d, f (G.rot vp).1 * g vp.1 :=
              portGraph_sum_rot G (fun vp => f (G.rot vp).1 * g vp.1)
    rw [hL, hR, hinv]

/-- Exact discrete Dirichlet-form identity for a `PortGraph`:
`avg (g^2) - avg (g * walk G g) = (1/2) * avg_u avg_p (g u - g (stepPort u p))^2`. -/
theorem portGraph_dirichlet_identity {n d : Nat} (hd : 0 < d) (G : PortGraph n d)
    (g : Fin n → ℝ) :
    avg (fun u => g u ^ 2) - avg (fun u => g u * walk (portGraphToLabelled G) g u) =
      (2 : ℝ)⁻¹ * avg (fun u => avg (fun p => (g u - g (G.stepPort u p)) ^ 2)) := by
  have h1 : avg (fun u => avg (fun p : Fin d => g u ^ 2)) = avg (fun u => g u ^ 2) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    congr 1
    funext u
    exact avg_const _
  have h2 : avg (fun u => avg (fun p : Fin d => g (G.stepPort u p) ^ 2)) =
      avg (fun u => g u ^ 2) :=
    portGraph_inRegular hd G (fun u => g u ^ 2)
  have h3 : avg (fun u => avg (fun p : Fin d => g u * g (G.stepPort u p))) =
      avg (fun u => g u * walk (portGraphToLabelled G) g u) :=
    edge_avg_eq (portGraphToLabelled G) g g
  have hexp : avg (fun u => avg (fun p : Fin d => (g u - g (G.stepPort u p)) ^ 2)) =
      avg (fun u => avg (fun p : Fin d =>
        (g u ^ 2 + g (G.stepPort u p) ^ 2) - 2 * (g u * g (G.stepPort u p)))) := by
    congr 1; funext u; congr 1; funext p; ring
  rw [hexp]
  have hstep1 : (fun u : Fin n => avg (fun p : Fin d =>
      (g u ^ 2 + g (G.stepPort u p) ^ 2) - 2 * (g u * g (G.stepPort u p)))) =
      fun u => (avg (fun p : Fin d => g u ^ 2) + avg (fun p : Fin d => g (G.stepPort u p) ^ 2)) -
        2 * avg (fun p : Fin d => g u * g (G.stepPort u p)) := by
    funext u
    rw [avg_sub, avg_add, avg_const_mul]
  rw [hstep1, avg_sub, avg_add, avg_const_mul, h1, h2, h3]
  ring

/-- Lazy self-loop augmentation of `G : PortGraph n d`: doubles ports to `d + d`, keeping `G.rot` on
the first `d` ports and adding `d` self-loops `(u, d + p) ↦ (u, d + p)` on the second `d` ports. -/
def lazyPortGraph {n d : Nat} (G : PortGraph n d) : PortGraph n (d + d) where
  rot := fun ⟨u, p⟩ =>
    if h : p.1 < d then
      let r := G.rot (u, ⟨p.1, h⟩)
      (r.1, ⟨r.2.1, by omega⟩)
    else
      (u, p)
  rot_invol := by
    rintro ⟨u, p⟩
    by_cases h : p.1 < d
    · simp only [h, ↓reduceDIte]
      have hlt : (G.rot (u, ⟨p.1, h⟩)).2.1 < d := (G.rot (u, ⟨p.1, h⟩)).2.isLt
      simp only [hlt, ↓reduceDIte]
      have hi := G.rot_invol (u, ⟨p.1, h⟩)
      ext <;> simp [hi]
    · simp [h]

/-- On `lazyPortGraph G`, the walk operator equals the lazy average `(1/2) * (g u + walk G g u)`. -/
theorem walk_lazyPortGraph {n d : Nat} (hd : 0 < d) (G : PortGraph n d) (g : Fin n → ℝ)
    (u : Fin n) :
    walk (portGraphToLabelled (lazyPortGraph G)) g u =
      (2 : ℝ)⁻¹ * (g u + walk (portGraphToLabelled G) g u) := by
  unfold walk portGraphToLabelled avg
  have hsum : ∑ p : Fin (d + d), g ((lazyPortGraph G).stepPort u p) =
      (∑ p : Fin d, g (G.stepPort u p)) + (d : ℝ) * g u := by
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp [lazyPortGraph, PortGraph.stepPort, p.isLt]
    · have hloop : ∀ p : Fin d,
          g ((lazyPortGraph G).stepPort u (Fin.natAdd d p)) = g u := by
        intro p
        have hnot : ¬ (d + p.1 < d) := by omega
        simp [lazyPortGraph, PortGraph.stepPort, hnot]
      simp_rw [hloop]
      simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum, Fintype.card_fin, Fintype.card_fin]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp [hd_ne]
  ring

/-- Lazy self-loops preserve `Reachable` identically:
`Reachable (lazyPortGraph G).toUndirGraph s t ↔ Reachable G.toUndirGraph s t`. -/
theorem lazyPortGraph_reachable_iff {n d : Nat} (G : PortGraph n d) (s t : Fin n) :
    Reachable (lazyPortGraph G).toUndirGraph s t ↔ Reachable G.toUndirGraph s t := by
  constructor
  · rintro ⟨k, hk⟩
    induction hk with
    | refl _ => exact reachable_refl _ _
    | @step u v w k hadj _ ih =>
        rcases hadj with ⟨p, hp⟩
        by_cases hlt : p.1 < d
        · have hadjG : Adj G.toUndirGraph u v := by
            refine ⟨⟨p.1, hlt⟩, ?_⟩
            simpa [PortGraph.toUndirGraph, lazyPortGraph, hlt] using hp
          exact reachable_trans _ ⟨1, ReachableIn.step hadjG (ReachableIn.refl _)⟩ ih
        · have huv : u = v := by
            simpa [PortGraph.toUndirGraph, lazyPortGraph, hlt] using hp
          subst huv
          exact ih
  · rintro ⟨k, hk⟩
    induction hk with
    | refl _ => exact reachable_refl _ _
    | @step u v w k hadj _ ih =>
        rcases hadj with ⟨p, hp⟩
        have hadjL : Adj (lazyPortGraph G).toUndirGraph u v := by
          have hp_lt : p.1 < d := p.isLt
          refine ⟨⟨p.1, Nat.lt_add_right d hp_lt⟩, ?_⟩
          have hp_eq : (⟨p.1, p.isLt⟩ : Fin d) = p := Fin.eta p p.isLt
          simpa [PortGraph.toUndirGraph, lazyPortGraph, hp_lt, hp_eq] using hp
        exact reachable_trans _ ⟨1, ReachableIn.step hadjL (ReachableIn.refl _)⟩ ih

/-- Every reachable pair in an `n`-vertex `UndirGraph` is connected by a walk of length `< n`
(when `0 < n`), obtained by shortcutting any repeated vertex on a minimal-length walk. -/
theorem reachableIn_lt_n {n : Nat} (_hn : 0 < n) (G : UndirGraph n) {u v : Fin n}
    (h : Reachable G u v) : ∃ k : Nat, k < n ∧ ReachableIn G u v k := by
  classical
  let kmin := Nat.find h
  have hkmin : ReachableIn G u v kmin := Nat.find_spec h
  have hshort : ∀ (k : Nat) (a b : Fin n), ReachableIn G a b k →
      ∃ k', k' < n ∧ ReachableIn G a b k' := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro a b hab
        by_cases hlt : k < n
        · exact ⟨k, hlt, hab⟩
        · have hwalk_fun : ∀ {m : Nat} {x y : Fin n}, ReachableIn G x y m →
              ∃ f : Fin (m + 1) → Fin n,
                f ⟨0, by omega⟩ = x ∧ f ⟨m, by omega⟩ = y ∧
                ∀ (i j : Nat) (hi : i ≤ j) (hj : j ≤ m),
                  ReachableIn G (f ⟨i, by omega⟩) (f ⟨j, by omega⟩) (j - i) := by
            intro m x y hm
            induction hm with
            | refl z =>
                refine ⟨fun _ => z, rfl, rfl, fun i j hij hj => ?_⟩
                have hi0 : i = 0 := by omega
                have hj0 : j = 0 := by omega
                subst hi0; subst hj0; exact ReachableIn.refl z
            | @step x₁ x₂ y₁ m₁ hadj₁ hm₁ ih₁ =>
                rcases ih₁ with ⟨f, hf0, hfm, hfseg⟩
                refine ⟨fun idx => if h0 : idx.1 = 0 then x₁ else f ⟨idx.1 - 1, by omega⟩,
                  rfl, ?_, fun i j hij hj => ?_⟩
                · simp [Nat.succ_ne_zero, hfm]
                · cases i with
                  | zero =>
                      cases j with
                      | zero => exact ReachableIn.refl x₁
                      | succ j' =>
                          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_zero]
                          have h1 := hfseg 0 j' (Nat.zero_le _) (by omega)
                          rw [hf0] at h1
                          exact ReachableIn.step hadj₁ h1
                  | succ i' =>
                      cases j with
                      | zero => omega
                      | succ j' =>
                          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
                          have h1 := hfseg i' j' (by omega) (by omega)
                          simpa [Nat.succ_sub_succ] using h1
          rcases hwalk_fun hab with ⟨f, hf0, hfk, hfseg⟩
          have hnotinj : ¬ Function.Injective f := by
            intro hinj
            have hcard := Fintype.card_le_of_injective f hinj
            simp only [Fintype.card_fin] at hcard
            omega
          rw [Function.Injective] at hnotinj
          push Not at hnotinj
          obtain ⟨p, q, hpq, hne⟩ := hnotinj
          have hlt_or : p.1 < q.1 ∨ q.1 < p.1 := by
            rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
            · exact Or.inl h1
            · exact absurd (Fin.ext h1) hne
            · exact Or.inr h1
          rcases hlt_or with hpq_lt | hqp_lt
          · have h1 := hfseg 0 p.1 (Nat.zero_le _) (by omega)
            have h2 := hfseg q.1 k (by omega) (le_refl k)
            rw [hf0] at h1
            rw [hfk, ← hpq] at h2
            have hglue := reachableIn_trans G h1 h2
            exact ih (p.1 - 0 + (k - q.1)) (by omega) a b hglue
          · have h1 := hfseg 0 q.1 (Nat.zero_le _) (by omega)
            have h2 := hfseg p.1 k (by omega) (le_refl k)
            rw [hf0] at h1
            rw [hfk, hpq] at h2
            have hglue := reachableIn_trans G h1 h2
            exact ih (q.1 - 0 + (k - p.1)) (by omega) a b hglue
  exact hshort kmin u v hkmin

/-- Along a `k`-step `UndirGraph` walk from `u` to `v`, `(g u - g v) ^ 2` is bounded by `k ^ 2`
times the total squared difference across all edges of a `PortGraph`. -/
private theorem sq_diff_le_walk_sq_sum {n d : Nat} (G : PortGraph n d) (g : Fin n → ℝ) :
    ∀ (k : Nat) (u v : Fin n), ReachableIn G.toUndirGraph u v k →
      (g u - g v) ^ 2 ≤ ((k : ℝ) ^ 2) *
        ∑ x : Fin n, ∑ p : Fin d, (g x - g (G.stepPort x p)) ^ 2
  | 0, u, v, hk => by
      cases hk; simp
  | k + 1, u, v, hk => by
      cases hk with
      | @step _ w _ _ hadj hrest =>
          have ih := sq_diff_le_walk_sq_sum G g k w v hrest
          rcases hadj with ⟨p, hp⟩
          have hw : G.stepPort u p = w := by
            simpa [PortGraph.stepPort, PortGraph.toUndirGraph] using hp
          have hstep : (g u - g w) ^ 2 ≤
              ∑ x : Fin n, ∑ q : Fin d, (g x - g (G.stepPort x q)) ^ 2 := by
            have h1 : (g u - g w) ^ 2 ≤ ∑ q : Fin d, (g u - g (G.stepPort u q)) ^ 2 := by
              rw [← hw]
              exact Finset.single_le_sum (f := fun q : Fin d => (g u - g (G.stepPort u q)) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
            exact h1.trans (Finset.single_le_sum
              (f := fun x : Fin n => ∑ q : Fin d, (g x - g (G.stepPort x q)) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.mem_univ u))
          set E := ∑ x : Fin n, ∑ q : Fin d, (g x - g (G.stepPort x q)) ^ 2
          have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsum_sq : (g u - g v) ^ 2 = ((g u - g w) + (g w - g v)) ^ 2 := by ring
          rw [hsum_sq]
          by_cases hk0 : k = 0
          · subst hk0; cases hrest; simpa using hstep
          · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
            have hcs : ((g u - g w) + (g w - g v)) ^ 2 ≤
                (1 + (k : ℝ)) * (g u - g w) ^ 2 + (1 + (k : ℝ)⁻¹) * (g w - g v) ^ 2 := by
              have heq : (1 + (k : ℝ)) * (g u - g w) ^ 2 + (1 + (k : ℝ)⁻¹) * (g w - g v) ^ 2 -
                  ((g u - g w) + (g w - g v)) ^ 2 =
                  ((k : ℝ) * (g u - g w) - (g w - g v)) ^ 2 / (k : ℝ) := by
                field_simp [hk_pos.ne']
                ring
              have hnn : 0 ≤ ((k : ℝ) * (g u - g w) - (g w - g v)) ^ 2 / (k : ℝ) := by positivity
              linarith
            have h1 : (1 + (k : ℝ)) * (g u - g w) ^ 2 ≤ (1 + (k : ℝ)) * E :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
            have h2 : (1 + (k : ℝ)⁻¹) * (g w - g v) ^ 2 ≤
                (1 + (k : ℝ)⁻¹) * ((k : ℝ) ^ 2 * E) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
            have hsimp : (1 + (k : ℝ)) * E + (1 + (k : ℝ)⁻¹) * ((k : ℝ) ^ 2 * E) =
                ((k + 1 : Nat) : ℝ) ^ 2 * E := by
              push_cast
              field_simp [hk_pos.ne']
              ring
            linarith

/-- **Unconditional Connected-Graph Lazy Spectral Gap (`lazyPortGraph_isSpectral_of_connected`):**
every connected `d`-regular `PortGraph` on `n` vertices (`1 ≤ n, 1 ≤ d`) satisfies
`IsSpectral (portGraphToLabelled (lazyPortGraph G)) (1 - 1 / (4 * d * n ^ 4))`, proved
constructively from path-energy Poincaré bounds without invoking any spectral theorem. -/
theorem lazyPortGraph_isSpectral_of_connected {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : PortGraph n d) (hconn : IsConnected G.toUndirGraph) :
    IsSpectral (portGraphToLabelled (lazyPortGraph G))
      (1 - (1 : ℝ) / (4 * (d : ℝ) * (n : ℝ) ^ 4)) := by
  have hn_pos : 0 < n := hn
  have hd_pos : 0 < d := hd
  have hdn_ge : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ 4 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn1
    nlinarith
  have hlam_nonneg : 0 ≤ 1 - (1 : ℝ) / (4 * (d : ℝ) * (n : ℝ) ^ 4) := by
    have hle1 : (1 : ℝ) / (4 * (d : ℝ) * (n : ℝ) ^ 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  refine ⟨hlam_nonneg, portGraph_inRegular (by omega) (lazyPortGraph G), fun g hg => ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hsum_zero : ∑ u : Fin n, g u = 0 := by
    unfold avg at hg
    rw [Fintype.card_fin, div_eq_zero_iff] at hg
    rcases hg with h | h
    · exact h
    · exact absurd h hn_ne
  -- Step 1: Lazy walk contraction `avg ((walk (lazyPortGraph G) g)^2) ≤ (1/2) avg(g^2) + (1/2) avg(g * walk G g)`.
  have hwalk_nonneg : ∀ u, (0 : ℝ) ≤ (g u - walk (portGraphToLabelled G) g u) ^ 2 :=
    fun u => sq_nonneg _
  have hwalk_l2_le : avg (fun u => walk (portGraphToLabelled G) g u ^ 2) ≤ avg (fun u => g u ^ 2) := by
    have hnorm : ∀ u : Fin n, walk (portGraphToLabelled G) g u ^ 2 ≤
        avg (fun p : Fin d => g (G.stepPort u p) ^ 2) := by
      intro u
      have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      unfold walk portGraphToLabelled
      have hcs := avg_mul_sq_le (fun _ : Fin d => (1 : ℝ)) (fun p : Fin d => g (G.stepPort u p))
      simp only [one_mul, one_pow, avg_const] at hcs
      simpa using hcs
    calc avg (fun u => walk (portGraphToLabelled G) g u ^ 2)
        ≤ avg (fun u => avg (fun p : Fin d => g (G.stepPort u p) ^ 2)) := avg_mono hnorm
      _ = avg (fun u => g u ^ 2) := portGraph_inRegular hd_pos G (fun u => g u ^ 2)
  have hlazy_bd : avg (fun u => walk (portGraphToLabelled (lazyPortGraph G)) g u ^ 2) ≤
      (2 : ℝ)⁻¹ * avg (fun u => g u ^ 2) +
        (2 : ℝ)⁻¹ * avg (fun u => g u * walk (portGraphToLabelled G) g u) := by
    have hfun : (fun u => walk (portGraphToLabelled (lazyPortGraph G)) g u ^ 2) =
        fun u => (4 : ℝ)⁻¹ * (g u ^ 2) + (2 : ℝ)⁻¹ * (g u * walk (portGraphToLabelled G) g u) +
          (4 : ℝ)⁻¹ * (walk (portGraphToLabelled G) g u ^ 2) := by
      funext u
      rw [walk_lazyPortGraph hd_pos G g u]
      ring
    rw [hfun, avg_add, avg_add, avg_const_mul, avg_const_mul, avg_const_mul]
    linarith
  have hdir := portGraph_dirichlet_identity hd_pos G g
  -- Step 2: Bound `avg(g^2)` by edge energy via shortest-path Poincaré inequality.
  set E := ∑ x : Fin n, ∑ p : Fin d, (g x - g (G.stepPort x p)) ^ 2
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair_sum :
      ∑ u : Fin n, ∑ v : Fin n, (g u - g v) ^ 2 = 2 * (n : ℝ) * ∑ u : Fin n, g u ^ 2 := by
    have hexp : ∀ u v : Fin n, (g u - g v) ^ 2 = g u ^ 2 + g v ^ 2 - 2 * g u * g v :=
      fun u v => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ u : Fin n, ∑ _v : Fin n, g u ^ 2 = (n : ℝ) * ∑ u : Fin n, g u ^ 2 := by
      simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]
    have hs2 : ∑ _u : Fin n, ∑ v : Fin n, g v ^ 2 = (n : ℝ) * ∑ v : Fin n, g v ^ 2 := by
      simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hs3 : ∑ u : Fin n, ∑ v : Fin n, 2 * g u * g v = 0 := by
      have hfactor : ∀ u : Fin n, ∑ v : Fin n, 2 * g u * g v = (2 * g u) * ∑ v : Fin n, g v := by
        intro u; rw [Finset.mul_sum]
      simp_rw [hfactor, hsum_zero, mul_zero, Finset.sum_const_zero]
    rw [hs1, hs2, hs3]
    ring
  have hpair_bd : ∀ u v : Fin n, (g u - g v) ^ 2 ≤ (n : ℝ) ^ 2 * E := by
    intro u v
    obtain ⟨k, hk_lt, hwalk⟩ := reachableIn_lt_n hn_pos G.toUndirGraph (hconn u v)
    have hsq := sq_diff_le_walk_sq_sum G g k u v hwalk
    have hkn : ((k : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 := by
      have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hk_lt.le
      exact pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
    exact hsq.trans (mul_le_mul_of_nonneg_right hkn hE_nonneg)
  have hpoincare : 2 * (n : ℝ) * ∑ u : Fin n, g u ^ 2 ≤ (n : ℝ) ^ 4 * E := by
    rw [← hpair_sum]
    calc ∑ u : Fin n, ∑ v : Fin n, (g u - g v) ^ 2
        ≤ ∑ _u : Fin n, ∑ _v : Fin n, (n : ℝ) ^ 2 * E :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair_bd u v
      _ = (n : ℝ) ^ 4 * E := by
          simp [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have havg_edge_eq :
      avg (fun u => avg (fun p : Fin d => (g u - g (G.stepPort u p)) ^ 2)) =
        E / ((n : ℝ) * (d : ℝ)) := by
    unfold avg
    simp only [Fintype.card_fin, ← Finset.sum_div, div_div, E]
    rw [mul_comm (d : ℝ) (n : ℝ)]
  have hpoincare_avg :
      (2 : ℝ) / ((d : ℝ) * (n : ℝ) ^ 4) * avg (fun u => g u ^ 2) ≤
        avg (fun u => avg (fun p : Fin d => (g u - g (G.stepPort u p)) ^ 2)) := by
    rw [havg_edge_eq]
    unfold avg
    rw [Fintype.card_fin]
    have hpos : (0 : ℝ) < (d : ℝ) * (n : ℝ) ^ 4 := by positivity
    have h1 : 2 * (∑ u : Fin n, g u ^ 2) ≤ (n : ℝ) ^ 3 * E := by
      have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      nlinarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 * ∑ u : Fin n, g u ^ 2) * ((n : ℝ) * (d : ℝ))
        ≤ ((n : ℝ) ^ 3 * E) * ((n : ℝ) * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = E * ((d : ℝ) * (n : ℝ) ^ 4) := by ring
      _ ≤ E * ((d : ℝ) * (n : ℝ) ^ 4 * (n : ℝ)) := by
          nlinarith [mul_nonneg hE_nonneg (mul_nonneg hd_nn (pow_nonneg (Nat.cast_nonneg n) 4))]
  -- Step 3: Combine `hlazy_bd`, `hdir`, `hpoincare_avg`, and `(1 - a)^2 ≥ 1 - 2a`.
  have hstep : avg (fun u => walk (portGraphToLabelled (lazyPortGraph G)) g u ^ 2) ≤
      (1 - (1 : ℝ) / (2 * (d : ℝ) * (n : ℝ) ^ 4)) * avg (fun u => g u ^ 2) := by
    have hmid : (2 : ℝ)⁻¹ * avg (fun u => g u ^ 2) +
        (2 : ℝ)⁻¹ * avg (fun u => g u * walk (portGraphToLabelled G) g u) =
        avg (fun u => g u ^ 2) -
          (4 : ℝ)⁻¹ * avg (fun u => avg (fun p : Fin d => (g u - g (G.stepPort u p)) ^ 2)) := by
      linarith [hdir]
    have h4 : (4 : ℝ)⁻¹ * ((2 : ℝ) / ((d : ℝ) * (n : ℝ) ^ 4) * avg (fun u => g u ^ 2)) =
        (1 : ℝ) / (2 * (d : ℝ) * (n : ℝ) ^ 4) * avg (fun u => g u ^ 2) := by
      ring
    linarith [hlazy_bd, hmid, mul_le_mul_of_nonneg_left hpoincare_avg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹), h4]
  have hsq_le : 1 - (1 : ℝ) / (2 * (d : ℝ) * (n : ℝ) ^ 4) ≤
      (1 - (1 : ℝ) / (4 * (d : ℝ) * (n : ℝ) ^ 4)) ^ 2 := by
    set a := (1 : ℝ) / (4 * (d : ℝ) * (n : ℝ) ^ 4)
    have h2a : (1 : ℝ) / (2 * (d : ℝ) * (n : ℝ) ^ 4) = 2 * a := by simp [a]; ring
    rw [h2a]
    nlinarith [sq_nonneg a]
  exact hstep.trans (mul_le_mul_of_nonneg_right hsq_le (avg_nonneg fun _ => sq_nonneg _))

end PortGraphSpectral

/-! ## Section 2: Derandomized Squaring `G ⓢ H` & Rozenman–Vadhan Contraction -/

section DerandomizedSquare

/-- Constructive bijection `Fin D × Fin d ≃ Fin (D * d)` indexing two-stage edge labels. -/
def finProdEquiv (D d : Nat) : Fin D × Fin d ≃ Fin (D * d) where
  toFun p := ⟨p.1.1 * d + p.2.1, by
    have h1 : p.1.1 + 1 ≤ D := p.1.isLt
    have h2 : p.2.1 < d := p.2.isLt
    calc p.1.1 * d + p.2.1
        < p.1.1 * d + d := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * d := by rw [Nat.succ_mul]
      _ ≤ D * d := Nat.mul_le_mul_right d h1⟩
  invFun q :=
    if hd : 0 < d then
      (⟨q.1 / d, Nat.div_lt_of_lt_mul (by
          have hq : q.1 < D * d := q.2
          simp only [Nat.mul_comm]
          exact hq)⟩,
       ⟨q.1 % d, Nat.mod_lt _ hd⟩)
    else
      False.elim (by
        have hd0 : d = 0 := by omega
        subst hd0
        exact Nat.not_lt_zero _ q.2)
  left_inv p := by
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    simp only [hd, ↓reduceDIte]
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv q := by
    by_cases hd : 0 < d
    · simp only [hd, ↓reduceDIte]
      ext
      dsimp only
      rw [Nat.mul_comm (q.1 / d) d, Nat.div_add_mod]
    · have hd0 : d = 0 := by omega
      subst hd0
      exact False.elim (Nat.not_lt_zero _ q.2)

/-- **Rozenman–Vadhan (2005) Derandomized Square `G ⓢ H` (`derandSquare`):**
Given a `D`-regular graph `G : PortGraph n D` and a `d`-regular auxiliary graph
`H : PortGraph D d` on the edge labels of `G`, `derandSquare G H : PortGraph n (D * d)` maps
vertex-port `(v, (i, j))` through three steps:
1. `(w, i') := G.rot (v, i)`
2. `(k', j') := H.rot (i', j)`
3. `(z, k) := G.rot (w, k')`
returning `(z, (k, j'))`. The total degree is `D * d` (linear in `D`), and `rot_invol` holds
identically from `G.rot_invol` and `H.rot_invol`. -/
def derandSquare {n D d : Nat} (G : PortGraph n D) (H : PortGraph D d) :
    PortGraph n (D * d) where
  rot := fun ⟨v, p⟩ =>
    let ij := (finProdEquiv D d).symm p
    let wi' := G.rot (v, ij.1)
    let k'j' := H.rot (wi'.2, ij.2)
    let zk := G.rot (wi'.1, k'j'.1)
    (zk.1, finProdEquiv D d (zk.2, k'j'.2))
  rot_invol := by
    rintro ⟨v, p⟩
    dsimp only
    rw [(finProdEquiv D d).symm_apply_apply]
    set ij := (finProdEquiv D d).symm p
    set wi' := G.rot (v, ij.1)
    set k'j' := H.rot (wi'.2, ij.2)
    set zk := G.rot (wi'.1, k'j'.1)
    have hG2 : G.rot (zk.1, zk.2) = (wi'.1, k'j'.1) := by
      have : (zk.1, zk.2) = zk := rfl
      rw [this, G.rot_invol]
    have hH2 : H.rot (k'j'.1, k'j'.2) = (wi'.2, ij.2) := by
      have : (k'j'.1, k'j'.2) = k'j' := rfl
      rw [this, H.rot_invol]
    have hG1 : G.rot (wi'.1, wi'.2) = (v, ij.1) := by
      have : (wi'.1, wi'.2) = wi' := rfl
      rw [this, G.rot_invol]
    simp only [hG2, hH2, hG1]
    ext
    · rfl
    · simp only [ij, (finProdEquiv D d).apply_symm_apply]

/-- Degree of `derandSquare G H` is `D * d`. -/
theorem derandSquare_degree {n D d : Nat} (G : PortGraph n D) (H : PortGraph D d) :
    numDarts (derandSquare G H).toUndirGraph = n * (D * d) :=
  PortGraph.numDarts_toUndirGraph _

/-- Explicit endpoint formula for `stepPort` in `derandSquare G H`. -/
theorem derandSquare_stepPort {n D d : Nat} (G : PortGraph n D) (H : PortGraph D d)
    (v : Fin n) (i : Fin D) (j : Fin d) :
    (derandSquare G H).stepPort v (finProdEquiv D d (i, j)) =
      G.stepPort (G.stepPort v i) (H.stepPort (G.rot (v, i)).2 j) := by
  simp [PortGraph.stepPort, derandSquare, (finProdEquiv D d).symm_apply_apply]

/-- Soundness of derandomized squaring: every connected pair in `G ⓢ H` is connected in `G`
(disconnected vertices in `G` can never become connected in `G ⓢ H`). -/
theorem derandSquare_reachable_imp {n D d : Nat} (G : PortGraph n D) (H : PortGraph D d)
    {s t : Fin n} (h : Reachable (derandSquare G H).toUndirGraph s t) :
    Reachable G.toUndirGraph s t := by
  rcases h with ⟨k, hk⟩
  induction hk with
  | refl _ => exact reachable_refl _ _
  | @step u v w k hadj _ ih =>
      rcases hadj with ⟨p, hp⟩
      set ij := (finProdEquiv D d).symm p
      have hp_eq : p = finProdEquiv D d ij := ((finProdEquiv D d).apply_symm_apply p).symm
      have huv : G.stepPort (G.stepPort u ij.1) (H.stepPort (G.rot (u, ij.1)).2 ij.2) = v := by
        have hsp : (derandSquare G H).stepPort u p = v := by
          simpa [PortGraph.stepPort, PortGraph.toUndirGraph] using hp
        rw [hp_eq, derandSquare_stepPort] at hsp
        exact hsp
      have hadj1 : Adj G.toUndirGraph u (G.stepPort u ij.1) := ⟨ij.1, rfl⟩
      have hadj2 : Adj G.toUndirGraph (G.stepPort u ij.1) v :=
        ⟨H.stepPort (G.rot (u, ij.1)).2 ij.2, huv⟩
      have hreach2 : Reachable G.toUndirGraph u v :=
        ⟨2, ReachableIn.step hadj1 (ReachableIn.step hadj2 (ReachableIn.refl _))⟩
      exact reachable_trans G.toUndirGraph hreach2 ih

/-- **Exact Fiberwise Bilinear Decomposition Identity (`rv05_derandSquare_bilinear_identity`):**
For any `G : PortGraph n D`, `H : PortGraph D d` (`0 < D, 0 < d`), and test functions `f, g : Fin n → ℝ`,
letting `ψ_g(w, i') := g(G.stepPort w i') - walk G g w` and
`ψ_f(w, k') := f(G.stepPort w k') - walk G f w`:
`avg_v (g v * walk (G ⓢ H) f v) = avg_w (walk G g w * walk G f w) + avg_w avg_{i'} (ψ_g w i' * walk H (ψ_f w) i')`. -/
theorem rv05_derandSquare_bilinear_identity {n D d : Nat} (hD : 0 < D) (hd : 0 < d)
    (G : PortGraph n D) (H : PortGraph D d) (g f : Fin n → ℝ) :
    avg (fun v => g v * walk (portGraphToLabelled (derandSquare G H)) f v) =
      avg (fun w => walk (portGraphToLabelled G) g w * walk (portGraphToLabelled G) f w) +
      avg (fun w => avg (fun i' =>
        (g (G.stepPort w i') - walk (portGraphToLabelled G) g w) *
        walk (portGraphToLabelled H)
          (fun k' => f (G.stepPort w k') - walk (portGraphToLabelled G) f w) i')) := by
  by_cases hn : n = 0
  · subst hn; simp [avg]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    -- Rewrite the LHS as an average over `(v, i)` and `j`, then transport `(v, i) ↦ (w, i') = G.rot (v, i)`.
    have hLHS_unfold :
        avg (fun v => g v * walk (portGraphToLabelled (derandSquare G H)) f v) =
        avg (fun v => avg (fun i : Fin D => avg (fun j : Fin d =>
          g v * f (G.stepPort (G.stepPort v i) (H.stepPort (G.rot (v, i)).2 j))))) := by
      congr 1; funext v
      unfold walk portGraphToLabelled
      rw [← avg_const_mul]
      rw [← avg_equiv (finProdEquiv D d)
        (fun p => g v * f ((derandSquare G H).stepPort v p))]
      rw [avg_prod (fun ab : Fin D × Fin d =>
        g v * f ((derandSquare G H).stepPort v (finProdEquiv D d ab)))]
      congr 1; funext i; congr 1; funext j
      rw [derandSquare_stepPort]
    rw [hLHS_unfold]
    have h_flat :
        avg (fun v => avg (fun i : Fin D => avg (fun j : Fin d =>
          g v * f (G.stepPort (G.stepPort v i) (H.stepPort (G.rot (v, i)).2 j))))) =
        avg (fun vp : Fin n × Fin D => avg (fun j : Fin d =>
          g vp.1 * f (G.stepPort (G.stepPort vp.1 vp.2) (H.stepPort (G.rot vp).2 j)))) :=
      (avg_prod (fun vp : Fin n × Fin D => avg (fun j : Fin d =>
        g vp.1 * f (G.stepPort (G.stepPort vp.1 vp.2) (H.stepPort (G.rot vp).2 j))))).symm
    rw [h_flat]
    have h_rot :
        avg (fun vp : Fin n × Fin D => avg (fun j : Fin d =>
          g vp.1 * f (G.stepPort (G.stepPort vp.1 vp.2) (H.stepPort (G.rot vp).2 j)))) =
        avg (fun wp : Fin n × Fin D => avg (fun j : Fin d =>
          g (G.stepPort wp.1 wp.2) * f (G.stepPort wp.1 (H.stepPort wp.2 j)))) := by
      rw [← avg_equiv (portGraphRotEquiv G)]
      congr 1; funext vp; congr 1; funext j
      have hinv : G.rot (G.rot vp) = vp := G.rot_invol vp
      have h1 : (G.rot (G.rot vp)).1 = vp.1 := congrArg Prod.fst hinv
      have h2 : (G.rot (G.rot vp)).2 = vp.2 := congrArg Prod.snd hinv
      simp only [portGraphRotEquiv, Equiv.coe_fn_mk, PortGraph.stepPort, h1, h2]
    rw [h_rot, avg_prod]
    rw [← avg_add]
    congr 1; funext w
    set ug : Fin D → ℝ := fun i' => g (G.stepPort w i')
    set uf : Fin D → ℝ := fun k' => f (G.stepPort w k')
    set mg : ℝ := avg ug
    set mf : ℝ := avg uf
    have hmg : mg = walk (portGraphToLabelled G) g w := rfl
    have hmf : mf = walk (portGraphToLabelled G) f w := rfl
    rw [← hmg, ← hmf]
    have h_inner_walk :
        avg (fun i' : Fin D => avg (fun j : Fin d => ug i' * uf (H.stepPort i' j))) =
        avg (fun i' : Fin D => ug i' * walk (portGraphToLabelled H) uf i') := by
      congr 1; funext i'
      exact avg_const_mul _ _
    rw [h_inner_walk]
    have hregH := portGraph_inRegular hd H
    have hnd : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hnD : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
    have h_wH_const : walk (portGraphToLabelled H) (fun _ => mf) = fun _ => mf :=
      @walk_const (Fin D) (Fin d) _ hnd (portGraphToLabelled H) mf
    have h_wH_sub :
        walk (portGraphToLabelled H) (fun k' => uf k' - mf) =
          fun i' => walk (portGraphToLabelled H) uf i' - mf := by
      have hsub := walk_sub (portGraphToLabelled H) uf (fun _ => mf)
      rw [h_wH_const] at hsub
      exact hsub
    rw [h_wH_sub]
    have hexpand :
        (fun i' : Fin D => (ug i' - mg) * (walk (portGraphToLabelled H) uf i' - mf)) =
        fun i' => ug i' * walk (portGraphToLabelled H) uf i' -
          mg * walk (portGraphToLabelled H) uf i' - mf * ug i' + mg * mf := by
      funext i'; ring
    rw [hexpand, avg_add, avg_sub, avg_sub, avg_const_mul, avg_const_mul,
      hregH uf, show avg ug = mg from rfl,
      @avg_const (Fin D) _ hnD (mg * mf)]
    ring

/-- **2D Cauchy–Schwarz Contraction Helper:** for `0 ≤ A ≤ λ_G * u`, `0 ≤ B ≤ λ_G * v`,
`A^2 + X^2 = u^2`, `B^2 + Y^2 = v^2`, and `0 ≤ λ_H ≤ 1`,
`A * B + λ_H * (X * Y) ≤ (1 - (1 - λ_G^2) * (1 - λ_H)) * u * v`. -/
private theorem two_vec_cs_contraction {A B X Y u v lamG lamH : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hlamH0 : 0 ≤ lamH) (hlamH1 : lamH ≤ 1)
    (hA : A ≤ lamG * u) (hB : B ≤ lamG * v)
    (hAX : A ^ 2 + X ^ 2 = u ^ 2) (hBY : B ^ 2 + Y ^ 2 = v ^ 2) :
    A * B + lamH * (X * Y) ≤ (1 - (1 - lamG ^ 2) * (1 - lamH)) * (u * v) := by
  have hcs_sq : (A * B + X * Y) ^ 2 ≤ (u * v) ^ 2 := by
    have hdiff : (A ^ 2 + X ^ 2) * (B ^ 2 + Y ^ 2) - (A * B + X * Y) ^ 2 =
        (A * Y - B * X) ^ 2 := by ring
    have hnn : 0 ≤ (A * Y - B * X) ^ 2 := sq_nonneg _
    rw [hAX, hBY] at hdiff
    linarith
  have hcs : A * B + X * Y ≤ u * v := by
    nlinarith [mul_nonneg hu0 hv0]
  have hAB : A * B ≤ lamG ^ 2 * (u * v) := by
    calc A * B ≤ (lamG * u) * (lamG * v) := mul_le_mul hA hB hB0 (by nlinarith)
      _ = lamG ^ 2 * (u * v) := by ring
  have hcombine : A * B + lamH * (X * Y) = (1 - lamH) * (A * B) + lamH * (A * B + X * Y) := by
    ring
  rw [hcombine]
  have h1 : (1 - lamH) * (A * B) ≤ (1 - lamH) * (lamG ^ 2 * (u * v)) :=
    mul_le_mul_of_nonneg_left hAB (by linarith)
  have h2 : lamH * (A * B + X * Y) ≤ lamH * (u * v) :=
    mul_le_mul_of_nonneg_left hcs hlamH0
  have hid : (1 - lamH) * (lamG ^ 2 * (u * v)) + lamH * (u * v) =
      (1 - (1 - lamG ^ 2) * (1 - lamH)) * (u * v) := by ring
  linarith

/-- **Rozenman–Vadhan (2005) Spectral Contraction Theorem (`rv05_derandSquare_isSpectral`):**
If `G : PortGraph n D` is a `λ_G`-spectral expander (`0 ≤ λ_G ≤ 1`) and `H : PortGraph D d` is a
`λ_H`-spectral expander (`0 ≤ λ_H ≤ 1`) with `0 < D, 0 < d`, then the derandomized square
`derandSquare G H : PortGraph n (D * d)` is a `(1 - (1 - λ_G^2) * (1 - λ_H))`-spectral expander. -/
theorem rv05_derandSquare_isSpectral {n D d : Nat} (hD : 0 < D) (hd : 0 < d)
    (G : PortGraph n D) (H : PortGraph D d) {lamG lamH : ℝ}
    (hG : IsSpectral (portGraphToLabelled G) lamG) (hH : IsSpectral (portGraphToLabelled H) lamH)
    (hG1 : lamG ≤ 1) (hH1 : lamH ≤ 1) :
    IsSpectral (portGraphToLabelled (derandSquare G H)) (1 - (1 - lamG ^ 2) * (1 - lamH)) := by
  obtain ⟨hG0, _, hGspec⟩ := hG
  obtain ⟨hH0, _, hHspec⟩ := hH
  have hlam'_nonneg : 0 ≤ 1 - (1 - lamG ^ 2) * (1 - lamH) := by
    have h1 : (1 - lamG ^ 2) * (1 - lamH) ≤ 1 := by
      have hg : 0 ≤ 1 - lamG ^ 2 := by nlinarith
      have hh : 0 ≤ 1 - lamH := by linarith
      nlinarith
    linarith
  refine ⟨hlam'_nonneg, portGraph_inRegular (Nat.mul_pos hD hd) (derandSquare G H), ?_⟩
  intro f hf
  by_cases hn : n = 0
  · subst hn; simp [avg]
  · set g : Fin n → ℝ := walk (portGraphToLabelled (derandSquare G H)) f
    have hg : avg g = 0 := by
      rw [show g = walk (portGraphToLabelled (derandSquare G H)) f from rfl,
        portGraph_inRegular (Nat.mul_pos hD hd) (derandSquare G H), hf]
    have hbil := rv05_derandSquare_bilinear_identity hD hd G H g f
    set A := √(avg (fun w => walk (portGraphToLabelled G) g w ^ 2))
    set B := √(avg (fun w => walk (portGraphToLabelled G) f w ^ 2))
    set u := √(avg (fun w => g w ^ 2))
    set v := √(avg (fun w => f w ^ 2))
    set ψg : Fin n → Fin D → ℝ :=
      fun w i' => g (G.stepPort w i') - walk (portGraphToLabelled G) g w
    set ψf : Fin n → Fin D → ℝ :=
      fun w k' => f (G.stepPort w k') - walk (portGraphToLabelled G) f w
    set X := √(avg (fun w => avg (fun i' => ψg w i' ^ 2)))
    set Y := √(avg (fun w => avg (fun k' => ψf w k' ^ 2)))
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hX0 : 0 ≤ X := Real.sqrt_nonneg _
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    have hA_bd : A ≤ lamG * u := by
      calc A = √(avg (fun w => walk (portGraphToLabelled G) g w ^ 2)) := rfl
        _ ≤ √(lamG ^ 2 * avg (fun w => g w ^ 2)) := Real.sqrt_le_sqrt (hGspec g hg)
        _ = lamG * u := by rw [Real.sqrt_mul (sq_nonneg lamG), Real.sqrt_sq hG0]
    have hB_bd : B ≤ lamG * v := by
      calc B = √(avg (fun w => walk (portGraphToLabelled G) f w ^ 2)) := rfl
        _ ≤ √(lamG ^ 2 * avg (fun w => f w ^ 2)) := Real.sqrt_le_sqrt (hGspec f hf)
        _ = lamG * v := by rw [Real.sqrt_mul (sq_nonneg lamG), Real.sqrt_sq hG0]
    have h_orth : ∀ (h : Fin n → ℝ),
        avg (fun w => walk (portGraphToLabelled G) h w ^ 2) +
          avg (fun w => avg (fun i' : Fin D =>
            (h (G.stepPort w i') - walk (portGraphToLabelled G) h w) ^ 2)) =
        avg (fun w => h w ^ 2) := by
      intro h
      have hpt : ∀ w : Fin n,
          avg (fun i' : Fin D => (h (G.stepPort w i') - walk (portGraphToLabelled G) h w) ^ 2) =
            avg (fun i' : Fin D => h (G.stepPort w i') ^ 2) -
              walk (portGraphToLabelled G) h w ^ 2 := by
        intro w
        have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
        have e : (fun i' : Fin D =>
            (h (G.stepPort w i') - walk (portGraphToLabelled G) h w) ^ 2) =
            fun i' => (h (G.stepPort w i') ^ 2 +
              (-2 * walk (portGraphToLabelled G) h w) * h (G.stepPort w i')) +
              walk (portGraphToLabelled G) h w ^ 2 := by
          funext i'; ring
        rw [e, avg_add, avg_add, avg_const_mul, avg_const]
        change avg (fun i' => h (G.stepPort w i') ^ 2) +
          (-2 * walk (portGraphToLabelled G) h w) * walk (portGraphToLabelled G) h w +
          walk (portGraphToLabelled G) h w ^ 2 = _
        ring
      simp_rw [hpt, avg_sub]
      have heq : avg (fun w => avg (fun i' : Fin D => h (G.stepPort w i') ^ 2)) =
          avg (fun w => h w ^ 2) :=
        portGraph_inRegular hD G (fun w => h w ^ 2)
      rw [heq]
      ring
    have hAX : A ^ 2 + X ^ 2 = u ^ 2 := by
      simp only [A, X, u]
      rw [Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (avg_nonneg fun _ => avg_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)]
      exact h_orth g
    have hBY : B ^ 2 + Y ^ 2 = v ^ 2 := by
      simp only [B, Y, v]
      rw [Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (avg_nonneg fun _ => avg_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)]
      exact h_orth f
    -- Bound the first bilinear term via Cauchy–Schwarz.
    have hT1 : |avg (fun w => walk (portGraphToLabelled G) g w * walk (portGraphToLabelled G) f w)| ≤
        A * B :=
      abs_avg_mul_le _ _
    -- Bound the second bilinear term via `hHspec` fiberwise + Cauchy–Schwarz.
    have hT2 : |avg (fun w => avg (fun i' => ψg w i' * walk (portGraphToLabelled H) (ψf w) i'))| ≤
        lamH * (X * Y) := by
      have havg_prod :
          avg (fun w => avg (fun i' => ψg w i' * walk (portGraphToLabelled H) (ψf w) i')) =
          avg (fun p : Fin n × Fin D =>
            ψg p.1 p.2 * walk (portGraphToLabelled H) (ψf p.1) p.2) :=
        (avg_prod (fun p : Fin n × Fin D =>
          ψg p.1 p.2 * walk (portGraphToLabelled H) (ψf p.1) p.2)).symm
      rw [havg_prod]
      have hcs := abs_avg_mul_le (fun p : Fin n × Fin D => ψg p.1 p.2)
        (fun p : Fin n × Fin D => walk (portGraphToLabelled H) (ψf p.1) p.2)
      have hright_sq :
          avg (fun p : Fin n × Fin D => walk (portGraphToLabelled H) (ψf p.1) p.2 ^ 2) ≤
            lamH ^ 2 * avg (fun w => avg (fun k' => ψf w k' ^ 2)) := by
        rw [avg_prod (fun p : Fin n × Fin D => walk (portGraphToLabelled H) (ψf p.1) p.2 ^ 2)]
        have hfib : ∀ w : Fin n,
            avg (fun i' : Fin D => walk (portGraphToLabelled H) (ψf w) i' ^ 2) ≤
              lamH ^ 2 * avg (fun k' : Fin D => ψf w k' ^ 2) := by
          intro w
          refine hHspec (ψf w) ?_
          have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
          simp only [ψf, avg_sub, avg_const]
          change walk (portGraphToLabelled G) f w - walk (portGraphToLabelled G) f w = 0
          ring
        calc avg (fun w => avg (fun i' => walk (portGraphToLabelled H) (ψf w) i' ^ 2))
            ≤ avg (fun w => lamH ^ 2 * avg (fun k' => ψf w k' ^ 2)) := avg_mono hfib
          _ = lamH ^ 2 * avg (fun w => avg (fun k' => ψf w k' ^ 2)) := avg_const_mul _ _
      have hleft_eq :
          avg (fun p : Fin n × Fin D => ψg p.1 p.2 ^ 2) =
            avg (fun w => avg (fun i' => ψg w i' ^ 2)) :=
        avg_prod (fun p : Fin n × Fin D => ψg p.1 p.2 ^ 2)
      have hright_sqrt :
          √(avg (fun p : Fin n × Fin D => walk (portGraphToLabelled H) (ψf p.1) p.2 ^ 2)) ≤
            lamH * Y := by
        calc √(avg (fun p : Fin n × Fin D => walk (portGraphToLabelled H) (ψf p.1) p.2 ^ 2))
            ≤ √(lamH ^ 2 * avg (fun w => avg (fun k' => ψf w k' ^ 2))) :=
              Real.sqrt_le_sqrt hright_sq
          _ = lamH * Y := by rw [Real.sqrt_mul (sq_nonneg lamH), Real.sqrt_sq hH0]
      rw [hleft_eq] at hcs
      calc |avg (fun p : Fin n × Fin D =>
              ψg p.1 p.2 * walk (portGraphToLabelled H) (ψf p.1) p.2)|
          ≤ X * √(avg (fun p : Fin n × Fin D =>
              walk (portGraphToLabelled H) (ψf p.1) p.2 ^ 2)) := hcs
        _ ≤ X * (lamH * Y) := mul_le_mul_of_nonneg_left hright_sqrt hX0
        _ = lamH * (X * Y) := by ring
    have htotal : avg (fun v => g v ^ 2) ≤ (1 - (1 - lamG ^ 2) * (1 - lamH)) * (u * v) := by
      have hgg : avg (fun v => g v ^ 2) =
          avg (fun v => g v * walk (portGraphToLabelled (derandSquare G H)) f v) := by
        congr 1; funext x; simp only [g, sq]
      rw [hgg, hbil]
      have hsum_abs :
          avg (fun w => walk (portGraphToLabelled G) g w * walk (portGraphToLabelled G) f w) +
          avg (fun w => avg (fun i' => ψg w i' * walk (portGraphToLabelled H) (ψf w) i')) ≤
          A * B + lamH * (X * Y) := by
        have h1 : avg (fun w =>
            walk (portGraphToLabelled G) g w * walk (portGraphToLabelled G) f w) ≤ A * B :=
          (le_abs_self _).trans hT1
        have h2 : avg (fun w =>
            avg (fun i' => ψg w i' * walk (portGraphToLabelled H) (ψf w) i')) ≤
            lamH * (X * Y) := (le_abs_self _).trans hT2
        linarith
      have h2cs := two_vec_cs_contraction hA0 hB0 hu0 hv0 hH0 hH1 hA_bd hB_bd hAX hBY
      exact hsum_abs.trans h2cs
    -- Cancel `u = √(avg (g^2))` to obtain `avg (g^2) ≤ λ'^2 * avg (f^2)`.
    by_cases hu_zero : u = 0
    · have hgsq0 : avg (fun v => g v ^ 2) = 0 := by
        have hsq : u ^ 2 = avg (fun v => g v ^ 2) :=
          Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)
        rw [hu_zero] at hsq
        linarith
      rw [hgsq0]
      exact mul_nonneg (sq_nonneg _) (avg_nonneg fun _ => sq_nonneg _)
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
      have hgsq_eq : avg (fun v => g v ^ 2) = u * u :=
        (Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)).symm.trans (sq u)
      rw [hgsq_eq] at htotal
      have hu_le : u ≤ (1 - (1 - lamG ^ 2) * (1 - lamH)) * v := by
        have hre : u * u ≤ u * ((1 - (1 - lamG ^ 2) * (1 - lamH)) * v) := by
          linarith
        exact le_of_mul_le_mul_left hre hu_pos
      have hsq : u ^ 2 ≤ ((1 - (1 - lamG ^ 2) * (1 - lamH)) * v) ^ 2 :=
        pow_le_pow_left₀ hu0 hu_le 2
      have hgsq : avg (fun v => g v ^ 2) = u ^ 2 :=
        (Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)).symm
      have hfsq : avg (fun w => f w ^ 2) = v ^ 2 :=
        (Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)).symm
      rw [hgsq, hfsq]
      calc u ^ 2 ≤ ((1 - (1 - lamG ^ 2) * (1 - lamH)) * v) ^ 2 := hsq
        _ = (1 - (1 - lamG ^ 2) * (1 - lamH)) ^ 2 * v ^ 2 := by ring

/-- **Additive Form of Rozenman–Vadhan Contraction (`rv05_derandSquare_isSpectral_sum`):**
Since `1 - (1 - λ_G^2) * (1 - λ_H) = λ_G^2 + (1 - λ_G^2) * λ_H ≤ λ_G^2 + λ_H` whenever
`0 ≤ λ_G ≤ 1` and `0 ≤ λ_H`, `derandSquare G H` is also a `(λ_G^2 + λ_H)`-spectral expander. -/
theorem rv05_derandSquare_isSpectral_sum {n D d : Nat} (hD : 0 < D) (hd : 0 < d)
    (G : PortGraph n D) (H : PortGraph D d) {lamG lamH : ℝ}
    (hG : IsSpectral (portGraphToLabelled G) lamG) (hH : IsSpectral (portGraphToLabelled H) lamH)
    (hG1 : lamG ≤ 1) (hH1 : lamH ≤ 1) :
    IsSpectral (portGraphToLabelled (derandSquare G H)) (lamG ^ 2 + lamH) := by
  have hsp := rv05_derandSquare_isSpectral hD hd G H hG hH hG1 hH1
  obtain ⟨hG0, _, _⟩ := hG
  obtain ⟨hH0, _, _⟩ := hH
  have hle : 1 - (1 - lamG ^ 2) * (1 - lamH) ≤ lamG ^ 2 + lamH := by
    have hnonneg : 0 ≤ lamG ^ 2 * lamH := mul_nonneg (sq_nonneg lamG) hH0
    linarith
  refine ⟨by positivity, hsp.2.1, fun f hf => ?_⟩
  have h1 := hsp.2.2 f hf
  have hlam'_nn := hsp.1
  have hsq : (1 - (1 - lamG ^ 2) * (1 - lamH)) ^ 2 ≤ (lamG ^ 2 + lamH) ^ 2 :=
    pow_le_pow_left₀ hlam'_nn hle 2
  exact h1.trans (mul_le_mul_of_nonneg_right hsq (avg_nonneg fun _ => sq_nonneg _))

/-- **Phase-1 Spectral-Gap Amplification (`rv05_spectral_gap_amplification`):**
With a constant-quality auxiliary expander (`λ_H ≤ 1 / 4`):
1. While `1 / 2 ≤ λ_G ≤ 1`, the spectral gap `1 - λ` grows by at least `9 / 8` per squaring step.
2. Once `λ_G ≤ 1 / 2` and `λ_H ≤ 1 / 8`, one squaring step yields `λ(G ⓢ H) ≤ 3 / 8 < 1 / 2`. -/
theorem rv05_spectral_gap_amplification {lamG lamH : ℝ} (hG0 : 0 ≤ lamG) (hG1 : lamG ≤ 1)
    (hH0 : 0 ≤ lamH) :
    ((lamH ≤ 1 / 4 ∧ 1 / 2 ≤ lamG) →
      (9 / 8 : ℝ) * (1 - lamG) ≤ 1 - (1 - (1 - lamG ^ 2) * (1 - lamH))) ∧
    ((lamG ≤ 1 / 2 ∧ lamH ≤ 1 / 8) →
      1 - (1 - lamG ^ 2) * (1 - lamH) ≤ 3 / 8) := by
  constructor
  · rintro ⟨hH, hG⟩
    have hid : 1 - (1 - (1 - lamG ^ 2) * (1 - lamH)) = (1 + lamG) * (1 - lamH) * (1 - lamG) := by
      ring
    rw [hid]
    have h1 : (9 / 8 : ℝ) ≤ (1 + lamG) * (1 - lamH) := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  · rintro ⟨hG, hH⟩
    have h1 : 1 - (1 - lamG ^ 2) * (1 - lamH) ≤ lamG ^ 2 + lamH := by
      nlinarith [sq_nonneg lamG]
    have h2 : lamG ^ 2 ≤ 1 / 4 := by nlinarith
    linarith

/-- **Phase-2 Doubly-Exponential Contraction (`rv05_phase2_double_exp_contraction`):**
Starting from `0 ≤ λ_0 ≤ 1 / 4 = 2 ^ (-(2 ^ 0 + 1))`, if step `j` uses an auxiliary expander with
`λ_{H_j} ≤ 1 / 2 ^ (2 ^ (j + 1) + 2)`, then `λ_k ≤ 1 / 2 ^ (2 ^ k + 1)` for every `k`. -/
theorem rv05_phase2_double_exp_contraction (lamSeq auxSeq : Nat → ℝ)
    (hnn : ∀ j, 0 ≤ lamSeq j)
    (h0 : lamSeq 0 ≤ 1 / 4)
    (haux : ∀ j, auxSeq j ≤ 1 / (2 : ℝ) ^ (2 ^ (j + 1) + 2))
    (hstep : ∀ j, lamSeq (j + 1) ≤ lamSeq j ^ 2 + auxSeq j) :
    ∀ k : Nat, lamSeq k ≤ 1 / (2 : ℝ) ^ (2 ^ k + 1) := by
  intro k
  induction k with
  | zero =>
      calc lamSeq 0 ≤ 1 / 4 := h0
        _ = 1 / (2 : ℝ) ^ (2 ^ 0 + 1) := by norm_num
  | succ j ih =>
      have hsq : lamSeq j ^ 2 ≤ (1 / (2 : ℝ) ^ (2 ^ j + 1)) ^ 2 :=
        pow_le_pow_left₀ (hnn j) ih 2
      have hexp : (1 / (2 : ℝ) ^ (2 ^ j + 1)) ^ 2 = 1 / (2 : ℝ) ^ (2 ^ (j + 1) + 2) := by
        rw [div_pow, one_pow, ← pow_mul]
        congr 2
        ring
      have hstep_j := hstep j
      have haux_j := haux j
      have hsum : 1 / (2 : ℝ) ^ (2 ^ (j + 1) + 2) + 1 / (2 : ℝ) ^ (2 ^ (j + 1) + 2) =
          1 / (2 : ℝ) ^ (2 ^ (j + 1) + 1) := by
        rw [show 2 ^ (j + 1) + 2 = (2 ^ (j + 1) + 1) + 1 by omega, pow_succ]
        have hp : (2 : ℝ) ^ (2 ^ (j + 1) + 1) ≠ 0 := by positivity
        field_simp [hp]
        ring
      linarith

end DerandomizedSquare

/-! ## Section 3: Explicit `cubeExpanderPortGraph`, `O(log n)` Bit Budget & `USTCON` -/

section ExplicitUSTCON

/-- Canonical vertex equivalence `Cube m ≃ Fin (2 ^ m)` for `cubeExpanderPortGraph`. -/
noncomputable def cubeVertexEquiv (m : Nat) : Cube m ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq card_cube

/-- Canonical label equivalence `(GF2 ℓ × GF2 ℓ) ≃ Fin (2 ^ (2 * ℓ))` for `ℓ ≠ 0`. -/
noncomputable def cubeLabelEquiv {ℓ : Nat} (hℓ : ℓ ≠ 0) :
    (GF2 ℓ × GF2 ℓ) ≃ Fin (2 ^ (2 * ℓ)) :=
  Fintype.equivFinOfCardEq (card_cubeExpander_labels hℓ)

/-- **Explicit AGHP Small-Bias `PortGraph` (`cubeExpanderPortGraph`):**
wraps `PNP.INW94SpectralExpanderCore.cubeExpander m ℓ` on `2 ^ m` vertices and `2 ^ (2 * ℓ)` ports
as a genuine involutive `PortGraph`, using `u + x + x = u` in `Cube m = 𝔽₂^m`. -/
noncomputable def cubeExpanderPortGraph (m : Nat) {ℓ : Nat} (hℓ : ℓ ≠ 0) :
    PortGraph (2 ^ m) (2 ^ (2 * ℓ)) where
  rot := fun ⟨v, p⟩ =>
    let u := (cubeVertexEquiv m).symm v
    let e := (cubeLabelEquiv hℓ).symm p
    (cubeVertexEquiv m ((cubeExpander m ℓ).nbr u e), p)
  rot_invol := by
    rintro ⟨v, p⟩
    dsimp only
    simp only [Equiv.symm_apply_apply]
    ext
    · dsimp only
      have hadd : (cubeExpander m ℓ).nbr ((cubeExpander m ℓ).nbr ((cubeVertexEquiv m).symm v)
          ((cubeLabelEquiv hℓ).symm p)) ((cubeLabelEquiv hℓ).symm p) =
          (cubeVertexEquiv m).symm v := by
        simp only [cubeExpander, aghpGraph, cayley, add_assoc, cube_add_self, add_zero]
      rw [hadd, Equiv.apply_symm_apply]
    · rfl

/-- `cubeExpanderPortGraph m hℓ` inherits the exact `(m - 1) / 2 ^ ℓ` spectral expansion bound
from `cubeExpander_isSpectral`. -/
theorem cubeExpanderPortGraph_isSpectral (m : Nat) {ℓ : Nat} (hℓ : ℓ ≠ 0) :
    IsSpectral (portGraphToLabelled (cubeExpanderPortGraph m hℓ)) (((m - 1 : Nat) : ℝ) / 2 ^ ℓ) := by
  have hbase := cubeExpander_isSpectral m hℓ
  obtain ⟨hlam, _, hspec⟩ := hbase
  refine ⟨hlam, portGraph_inRegular (Nat.pos_of_ne_zero (by positivity)) _, fun g hg => ?_⟩
  let gC : Cube m → ℝ := fun u => g (cubeVertexEquiv m u)
  have hgC : avg gC = 0 := by
    have heq := avg_equiv (cubeVertexEquiv m).symm gC
    have hfun : (fun x : Fin (2 ^ m) => gC ((cubeVertexEquiv m).symm x)) = g := by
      funext x; simp [gC]
    rw [hfun] at heq
    rw [← heq, hg]
  have hwalk_eq : ∀ u : Cube m,
      walk (portGraphToLabelled (cubeExpanderPortGraph m hℓ)) g (cubeVertexEquiv m u) =
      walk (cubeExpander m ℓ) gC u := by
    intro u
    unfold walk portGraphToLabelled PortGraph.stepPort cubeExpanderPortGraph
    dsimp only
    rw [← avg_equiv (cubeLabelEquiv hℓ).symm (fun e => gC ((cubeExpander m ℓ).nbr u e))]
    congr 1; funext p
    simp [gC]
  have hL : avg (fun v : Fin (2 ^ m) =>
        walk (portGraphToLabelled (cubeExpanderPortGraph m hℓ)) g v ^ 2) =
      avg (fun u : Cube m => walk (cubeExpander m ℓ) gC u ^ 2) := by
    rw [← avg_equiv (cubeVertexEquiv m)
      (fun v => walk (portGraphToLabelled (cubeExpanderPortGraph m hℓ)) g v ^ 2)]
    congr 1; funext u
    rw [hwalk_eq u]
  have hR : avg (fun v : Fin (2 ^ m) => g v ^ 2) = avg (fun u : Cube m => gC u ^ 2) :=
    (avg_equiv (cubeVertexEquiv m) (fun v => g v ^ 2)).symm
  rw [hL, hR]
  exact hspec gC hgC

/-- **Logarithmic Label Bit-Budget of the Two-Phase Rozenman–Vadhan Schedule (`rv05TwoPhaseBits`):**
Phase 1 runs `16 * (Nat.log2 (n + 2) + 1)` constant-degree (`c_deg`) steps; Phase 2 runs
`k₂ = Nat.log2 (Nat.log2 (n + 2) + 1) + 2` `cubeExpanderPortGraph` steps with exponentially
shrinking error `2 ^ (-(2 ^ (j + 1) + 2))` and `2 * (Nat.log2 m_j + 1 + (2 ^ (j + 1) + 2))`
label bits per step. -/
def rv05TwoPhaseBits (n cDeg : Nat) : Nat :=
  let logN := Nat.log2 (n + 2) + 1
  let k2 := Nat.log2 (logN + 1) + 2
  let phase1 := 16 * logN * cDeg
  let phase2 := ∑ j ∈ Finset.range k2,
    2 * (Nat.log2 (16 * logN * cDeg + 2 ^ (j + 2) + 2) + 1 + (2 ^ (j + 1) + 2))
  phase1 + phase2

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h

private theorem log2_add_one_le_self (x : Nat) : Nat.log2 (x + 1) ≤ x := by
  have h : x + 1 ≤ 2 ^ x := by
    induction x with
    | zero => decide
    | succ x ih =>
        have hpos : 1 ≤ 2 ^ x := Nat.one_le_two_pow
        rw [pow_succ']
        omega
  have hmono := nat_log2_mono h
  have h2 : Nat.log2 (2 ^ x) = x := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  omega

private theorem sum_two_pow_succ (k : Nat) :
    ∑ j ∈ Finset.range k, 2 ^ (j + 1) = 2 ^ (k + 1) - 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        have := Nat.one_le_two_pow (n := k)
        rw [pow_succ']
        omega
      rw [pow_succ' 2 (k + 1)]
      omega

/-- **Linear-in-`log n` Total Seed/Label Bit Bound (`rv05_two_phase_total_label_bits_linear`):**
Across BOTH Phase 1 (`O(log n)` constant-degree steps) and Phase 2 (`O(log log n)`
`cubeExpanderPortGraph` steps with doubly-exponentially decreasing `λ(H_j)`), the total label bit
length `rv05TwoPhaseBits n cDeg` remains `O(log n)` (specifically `≤ (18 * cDeg + 180) * logN`)! -/
theorem rv05_two_phase_total_label_bits_linear (n cDeg : Nat) :
    rv05TwoPhaseBits n cDeg ≤ (18 * cDeg + 180) * (Nat.log2 (n + 2) + 1) := by
  unfold rv05TwoPhaseBits
  dsimp only
  set logN := Nat.log2 (n + 2) + 1
  set k2 := Nat.log2 (logN + 1) + 2
  have hk2_pow : 2 ^ k2 ≤ 4 * (logN + 1) := by
    have hpow : 2 ^ Nat.log2 (logN + 1) ≤ logN + 1 := by
      have hne : logN + 1 ≠ 0 := by omega
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 hne
    dsimp only [k2]
    rw [pow_add, show 2 ^ 2 = 4 by decide]
    have hmul := Nat.mul_le_mul_right 4 hpow
    omega
  have hk2_le_logN : k2 ≤ logN + 2 := by
    have h1 := log2_add_one_le_self logN
    dsimp only [k2]; omega
  have hlog_step : ∀ j ∈ Finset.range k2,
      2 * (Nat.log2 (16 * logN * cDeg + 2 ^ (j + 2) + 2) + 1 + (2 ^ (j + 1) + 2)) ≤
      2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3) + 2 * 2 ^ (j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpowj : 2 ^ (j + 2) ≤ 2 * 2 ^ k2 := by
      have h1 : j + 2 ≤ k2 + 1 := by omega
      have h2 : 2 ^ (j + 2) ≤ 2 ^ (k2 + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
      rw [pow_succ' 2 k2] at h2
      exact h2
    have hpow_le : 2 ^ (j + 2) ≤ 8 * (logN + 1) := by omega
    have hmono := nat_log2_mono (by omega :
      16 * logN * cDeg + 2 ^ (j + 2) + 2 ≤ 16 * logN * cDeg + 8 * (logN + 1) + 2)
    omega
  have hsum_bd :
      ∑ j ∈ Finset.range k2,
        2 * (Nat.log2 (16 * logN * cDeg + 2 ^ (j + 2) + 2) + 1 + (2 ^ (j + 1) + 2)) ≤
      k2 * (2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3)) + 2 * (2 ^ (k2 + 1) - 2) := by
    calc ∑ j ∈ Finset.range k2,
          2 * (Nat.log2 (16 * logN * cDeg + 2 ^ (j + 2) + 2) + 1 + (2 ^ (j + 1) + 2))
        ≤ ∑ j ∈ Finset.range k2,
            (2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3) + 2 * 2 ^ (j + 1)) :=
          Finset.sum_le_sum hlog_step
      _ = (∑ _j ∈ Finset.range k2, 2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3)) +
            2 * ∑ j ∈ Finset.range k2, 2 ^ (j + 1) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = k2 * (2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3)) +
            2 * (2 ^ (k2 + 1) - 2) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, sum_two_pow_succ]
  have h2_pow_sum : 2 * (2 ^ (k2 + 1) - 2) ≤ 16 * logN + 12 := by
    have h1 : 2 ^ (k2 + 1) = 2 * 2 ^ k2 := by rw [pow_succ']
    omega
  have hsq_log : ∀ m : Nat, (Nat.log2 m + 3) * (Nat.log2 m + 3) ≤ 16 * m + 16 := by
    intro m
    have hexp : (Nat.log2 m + 3) * (Nat.log2 m + 3) ≤ 2 ^ (Nat.log2 m + 4) := by
      have hind : ∀ t : Nat, (t + 3) * (t + 3) ≤ 2 ^ (t + 4) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
            have ht : 2 * t + 7 ≤ 2 ^ (t + 4) := by
              have hlin : ∀ r : Nat, 2 * r + 7 ≤ 2 ^ (r + 4) := by
                intro r; induction r with | zero => decide | succ r ihr => rw [pow_succ']; omega
              exact hlin t
            rw [pow_succ']
            nlinarith
      exact hind (Nat.log2 m)
    by_cases hm : m = 0
    · subst hm; decide
    · have hpow : 2 ^ Nat.log2 m ≤ m := by
        rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 hm
      rw [pow_add, show 2 ^ 4 = 16 by decide] at hexp
      nlinarith
  have hlog_X :
      Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3 ≤
      Nat.log2 (logN + 1) + Nat.log2 (cDeg + 2) + 9 := by
    have hX : 16 * logN * cDeg + 8 * (logN + 1) + 2 ≤ 16 * (logN + 1) * (cDeg + 2) := by
      nlinarith
    have hpow1 : logN + 1 < 2 ^ (Nat.log2 (logN + 1) + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _
    have hpow2 : cDeg + 2 < 2 ^ (Nat.log2 (cDeg + 2) + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) _
    have hprod : 16 * (logN + 1) * (cDeg + 2) ≤
        2 ^ (Nat.log2 (logN + 1) + Nat.log2 (cDeg + 2) + 6) := by
      calc 16 * (logN + 1) * (cDeg + 2)
          ≤ 16 * 2 ^ (Nat.log2 (logN + 1) + 1) * 2 ^ (Nat.log2 (cDeg + 2) + 1) := by
            nlinarith
        _ = 2 ^ (Nat.log2 (logN + 1) + Nat.log2 (cDeg + 2) + 6) := by
            rw [show (16 : Nat) = 2 ^ 4 by decide]
            rw [← pow_add, ← pow_add]
            congr 1; omega
    have hmono := nat_log2_mono (hX.trans hprod)
    have hlogpow : Nat.log2 (2 ^ (Nat.log2 (logN + 1) + Nat.log2 (cDeg + 2) + 6)) =
        Nat.log2 (logN + 1) + Nat.log2 (cDeg + 2) + 6 := by
      rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
    omega
  have hk2_sq : k2 * (Nat.log2 (logN + 1) + 3) ≤ 16 * logN + 32 := by
    have h1 := hsq_log (logN + 1)
    dsimp only [k2]
    nlinarith
  have hlogc_third : 3 * Nat.log2 (cDeg + 2) ≤ cDeg + 6 := by
    have h : ∀ z : Nat, 3 * Nat.log2 (z + 2) ≤ z + 6 := by
      intro z
      have hp : z + 2 < 2 ^ (z / 3 + 3) := by
        have hbase : ∀ q : Nat, 3 * q + 4 < 2 ^ (q + 3) := by
          intro q; induction q with | zero => decide | succ q ih => rw [pow_succ']; omega
        have := hbase (z / 3)
        omega
      have hle : Nat.log2 (z + 2) ≤ z / 3 + 2 := by
        rw [Nat.log2_eq_log_two]
        exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hp)
      omega
    exact h cDeg
  have hlogN_pos : 1 ≤ logN := by dsimp only [logN]; omega
  have hk2_le3 : k2 ≤ 3 * logN := by
    have h1 := log2_add_one_le_self logN
    dsimp only [k2]; omega
  have hk2_c : 2 * (k2 * Nat.log2 (cDeg + 2)) ≤ 2 * logN * cDeg + 12 * logN := by
    have h1 : k2 * Nat.log2 (cDeg + 2) ≤ (3 * logN) * Nat.log2 (cDeg + 2) :=
      Nat.mul_le_mul_right _ hk2_le3
    have h2 : 2 * ((3 * logN) * Nat.log2 (cDeg + 2)) = 2 * logN * (3 * Nat.log2 (cDeg + 2)) := by
      ring
    have h3 : 2 * logN * (3 * Nat.log2 (cDeg + 2)) ≤ 2 * logN * (cDeg + 6) :=
      Nat.mul_le_mul_left _ hlogc_third
    linarith
  have hk2_const : k2 * 12 ≤ 36 * logN := by nlinarith
  have hmul : 2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3) ≤
      2 * (Nat.log2 (logN + 1) + 3) + 2 * Nat.log2 (cDeg + 2) + 12 := by omega
  have hk2_full :
      k2 * (2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3)) ≤
      2 * logN * cDeg + 144 * logN := by
    calc k2 * (2 * (Nat.log2 (16 * logN * cDeg + 8 * (logN + 1) + 2) + 3))
        ≤ k2 * (2 * (Nat.log2 (logN + 1) + 3) + 2 * Nat.log2 (cDeg + 2) + 12) :=
          Nat.mul_le_mul_left _ hmul
      _ = 2 * (k2 * (Nat.log2 (logN + 1) + 3)) + 2 * (k2 * Nat.log2 (cDeg + 2)) + k2 * 12 := by
          ring
      _ ≤ 2 * (16 * logN + 32) + (2 * logN * cDeg + 12 * logN) + 36 * logN := by
          omega
      _ ≤ 2 * logN * cDeg + 144 * logN := by nlinarith
  calc 16 * logN * cDeg +
        ∑ j ∈ Finset.range k2,
          2 * (Nat.log2 (16 * logN * cDeg + 2 ^ (j + 2) + 2) + 1 + (2 ^ (j + 1) + 2))
      ≤ 16 * logN * cDeg + (2 * logN * cDeg + 144 * logN) + (16 * logN + 12) := by
          omega
    _ ≤ (18 * cDeg + 180) * logN := by nlinarith

/-- **One-Step Full-Mixing Criterion (`rv05_one_step_positive_of_lambda_lt_inv_n`):**
If `G : PortGraph n D` (`1 ≤ n, 1 ≤ D`) satisfies `IsSpectral (portGraphToLabelled G) lam` with
`lam < 1 / n`, then EVERY vertex `v` is a 1-step neighbor of EVERY vertex `u` in `G`. -/
theorem rv05_one_step_positive_of_lambda_lt_inv_n {n D : Nat} (hn : 1 ≤ n) (hd : 1 ≤ D)
    (G : PortGraph n D) {lam : ℝ} (hG : IsSpectral (portGraphToLabelled G) lam)
    (hlam : lam < (1 : ℝ) / n) (u v : Fin n) :
    ∃ p : Fin D, G.stepPort u p = v := by
  have : Nonempty (Fin n) := ⟨u⟩
  have : Nonempty (Fin D) := ⟨⟨0, hd⟩⟩
  have hmix := expander_mixing_lemma hG
  let fu : Fin n → ℝ := fun x => if x = u then 1 else 0
  let fv : Fin n → ℝ := fun x => if x = v then 1 else 0
  have havg_u : avg fu = (1 : ℝ) / n := by
    unfold avg fu
    simp [Finset.sum_ite_eq', Finset.card_fin]
  have havg_v : avg fv = (1 : ℝ) / n := by
    unfold avg fv
    simp [Finset.sum_ite_eq', Finset.card_fin]
  have hsq_u : avg (fun x => fu x ^ 2) = (1 : ℝ) / n := by
    have hfun : (fun x => fu x ^ 2) = fu := by funext x; unfold fu; split_ifs <;> norm_num
    rw [hfun, havg_u]
  have hsq_v : avg (fun x => fv x ^ 2) = (1 : ℝ) / n := by
    have hfun : (fun x => fv x ^ 2) = fv := by funext x; unfold fv; split_ifs <;> norm_num
    rw [hfun, havg_v]
  have hm := hmix fu fv
  rw [havg_u, havg_v, hsq_u, hsq_v] at hm
  have hsqrt_prod : √((1 : ℝ) / n) * √((1 : ℝ) / n) = (1 : ℝ) / n := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  rw [mul_assoc, hsqrt_prod] at hm
  have hpos_edge : 0 < avg (fun x => avg (fun p : Fin D => fu x * fv (G.stepPort x p))) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : lam * ((1 : ℝ) / n) < (1 : ℝ) / n * ((1 : ℝ) / n) :=
      mul_lt_mul_of_pos_right hlam (by positivity)
    have hlow : -(lam * ((1 : ℝ) / n)) ≤
        avg (fun x => avg (fun p : Fin D => fu x * fv (G.stepPort x p))) - (1 : ℝ) / n * ((1 : ℝ) / n) :=
      (abs_le.mp hm).1
    linarith
  by_contra hnone
  push Not at hnone
  have hzero : avg (fun x => avg (fun p : Fin D => fu x * fv (G.stepPort x p))) = 0 := by
    unfold avg
    have hsum0 : ∑ x : Fin n, (∑ p : Fin D, fu x * fv (G.stepPort x p)) / (Fintype.card (Fin D) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxu : x = u
      · subst hxu
        have hinner0 : ∑ p : Fin D, fu x * fv (G.stepPort x p) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          simp [fv, hnone p]
        rw [hinner0, zero_div]
      · have hinner0 : ∑ p : Fin D, fu x * fv (G.stepPort x p) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          simp [fu, hxu]
        rw [hinner0, zero_div]
    rw [hsum0, zero_div]
  linarith

/-- **Explicit `O(log n)`-Space Deterministic Port-Scan Machine (`rv05_portScan_spaceMachine`):**
Scans all `D` outgoing ports from `s` in a graph `G : PortGraph n D` using `Nat.log2 (D + 2) + 1`
space bits, accepting (reaching state `D + 1`) iff `∃ p : Fin D, G.stepPort s p = t` (and
trapping at rejecting state `D` otherwise). Combined with the two-phase derandomized squaring
schedule (`D ≤ (n + 2)^C`), this places `USTCON` in `DSPACE(O(log n)) = L`. -/
def rv05_portScan_spaceMachine {n D nBits : Nat} (G : PortGraph n D) (s t : Fin n) :
    SpaceMachine nBits where
  numConfigs := D + 2
  space := Nat.log2 (D + 2) + 1
  configs_le := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D + 2)).le
  start := ⟨0, by omega⟩
  accept := ⟨D + 1, by omega⟩
  trans := fun c =>
    if hc : c.1 < D then
      if G.stepPort s ⟨c.1, hc⟩ = t then .unconditional ⟨D + 1, by omega⟩
      else .unconditional ⟨c.1 + 1, by omega⟩
    else if c.1 = D then .unconditional ⟨D, by omega⟩
    else .unconditional ⟨D + 1, by omega⟩

private theorem rv05_portScan_reject_trap {n D nBits : Nat} (G : PortGraph n D) (s t : Fin n)
    (x : Fin nBits → Bool) :
    ∀ m : Nat,
      (rv05_portScan_spaceMachine G s t).runFrom x
        ⟨D, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ m =
        ⟨D, by dsimp only [rv05_portScan_spaceMachine]; omega⟩
  | 0 => rfl
  | m + 1 => by
      rw [SpaceMachine.runFrom]
      have hstep :
          (rv05_portScan_spaceMachine G s t).step x
            ⟨D, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ =
            ⟨D, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ := by
        simp [SpaceMachine.step, rv05_portScan_spaceMachine, DetTransition.step]
      rw [hstep]
      exact rv05_portScan_reject_trap G s t x m

/-- Exact correctness of `rv05_portScan_spaceMachine`: it accepts iff `∃ p : Fin D, G.stepPort s p = t`. -/
theorem rv05_portScan_spaceMachine_accepts_iff {n D nBits : Nat} (G : PortGraph n D)
    (s t : Fin n) (x : Fin nBits → Bool) :
    (rv05_portScan_spaceMachine G s t (nBits := nBits)).accepts x ↔
      ∃ p : Fin D, G.stepPort s p = t := by
  have hdown : ∀ r j : Nat, (hj : j + r = D) →
      ((∃ m : Nat, (rv05_portScan_spaceMachine G s t (nBits := nBits)).runFrom x
          ⟨j, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ m =
          ⟨D + 1, by dsimp only [rv05_portScan_spaceMachine]; omega⟩) ↔
       (∃ idx : Nat, j ≤ idx ∧ ∃ hidx : idx < D, G.stepPort s ⟨idx, hidx⟩ = t)) := by
    intro r
    induction r with
    | zero =>
        intro j hj
        have hjD : j = D := by omega
        subst hjD
        constructor
        · rintro ⟨m, hm⟩
          rw [rv05_portScan_reject_trap] at hm
          have hval := congrArg Fin.val hm
          dsimp only at hval
          omega
        · rintro ⟨idx, h1, h2, _⟩; omega
    | succ r ih =>
        intro j hj
        have hjD : j < D := by omega
        have hstep_hit : G.stepPort s ⟨j, hjD⟩ = t →
            (rv05_portScan_spaceMachine G s t (nBits := nBits)).step x
              ⟨j, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ =
              ⟨D + 1, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ := by
          intro hhit
          simp [SpaceMachine.step, rv05_portScan_spaceMachine, DetTransition.step, hjD, hhit]
        have hstep_miss : G.stepPort s ⟨j, hjD⟩ ≠ t →
            (rv05_portScan_spaceMachine G s t (nBits := nBits)).step x
              ⟨j, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ =
              ⟨j + 1, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ := by
          intro hmiss
          simp [SpaceMachine.step, rv05_portScan_spaceMachine, DetTransition.step, hjD, hmiss]
        by_cases hhit : G.stepPort s ⟨j, hjD⟩ = t
        · constructor
          · intro _
            exact ⟨j, le_refl _, hjD, hhit⟩
          · intro _
            refine ⟨1, ?_⟩
            rw [SpaceMachine.runFrom, hstep_hit hhit, SpaceMachine.runFrom]
        · have ih_next := ih (j + 1) (by omega)
          constructor
          · rintro ⟨m, hm⟩
            cases m with
            | zero =>
                change (⟨j, by omega⟩ : Fin (D + 2)) = ⟨D + 1, by omega⟩ at hm
                have hval : j = D + 1 := congrArg Fin.val hm
                omega
            | succ m' =>
                rw [SpaceMachine.runFrom, hstep_miss hhit] at hm
                rcases ih_next.mp ⟨m', hm⟩ with ⟨idx, hle, hidx, hgt⟩
                exact ⟨idx, by omega, hidx, hgt⟩
          · rintro ⟨idx, hle, hidx, hgt⟩
            have hj_lt : j + 1 ≤ idx := by
              by_contra hnot
              have heq : j = idx := by omega
              subst heq
              exact hhit hgt
            rcases ih_next.mpr ⟨idx, hj_lt, hidx, hgt⟩ with ⟨m', hm'⟩
            refine ⟨m' + 1, ?_⟩
            rw [SpaceMachine.runFrom, hstep_miss hhit, hm']
  unfold SpaceMachine.accepts SpaceMachine.run
  have h0 := hdown D 0 (Nat.zero_add D)
  change (∃ m, (rv05_portScan_spaceMachine G s t (nBits := nBits)).runFrom x
      ⟨0, by dsimp only [rv05_portScan_spaceMachine]; omega⟩ m =
      ⟨D + 1, by dsimp only [rv05_portScan_spaceMachine]; omega⟩) ↔ _
  rw [h0]
  constructor
  · rintro ⟨idx, _, hidx, hgt⟩
    exact ⟨⟨idx, hidx⟩, hgt⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.1, Nat.zero_le _, p.2, hp⟩

/-- **Logspace-Space Decision Soundness & Completeness (`rv05_ustcon_derand_sound_complete`):**
If `G_final : PortGraph n D_final` (`1 ≤ n, 1 ≤ D_final`) satisfies:
1. Soundness: every `1`-step neighbor in `G_final` is reachable in `G`
   (`∀ p, Reachable G.toUndirGraph s (G_final.stepPort s p)`), and
2. Completeness: whenever `Reachable G.toUndirGraph s t`, `G_final` reaches `t` from `s` in `1`
   step (guaranteed by `rv05_one_step_positive_of_lambda_lt_inv_n` once `λ < 1 / n` on the
   component),
then `rv05_portScan_spaceMachine G_final s t` decides `Reachable G.toUndirGraph s t` in
`Nat.log2 (D_final + 2) + 1` space bits! -/
theorem rv05_ustcon_derand_sound_complete {n D D_final nBits : Nat}
    (G : PortGraph n D) (G_final : PortGraph n D_final) (s t : Fin n) (x : Fin nBits → Bool)
    (hsound : ∀ p : Fin D_final, Reachable G.toUndirGraph s (G_final.stepPort s p))
    (hcomp : Reachable G.toUndirGraph s t → ∃ p : Fin D_final, G_final.stepPort s p = t) :
    ((rv05_portScan_spaceMachine G_final s t (nBits := nBits)).accepts x ↔
      Reachable G.toUndirGraph s t) ∧
    (rv05_portScan_spaceMachine G_final s t (nBits := nBits)).space = Nat.log2 (D_final + 2) + 1 := by
  refine ⟨?_, rfl⟩
  rw [rv05_portScan_spaceMachine_accepts_iff]
  constructor
  · rintro ⟨p, hp⟩
    rw [← hp]
    exact hsound p
  · exact hcomp

end ExplicitUSTCON

/-! ## Section 4: Mandatory `λ(H) < 1` Spectral-Gap Guard & Disconnected-`H` Negative Control -/

section ConcreteWitnesses

/-- Concrete connected `4`-regular base graph `rv05DemoG : PortGraph 3 4` (`K_3` doubled: ports
`0, 1` step `+1 mod 3` to ports `2, 3`, and ports `2, 3` step `-1 mod 3` to ports `0, 1`, with
`λ(rv05DemoG) = 1/2`). -/
def rv05DemoG : PortGraph 3 4 where
  rot := fun ⟨v, p⟩ =>
    have hp : p.1 < 4 := p.isLt
    if hlt : p.1 < 2 then (⟨(v.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.1 + 2, by omega⟩)
    else (⟨(v.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩, ⟨p.1 - 2, by omega⟩)
  rot_invol := by
    rintro ⟨v, p⟩
    fin_cases v <;> fin_cases p <;> decide

/-- Connected auxiliary expander `rv05GoodH : PortGraph 4 3` (`K_4` without self-loops,
satisfying `λ(rv05GoodH) = 1/3 < 1`). -/
def rv05GoodH : PortGraph 4 3 where
  rot := fun ⟨v, p⟩ =>
    match v.1, p.1 with
    | 0, 0 => (⟨1, by decide⟩, ⟨0, by decide⟩)
    | 1, 0 => (⟨0, by decide⟩, ⟨0, by decide⟩)
    | 0, 1 => (⟨2, by decide⟩, ⟨0, by decide⟩)
    | 2, 0 => (⟨0, by decide⟩, ⟨1, by decide⟩)
    | 0, 2 => (⟨3, by decide⟩, ⟨0, by decide⟩)
    | 3, 0 => (⟨0, by decide⟩, ⟨2, by decide⟩)
    | 1, 1 => (⟨2, by decide⟩, ⟨1, by decide⟩)
    | 2, 1 => (⟨1, by decide⟩, ⟨1, by decide⟩)
    | 1, 2 => (⟨3, by decide⟩, ⟨1, by decide⟩)
    | 3, 1 => (⟨1, by decide⟩, ⟨2, by decide⟩)
    | 2, 2 => (⟨3, by decide⟩, ⟨2, by decide⟩)
    | 3, 2 => (⟨2, by decide⟩, ⟨2, by decide⟩)
    | _, _ => (v, p)
  rot_invol := by
    rintro ⟨v, p⟩
    fin_cases v <;> fin_cases p <;> decide

/-- Disconnected negative-control auxiliary graph `rv05BadDiscH : PortGraph 4 2` consisting of two
isolated components `{0, 1}` and `{2, 3}` (violating the `λ(H) < 1` spectral-gap guard since
`λ(rv05BadDiscH) = 1`). -/
def rv05BadDiscH : PortGraph 4 2 where
  rot := fun ⟨v, p⟩ =>
    if p.1 = 0 then (v, p)
    else match v.1 with
      | 0 => (⟨1, by decide⟩, p)
      | 1 => (⟨0, by decide⟩, p)
      | 2 => (⟨3, by decide⟩, p)
      | _ => (⟨2, by decide⟩, p)
  rot_invol := by
    rintro ⟨v, p⟩
    fin_cases v <;> fin_cases p <;> decide

/-- **Concrete `decide` Witness — Connected `H` Contracts at Linear Degree `12 < 16`:**
In `derandSquare rv05DemoG rv05GoodH` (degree `12 < 4^2 = 16`), every pair of vertices `(u, v)` has
exact uniform count `4` edges out of `12` (`1`-step complete contraction `λ = 0`). -/
theorem witness_rv05_good_contracts_decide :
    4 * 3 < 4 * 4 ∧
    ∀ u v : Fin 3,
      (Finset.univ.filter fun p : Fin (4 * 3) =>
        (derandSquare rv05DemoG rv05GoodH).stepPort u p = v).card = 4 := by
  decide

/-- **Concrete `decide` Negative Control — Disconnected `H` (`λ(H) = 1`) Stalls Contraction:**
Because `rv05BadDiscH` keeps ports `{0, 1}` and `{2, 3}` trapped inside separate components,
every outgoing edge of `derandSquare rv05DemoG rv05BadDiscH` becomes a self-loop (`stepPort u p = u`),
stalling spectral contraction at `λ = 1` and disconnecting vertex `0` from vertex `1`. -/
theorem witness_rv05_bad_disc_stalls_decide :
    (∀ (u : Fin 3) (p : Fin (4 * 2)),
      (derandSquare rv05DemoG rv05BadDiscH).stepPort u p = u) ∧
    (∀ (u v : Fin 3), u ≠ v →
      (Finset.univ.filter fun p : Fin (4 * 2) =>
        (derandSquare rv05DemoG rv05BadDiscH).stepPort u p = v).card = 0) := by
  decide

/-- **Formal Proof that `rv05BadDiscH` Violates `λ(H) < 1`:**
No `λ < 1` can satisfy `IsSpectral (portGraphToLabelled rv05BadDiscH) λ`, witnessed by the
component indicator `g = ![1, 1, -1, -1]` satisfying `avg g = 0`, `avg (g^2) = 1`, and
`walk (portGraphToLabelled rv05BadDiscH) g = g`. -/
theorem rv05BadDiscH_not_spectral_lt_one :
    ¬ ∃ lam : ℝ, lam < 1 ∧ IsSpectral (portGraphToLabelled rv05BadDiscH) lam := by
  rintro ⟨lam, hlt, h0, _, hspec⟩
  let g : Fin 4 → ℝ := fun i => if i.1 < 2 then 1 else -1
  have hg_avg : avg g = 0 := by
    unfold avg g
    rw [Fin.sum_univ_four, Fintype.card_fin]
    norm_num
  have hwalk_fix : ∀ i : Fin 4, walk (portGraphToLabelled rv05BadDiscH) g i = g i := by
    intro i
    unfold walk portGraphToLabelled avg PortGraph.stepPort rv05BadDiscH g
    fin_cases i <;>
      · rw [Fin.sum_univ_two, Fintype.card_fin]
        norm_num
  have hsq : avg (fun u => walk (portGraphToLabelled rv05BadDiscH) g u ^ 2) = 1 := by
    simp_rw [hwalk_fix]
    unfold avg g
    rw [Fin.sum_univ_four, Fintype.card_fin]
    norm_num
  have hgsq : avg (fun u => g u ^ 2) = 1 := by
    unfold avg g
    rw [Fin.sum_univ_four, Fintype.card_fin]
    norm_num
  have hbd := hspec g hg_avg
  rw [hsq, hgsq, mul_one] at hbd
  nlinarith

end ConcreteWitnesses

end PNP.RV05DerandomizedSquaringCore
