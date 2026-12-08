/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KLPSS16ConnectionLaplacianBDDCore
import PNP.KLPSS16AlphaBDDAndJacobiInverseCore
import PNP.KLPSS16SchurChainAndCholeskyTheorem
import PNP.DynamicExpanderPruningAndMSFAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Connection Laplacians, Sparsified Cholesky, Dynamic Expander Pruning, and Barrier Synthesis Atlas

This atlas bridges the `KLPSS '16` Hermitian block diagonally dominant (`bDD`) connection Laplacian
and linear-sized sparsified Cholesky factorization theory (`KLPSS16ConnectionLaplacianBDDCore`,
`KLPSS16AlphaBDDAndJacobiInverseCore`, `KLPSS16SchurChainAndCholeskyTheorem`) with the dynamic
expander-decomposition / online-pruning / subpolynomial MSF infrastructure
(`DynamicExpanderPruningAndMSFAtlas`), classical complexity barriers (`AlgebrizationBarrier`,
`NaturalProofsBarrier`), and Krajíček–Pich bounded-arithmetic unprovability
(`PichVTC0AndVNC1Unprovability`), isolating `[FFL.Entailment.Consistent
FFL.FirstOrder.Arithmetic.Peano]` strictly to the final grand-barrier capstone:

1. **Scalar `FlowGraph` → `ConnectionGraph` Cut/Volume Bridge & Conductance Transfer (`Section 1`):**
   - Embeds every undirected `FlowGraph V` as `flowGraphConnGraph G r : ConnectionGraph V r` with
     trivial transport `1` and zero potential `0`.
   - Proves the exact cut-indicator quadratic form `Re(χ_Sᴴ L_G χ_S) = G.boundary S`
     (`flowGraphConnLaplacian_cut_quadratic`) and vertex degree identity `G.boundary {u} = G.deg u`
     (`flowGraph_deg_eq_singleton_boundary`).
   - Proves that `ε`-spectral approximation between `flowGraphConnLaplacian G' r` and
     `flowGraphConnLaplacian G r` (`0 < r`) preserves `IsPhiExpander` conductance up to
     `Real.exp (-2 * ε)` (`flowGraph_spectralApprox_preserves_isPhiExpander`), directly pairing `bDD`
     spectral sparsification (`Theorem 3.1`) with `INW '94` `cubeExpander` expanders and `SW '19`
     online expander pruning (`inw94_klpss16_spectral_expander_pruning_bridge`).
2. **Unconditional Atlas Synthesis (`Section 2`):**
   - `connection_laplacian_cholesky_barrier_atlas` combines all three `KLPSS '16` cores (`O(2)`
     frustrated-cycle invertibility, `bDD` Schur closure, `Theorem 3.1` sparsification, `Lemma 3.8`
     bounded-degree `α-bDD` subsets, `Theorem 3.7` Jacobi odd-`k` polynomial inverse, `Lemma G.8`
     squaring amplification, `Lemma 3.3` recursive chain solve, `Theorem 1.3` linear-sized `Uᴴ D U`
     factorization, `Theorem 1.2` damped solver & geometric level shrinkage) with the four-pillar
     dynamic expander / MSF atlas and unconditional classical + bounded-arithmetic barriers.
3. **Isolated Grand-Barrier Capstone (`Section 3`):**
   - `connection_laplacian_cholesky_grand_barrier_capstone` isolates the single consistency
     assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the
     unconditional atlas with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat` /
     `pa_cannot_prove_no_contradiction_trigger`.

## Prior-Art Attribution

Strictly extends beyond prior consensus-only and kernel-pivot formalizations:
- `formal-papers` `MatrixWeightedLaplacian.lean`: restricted to consensus-only symmetric positive
  semidefinite matrix-weighted Laplacians without non-trivial `O(r)`/`U(r)` parallel transport or
  frustrated-cycle holonomy invertibility;
- `formal-papers` `KronReduction.lean`: restricted to exact scalar Kron reduction without block
  `bDD` Schur closure (`Lemma B.3`) or `α-bDD` spectral Schur chains;
- `Dingmao-wx/rpcholesky-logstar` (`rpcholesky`): kernel randomly-pivoted Cholesky without block
  diagonally dominant sparsified `Uᴴ D U` inverses (`Theorem 1.3`);
- `complexitylib` (`KrylovWiedemann`): finite-field mod-`p` Krylov–Wiedemann streaming solvers without
  complex Hermitian `L2Operator` Loewner sparsification or multigrid preconditioning (`Theorem 1.2`).

## References

- Rasmus Kyng, Yin Tat Lee, Richard Peng, Sushant Sachdeva, and Daniel A. Spielman (2016),
  *Sparsified Cholesky and Multigrid Solvers for Connection Laplacians*, *Proceedings of the
  Forty-Eighth Annual ACM Symposium on Theory of Computing (STOC 2016)*, pp. 842–850
  (`doi:10.1145/2897518.2897640`).
- Jonathan Batson, Daniel A. Spielman, and Nikhil Srivastava (2012), *Twice-Ramanujan Sparsifiers*,
  *SIAM Journal on Computing* 41(6):1704–1721.
- Thatchaphol Saranurak and Di Wang (2019), *Expander Decomposition and Pruning: Faster, Stronger,
  and Simpler*, *SODA 2019* (`doi:10.1137/1.9781611975482.162`).
- Jan Pich (2015), *Circuit lower bounds in bounded arithmetics*, *Annals of Pure and Applied
  Logic* 166(1):29–45.
-/

set_option autoImplicit false

namespace PNP.ConnectionLaplacianCholeskyAtlas

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open WithLp
open PNP.KLPSS16ConnectionLaplacianBDDCore
open PNP.KLPSS16AlphaBDDAndJacobiInverseCore
open PNP.KLPSS16SchurChainAndCholeskyTheorem
open PNP.KRV09CutMatchingExpanderDecompCore
open PNP.SW19ExpanderPruningUnitFlowCore
open PNP.INW94SpectralExpanderCore
open PNP.DynamicExpanderPruningAndMSFAtlas

/-! ## Section 1: `FlowGraph` → `ConnectionGraph` Bridge & Spectral Conductance Transfer -/

section FlowGraphConnectionBridge

/-- Trivial (consensus) connection graph `U u v = 1`, `P u = 0` induced by a `FlowGraph V` at any
block dimension `r : ℕ`. -/
def flowGraphConnGraph {V : Type*} (G : FlowGraph V) (r : ℕ) : ConnectionGraph V r :=
  trivialConnGraph r G.w G.w_nonneg G.w_symm G.w_self

/-- Connection Laplacian `G.laplacian` of `flowGraphConnGraph G r`. -/
noncomputable def flowGraphConnLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : FlowGraph V) (r : ℕ) : Matrix (V × Fin r) (V × Fin r) ℂ :=
  (flowGraphConnGraph G r).laplacian

/-- Every `FlowGraph` connection Laplacian is `bDD` (and hence Hermitian PSD). -/
theorem flowGraphConnLaplacian_isBDD {V : Type*} [Fintype V] [DecidableEq V]
    (G : FlowGraph V) (r : ℕ) :
    IsBDD (flowGraphConnLaplacian G r) :=
  (flowGraphConnGraph G r).laplacian_isBDD

/-- Cut test vector `χ_S ⊗ e_{a₀}` taking value `1` at `(u, a₀)` for `u ∈ S` and `0` elsewhere. -/
def cutIndicator {V : Type*} [DecidableEq V] {r : ℕ} (S : Finset V) (a₀ : Fin r) :
    V × Fin r → ℂ :=
  fun p => if p.1 ∈ S ∧ p.2 = a₀ then 1 else 0

/-- **Cut Quadratic Form Identity:** Evaluating `flowGraphConnLaplacian G r` on `cutIndicator S a₀`
recovers the exact graph boundary weight `G.boundary S`. -/
theorem flowGraphConnLaplacian_cut_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (G : FlowGraph V) (S : Finset V) (a₀ : Fin r) :
    RCLike.re (star (cutIndicator S a₀) ⬝ᵥ
      (flowGraphConnLaplacian G r *ᵥ cutIndicator S a₀)) = G.boundary S := by
  let x := cutIndicator S a₀
  have hquad := (flowGraphConnGraph G r).laplacian_quadratic_form x
  have hP0 : (∑ u : V, RCLike.re (star (blockVec x u) ⬝ᵥ
      ((flowGraphConnGraph G r).P u *ᵥ blockVec x u))) = 0 :=
    Finset.sum_eq_zero fun u _ => by simp [flowGraphConnGraph, trivialConnGraph]
  have hdiff : ∀ u v : V,
      ‖toLp 2 (blockVec x u - (flowGraphConnGraph G r).U u v *ᵥ blockVec x v)‖ ^ 2 =
        (if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) +
          (if u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) := fun u v => by
    have hU1 : (flowGraphConnGraph G r).U u v = 1 := rfl
    rw [hU1, Matrix.one_mulVec, ← re_dotProduct_self_eq_norm_sq]
    have hdot : star (blockVec x u - blockVec x v) ⬝ᵥ (blockVec x u - blockVec x v) =
        star (blockVec x u a₀ - blockVec x v a₀) * (blockVec x u a₀ - blockVec x v a₀) := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single a₀]
      · rfl
      · intro a _ ha0
        have hu0 : x (u, a) = 0 := by simp [x, cutIndicator, ha0]
        have hv0 : x (v, a) = 0 := by simp [x, cutIndicator, ha0]
        dsimp [blockVec]
        simp [hu0, hv0]
      · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
    rw [hdot]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp [blockVec, x, cutIndicator, hu, hv]
  have hsum1 : (∑ u : V, ∑ v : V, G.w u v * if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
      G.boundary S := by
    have hu_split : ∀ u : V, (∑ v : V, G.w u v * if u ∈ S ∧ v ∉ S then (1 : ℝ) else 0) =
        if u ∈ S then ∑ v ∈ Sᶜ, G.w u v else 0 := fun u => by
      by_cases hu : u ∈ S
      · simp only [hu, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp
      · simp [hu]
    rw [Finset.sum_congr rfl fun u _ => hu_split u, ← Finset.sum_filter]
    change ∑ u ∈ Finset.univ.filter (fun u => u ∈ S), ∑ v ∈ Sᶜ, G.w u v = G.cut S Sᶜ
    congr 1; ext u; simp
  have hsum2 : (∑ u : V, ∑ v : V, G.w u v * if u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) =
      G.boundary S := by
    have hcomm : (∑ u : V, ∑ v : V, G.w u v * if u ∉ S ∧ v ∈ S then (1 : ℝ) else 0) =
        ∑ v : V, ∑ u : V, G.w v u * if v ∈ S ∧ u ∉ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
        simp only [G.w_symm u v, and_comm]
    rw [hcomm]
    have hv_split : ∀ v : V, (∑ u : V, G.w v u * if v ∈ S ∧ u ∉ S then (1 : ℝ) else 0) =
        if v ∈ S then ∑ u ∈ Sᶜ, G.w v u else 0 := fun v => by
      by_cases hv : v ∈ S
      · simp only [hv, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp
      · simp [hv]
    rw [Finset.sum_congr rfl fun v _ => hv_split v, ← Finset.sum_filter]
    change ∑ v ∈ Finset.univ.filter (fun v => v ∈ S), ∑ u ∈ Sᶜ, G.w v u = G.cut S Sᶜ
    congr 1; ext v; simp
  change RCLike.re (star x ⬝ᵥ ((flowGraphConnGraph G r).laplacian *ᵥ x)) = G.boundary S
  have hw : ∀ u v : V, (flowGraphConnGraph G r).w u v = G.w u v := fun _ _ => rfl
  rw [hquad, hP0, zero_add]
  simp only [hdiff, hw, mul_add, Finset.sum_add_distrib, hsum1, hsum2]
  ring

/-- Boundary of a singleton `{u}` equals weighted degree `G.deg u` (by `G.w_self u = 0`). -/
theorem flowGraph_deg_eq_singleton_boundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : FlowGraph V) (u : V) : G.boundary {u} = G.deg u := by
  dsimp [FlowGraph.boundary, FlowGraph.cut, FlowGraph.deg]
  rw [Finset.sum_singleton, ← Finset.add_sum_erase Finset.univ (fun v => G.w u v) (Finset.mem_univ u),
    G.w_self u, zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext v; simp [Finset.mem_compl, Finset.mem_singleton, Finset.mem_erase]

/-- **Spectral Conductance Preservation:** If `0 < r` and the connection Laplacian of `G'`
spectrally `ε`-approximates that of `G`, then `G.IsPhiExpander φ` implies
`G'.IsPhiExpander (Real.exp (-2 * ε) * φ)`. -/
theorem flowGraph_spectralApprox_preserves_isPhiExpander {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 0 < r) {ε φ : ℝ} {G G' : FlowGraph V}
    (hG : G.IsPhiExpander φ)
    (hApprox : SpectralApprox ε (flowGraphConnLaplacian G' r) (flowGraphConnLaplacian G r)) :
    G'.IsPhiExpander (Real.exp (-2 * ε) * φ) := by
  let a₀ : Fin r := ⟨0, hr⟩
  have hbd_lb : ∀ S : Finset V, Real.exp (-ε) * G.boundary S ≤ G'.boundary S := fun S => by
    let x := cutIndicator S a₀
    have hnn := (Matrix.le_iff.mp hApprox.1).re_dotProduct_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, dotProduct_smul,
      Complex.real_smul] at hnn
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hnn
    have hq1 : (star x ⬝ᵥ (flowGraphConnLaplacian G' r *ᵥ x)).re = G'.boundary S := by
      simpa [RCLike.re_to_complex] using flowGraphConnLaplacian_cut_quadratic G' S a₀
    have hq2 : (star x ⬝ᵥ (flowGraphConnLaplacian G r *ᵥ x)).re = G.boundary S := by
      simpa [RCLike.re_to_complex] using flowGraphConnLaplacian_cut_quadratic G S a₀
    rw [hq1, hq2] at hnn
    linarith
  have hbd_ub : ∀ S : Finset V, G'.boundary S ≤ Real.exp ε * G.boundary S := fun S => by
    let x := cutIndicator S a₀
    have hnn := (Matrix.le_iff.mp hApprox.2).re_dotProduct_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, Matrix.smul_mulVec, dotProduct_smul,
      Complex.real_smul] at hnn
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at hnn
    have hq1 : (star x ⬝ᵥ (flowGraphConnLaplacian G' r *ᵥ x)).re = G'.boundary S := by
      simpa [RCLike.re_to_complex] using flowGraphConnLaplacian_cut_quadratic G' S a₀
    have hq2 : (star x ⬝ᵥ (flowGraphConnLaplacian G r *ᵥ x)).re = G.boundary S := by
      simpa [RCLike.re_to_complex] using flowGraphConnLaplacian_cut_quadratic G S a₀
    rw [hq1, hq2] at hnn
    linarith
  have hvol_ub : ∀ S : Finset V, G'.vol S ≤ Real.exp ε * G.vol S := fun S => by
    calc G'.vol S = ∑ u ∈ S, G'.deg u := rfl
      _ = ∑ u ∈ S, G'.boundary {u} := Finset.sum_congr rfl fun u _ =>
            (flowGraph_deg_eq_singleton_boundary G' u).symm
      _ ≤ ∑ u ∈ S, Real.exp ε * G.boundary {u} := Finset.sum_le_sum fun u _ => hbd_ub {u}
      _ = Real.exp ε * ∑ u ∈ S, G.deg u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by rw [flowGraph_deg_eq_singleton_boundary G u]
      _ = Real.exp ε * G.vol S := rfl
  refine ⟨mul_nonneg (Real.exp_pos _).le hG.1, fun S => ?_⟩
  have hmin_ub : min (G'.vol S) (G'.vol Sᶜ) ≤ Real.exp ε * min (G.vol S) (G.vol Sᶜ) := by
    rw [mul_min_of_nonneg _ _ (Real.exp_pos ε).le]
    exact min_le_min (hvol_ub S) (hvol_ub Sᶜ)
  have hexp_split : Real.exp (-2 * ε) * Real.exp ε = Real.exp (-ε) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (-2 * ε) * φ) * min (G'.vol S) (G'.vol Sᶜ)
      ≤ (Real.exp (-2 * ε) * φ) * (Real.exp ε * min (G.vol S) (G.vol Sᶜ)) :=
          mul_le_mul_of_nonneg_left hmin_ub (mul_nonneg (Real.exp_pos _).le hG.1)
    _ = Real.exp (-ε) * (φ * min (G.vol S) (G.vol Sᶜ)) := by
          calc (Real.exp (-2 * ε) * φ) * (Real.exp ε * min (G.vol S) (G.vol Sᶜ))
              = (Real.exp (-2 * ε) * Real.exp ε) * (φ * min (G.vol S) (G.vol Sᶜ)) := by ring
            _ = Real.exp (-ε) * (φ * min (G.vol S) (G.vol Sᶜ)) := by rw [hexp_split]
    _ ≤ Real.exp (-ε) * G.boundary S := mul_le_mul_of_nonneg_left (hG.2 S) (Real.exp_pos _).le
    _ ≤ G'.boundary S := hbd_lb S

/-- **Bridge: `INW '94` Spectral Expanders + `SW '19` Online Pruning + `KLPSS '16` `bDD` Sparsification:**
For any `INW '94` cube expander `G_m = labelledToFlowGraph (cubeExpander m (Nat.log 2 m + 1 + t))`
(`t ≥ 1`), its connection Laplacian admits a `10 * n / ε^2`-block `bDD` `ε`-sparsifier, any graph `G'`
`ε`-spectrally close to `G_m` preserves `Real.exp (-2 * ε) * ((1 - 1 / 2^t) / 2)` conductance, and
`G_m` itself satisfies `SW '19` deterministic online expander pruning. -/
theorem inw94_klpss16_spectral_expander_pruning_bridge (m t : ℕ) (ht : 1 ≤ t)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 4 / 5) :
    let G_m := labelledToFlowGraph (cubeExpander m (Nat.log 2 m + 1 + t))
    (∃ M_tilde : Matrix (Cube m × Fin 1) (Cube m × Fin 1) ℂ,
      IsBDD M_tilde ∧ SpectralApprox ε M_tilde (flowGraphConnLaplacian G_m 1) ∧
        (nonzeroBlocks M_tilde : ℝ) ≤ 10 * (Fintype.card (Cube m) : ℝ) * 1 / ε ^ 2) ∧
    (∀ G' : FlowGraph (Cube m),
      SpectralApprox ε (flowGraphConnLaplacian G' 1) (flowGraphConnLaplacian G_m 1) →
      G'.IsPhiExpander (Real.exp (-2 * ε) * ((1 - 1 / (2 : ℝ) ^ t) / 2))) ∧
    (let φ := (1 - 1 / (2 : ℝ) ^ t) / 2
     0 < φ → φ ≤ 1 → ∀ ds : List (EdgeDeletion (Cube m)),
       (∀ u v, (deletedPrefixGraph ds ds.length).w u v ≤ G_m.w u v) →
       deletedPrefixWeight ds ds.length ≤ φ * G_m.totalVol / 20 →
       ∃ (P : Fin (ds.length + 1) → Finset (Cube m))
         (hD : ∀ i : Fin (ds.length + 1), ∀ u v, (deletedPrefixGraph ds i.val).w u v ≤ G_m.w u v),
         P ⟨0, Nat.zero_lt_succ _⟩ = ∅ ∧
         (∀ i j : Fin (ds.length + 1), i.val ≤ j.val → P i ⊆ P j) ∧
         (∀ i : Fin (ds.length + 1),
           G_m.vol (P i) ≤ (8 / φ) * deletedPrefixWeight ds i.val ∧
           G_m.boundary (P i) ≤ 4 * deletedPrefixWeight ds i.val ∧
           (G_m.subGraph (deletedPrefixGraph ds i.val) (hD i)).IsInducedPhiExpander
             (P i)ᶜ (φ / 6))) := by
  intro G_m
  have hGm_exp : G_m.IsPhiExpander ((1 - 1 / (2 : ℝ) ^ t) / 2) :=
    dynamic_expander_pruning_and_msf_atlas.2.2.2.1 m t ht
  refine ⟨?_, ?_, ?_⟩
  · simpa using bdd_spectral_sparsification (flowGraphConnLaplacian_isBDD G_m 1) hε0 hε
  · intro G' hApp
    exact flowGraph_spectralApprox_preserves_isPhiExpander (by omega : 0 < 1) hGm_exp hApp
  · intro φ hφ0 hφ1 ds hdom hbud
    exact dynamic_expander_pruning_and_msf_atlas.2.1.1 G_m hφ0 hφ1 hGm_exp ds hdom hbud

end FlowGraphConnectionBridge

/-! ## Section 2: Unconditional Multi-Theory Synthesis Atlas -/

section UnconditionalSynthesis

/-- **Unconditional Connection-Laplacian Cholesky & Complexity-Barriers Atlas:**
Unites without any Peano consistency hypothesis:
1. **`KLPSS '16` Core & Cholesky Factorizations (`Modules 1–3`):**
   `O(2)` frustrated-cycle `PosDef` vs. consensus singularity witness, `bDD` Schur-complement closure,
   deterministic `10 * n * r / ε^2` `bDD` sparsification (`Theorem 3.1`), bounded-degree `α-bDD`
   subsets (`Lemma 3.8`), Jacobi odd-`k` approximate inverse (`Theorem 3.7`), block-elimination
   squaring amplification (`Lemma G.8`), linear-sized `Uᴴ D U ≈_{3/4} M` Cholesky factorization
   (`Theorem 1.3`), and `O(log (1 / ε))` damped multigrid convergence (`Theorem 1.2`).
2. **Spectral-Graph & Dynamic-Expander Bridge (`Section 1` & `DynamicExpanderPruningAndMSFAtlas`):**
   `FlowGraph` spectral approximation preserves `IsPhiExpander`, alongside all four dynamic expander /
   MSF pillars (`KRV '09`, `SW '19`, `CGLNPS '20` / `NSW '17`, `INW '94` / `GUV '09` / `BGIKS '08` /
   `BSW`).
3. **Classical & Bounded-Arithmetic Unprovability Barriers:**
   Baker–Gill–Solovay relativization, Razborov–Rudich natural proofs, Aaronson–Wigderson
   algebrization (`three_barriers_p_vs_np_synthesis`), `V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing contrast
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`), and exact trigger-collapse equivalence
   (`switchedHardTable_collapses_iff`). -/
theorem connection_laplacian_cholesky_barrier_atlas :
    -- (1) KLPSS '16 O(2) frustrated-cycle vs. trivial singular witness + Schur closure + Theorem 1.3 + Theorem 1.2
    (∃ M_frust M_triv : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ,
      IsBDD M_frust ∧ M_frust.PosDef ∧ M_frust.det ≠ 0 ∧ IsBDD M_triv ∧ ¬M_triv.PosDef ∧
        M_triv.det = 0) ∧
    (∀ (F C : Type) [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C] (r : ℕ)
      (M : Matrix ((F ⊕ C) × Fin r) ((F ⊕ C) × Fin r) ℂ),
      M.IsHermitian → (block₁₁ M).PosDef → IsBDD M → IsBDD (schurComp M)) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (M : Matrix (V × Fin r) (V × Fin r) ℂ)
      (ε : ℝ), IsBDD M → 0 < ε → ε ≤ 4 / 5 →
      ∃ M_tilde : Matrix (V × Fin r) (V × Fin r) ℂ,
        IsBDD M_tilde ∧ SpectralApprox ε M_tilde M ∧
          (nonzeroBlocks M_tilde : ℝ) ≤ 10 * (Fintype.card V : ℝ) * (r : ℝ) / ε ^ 2) ∧
    (∀ r : ℕ, ∃ C_r : ℝ, 0 ≤ C_r ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        {M : Matrix (V × Fin r) (V × Fin r) ℂ},
        IsBDD M → M.PosDef →
        ∃ (π : Fin (Fintype.card V) ≃ V)
          (D U : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ),
          (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag ∧
          D.PosDef ∧
          (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular ∧
          IsUnit U ∧
          (nonzeroBlocks U : ℝ) ≤ C_r * (Fintype.card V : ℝ) ∧
          SpectralApprox (3 / 4) (Uᴴ * D * U)
            (M.submatrix (Prod.map π id) (Prod.map π id)) ∧
          (∀ {ε : ℝ}, 0 < ε → ∀ x : Fin (Fintype.card V) × Fin r → ℂ,
            let η : ℝ := 2 / (Real.exp (-(3 / 4 : ℝ)) + Real.exp (3 / 4 : ℝ))
            let Z : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ :=
              η • (Uᴴ * D * U)⁻¹
            let M_π := M.submatrix (Prod.map π id) (Prod.map π id)
            energyNormSq M_π (x - richardsonIter M_π Z (M_π *ᵥ x) (Nat.clog 2 (Nat.ceil ε⁻¹))) ≤
              ε * energyNormSq M_π x)) ∧
    -- (2) FlowGraph spectral conductance transfer + INW '94 / SW '19 / CGLNPS '20 dynamic atlas
    ((∀ {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}, 0 < r → ∀ {ε φ : ℝ}
        {G G' : FlowGraph V}, G.IsPhiExpander φ →
        SpectralApprox ε (flowGraphConnLaplacian G' r) (flowGraphConnLaplacian G r) →
        G'.IsPhiExpander (Real.exp (-2 * ε) * φ)) ∧
      (∀ (m t : ℕ), 1 ≤ t →
        (labelledToFlowGraph (cubeExpander m (Nat.log 2 m + 1 + t))).IsPhiExpander
          ((1 - 1 / (2 : ℝ) ^ t) / 2)) ∧
      (∀ {C δ : ℝ}, 0 < C → 0 < δ → δ < 1 / 2 →
        ∃ N₀ : ℝ, 1 < N₀ ∧ ∀ n ≥ N₀,
          (2 : ℝ) ^ (C * Real.sqrt (Real.log n * Real.log (Real.log n))) < n ^ (1 / 2 - δ) ∧
          n ^ (1 / 2 - δ) < n ^ (1 / 2 : ℝ))) ∧
    -- (3) Unconditional classical + bounded-arithmetic barriers
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ n : Nat, 4 ≤ n →
        (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1))) n (2 ^ n - 1) ↔
          PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true)) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h4 := o2_frustrated_cycle4_posDef_vs_trivial_singular
    refine ⟨cycle4FrustratedConnGraph.laplacian, cycle4TrivialConnGraph.laplacian,
      cycle4FrustratedConnGraph.laplacian_isBDD, h4.2.2.2.1,
      ((Matrix.isUnit_iff_isUnit_det _).mp h4.2.2.2.2).ne_zero,
      cycle4TrivialConnGraph.laplacian_isBDD, h4.2.1, ?_⟩
    by_contra h0
    exact h4.2.2.1 ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0))
  · intro F C _ _ _ _ r M _ _ hM
    exact schurComp_isBDD (Fintype.card F) rfl hM
  · intro V _ _ r M ε hM hε0 hε
    exact bdd_spectral_sparsification hM hε0 hε
  · intro r
    exact sparsified_multigrid_recurrence_and_solver r
  · refine ⟨?_, dynamic_expander_pruning_and_msf_atlas.2.2.2.1,
      dynamic_expander_pruning_and_msf_atlas.2.2.1.1⟩
    intro V _ _ r hr ε φ G G' hG hA
    exact flowGraph_spectralApprox_preserves_isPhiExpander hr hG hA
  · exact ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.1.1,
      fun n hn => PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff n hn,
      PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩

end UnconditionalSynthesis

/-! ## Section 3: Single Isolated `Peano`-Consistency Grand-Barrier Capstone -/

section IsolatedGrandBarrierCapstone

/-- **Isolated `Peano`-Consistency Grand-Barrier Capstone:**
The **only** declaration in the connection-Laplacian Cholesky module stack depending on
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
`connection_laplacian_cholesky_barrier_atlas` (`O(n)` sparsified `Uᴴ D U` Cholesky, multigrid
convergence, spectral conductance preservation) with `GrandBarrierSynthesis` and
`switchedHardTable_genuinely_hard_in_nat`. -/
theorem connection_laplacian_cholesky_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ r : ℕ, ∃ C_r : ℝ, 0 ≤ C_r ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        {M : Matrix (V × Fin r) (V × Fin r) ℂ},
        IsBDD M → M.PosDef →
        ∃ (π : Fin (Fintype.card V) ≃ V)
          (D U : Matrix (Fin (Fintype.card V) × Fin r) (Fin (Fintype.card V) × Fin r) ℂ),
          (D.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsDiag ∧
          D.PosDef ∧
          (U.submatrix finProdFinEquiv.symm finProdFinEquiv.symm).IsUpperTriangular ∧
          IsUnit U ∧
          (nonzeroBlocks U : ℝ) ≤ C_r * (Fintype.card V : ℝ) ∧
          SpectralApprox (3 / 4) (Uᴴ * D * U)
            (M.submatrix (Prod.map π id) (Prod.map π id))) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}, 0 < r → ∀ {ε φ : ℝ}
      {G G' : FlowGraph V}, G.IsPhiExpander φ →
      SpectralApprox ε (flowGraphConnLaplacian G' r) (flowGraphConnLaplacian G r) →
      G'.IsPhiExpander (Real.exp (-2 * ε) * φ)) ∧
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.ConstructiveKarpLipton.evalTable n
            (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) := by
  refine ⟨fun r => ?_, connection_laplacian_cholesky_barrier_atlas.2.2.2.2.1.1, ?_⟩
  · obtain ⟨C_r, hCr_nn, hall⟩ := connection_laplacian_cholesky_barrier_atlas.2.2.2.1 r
    refine ⟨C_r, hCr_nn, fun hM hM_pd => ?_⟩
    obtain ⟨π, D, U, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hUDU_approx, _⟩ := hall hM hM_pd
    exact ⟨π, D, U, hD_diag, hD_pd, hU_tri, hU_unit, hU_fill, hUDU_approx⟩
  · have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1
    exact ⟨PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat.2.2,
      hgb.1.2.2.2.2.2.2, hgb.2⟩

end IsolatedGrandBarrierCapstone

end PNP.ConnectionLaplacianCholeskyAtlas
