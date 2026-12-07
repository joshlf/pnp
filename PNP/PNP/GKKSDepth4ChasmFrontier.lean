/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KayalShiftedPDDetPermLB
import PNP.AgrawalVinayTavenasDepth4Chasm
import PNP.GKKSFischerDepth3Chasm

/-!
# Approaching the Chasm at Depth Four: Shifted Partial Derivatives Meet Tavenas's Collapse

This module directly links the characteristic-free shifted-partial-derivative depth-4 lower bounds
of `PNP.KayalShiftedPDDetPermLB` (Kayal 2012; Gupta–Kamath–Kayal–Saptharishi, *J. ACM* **61(6)**,
Article 33, 2014, `doi:10.1145/2629541`) with the Agrawal–Vinay / Koiran / Tavenas depth-4 chasm
(`PNP.AgrawalVinayTavenasDepth4Chasm`) and Fischer's polarization identity
(`PNP.GKKSFischerDepth3Chasm.fischer_prod_identity`):

1. **Faithful Bridge from `Depth4SPSP` to `SigmaPiSigmaPi` (`Section 1`):**
   - Translates every `Depth4SPSP F N` formula into a `SigmaPiSigmaPi F N` circuit `ofDepth4SPSP D`
     preserving the formal polynomial identically (`ofDepth4SPSP_eval`), never increasing size
     (`ofDepth4SPSP_size_le`), and faithfully transferring both `HasFaninBounds a t`
     (`ofDepth4SPSP_hasBounds`) and syntactic homogeneity `IsHomogeneous d` (`ofDepth4SPSP_hasDegSumBounds`).
   - Transfers the GKKS shifted-PD upper bound (`spdDim_depth4SPSP_le`, `spdDim_depth4SPSP_le_any`)
     and unconditional characteristic-free `2^{Ω(n/t)}` and `2^{Ω(√n)}` lower bounds for `Det_n`
     and `Perm_n` directly onto Tavenas's exact `Depth4SPSP F (n * n)` type
     (`gkks_det_perm_depth4SPSP_exp_lb`, `gkks_det_perm_depth4SPSP_sqrt_lb`,
     `gkks_det_perm_homog_depth4SPSP_sqrt_lb`).
2. **Characteristic-`0` Fischer Polarization (`ΣΠ^{[a]}ΣΠ^{[t]} → ΣΛΣΠ^{[t]}`) (`Section 2`):**
   - Over any `[Field F] [CharZero F]`, compiles any `SigmaPiSigmaPi F N` circuit with
     `HasBounds a t` into an equivalent sum-of-powers `SigmaPowSigmaPi F N` circuit with bottom
     degree `≤ t` and size `≤ C.size * 2 ^ a` (`exists_sumPow_of_depth4`), giving a corresponding
     conditional `VP ≠ VNP` trigger for sums of powers (`sumPow_chasm_implies_vp_ne_vnp`).
3. **Tavenas Chasm Upper Bounds for `Det_n` and `VP` (`Section 3`):**
   - Compiles Bird's division-free determinant circuit `birdDetDAG F n` via
     `agrawal_vinay_tavenas_sqrt_chasm` into a homogeneous `Depth4SPSP F (n * n)` formula for
     `detPoly F n` with fan-in bounds `(2 * √n + 6, √n + 1)` and size
     `≤ (n + 2) ^ (1080 * (√n + 1))` (`≤ 2 ^ (1080 * (√n + 1) * ceilLog2 (n + 2))`) over **every**
     `[Field F]` (`det_depth4SPSP_chasm_ub`, `det_sigmaPiSigmaPi_chasm_ub`).
   - Proves the analogous general `VP` depth-4 chasm upper bound (`vp_depth4SPSP_chasm_ub`).
4. **Approaching the Chasm at Depth Four (`Section 4`):**
   - `gkks_approaching_chasm_frontier` places GKKS's unconditional `2 ^ (√n / 4500000)` lower bound
     for `Det_n` and `Perm_n` directly beside Tavenas's `2 ^ (1080 * (√n + 1) * ceilLog2 (n + 2))`
     upper bound for `Det_n` on the **exact same** `Depth4SPSP F (n * n)` model with fan-in bounds
     `(2 * √n + 6, √n + 1)`, together with the exact `chasm_at_depth4_implies_vp_ne_vnp` threshold
     for `permanentFamily F` — formalizing the famous **`Θ(log n)` factor in the exponent**
     (`2^{Ω(√n)}` vs. `2^{O(√n · log n)}`) separating current lower bounds from `VP ≠ VNP`.
5. **The Shifted-PD `Det` vs. `Perm` Blindness Barrier (`Section 5`):**
   - Formalizes the shared GKKS leading-monomial shifted-PD lower-bound profiles
     (`SatisfiesGKKSBlockLBProfile` and `SatisfiesDiagSpdLBProfile`) satisfied identically by both
     `detPoly F n` and `permPoly F n` over every `[Field F]`.
   - Proves `det_depth4_chasm_ceiling` and `shifted_pd_still_blind_to_det_vs_perm`: any lower-bound
     argument that holds for `detPoly F n` (in particular, any argument factoring through the
     shared GKKS shifted-PD / leading-monomial profile) is hard-capped by
     `(n + 2) ^ (1080 * (√n + 1))` for every `n`, and therefore **cannot** cross the `Θ(log n)`
     chasm to separate `VP` from `VNP`.
   - Adds the exact characteristic-`2` collapse witness (`detPoly_eq_permPoly_charTwo`): over any
     field of characteristic `2`, `detPoly F n = permPoly F n` identically, so
     `spdDim F k ℓ (detPoly F n) = spdDim F k ℓ (permPoly F n)` for all `k, ℓ`.
-/

namespace PNP.GKKSDepth4ChasmFrontier

open scoped BigOperators
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.AlgebraicNaturalProofsCore
open PNP.NisanWigdersonDetPermDepth3LB
open PNP.ShiftedPartialDerivativesCore
open PNP.KayalShiftedPDDetPermLB
open PNP.AgrawalVinayDepth4Chasm
open PNP.VSBRDepthReduction
open PNP.VSBRBalancedCompilation
open PNP.VSBRMainTheorem

/-! ## Section 1: Faithful Bridge from `Depth4SPSP` to `SigmaPiSigmaPi` -/

/-- Every entry of a list of naturals is at most its `foldr max 0`. -/
theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hx
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hx)

/-- A product of `k` variables has total degree at most `k`. -/
theorem prod_X_mem_degLe {F : Type} [Field F] {N : Nat} (vs : List (Fin N)) :
    (vs.map MvPolynomial.X).prod ∈ degLe F N vs.length := by
  induction vs with
  | nil => simpa using one_mem_degLe (F := F) (N := N) (D := 0)
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [Nat.add_comm]
      exact mul_mem_degLe (monomial_mem_degLe (μ := Finsupp.single v 1) (by simp) (1 : F)) ih

/-- A bottom monomial `c · ∏ vars` has total degree at most `vars.length`. -/
theorem depth4Monom_mem_degLe {F : Type} [Field F] {N : Nat} (m : Depth4Monom F N) :
    m.toMvPoly ∈ degLe F N m.vars.length := by
  unfold Depth4Monom.toMvPoly
  simpa using mul_mem_degLe (C_mem_degLe (D := 0) m.coeff) (prod_X_mem_degLe (F := F) m.vars)

/-- A bottom sum has total degree at most its bottom product fan-in. -/
theorem depth4BotSum_mem_degLe {F : Type} [Field F] {N : Nat} (S : Depth4BotSum F N) :
    S.toMvPoly ∈ degLe F N S.botProdFanin := by
  unfold Depth4BotSum.toMvPoly Depth4BotSum.botProdFanin
  have haux : ∀ ts : List (Depth4Monom F N), ∀ D : Nat,
      (∀ m ∈ ts, m.vars.length ≤ D) → (ts.map Depth4Monom.toMvPoly).sum ∈ degLe F N D := by
    intro ts D h
    induction ts with
    | nil => simp
    | cons m ms ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Submodule.add_mem _ (degLe_mono (h m (by simp)) (depth4Monom_mem_degLe m))
          (ih fun m' hm' => h m' (by simp [hm']))
  exact haux S.terms _ fun m hm => le_foldr_max (List.mem_map.mpr ⟨m, hm, rfl⟩)

/-- A homogeneous bottom sum has total degree at most `S.deg`. -/
theorem depth4BotSum_totalDegree_le_deg {F : Type} [Field F] {N : Nat} (S : Depth4BotSum F N)
    (hS : S.IsHomogeneous) : S.toMvPoly.totalDegree ≤ S.deg := by
  have hhom := S.toMvPoly_isHomogeneous hS
  exact hhom.totalDegree_le

/-- View a `Depth4SPSP` formula as a `SigmaPiSigmaPi` circuit (bottom sums become their
formal polynomials). -/
noncomputable def ofDepth4SPSP {F : Type} [CommSemiring F] {N : Nat} (D : Depth4SPSP F N) :
    SigmaPiSigmaPi F N :=
  ⟨D.gates.map fun g => ⟨g.coeff, g.factors.map Depth4BotSum.toMvPoly⟩⟩

/-- `ofDepth4SPSP` preserves the computed polynomial identically. -/
theorem ofDepth4SPSP_eval {F : Type} [CommSemiring F] {N : Nat} (D : Depth4SPSP F N) :
    (ofDepth4SPSP D).eval = D.toMvPoly := by
  simp only [ofDepth4SPSP, SigmaPiSigmaPi.eval, Depth4SPSP.toMvPoly, List.map_map]
  rfl

/-- `ofDepth4SPSP` never increases circuit size: its top fan-in is at most `D.size`. -/
theorem ofDepth4SPSP_size_le {F : Type} [CommSemiring F] {N : Nat} (D : Depth4SPSP F N) :
    (ofDepth4SPSP D).size ≤ D.size := by
  simp only [ofDepth4SPSP, SigmaPiSigmaPi.size, List.length_map, Depth4SPSP.size]
  omega

/-- Fan-in bounds of a `Depth4SPSP` formula transfer directly to `HasBounds` on `ofDepth4SPSP D`. -/
theorem ofDepth4SPSP_hasBounds {F : Type} [Field F] {N a t : Nat} (D : Depth4SPSP F N)
    (hfan : D.HasFaninBounds a t) : (ofDepth4SPSP D).HasBounds a t := by
  intro G hG
  simp only [ofDepth4SPSP, List.mem_map] at hG
  obtain ⟨g, hg, rfl⟩ := hG
  refine ⟨?_, fun Q hQ => ?_⟩
  · simp only [List.length_map]
    exact (le_foldr_max (List.mem_map.mpr ⟨g, hg, rfl⟩)).trans hfan.1
  · simp only [List.mem_map] at hQ
    obtain ⟨S, hS, rfl⟩ := hQ
    have h1 : S.botProdFanin ≤ g.botProdFanin := le_foldr_max (List.mem_map.mpr ⟨S, hS, rfl⟩)
    have h2 : g.botProdFanin ≤ D.botProdFanin := le_foldr_max (List.mem_map.mpr ⟨g, hg, rfl⟩)
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      (degLe_mono (h1.trans (h2.trans hfan.2)) (depth4BotSum_mem_degLe S))

/-- Helper: list sum bound when each element satisfies `f x ≤ g x`. -/
theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Syntactic homogeneity `D.IsHomogeneous d` and `D.botProdFanin ≤ t` transfer to
`HasDegSumBounds d t` on `ofDepth4SPSP D` (requiring no explicit top product fan-in bound). -/
theorem ofDepth4SPSP_hasDegSumBounds {F : Type} [Field F] {N d t : Nat} (D : Depth4SPSP F N)
    (hhom : D.IsHomogeneous d) (hbot : D.botProdFanin ≤ t) :
    (ofDepth4SPSP D).HasDegSumBounds d t := by
  intro G hG
  simp only [ofDepth4SPSP, List.mem_map] at hG
  obtain ⟨g, hg, rfl⟩ := hG
  obtain ⟨hdegsum, hghom⟩ := hhom g hg
  refine ⟨fun Q hQ => ?_, ?_⟩
  · simp only [List.mem_map] at hQ
    obtain ⟨S, hS, rfl⟩ := hQ
    have h1 : S.botProdFanin ≤ g.botProdFanin := le_foldr_max (List.mem_map.mpr ⟨S, hS, rfl⟩)
    have h2 : g.botProdFanin ≤ D.botProdFanin := le_foldr_max (List.mem_map.mpr ⟨g, hg, rfl⟩)
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      (degLe_mono (h1.trans (h2.trans hbot)) (depth4BotSum_mem_degLe S))
  · simp only [List.map_map]
    calc (g.factors.map (fun S : Depth4BotSum F N => S.toMvPoly.totalDegree)).sum
        ≤ (g.factors.map Depth4BotSum.deg).sum :=
          list_sum_map_le g.factors _ _ fun S hS => depth4BotSum_totalDegree_le_deg S (hghom S hS)
      _ = d := hdegsum

/-- **GKKS upper bound for Tavenas formulas (`k ≤ a`):** every `Depth4SPSP F N` with fan-in bounds
`(a, t)` satisfies `spdDim F k ℓ D.toMvPoly ≤ D.size * (C(a, k) * C(N + ℓ + k(t - 1), N))`. -/
theorem spdDim_depth4SPSP_le {F : Type} [Field F] {N a t k : Nat} (D : Depth4SPSP F N)
    (hfan : D.HasFaninBounds a t) (hk : k ≤ a) (ℓ : Nat) :
    spdDim F k ℓ D.toMvPoly ≤ D.size * (Nat.choose a k * Nat.choose (N + ℓ + k * (t - 1)) N) := by
  rw [← ofDepth4SPSP_eval]
  exact (spdDim_depth4_le _ (ofDepth4SPSP_hasBounds D hfan) hk ℓ).trans
    (Nat.mul_le_mul_right _ (ofDepth4SPSP_size_le D))

/-- **Unrestricted-`k` GKKS upper bound for Tavenas formulas (`spdDim_depth4SPSP_le_any`).** -/
theorem spdDim_depth4SPSP_le_any {F : Type} [Field F] {N a t : Nat} (D : Depth4SPSP F N)
    (hfan : D.HasFaninBounds a t) (k ℓ : Nat) :
    spdDim F k ℓ D.toMvPoly ≤
      D.size * (max 1 (Nat.choose a k) * Nat.choose (N + ℓ + k * (t - 1)) N) := by
  rw [← ofDepth4SPSP_eval]
  exact (spdDim_sigmaPiSigmaPi_le _ (ofDepth4SPSP_hasBounds D hfan) k ℓ).trans
    (Nat.mul_le_mul_right _ (ofDepth4SPSP_size_le D))

/-- **GKKS `2^{Ω(n / t)}` Lower Bound Directly on `Depth4SPSP`:**
over every `[Field F]`, every `D4 : Depth4SPSP F (n * n)` with `D4.HasFaninBounds a t` (`1 ≤ t`,
`a * (t + 1) ≤ 3 * n`) computing `detPoly F n` or `permPoly F n` has size at least
`2 ^ (n / (gkksBlockConst * (t + 1)))`. -/
theorem gkks_det_perm_depth4SPSP_exp_lb (F : Type) [Field F] {n a t : Nat} (ht : 1 ≤ t)
    (hat : a * (t + 1) ≤ 3 * n) (D4 : Depth4SPSP F (n * n)) (hfan : D4.HasFaninBounds a t)
    (heval : D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) :
    2 ^ (n / (gkksBlockConst * (t + 1))) ≤ D4.size := by
  have heval' : (ofDepth4SPSP D4).eval = detPoly F n ∨ (ofDepth4SPSP D4).eval = permPoly F n := by
    rw [ofDepth4SPSP_eval]; exact heval
  exact (gkks_det_perm_depth4_exp_lb F ht hat (ofDepth4SPSP D4)
    (ofDepth4SPSP_hasBounds D4 hfan) heval').trans (ofDepth4SPSP_size_le D4)

/-- **GKKS `2^{Ω(√n)}` Lower Bound Directly on Tavenas's Exact `Depth4SPSP` Model
(`gkks_det_perm_depth4SPSP_sqrt_lb`):**
over **every** `[Field F]`, every `D4 : Depth4SPSP F (n * n)` with fan-in bounds
`(2 * Nat.sqrt n + 6, Nat.sqrt n + 1)` (the exact fan-in regime produced by
`agrawal_vinay_tavenas_sqrt_chasm`) computing `detPoly F n` or `permPoly F n` satisfies
`2 ^ (Nat.sqrt n / 4500000) ≤ D4.size`. -/
theorem gkks_det_perm_depth4SPSP_sqrt_lb (F : Type) [Field F] {n : Nat}
    (D4 : Depth4SPSP F (n * n))
    (hfan : D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1))
    (heval : D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) :
    2 ^ (Nat.sqrt n / 4500000) ≤ D4.size := by
  have heval' : (ofDepth4SPSP D4).eval = detPoly F n ∨ (ofDepth4SPSP D4).eval = permPoly F n := by
    rw [ofDepth4SPSP_eval]; exact heval
  exact (gkks_det_perm_depth4_sqrt_lb F le_rfl (Nat.succ_pos _) le_rfl (ofDepth4SPSP D4)
    (ofDepth4SPSP_hasBounds D4 hfan) heval').trans (ofDepth4SPSP_size_le D4)

/-- **GKKS `2^{Ω(√n)}` Lower Bound for Homogeneous `Depth4SPSP` Without Top Fan-In Hypothesis
(`gkks_det_perm_homog_depth4SPSP_sqrt_lb`):**
over **every** `[Field F]`, every homogeneous `D4 : Depth4SPSP F (n * n)` of degree `n` and
bottom product fan-in `≤ Nat.sqrt n + 1` computing `detPoly F n` or `permPoly F n` satisfies
`2 ^ (Nat.sqrt n / 4500000) ≤ D4.size`. -/
theorem gkks_det_perm_homog_depth4SPSP_sqrt_lb (F : Type) [Field F] {n : Nat}
    (D4 : Depth4SPSP F (n * n)) (hhom : D4.IsHomogeneous n)
    (hbot : D4.botProdFanin ≤ Nat.sqrt n + 1)
    (heval : D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) :
    2 ^ (Nat.sqrt n / 4500000) ≤ D4.size := by
  have heval' : (ofDepth4SPSP D4).eval = detPoly F n ∨ (ofDepth4SPSP D4).eval = permPoly F n := by
    rw [ofDepth4SPSP_eval]; exact heval
  exact (gkks_det_perm_homog_depth4_sqrt_lb F (Nat.succ_pos _) le_rfl (ofDepth4SPSP D4)
    (ofDepth4SPSP_hasDegSumBounds D4 hhom hbot) heval').trans (ofDepth4SPSP_size_le D4)

/-! ## Section 2: Characteristic-`0` Fischer Polarization (`ΣΠ^{[a]}ΣΠ^{[t]} → ΣΛΣΠ^{[t]}`) -/

/-- The sign `±1 ∈ ℚ` attached to a Boolean bit. -/
def sgnQ (b : Bool) : ℚ :=
  if b then 1 else -1

/-- Fischer's `2^L`-gate sum-of-powers expansion of one product gate `G` over a field of
characteristic zero (`L = G.factors.length`). -/
noncomputable def fischerGates {F : Type} [Field F] [CharZero F] {N : Nat} (G : SPSPGate F N) :
    List (PowGate F N) :=
  (Finset.univ : Finset (Fin G.factors.length → Bool)).toList.map fun ε =>
    ⟨G.coeff * algebraMap ℚ F ((∏ i, sgnQ (ε i)) /
        ((2 ^ G.factors.length * G.factors.length.factorial : Nat) : ℚ)),
      ∑ i, sgnQ (ε i) • G.factors.get i, G.factors.length⟩

/-- `fischerGates G` has exact length `2 ^ G.factors.length`. -/
theorem fischerGates_length {F : Type} [Field F] [CharZero F] {N : Nat} (G : SPSPGate F N) :
    (fischerGates G).length = 2 ^ G.factors.length := by
  simp [fischerGates]

/-- Every base polynomial produced by `fischerGates G` inherits the bottom degree bound `t`. -/
theorem fischerGates_bottomDegree {F : Type} [Field F] [CharZero F] {N t : Nat}
    (G : SPSPGate F N) (hdeg : ∀ Q ∈ G.factors, Q.totalDegree ≤ t) :
    ∀ P ∈ fischerGates G, P.base.totalDegree ≤ t := by
  intro P hP
  simp only [fischerGates, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hP
  obtain ⟨ε, rfl⟩ := hP
  have hmem_sum : (∑ i, sgnQ (ε i) • G.factors.get i) ∈ degLe F N t := by
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : G.factors.get i ∈ degLe F N t :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hdeg _ (List.get_mem _ _))
    have hsmul : sgnQ (ε i) • G.factors.get i = algebraMap ℚ F (sgnQ (ε i)) • G.factors.get i := by
      rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply ℚ F (MvPolynomial (Fin N) F), MvPolynomial.algebraMap_eq]
    rw [hsmul]
    exact Submodule.smul_mem _ _ hmem
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hmem_sum

/-- `fischerGates G` evaluates identically to `G.eval` via `fischer_prod_identity`. -/
theorem fischerGates_eval {F : Type} [Field F] [CharZero F] {N : Nat} (G : SPSPGate F N) :
    ((fischerGates G).map PowGate.eval).sum = G.eval := by
  set L := G.factors.length
  set p : Fin L → MvPolynomial (Fin N) F := fun i => G.factors.get i
  have hM : ((2 ^ L * L.factorial : Nat) : ℚ) ≠ 0 := by positivity
  have hfischer := PNP.GKKSFischerDepth3Chasm.fischer_prod_identity p
  have hprod : (∏ i, p i) = ((2 ^ L * L.factorial : Nat) : ℚ)⁻¹ •
      ∑ ε : Fin L → Bool, (∏ i, sgnQ (ε i)) • (∑ i, sgnQ (ε i) • p i) ^ L := by
    have hf : (((2 ^ L * L.factorial : Nat) : ℚ) • ∏ i, p i) =
        ∑ ε : Fin L → Bool, (∏ i, sgnQ (ε i)) • (∑ i, sgnQ (ε i) • p i) ^ L := hfischer
    rw [← hf, smul_smul, inv_mul_cancel₀ hM, one_smul]
  unfold fischerGates
  rw [List.map_map]
  have hsum_list : ∀ (s : Finset (Fin L → Bool)) (f : (Fin L → Bool) → MvPolynomial (Fin N) F),
      (s.toList.map f).sum = ∑ ε ∈ s, f ε := by
    intro s f
    change (Multiset.map f (s.toList : Multiset (Fin L → Bool))).sum = ∑ ε ∈ s, f ε
    rw [Finset.coe_toList]
    rfl
  rw [hsum_list]
  unfold SPSPGate.eval
  rw [list_prod_eq_prod_get]
  change (∑ ε : Fin L → Bool, MvPolynomial.C (G.coeff * algebraMap ℚ F ((∏ i, sgnQ (ε i)) /
      ((2 ^ L * L.factorial : Nat) : ℚ))) * (∑ i, sgnQ (ε i) • p i) ^ L) =
    MvPolynomial.C G.coeff * ∏ i, p i
  rw [hprod, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [smul_smul, map_mul, mul_assoc]
  congr 1
  rw [Algebra.smul_def, div_eq_inv_mul, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply ℚ F (MvPolynomial (Fin N) F)]

/-- **Fischer Compilation (`exists_sumPow_of_depth4`):**
over any `[Field F] [CharZero F]`, every `ΣΠ^{[a]}ΣΠ^{[t]}` circuit `C` compiles into an
equivalent sum-of-powers `SigmaPowSigmaPi F N` circuit `P` with bottom degree `≤ t` and
`P.size ≤ C.size * 2 ^ a`. -/
theorem exists_sumPow_of_depth4 {F : Type} [Field F] [CharZero F] {N a t : Nat}
    (C : SigmaPiSigmaPi F N) (hC : C.HasBounds a t) :
    ∃ P : SigmaPowSigmaPi F N,
      P.eval = C.eval ∧ P.HasBottomDegree t ∧ P.size ≤ C.size * 2 ^ a := by
  have haux : ∀ gs : List (SPSPGate F N),
      (∀ G ∈ gs, G.factors.length ≤ a ∧ ∀ Q ∈ G.factors, Q.totalDegree ≤ t) →
      ∃ ps : List (PowGate F N),
        (ps.map PowGate.eval).sum = (gs.map SPSPGate.eval).sum ∧
        (∀ P ∈ ps, P.base.totalDegree ≤ t) ∧
        ps.length ≤ gs.length * 2 ^ a := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨[], rfl, fun _ h => by simp at h, by simp⟩
    | cons G tl ih =>
        intro h
        obtain ⟨hGa, hGt⟩ := h G (by simp)
        obtain ⟨ps, hpe, hpd, hpl⟩ := ih fun x hx => h x (by simp [hx])
        refine ⟨fischerGates G ++ ps, ?_, ?_, ?_⟩
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            fischerGates_eval, hpe]
        · intro P hP
          rcases List.mem_append.mp hP with h1 | h2
          · exact fischerGates_bottomDegree G hGt P h1
          · exact hpd P h2
        · simp only [List.length_append, List.length_cons, fischerGates_length]
          have hpow : 2 ^ G.factors.length ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hGa
          nlinarith
  obtain ⟨ps, hpe, hpd, hpl⟩ := haux C.gates hC
  exact ⟨⟨ps⟩, hpe, hpd, hpl⟩

/-! ## Section 3: Tavenas Chasm Upper Bounds for `Det_n` and `VP` -/

/-- Coarse polynomial envelope for Bird's determinant circuit:
`(birdDetDAG F n).size + n + 2 ≤ (n + 2) ^ 6` for every `n : Nat`. -/
theorem birdDetDAG_size_add_le (F : Type) [CommRing F] (n : Nat) :
    (birdDetDAG F n).size + n + 2 ≤ (n + 2) ^ 6 := by
  have hsp := (birdDetDAG_spec F n).2.1
  have hexp : (n + 2) ^ 6 =
      n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 240 * n ^ 2 + 192 * n + 64 := by ring
  omega

/-- **Tavenas Depth-4 Chasm Upper Bound for `Det_n` (`det_depth4SPSP_chasm_ub`):**
over **every** `[CommRing F]` and every `n : Nat`, `detPoly F n` is computed by a homogeneous
`Depth4SPSP F (n * n)` formula of top product fan-in `≤ 2 * Nat.sqrt n + 6`, bottom product
fan-in `≤ Nat.sqrt n + 1`, and size `≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1))`
(`≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2))`). -/
theorem det_depth4SPSP_chasm_ub (F : Type) [CommRing F] (n : Nat) :
    ∃ D4 : Depth4SPSP F (n * n),
      D4.IsHomogeneous n ∧
      D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) ∧
      D4.size ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
      D4.size ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) ∧
      D4.toMvPoly = detPoly F n := by
  have hsp := birdDetDAG_spec F n
  have hhom : (birdDetDAG F n).toMvPoly.IsHomogeneous n := by
    rw [birdDetDAG_computes_detPoly]
    exact detPoly_isHomogeneous F n
  obtain ⟨h4_hom, h4_fan, h4_sz, _, h4_pol⟩ :=
    agrawal_vinay_tavenas_sqrt_chasm (birdDetDAG F n) hsp.1 n hhom
  set D4 := balancedHomogToDepth4 (vsbrCompile (strassenHomogenizeAt (birdDetDAG F n) n n))
    (max 1 (Nat.sqrt n))
  have hsz_poly : D4.size ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) := by
    calc D4.size ≤ ((birdDetDAG F n).size + n + 2) ^ (180 * (Nat.sqrt n + 1)) := h4_sz
      _ ≤ ((n + 2) ^ 6) ^ (180 * (Nat.sqrt n + 1)) :=
          Nat.pow_le_pow_left (birdDetDAG_size_add_le F n) _
      _ = (n + 2) ^ (1080 * (Nat.sqrt n + 1)) := by rw [← Nat.pow_mul]; congr 1; ring
  have hsz_exp : D4.size ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) := by
    calc D4.size ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) := hsz_poly
      _ ≤ (2 ^ ceilLog2 (n + 2)) ^ (1080 * (Nat.sqrt n + 1)) :=
          Nat.pow_le_pow_left (le_pow_ceilLog2 _) _
      _ = 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) := by rw [← Nat.pow_mul]; congr 1; ring
  exact ⟨D4, h4_hom, h4_fan, hsz_poly, hsz_exp, h4_pol.trans (birdDetDAG_computes_detPoly F n)⟩

/-- **Tavenas Depth-4 Chasm Upper Bound for `Det_n` as a `SigmaPiSigmaPi` Circuit:**
over every `[Field F]`, `detPoly F n` has a `SigmaPiSigmaPi F (n * n)` circuit with both
`HasBounds (2 * √n + 6) (√n + 1)` and `HasDegSumBounds n (√n + 1)` of size
`≤ (n + 2) ^ (1080 * (√n + 1))`. -/
theorem det_sigmaPiSigmaPi_chasm_ub (F : Type) [Field F] (n : Nat) :
    ∃ C : SigmaPiSigmaPi F (n * n),
      C.HasBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) ∧
      C.HasDegSumBounds n (Nat.sqrt n + 1) ∧
      C.size ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
      C.size ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) ∧
      C.eval = detPoly F n := by
  obtain ⟨D4, hhom, hfan, hpoly, hexp, heval⟩ := det_depth4SPSP_chasm_ub F n
  exact ⟨ofDepth4SPSP D4, ofDepth4SPSP_hasBounds D4 hfan,
    ofDepth4SPSP_hasDegSumBounds D4 hhom hfan.2,
    (ofDepth4SPSP_size_le D4).trans hpoly, (ofDepth4SPSP_size_le D4).trans hexp,
    (ofDepth4SPSP_eval D4).trans heval⟩

/-- Elementary polynomial-to-chasm envelope: if `s ≤ cs * (N + 2) ^ ks`, then
`(s + d + 2) ^ (180 * (√d + 1)) ≤ (N + d + 2) ^ (180 * (ceilLog2 cs + ks + 2) * (√d + 1))`. -/
theorem vp_chasm_nat_envelope (N d s cs ks : Nat) (hs : s ≤ cs * (N + 2) ^ ks) :
    (s + d + 2) ^ (180 * (Nat.sqrt d + 1)) ≤
      (N + d + 2) ^ (180 * (ceilLog2 cs + ks + 2) * (Nat.sqrt d + 1)) := by
  set M := N + d + 2
  have hM2 : 2 ≤ M := by omega
  have hcs_pow : cs ≤ M ^ ceilLog2 cs :=
    (le_pow_ceilLog2 cs).trans (Nat.pow_le_pow_left hM2 _)
  have hN2 : N + 2 ≤ M := by omega
  have hbase : s + d + 2 ≤ M ^ (ceilLog2 cs + ks + 2) := by
    have hs1 : s ≤ M ^ ceilLog2 cs * M ^ ks :=
      hs.trans (Nat.mul_le_mul hcs_pow (Nat.pow_le_pow_left hN2 ks))
    have h1 : 1 ≤ M ^ ceilLog2 cs := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ M ^ ks := Nat.one_le_pow _ _ (by omega)
    have hmul : M ^ ceilLog2 cs * M ^ ks + M ≤ M ^ (ceilLog2 cs + ks + 2) := by
      have h3 : M ^ ceilLog2 cs * M ^ ks + M ≤ M ^ ceilLog2 cs * M ^ ks * M * M := by
        have h12 : 1 ≤ M ^ ceilLog2 cs * M ^ ks := Nat.mul_pos h1 h2
        have hMsq : M ^ ceilLog2 cs * M ^ ks * 2 ≤ M ^ ceilLog2 cs * M ^ ks * M :=
          Nat.mul_le_mul_left _ hM2
        have hMsq2 : M ^ ceilLog2 cs * M ^ ks * M * 2 ≤ M ^ ceilLog2 cs * M ^ ks * M * M :=
          Nat.mul_le_mul_left _ hM2
        nlinarith
      have hpow : M ^ (ceilLog2 cs + ks + 2) = M ^ ceilLog2 cs * M ^ ks * M * M := by
        rw [Nat.pow_add, Nat.pow_add]; ring
      rw [hpow]; exact h3
    omega
  calc (s + d + 2) ^ (180 * (Nat.sqrt d + 1))
      ≤ (M ^ (ceilLog2 cs + ks + 2)) ^ (180 * (Nat.sqrt d + 1)) := Nat.pow_le_pow_left hbase _
    _ = M ^ (180 * (ceilLog2 cs + ks + 2) * (Nat.sqrt d + 1)) := by
        rw [← Nat.pow_mul]; congr 1; ring

/-- **General `VP` Depth-4 Chasm Upper Bound (`vp_depth4SPSP_chasm_ub`):**
every homogeneous degree-`d` polynomial family `P ∈ InVP F` admits a constant `c : Nat` such that
at every index `N`, `P` is computed by a homogeneous `Depth4SPSP` formula of fan-in bounds
`(2 * √(d N) + 6, √(d N) + 1)` and size `≤ (N + d N + 2) ^ (c * (√(d N) + 1))`. -/
theorem vp_depth4SPSP_chasm_ub {F : Type} [CommRing F]
    (P : PNP.IdealProofSystem.PolyFamily F) (hVP : PNP.IdealProofSystem.InVP F P)
    (d : Nat → Nat)
    (hhom : ∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N)) :
    ∃ c : Nat, ∀ N : Nat, ∃ D4 : Depth4SPSP F (P.numVars N),
      D4.IsHomogeneous (d N) ∧
      D4.HasFaninBounds (2 * Nat.sqrt (d N) + 6) (Nat.sqrt (d N) + 1) ∧
      D4.size ≤ (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) ∧
      D4.toMvPoly = P.evalHom MvPolynomial.C N MvPolynomial.X := by
  obtain ⟨_, C, cs, ks, _, _, hsize, _, hcomp⟩ := hVP
  refine ⟨180 * (ceilLog2 cs + ks + 2), fun N => ?_⟩
  have hCs := sanitizeAlgCircuit_spec (C N)
  have hA := algCircuitToArithDAG_spec (sanitizeAlgCircuit (C N))
  have hP_eq : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly =
      P.evalHom MvPolynomial.C N MvPolynomial.X :=
    hA.2.2.2.2.trans (hCs.2.2.trans ((PNP.IdealProofSystem.computesAt_iff_toMvPoly_eq P N (C N)).mp
      (hcomp N)))
  have hhomA : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).toMvPoly.IsHomogeneous (d N) :=
    hP_eq ▸ hhom N
  obtain ⟨h4_hom, h4_fan, h4_sz, _, h4_pol⟩ :=
    agrawal_vinay_tavenas_sqrt_chasm (algCircuitToArithDAG (sanitizeAlgCircuit (C N)))
      (hA.1 hCs.1) (d N) hhomA
  have hAsz : (algCircuitToArithDAG (sanitizeAlgCircuit (C N))).size ≤ cs * (N + 2) ^ ks := by
    rw [hA.2.1, hCs.2.1]; exact hsize N
  exact ⟨_, h4_hom, h4_fan,
    h4_sz.trans (vp_chasm_nat_envelope N (d N) _ cs ks hAsz), h4_pol.trans hP_eq⟩

/-- **Conditional `VP ≠ VNP` Trigger for Sums of Powers (`sumPow_chasm_implies_vp_ne_vnp`):**
over any `[Field F] [CharZero F]`, if a homogeneous `VNP` family requires strictly more than
`(N + d N + 2) ^ (c * (√(d N) + 1)) * 2 ^ (2 * √(d N) + 6)` summands in any `ΣΛΣΠ^{[√(d N) + 1]}`
sum-of-powers circuit for every constant `c`, then `¬ InVP F P ∧ VPNeVNP F`. -/
theorem sumPow_chasm_implies_vp_ne_vnp {F : Type} [Field F] [CharZero F]
    (P : PNP.IdealProofSystem.PolyFamily F) (hVNP : PNP.IdealProofSystem.InVNP F P)
    (d : Nat → Nat)
    (hhom : ∀ N : Nat, (P.evalHom MvPolynomial.C N MvPolynomial.X).IsHomogeneous (d N))
    (hlb : ∀ c : Nat, ∃ N : Nat, ∀ S : SigmaPowSigmaPi F (P.numVars N),
      S.HasBottomDegree (Nat.sqrt (d N) + 1) →
      S.eval = P.evalHom MvPolynomial.C N MvPolynomial.X →
      (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) * 2 ^ (2 * Nat.sqrt (d N) + 6) < S.size) :
    ¬ PNP.IdealProofSystem.InVP F P ∧ PNP.IdealProofSystem.VPNeVNP F := by
  have hnot : ¬ PNP.IdealProofSystem.InVP F P := by
    intro hVP
    obtain ⟨c, hchasm⟩ := vp_depth4SPSP_chasm_ub P hVP d hhom
    obtain ⟨N, hN⟩ := hlb c
    obtain ⟨D4, _, hfan, hsz, heval⟩ := hchasm N
    obtain ⟨S, hSeval, hSdeg, hSsz⟩ :=
      exists_sumPow_of_depth4 (ofDepth4SPSP D4) (ofDepth4SPSP_hasBounds D4 hfan)
    have hstrict := hN S hSdeg (hSeval.trans ((ofDepth4SPSP_eval D4).trans heval))
    have hub : S.size ≤ (N + d N + 2) ^ (c * (Nat.sqrt (d N) + 1)) * 2 ^ (2 * Nat.sqrt (d N) + 6) :=
      hSsz.trans (Nat.mul_le_mul_right _ ((ofDepth4SPSP_size_le D4).trans hsz))
    exact Nat.not_le_of_lt hstrict hub
  exact ⟨hnot, P, hVNP, hnot⟩

/-! ## Section 4: Approaching the Chasm at Depth Four -/

/-- **Approaching the Chasm at Depth Four (`gkks_approaching_chasm_frontier`):**
Unites the four core sides of the Gupta–Kamath–Kayal–Saptharishi / Tavenas depth-4 chasm frontier
over **every** field `[Field F]`:
1. **Unconditional GKKS `2^{Ω(√n)}` Lower Bound on Tavenas's Exact `Depth4SPSP` Model:**
   For every `n : Nat`, every `D4 : Depth4SPSP F (n * n)` with fan-in bounds
   `(2 * √n + 6, √n + 1)` computing `detPoly F n` or `permPoly F n` has size at least
   `2 ^ (Nat.sqrt n / 4500000)`.
2. **Unconditional Homogeneous `ΣΠΣΠ^{[√n + 1]}` Lower Bound Without Top Fan-In Hypothesis:**
   Every homogeneous `D4 : Depth4SPSP F (n * n)` of degree `n` and bottom fan-in `≤ √n + 1`
   computing `detPoly F n` or `permPoly F n` has size at least `2 ^ (Nat.sqrt n / 4500000)`.
3. **Matching Tavenas `2^{O(√n · log n)}` Upper Bound on the Exact Same Model for `Det_n`:**
   For every `n : Nat`, there exists a homogeneous `D4 : Depth4SPSP F (n * n)` with the **exact
   same** fan-in bounds `(2 * √n + 6, √n + 1)` computing `detPoly F n` of size
   `≤ (n + 2) ^ (1080 * (√n + 1))` (`≤ 2 ^ (1080 * (√n + 1) * ceilLog2 (n + 2))`).
4. **Exact `Θ(log n)` Chasm-to-`VP ≠ VNP` Threshold for `Perm_n`:**
   Improving the `2 ^ (√n / 4500000)` lower bound on `permPoly F n` by a super-constant factor
   in the `√n · log n` exponent (`∀ c, ∃ n, ∀ D4, (2 * n + 2) ^ (c * (√n + 1)) < D4.size`)
   implies `¬ InVP F (permanentFamily F) ∧ VPNeVNP F`. -/
theorem gkks_approaching_chasm_frontier (F : Type) [Field F] :
    (∀ (n : Nat) (D4 : Depth4SPSP F (n * n)),
      D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
      (D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) →
      2 ^ (Nat.sqrt n / 4500000) ≤ D4.size) ∧
    (∀ (n : Nat) (D4 : Depth4SPSP F (n * n)),
      D4.IsHomogeneous n → D4.botProdFanin ≤ Nat.sqrt n + 1 →
      (D4.toMvPoly = detPoly F n ∨ D4.toMvPoly = permPoly F n) →
      2 ^ (Nat.sqrt n / 4500000) ≤ D4.size) ∧
    (∀ n : Nat, ∃ D4 : Depth4SPSP F (n * n),
      D4.IsHomogeneous n ∧
      D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) ∧
      D4.size ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
      D4.size ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) ∧
      D4.toMvPoly = detPoly F n) ∧
    ((∀ c : Nat, ∃ n : Nat, ∀ D4 : Depth4SPSP F (n * n),
        D4.IsHomogeneous n →
        D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
        D4.toMvPoly = permPoly F n →
        (n + n + 2) ^ (c * (Nat.sqrt n + 1)) < D4.size) →
      ¬ PNP.IdealProofSystem.InVP F (PNP.IdealProofSystem.permanentFamily F) ∧
      PNP.IdealProofSystem.VPNeVNP F) := by
  refine ⟨fun _ D4 hfan heval => gkks_det_perm_depth4SPSP_sqrt_lb F D4 hfan heval,
    fun _ D4 hhom hbot heval => gkks_det_perm_homog_depth4SPSP_sqrt_lb F D4 hhom hbot heval,
    fun n => det_depth4SPSP_chasm_ub F n, fun hlb => ?_⟩
  refine chasm_at_depth4_implies_vp_ne_vnp (PNP.IdealProofSystem.permanentFamily F)
    (PNP.IdealProofSystem.permanent_in_vnp F) (fun n => n) (fun n => ?_) (fun c => ?_)
  · rw [permanentFamily_toMvPoly_eq_permPoly]; exact permPoly_isHomogeneous F n
  · obtain ⟨n, hn⟩ := hlb c
    refine ⟨n, fun D4 hhom hfan hpol => ?_⟩
    rw [permanentFamily_toMvPoly_eq_permPoly] at hpol
    exact hn D4 hhom hfan hpol

/-! ## Section 5: The Shifted-PD `Det` vs. `Perm` Blindness Barrier -/

/-- The **GKKS block-subdiagonal shifted-PD lower-bound profile**: the exact family of
characteristic-free `spdDim` inequalities proved for both `Det_n` and `Perm_n` in
`gkks_det_perm_spdDim_lb`. -/
def SatisfiesGKKSBlockLBProfile (F : Type) [Field F] (n : Nat)
    (f : MvPolynomial (Fin (n * n)) F) : Prop :=
  ∀ (k M Δ ℓ : Nat), 1 ≤ n → 1 ≤ Δ → 2 ≤ M → k * (2 * M * Δ) ≤ n →
    ((Nat.choose M 2 : ℚ) ^ k) * (Nat.choose (n * n + ℓ) (n * n) : ℚ) ≤
      (spdDim F k ℓ f : ℚ) *
        (1 + (Nat.choose M 2 : ℚ) * ((ℓ : ℚ) / (n * n + ℓ : ℚ)) ^ Δ) ^ k

/-- The **Kayal diagonal-leading shifted-PD lower-bound profile**: the family of `spdDim`
inequalities proved for both `Det_n` and `Perm_n` in `gkks_det_perm_diag_spdDim_lb`. -/
def SatisfiesDiagSpdLBProfile (F : Type) [Field F] (n : Nat)
    (f : MvPolynomial (Fin (n * n)) F) : Prop :=
  ∀ (k ℓ : Nat), Nat.choose n k * Nat.choose (n * n - k + ℓ) ℓ ≤ spdDim F k ℓ f

/-- The **shared GKKS leading-monomial certificate**: asserts that every block-matching
derivative `∂_{blockMatchSet σ} f` has the exact same row-major lex-leading monomial
`subsetMono (blockLeadSet σ)` and every diagonal derivative has `complDiagMono (diagIdx n) T`. -/
def HasGKKSLeadingMonomialCert (F : Type) [Field F] (n : Nat)
    (f : MvPolynomial (Fin (n * n)) F) : Prop :=
  (∀ (k M Δ B : Nat) (hkB : k * B ≤ n) (hB : 2 * M * Δ ≤ B) (hΔ : 1 ≤ Δ) (hBpos : 0 < B)
      (σ : Fin k → PairIdx M),
    IsLexLeading (subsetPDeriv (blockMatchSet hkB hB hΔ σ) f)
      (subsetMono (blockLeadSet hkB hB hΔ hBpos σ))) ∧
  (∀ k : Nat, DiagLeading F (diagIdx n) k f)

/-- Both `detPoly F n` and `permPoly F n` satisfy `HasGKKSLeadingMonomialCert` over every field. -/
theorem det_perm_hasGKKSLeadingMonomialCert (F : Type) [Field F] (n : Nat) :
    HasGKKSLeadingMonomialCert F n (detPoly F n) ∧
    HasGKKSLeadingMonomialCert F n (permPoly F n) := by
  refine ⟨⟨fun k M Δ B hkB hB hΔ hBpos σ => ?_, fun k => detPoly_diagLeading F n k⟩,
    ⟨fun k M Δ B hkB hB hΔ hBpos σ => ?_, fun k => permPoly_diagLeading F n k⟩⟩
  · rw [← weightedPermPoly_sign]
    exact subsetPDeriv_weightedPermPoly_isLexLeading hkB hB hΔ hBpos _
      (fun τ => by rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]) σ
  · rw [← weightedPermPoly_one]
    exact subsetPDeriv_weightedPermPoly_isLexLeading hkB hB hΔ hBpos _ (fun _ => one_ne_zero) σ

/-- Both `detPoly F n` and `permPoly F n` satisfy `SatisfiesGKKSBlockLBProfile` and
`SatisfiesDiagSpdLBProfile` over every `[Field F]`. -/
theorem det_perm_satisfy_gkks_profiles (F : Type) [Field F] (n : Nat) :
    SatisfiesGKKSBlockLBProfile F n (detPoly F n) ∧
    SatisfiesGKKSBlockLBProfile F n (permPoly F n) ∧
    SatisfiesDiagSpdLBProfile F n (detPoly F n) ∧
    SatisfiesDiagSpdLBProfile F n (permPoly F n) :=
  ⟨fun _ _ _ ℓ hn hΔ hM hkB => (gkks_det_perm_spdDim_lb F hn hΔ hM hkB ℓ).1,
   fun _ _ _ ℓ hn hΔ hM hkB => (gkks_det_perm_spdDim_lb F hn hΔ hM hkB ℓ).2,
   fun k ℓ => (gkks_det_perm_diag_spdDim_lb F n k ℓ).1,
   fun k ℓ => (gkks_det_perm_diag_spdDim_lb F n k ℓ).2⟩

/-- **Depth-4 Ceiling on `Det_n` (`det_depth4_chasm_ceiling`):**
any lower bound `B n` that holds for every homogeneous `Depth4SPSP F (n * n)` formula of fan-in
`(2 * √n + 6, √n + 1)` computing `detPoly F n` MUST satisfy
`B n ≤ (n + 2) ^ (1080 * (√n + 1))` and `B n ≤ 2 ^ (1080 * (√n + 1) * ceilLog2 (n + 2))`. -/
theorem det_depth4_chasm_ceiling (F : Type) [CommRing F] {n : Nat} {B : Nat}
    (hB : ∀ D4 : Depth4SPSP F (n * n),
      D4.IsHomogeneous n →
      D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
      D4.toMvPoly = detPoly F n → B ≤ D4.size) :
    B ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
    B ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2)) := by
  obtain ⟨D4, hhom, hfan, hpoly, hexp, heval⟩ := det_depth4SPSP_chasm_ub F n
  have hle := hB D4 hhom hfan heval
  exact ⟨hle.trans hpoly, hle.trans hexp⟩

/-- **Shifted-PD `Det`/`Perm` Blindness Barrier (`shifted_pd_still_blind_to_det_vs_perm`):**
Over **every** field `[Field F]`:
1. `detFamily F ∈ InVP F` and `permanentFamily F ∈ InVNP F`.
2. At every `n : Nat`, `detPoly F n` and `permPoly F n` satisfy the **exact same** GKKS
   leading-monomial certificate (`HasGKKSLeadingMonomialCert`), the **exact same** block
   shifted-PD lower-bound profile (`SatisfiesGKKSBlockLBProfile`), and the **exact same**
   diagonal shifted-PD profile (`SatisfiesDiagSpdLBProfile`).
3. **Hard `2^{O(√n · log n)}` Ceiling on Any `Det`-Shared Method:** For **every** property
   `Φ : (n : Nat) → MvPolynomial (Fin (n * n)) F → Prop` satisfied by `detPoly F n` (in particular,
   `HasGKKSLeadingMonomialCert`, `SatisfiesGKKSBlockLBProfile`, `SatisfiesDiagSpdLBProfile`, or
   any property true of both `Det_n` and `Perm_n`) and every lower-bound function `B : Nat → Nat`
   proved from `Φ`, `B n ≤ (n + 2) ^ (1080 * (√n + 1))` and
   `B n ≤ 2 ^ (1080 * (√n + 1) * ceilLog2 (n + 2))` for **every** `n : Nat`.
4. **Inability to Trigger the Depth-4 `VP ≠ VNP` Chasm:** No method satisfied by `detPoly F n`
   can ever establish the super-`(n + n + 2) ^ (c * (√n + 1))` depth-4 lower bound needed by
   `chasm_at_depth4_implies_vp_ne_vnp` (already blocked at `c = 1080` for every `n : Nat`!).

Hence, although shifted partial derivatives break through the depth-3 barrier all the way to
`2^{Ω(√n)}` on `ΣΠΣΠ^{[√n]}` circuits, crossing the remaining `Θ(log n)` factor in the exponent
to separate `VP` from `VNP` **logically requires** a method that distinguishes `Perm_n` from
`Det_n`. -/
theorem shifted_pd_still_blind_to_det_vs_perm (F : Type) [Field F] :
    PNP.IdealProofSystem.InVP F (detFamily F) ∧
    PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F) ∧
    (∀ n : Nat,
      HasGKKSLeadingMonomialCert F n (detPoly F n) ∧
      HasGKKSLeadingMonomialCert F n (permPoly F n) ∧
      SatisfiesGKKSBlockLBProfile F n (detPoly F n) ∧
      SatisfiesGKKSBlockLBProfile F n (permPoly F n) ∧
      SatisfiesDiagSpdLBProfile F n (detPoly F n) ∧
      SatisfiesDiagSpdLBProfile F n (permPoly F n)) ∧
    (∀ (Φ : (n : Nat) → MvPolynomial (Fin (n * n)) F → Prop) (B : Nat → Nat),
      (∀ n : Nat, Φ n (detPoly F n)) →
      (∀ (n : Nat) (f : MvPolynomial (Fin (n * n)) F), Φ n f →
        ∀ D4 : Depth4SPSP F (n * n),
          D4.IsHomogeneous n →
          D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
          D4.toMvPoly = f → B n ≤ D4.size) →
      ∀ n : Nat,
        B n ≤ (n + 2) ^ (1080 * (Nat.sqrt n + 1)) ∧
        B n ≤ 2 ^ (1080 * (Nat.sqrt n + 1) * ceilLog2 (n + 2))) ∧
    (∀ (Φ : (n : Nat) → MvPolynomial (Fin (n * n)) F → Prop),
      (∀ n : Nat, Φ n (detPoly F n)) →
      ¬ (∀ c : Nat, ∃ n : Nat, ∀ f : MvPolynomial (Fin (n * n)) F, Φ n f →
          ∀ D4 : Depth4SPSP F (n * n),
            D4.IsHomogeneous n →
            D4.HasFaninBounds (2 * Nat.sqrt n + 6) (Nat.sqrt n + 1) →
            D4.toMvPoly = f → (n + n + 2) ^ (c * (Nat.sqrt n + 1)) < D4.size)) := by
  refine ⟨detFamily_inVP F, PNP.IdealProofSystem.permanent_in_vnp F, fun n => ?_, ?_, ?_⟩
  · obtain ⟨hc1, hc2⟩ := det_perm_hasGKKSLeadingMonomialCert F n
    obtain ⟨hp1, hp2, hd1, hd2⟩ := det_perm_satisfy_gkks_profiles F n
    exact ⟨hc1, hc2, hp1, hp2, hd1, hd2⟩
  · intro Φ B hΦdet hLB n
    exact det_depth4_chasm_ceiling F (fun D4 hhom hfan heval =>
      hLB n (detPoly F n) (hΦdet n) D4 hhom hfan heval)
  · intro Φ hΦdet hchasm
    obtain ⟨n, hn⟩ := hchasm 1080
    obtain ⟨D4, hhom, hfan, hpoly, _, heval⟩ := det_depth4SPSP_chasm_ub F n
    have hstrict := hn (detPoly F n) (hΦdet n) D4 hhom hfan heval
    have hle : D4.size ≤ (n + n + 2) ^ (1080 * (Nat.sqrt n + 1)) :=
      hpoly.trans (Nat.pow_le_pow_left (by omega) _)
    exact Nat.not_le_of_lt hstrict hle

/-- **Characteristic-`2` Identity Witness (`detPoly_eq_permPoly_charTwo`):**
over any `[Field F] [CharP F 2]`, `detPoly F n = permPoly F n` identically, and hence
`spdDim F k ℓ (detPoly F n) = spdDim F k ℓ (permPoly F n)` for every `n, k, ℓ`.
Thus any shifted-PD invariant separating `Perm_n` from `Det_n` must depend essentially on
`char F ≠ 2` (in addition to going beyond the shared leading-monomial certificate). -/
theorem detPoly_eq_permPoly_charTwo (F : Type) [Field F] [CharP F 2] (n : Nat) :
    detPoly F n = permPoly F n ∧
    ∀ k ℓ : Nat, spdDim F k ℓ (detPoly F n) = spdDim F k ℓ (permPoly F n) := by
  have heq : detPoly F n = permPoly F n := by
    rw [← weightedPermPoly_sign, ← weightedPermPoly_one]
    unfold weightedPermPoly
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact CharTwo.neg_eq (1 : F)
  exact ⟨heq, fun k ℓ => by rw [heq]⟩

end PNP.GKKSDepth4ChasmFrontier
