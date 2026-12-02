/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IteratedMatrixMultCore

/-!
# Shifted-Partial-Derivative Lower Bounds for `IMM_{n,d}` against Depth-4 `ΣΠΣΠ^{[t]}` Circuits

This module proves the `n^{Ω(d/t)}` lower bound of Hervé Fournier, Nutan Limaye, Guillaume Malod
and Srikanth Srinivasan (*Lower Bounds for Depth-4 Formulas Computing Iterated Matrix
Multiplication*, *SIAM J. Comput.* **44**(5):1173–1201, 2015, `doi:10.1137/140990280`) on the
top fan-in of depth-4 `ΣΠΣΠ^{[t]}` circuits computing `IMM_{n,d}`, over **every** field, using a
characteristic-free restriction argument and the shifted-partial-derivative measure of
`PNP.ShiftedPartialDerivativesCore`.

The argument here is a self-contained variant built for this formalization. It follows the FLMS
strategy (restrict `IMM`, lower-bound the shifted partials of the restriction, compare with the
depth-4 upper bound), but its restriction is a simple block-diagonal one rather than the one in
the paper.

1. **Zeroing restrictions (Section 1).** `zeroOut F keep` sends every variable outside `keep` to
   `0`. It never increases total degree (`zeroOut_totalDegree_le`), and `restrictCircuit` applies
   it gate-by-gate to a `SigmaPiSigmaPi` circuit with the same size, the same polynomial image
   (`restrictCircuit_eval`), and the same fan-in and degree bounds.
2. **Block-diagonal restriction of `IMM` (Section 2).** A `BlockParams d` record fixes `m ≥ 1`
   blocks of length `h + 1` with `m (h + 1) + 1 ≤ d`. Layers at block starts `β (h + 1)` and the
   last layer stay generic. Every other layer is restricted to its diagonal. The restricted
   polynomial `gPoly` is the sum of the monomials of `IMM` paths that stay constant on the
   diagonal layers (`gPoly_eq_sum`).
3. **A monomial derivative family (Section 3).** For every `σ : Fin m → Fin n` the block path
   `blockPath P σ` sits at index `σ β` throughout block `β`. Differentiating `gPoly` by the `m`
   block-start variables of this path (`derivSet P σ`) leaves exactly the single monomial on the
   remaining path variables (`subsetPDeriv_gPoly`). The coefficient is `1` in every
   characteristic.
4. **Shifted-PD lower bound (Section 4).** Lead sets of `σ` and `τ` differ in at least
   `h · #{β | σ β ≠ τ β}` variables (`leadSet_sdiff_card_ge`). With the discrete
   Cauchy–Schwarz inequality and the shifted-cone intersection bounds of
   `PNP.KayalShiftedPDDetPermLB`, this gives
   `n^m · C(N + ℓ, N) ≤ spdDim F m ℓ gPoly · (1 + n (ℓ / (N + ℓ))^h)^m` for `N = d n²`
   (`spdDim_gPoly_lb`).
5. **Depth-4 lower bounds (Sections 5–6).** Combining this with `spdDim_degSum_depth4_le`
   (degree-sum-bounded, including homogeneous, `ΣΠΣΠ^{[t]}`) or with `spdDim_sigmaPiSigmaPi_le`
   (explicit product fan-in `a`) gives parametric inequalities. For `h = 2t`, a shift `ℓ` with
   `n ≤ ((N + ℓ)/ℓ)^h ≤ 3n` (`exists_good_shift`), and `m = ⌊(d - 1)/(2t + 1)⌋`, this proves
   `n^m ≤ 12^m · max(1, C(2d/(t+1) + 1, m))² · s²` (`flms_imm_degSum_depth4_lb`),
   `n^m ≤ 256 · 3072^m · s²` (`flms_imm_degSum_depth4_lb_explicit`), and `n^m ≤ 2^16 · s^4`
   once `n ≥ 3072²` (`flms_imm_degSum_depth4_lb_clean`). Here `s` is the top fan-in. These are
   `n^{Ω(d/t)}` lower bounds, and `n^{Ω(√d)}` at `t ≈ √d`.

Scope: the depth-4 model is `SigmaPiSigmaPi` with bottom degree `≤ t`. For the homogeneous case it
uses the syntactic degree-sum bound `HasDegSumBounds d t`, which holds for every product gate of
formal degree `≤ d`. Lower bounds for homogeneous depth-4 circuits without a bottom-degree bound,
and the paper's multilinear-formula results, are not formalized.
-/

namespace PNP.FLMSShiftedPDIMMLowerBound

open scoped BigOperators
open PNP.IteratedMatrixMultCore
open PNP.ShiftedPartialDerivativesCore
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Zeroing restrictions and depth-4 circuits -/

open Classical in
/-- The zeroing restriction: the `F`-algebra map sending `x_v ↦ x_v` for `keep v` and `x_v ↦ 0`
otherwise. -/
noncomputable def zeroOut (F : Type) [CommSemiring F] {N : Nat} (keep : Fin N → Prop) :
    MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F :=
  MvPolynomial.aeval fun v => if keep v then MvPolynomial.X v else 0

/-- A monomial all of whose variables are kept is fixed by `zeroOut`. -/
theorem zeroOut_monomial_of_forall (F : Type) [CommSemiring F] {N : Nat} (keep : Fin N → Prop)
    {e : Fin N →₀ ℕ} (h : ∀ v ∈ e.support, keep v) (c : F) :
    zeroOut F keep (MvPolynomial.monomial e c) = MvPolynomial.monomial e c := by
  classical
  rw [zeroOut, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hv => ?_
  rw [ite_eq_left (h v hv)]

/-- A monomial containing a variable that is not kept is sent to `0` by `zeroOut`. -/
theorem zeroOut_monomial_of_exists (F : Type) [CommSemiring F] {N : Nat} (keep : Fin N → Prop)
    {e : Fin N →₀ ℕ} (h : ∃ v ∈ e.support, ¬ keep v) (c : F) :
    zeroOut F keep (MvPolynomial.monomial e c) = 0 := by
  classical
  obtain ⟨v, hv, hk⟩ := h
  rw [zeroOut, MvPolynomial.aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero hv ?_
  rw [ite_eq_right hk]
  exact zero_pow (Finsupp.mem_support_iff.mp hv)

/-- `zeroOut` never increases total degree. -/
theorem zeroOut_totalDegree_le (F : Type) [CommSemiring F] {N : Nat} (keep : Fin N → Prop)
    (Q : MvPolynomial (Fin N) F) :
    (zeroOut F keep Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
  by_cases h : ∀ v ∈ e.support, keep v
  · rw [zeroOut_monomial_of_forall F keep h]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree he)
  · push Not at h
    rw [zeroOut_monomial_of_exists F keep h]
    simp

/-- Apply an algebra map `ρ` to every bottom polynomial of a depth-4 circuit. -/
noncomputable def restrictCircuit {F : Type} [CommSemiring F] {N : Nat}
    (ρ : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F) (C : SigmaPiSigmaPi F N) :
    SigmaPiSigmaPi F N :=
  ⟨C.gates.map fun G => ⟨G.coeff, G.factors.map ρ⟩⟩

/-- The restricted circuit computes the image of the original polynomial. -/
theorem restrictCircuit_eval {F : Type} [CommSemiring F] {N : Nat}
    (ρ : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F) (C : SigmaPiSigmaPi F N) :
    (restrictCircuit ρ C).eval = ρ C.eval := by
  unfold restrictCircuit SigmaPiSigmaPi.eval
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun G _ => ?_
  simp only [Function.comp, SPSPGate.eval, map_mul, map_list_prod, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq]

/-- Restriction preserves the top fan-in. -/
theorem restrictCircuit_size {F : Type} [CommSemiring F] {N : Nat}
    (ρ : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F) (C : SigmaPiSigmaPi F N) :
    (restrictCircuit ρ C).size = C.size := by
  simp [restrictCircuit, SigmaPiSigmaPi.size]

/-- A degree-non-increasing restriction preserves the degree-sum bounds `HasDegSumBounds d t`. -/
theorem restrictCircuit_hasDegSumBounds {F : Type} [CommSemiring F] {N : Nat}
    {ρ : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F}
    (hρ : ∀ Q, (ρ Q).totalDegree ≤ Q.totalDegree) {C : SigmaPiSigmaPi F N} {d t : Nat}
    (hC : C.HasDegSumBounds d t) : (restrictCircuit ρ C).HasDegSumBounds d t := by
  intro G hG
  simp only [restrictCircuit, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  obtain ⟨h1, h2⟩ := hC G₀ hG₀
  refine ⟨fun Q hQ => ?_, ?_⟩
  · simp only [List.mem_map] at hQ
    obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
    exact (hρ Q₀).trans (h1 Q₀ hQ₀)
  · simp only [List.map_map]
    exact (List.sum_le_sum fun Q _ => hρ Q).trans h2

/-- A degree-non-increasing restriction preserves the fan-in and degree bounds `HasBounds a t`. -/
theorem restrictCircuit_hasBounds {F : Type} [CommSemiring F] {N : Nat}
    {ρ : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin N) F}
    (hρ : ∀ Q, (ρ Q).totalDegree ≤ Q.totalDegree) {C : SigmaPiSigmaPi F N} {a t : Nat}
    (hC : C.HasBounds a t) : (restrictCircuit ρ C).HasBounds a t := by
  intro G hG
  simp only [restrictCircuit, List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  obtain ⟨h1, h2⟩ := hC G₀ hG₀
  refine ⟨by simpa using h1, fun Q hQ => ?_⟩
  simp only [List.mem_map] at hQ
  obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
  exact (hρ Q₀).trans (h2 Q₀ hQ₀)

/-! ## Section 2: The block-diagonal restriction of `IMM_{n,d}` -/

/-- Block parameters for degree `d`: `m ≥ 1` blocks of length `h + 1`, followed by at least one
further layer (`m (h + 1) + 1 ≤ d`). -/
structure BlockParams (d : Nat) where
  -- Number of blocks, which is also the derivative order.
  m : Nat
  -- Number of diagonal layers in each block.
  h : Nat
  -- There is at least one block.
  one_le_m : 1 ≤ m
  -- The blocks and one further layer fit into the `d` layers.
  le_d : m * (h + 1) + 1 ≤ d

/-- Layer `p` stays generic: either `p` is a block start `β (h + 1)` with `β < m`, or `p` is the
last layer. -/
def IsFullPos {d : Nat} (P : BlockParams d) (p : Fin d) : Prop :=
  (p.val % (P.h + 1) = 0 ∧ p.val < P.m * (P.h + 1)) ∨ p.val + 1 = d

/-- `IsFullPos` is decidable. -/
instance {d : Nat} (P : BlockParams d) (p : Fin d) : Decidable (IsFullPos P p) := by
  unfold IsFullPos
  infer_instance

/-- The kept variables: all variables of generic layers, and the diagonal variables of the other
layers. -/
def KeepVar {n d : Nat} (P : BlockParams d) (v : Fin (d * (n * n))) : Prop :=
  ∃ p : Fin d, ∃ i j : Fin n, v = immVar p i j ∧ (IsFullPos P p ∨ i = j)

/-- `x^{(p)}_{i,j}` is kept iff layer `p` is generic or `i = j`. -/
theorem keepVar_immVar {n d : Nat} (P : BlockParams d) (p : Fin d) (i j : Fin n) :
    KeepVar P (immVar p i j) ↔ IsFullPos P p ∨ i = j := by
  constructor
  · rintro ⟨p', i', j', he, hk⟩
    obtain ⟨rfl, rfl, rfl⟩ := immVar_inj.mp he
    exact hk
  · intro hk
    exact ⟨p, i, j, rfl, hk⟩

/-- The block-diagonal restriction `ρ_P`. -/
noncomputable def blockRestrict (F : Type) [CommSemiring F] (n : Nat) {d : Nat}
    (P : BlockParams d) : MvPolynomial (Fin (d * (n * n))) F →ₐ[F] MvPolynomial (Fin (d * (n * n))) F :=
  zeroOut F (KeepVar P)

/-- A path is **diagonal-respecting** if it keeps its index on every restricted layer. -/
def GoodDiag {n d : Nat} (P : BlockParams d) (π : Fin (d + 1) → Fin n) : Prop :=
  ∀ p : Fin d, IsFullPos P p ∨ π p.castSucc = π p.succ

/-- `GoodDiag` is decidable. -/
instance {n d : Nat} (P : BlockParams d) (π : Fin (d + 1) → Fin n) : Decidable (GoodDiag P π) := by
  unfold GoodDiag
  infer_instance

/-- The support of a path monomial is the set of its path variables. -/
theorem mem_support_pathExp {n d : Nat} (π : Fin (d + 1) → Fin n) (v : Fin (d * (n * n))) :
    v ∈ (pathExp π).support ↔ ∃ p : Fin d, v = pathVar π p := by
  rw [Finsupp.mem_support_iff]
  obtain ⟨p, i, j, rfl⟩ := exists_immVar v
  rw [pathExp_apply]
  constructor
  · intro hne
    have h : π p.castSucc = i ∧ π p.succ = j := by
      by_contra hc
      exact hne (ite_eq_right hc)
    exact ⟨p, by rw [pathVar, h.1, h.2]⟩
  · rintro ⟨p', hp'⟩
    rw [pathVar, immVar_inj] at hp'
    obtain ⟨rfl, rfl, rfl⟩ := hp'
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact one_ne_zero

/-- The restriction keeps the monomial of a diagonal-respecting path. -/
theorem blockRestrict_pathMono_of_good (F : Type) [CommSemiring F] (n : Nat) {d : Nat}
    (P : BlockParams d) {π : Fin (d + 1) → Fin n} (hg : GoodDiag P π) (c : F) :
    blockRestrict F n P (MvPolynomial.monomial (pathExp π) c) =
      MvPolynomial.monomial (pathExp π) c := by
  refine zeroOut_monomial_of_forall F _ (fun v hv => ?_) c
  obtain ⟨p, rfl⟩ := (mem_support_pathExp π v).mp hv
  exact (keepVar_immVar P p _ _).mpr (hg p)

/-- The restriction kills the monomial of a path that leaves the diagonal on a restricted
layer. -/
theorem blockRestrict_pathMono_of_not_good (F : Type) [CommSemiring F] (n : Nat) {d : Nat}
    (P : BlockParams d) {π : Fin (d + 1) → Fin n} (hg : ¬ GoodDiag P π) (c : F) :
    blockRestrict F n P (MvPolynomial.monomial (pathExp π) c) = 0 := by
  refine zeroOut_monomial_of_exists F _ ?_ c
  unfold GoodDiag at hg
  push Not at hg
  obtain ⟨p, hp1, hp2⟩ := hg
  refine ⟨pathVar π p, (mem_support_pathExp π _).mpr ⟨p, rfl⟩, ?_⟩
  rw [pathVar, keepVar_immVar]
  rintro (h | h)
  · exact hp1 h
  · exact hp2 h

/-- The **block-restricted `IMM`** polynomial `g_P = ρ_P(IMM_{n,d})`. -/
noncomputable def gPoly (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) : MvPolynomial (Fin (d * (n * n))) F :=
  blockRestrict F n P (immPoly F n d)

/-- `g_P` is the sum of the monomials of the diagonal-respecting `IMM` paths. -/
theorem gPoly_eq_sum (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) :
    gPoly F n P =
      ∑ π : Fin (d + 1) → Fin n,
        if IsIMMPath π ∧ GoodDiag P π then MvPolynomial.monomial (pathExp π) (1 : F) else 0 := by
  rw [gPoly, immPoly_eq_sum_paths, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsIMMPath π
  · by_cases hg : GoodDiag P π
    · rw [ite_eq_left hπ, ite_eq_left ⟨hπ, hg⟩, blockRestrict_pathMono_of_good F n P hg]
    · rw [ite_eq_left hπ, ite_eq_right (fun h => hg h.2),
        blockRestrict_pathMono_of_not_good F n P hg]
  · rw [ite_eq_right hπ, ite_eq_right (fun h => hπ h.1), map_zero]

/-- Coefficient formula for `g_P`. -/
theorem coeff_gPoly (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) (ν : Fin (d * (n * n)) →₀ ℕ) :
    (gPoly F n P).coeff ν =
      ∑ π : Fin (d + 1) → Fin n,
        if (IsIMMPath π ∧ GoodDiag P π) ∧ pathExp π = ν then (1 : F) else 0 := by
  rw [gPoly_eq_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hπ : IsIMMPath π ∧ GoodDiag P π
  · rw [ite_eq_left hπ, MvPolynomial.coeff_monomial]
    by_cases he : pathExp π = ν
    · rw [ite_eq_left he, ite_eq_left ⟨hπ, he⟩]
    · rw [ite_eq_right he, ite_eq_right (fun h => he h.2)]
  · rw [ite_eq_right hπ, ite_eq_right (fun h => hπ h.1)]
    rfl

/-- The coefficient of the monomial of a diagonal-respecting `IMM` path in `g_P` is `1`. -/
theorem coeff_gPoly_pathExp (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) {π : Fin (d + 1) → Fin n} (hπ : IsIMMPath π) (hg : GoodDiag P π) :
    (gPoly F n P).coeff (pathExp π) = 1 := by
  rw [coeff_gPoly, Finset.sum_eq_single π]
  · rw [ite_eq_left ⟨⟨hπ, hg⟩, rfl⟩]
  · intro π' _ hne
    rw [ite_eq_right]
    rintro ⟨⟨hπ', _⟩, he⟩
    exact hne (pathExp_injective (hπ'.1.trans hπ.1.symm) he)
  · intro h
    exact absurd (Finset.mem_univ π) h

/-- Coefficients of `g_P` vanish off the monomials of diagonal-respecting `IMM` paths. -/
theorem coeff_gPoly_eq_zero (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) {ν : Fin (d * (n * n)) →₀ ℕ}
    (hν : ∀ π : Fin (d + 1) → Fin n, IsIMMPath π → GoodDiag P π → pathExp π ≠ ν) :
    (gPoly F n P).coeff ν = 0 := by
  rw [coeff_gPoly]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [ite_eq_right]
  rintro ⟨⟨hπ, hg⟩, he⟩
  exact hν π hπ hg he

/-! ## Section 3: Block paths and the monomial derivative family -/

/-- Block index of path position `q`: `min ((q - 1) / (h + 1)) (m - 1)`. -/
def blockIdx {d : Nat} (P : BlockParams d) (q : Nat) : Nat :=
  min ((q - 1) / (P.h + 1)) (P.m - 1)

/-- The block index is a valid block. -/
theorem blockIdx_lt {d : Nat} (P : BlockParams d) (q : Nat) : blockIdx P q < P.m := by
  have := P.one_le_m
  unfold blockIdx
  omega

/-- The **block path** of `σ : Fin m → Fin n`: index `0` at both ends, and index `σ β` on the
interior positions of block `β` (the last block extends to the end). -/
def blockPath {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n) :
    Fin (d + 1) → Fin n :=
  fun q => if q.val = 0 ∨ q.val = d then 0 else σ ⟨blockIdx P q.val, blockIdx_lt P q.val⟩

/-- Positions `β (h + 1) + r + 1` with `r ≤ h` lie strictly inside the layer range. -/
theorem block_pos_lt {d : Nat} (P : BlockParams d) (β : Fin P.m) {r : Nat} (hr : r ≤ P.h) :
    β.val * (P.h + 1) + r + 1 < d := by
  have h1 : (β.val + 1) * (P.h + 1) ≤ P.m * (P.h + 1) := Nat.mul_le_mul_right _ β.isLt
  have h2 := P.le_d
  rw [Nat.succ_mul] at h1
  omega

/-- The block index of a position inside block `β` is `β`. -/
theorem blockIdx_block {d : Nat} (P : BlockParams d) (β : Fin P.m) {r : Nat} (hr : r ≤ P.h) :
    blockIdx P (β.val * (P.h + 1) + r + 1) = β.val := by
  have hb : 0 < P.h + 1 := Nat.succ_pos _
  have hdiv : (β.val * (P.h + 1) + r + 1 - 1) / (P.h + 1) = β.val := by
    rw [show β.val * (P.h + 1) + r + 1 - 1 = r + β.val * (P.h + 1) by omega,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
  have hβ := β.isLt
  unfold blockIdx
  rw [hdiv]
  omega

/-- The block path takes the value `σ β` inside block `β`. -/
theorem blockPath_block {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n)
    (β : Fin P.m) {r : Nat} (hr : r ≤ P.h) (hq : β.val * (P.h + 1) + r + 1 < d + 1) :
    blockPath P σ ⟨β.val * (P.h + 1) + r + 1, hq⟩ = σ β := by
  have hlt := block_pos_lt P β hr
  unfold blockPath
  rw [ite_eq_right (by simp only; omega)]
  congr 1
  exact Fin.ext (blockIdx_block P β hr)

/-- Block paths are `IMM` paths. -/
theorem blockPath_isIMMPath {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n) :
    IsIMMPath (blockPath P σ) := by
  refine ⟨?_, ?_⟩
  · unfold blockPath
    exact ite_eq_left (Or.inl (by simp))
  · unfold blockPath
    exact ite_eq_left (Or.inr (by simp))

/-- If `p % b ≠ 0` then `(p - 1) / b = p / b`. -/
theorem pred_div_eq_of_mod_ne {p b : Nat} (hb : 0 < b) (hp : p % b ≠ 0) :
    (p - 1) / b = p / b := by
  have hdm := Nat.div_add_mod p b
  have hlt := Nat.mod_lt p hb
  have h2 : p - 1 = b * (p / b) + (p % b - 1) := by
    generalize b * (p / b) = X at hdm ⊢
    omega
  rw [h2, Nat.mul_add_div hb, Nat.div_eq_of_lt (show p % b - 1 < b by omega), add_zero]

/-- Block paths are diagonal-respecting. -/
theorem blockPath_goodDiag {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n) :
    GoodDiag P (blockPath P σ) := by
  intro p
  by_cases hf : IsFullPos P p
  · exact Or.inl hf
  · right
    unfold IsFullPos at hf
    push Not at hf
    obtain ⟨hf1, hf2⟩ := hf
    have hb : 0 < P.h + 1 := Nat.succ_pos _
    have hm := P.one_le_m
    have hmb : 1 ≤ P.m * (P.h + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hp0 : p.val ≠ 0 := by
      intro h0
      have := hf1 (by rw [h0, Nat.zero_mod])
      omega
    have hpd := p.isLt
    have hidx : blockIdx P p.val = blockIdx P (p.val + 1) := by
      unfold blockIdx
      rw [Nat.add_sub_cancel]
      by_cases hmod : p.val % (P.h + 1) = 0
      · have hge := hf1 hmod
        have h1 : P.m ≤ p.val / (P.h + 1) := (Nat.le_div_iff_mul_le hb).mpr hge
        have h2 : P.m - 1 ≤ (p.val - 1) / (P.h + 1) := by
          refine (Nat.le_div_iff_mul_le hb).mpr ?_
          have : (P.m - 1) * (P.h + 1) + (P.h + 1) = P.m * (P.h + 1) := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
          omega
        omega
      · rw [pred_div_eq_of_mod_ne hb hmod]
    unfold blockPath
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    exact Fin.ext hidx

/-- The block-start layer `β (h + 1)` of block `β`. -/
def blockStart {d : Nat} (P : BlockParams d) (β : Fin P.m) : Fin d :=
  ⟨β.val * (P.h + 1), by have := block_pos_lt P β (Nat.zero_le _); omega⟩

/-- The block path enters block `β` with index `σ β`. -/
theorem blockPath_blockStart_succ {n d : Nat} [NeZero n] (P : BlockParams d)
    (σ : Fin P.m → Fin n) (β : Fin P.m) :
    blockPath P σ (blockStart P β).succ = σ β := by
  have := blockPath_block P σ β (Nat.zero_le P.h)
    (by have := block_pos_lt P β (Nat.zero_le P.h); omega)
  simpa [blockStart] using this

/-- **Uniqueness of block paths:** a diagonal-respecting `IMM` path that enters every block `β`
with index `σ β` is the block path of `σ`. -/
theorem blockPath_unique {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n)
    {π : Fin (d + 1) → Fin n} (hπ : IsIMMPath π) (hg : GoodDiag P π)
    (hσ : ∀ β : Fin P.m, π (blockStart P β).succ = σ β) : π = blockPath P σ := by
  funext q
  obtain ⟨q, hq⟩ := q
  induction q with
  | zero =>
      have h0 : (⟨0, hq⟩ : Fin (d + 1)) = 0 := rfl
      rw [h0, hπ.1, (blockPath_isIMMPath P σ).1]
  | succ q ih =>
      have hqd : q < d := by omega
      have ih' := ih (by omega)
      let p : Fin d := ⟨q, hqd⟩
      by_cases hlast : q + 1 = d
      · have hl : (⟨q + 1, hq⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hlast])
        rw [hl, hπ.2, (blockPath_isIMMPath P σ).2]
      · by_cases hstart : q % (P.h + 1) = 0 ∧ q < P.m * (P.h + 1)
        · have hb : 0 < P.h + 1 := Nat.succ_pos _
          let β : Fin P.m := ⟨q / (P.h + 1), (Nat.div_lt_iff_lt_mul hb).mpr hstart.2⟩
          have hqβ : q / (P.h + 1) * (P.h + 1) = q :=
            Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hstart.1)
          have hs := hσ β
          have e1 : (blockStart P β).succ = ⟨q + 1, hq⟩ := Fin.ext (by simp [blockStart, β, hqβ])
          rw [e1] at hs
          rw [hs, ← blockPath_blockStart_succ P σ β, e1]
        · have hnf : ¬ IsFullPos P p := by
            unfold IsFullPos
            rintro (h | h)
            · exact hstart h
            · exact hlast h
          have h1 := (hg p).resolve_left hnf
          have h2 := (blockPath_goodDiag P σ p).resolve_left hnf
          calc π ⟨q + 1, hq⟩ = π p.succ := rfl
            _ = π p.castSucc := h1.symm
            _ = blockPath P σ ⟨q, by omega⟩ := ih'
            _ = blockPath P σ p.succ := h2

/-- `q` is a block-start layer. -/
def IsStart {d : Nat} (P : BlockParams d) (p : Fin d) : Prop :=
  ∃ β : Fin P.m, blockStart P β = p

/-- `IsStart` is decidable. -/
instance {d : Nat} (P : BlockParams d) (p : Fin d) : Decidable (IsStart P p) := by
  unfold IsStart
  infer_instance

/-- The derivative set of `σ`: the path variables of `blockPath P σ` at the `m` block starts. -/
noncomputable def derivSet {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n) :
    Finset (Fin (d * (n * n))) :=
  (Finset.univ.filter (IsStart P)).image (pathVar (blockPath P σ))

/-- The lead set of `σ`: the remaining path variables of `blockPath P σ`. -/
noncomputable def leadSet {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n) :
    Finset (Fin (d * (n * n))) :=
  (Finset.univ.filter (fun p => ¬ IsStart P p)).image (pathVar (blockPath P σ))

/-- Path variables at distinct layers are distinct. -/
theorem pathVar_injective {n d : Nat} (π : Fin (d + 1) → Fin n) :
    Function.Injective (pathVar π) := fun _ _ h => (immVar_inj.mp h).1

/-- A path monomial splits along any predicate on layers. -/
theorem pathExp_split {n d : Nat} (π : Fin (d + 1) → Fin n) (Pr : Fin d → Prop)
    [DecidablePred Pr] :
    pathExp π = subsetMono ((Finset.univ.filter Pr).image (pathVar π)) +
      subsetMono ((Finset.univ.filter (fun p => ¬ Pr p)).image (pathVar π)) := by
  rw [pathExp, ← Finset.sum_filter_add_sum_filter_not Finset.univ Pr]
  congr 1
  · rw [subsetMono, Finset.sum_image fun x _ y _ h => pathVar_injective π h]
  · rw [subsetMono, Finset.sum_image fun x _ y _ h => pathVar_injective π h]

/-- The block-path monomial is `x^{derivSet} · x^{leadSet}`. -/
theorem pathExp_blockPath {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n) :
    pathExp (blockPath P σ) = subsetMono (derivSet P σ) + subsetMono (leadSet P σ) :=
  pathExp_split _ _

/-- The derivative and lead sets are disjoint. -/
theorem disjoint_derivSet_leadSet {n d : Nat} [NeZero n] (P : BlockParams d)
    (σ : Fin P.m → Fin n) : Disjoint (derivSet P σ) (leadSet P σ) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [derivSet, leadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv hv'
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨p', hp', he⟩ := hv'
  exact hp' (pathVar_injective _ he ▸ hp)

/-- Block starts are pairwise distinct. -/
theorem blockStart_injective {d : Nat} (P : BlockParams d) : Function.Injective (blockStart P) := by
  intro β β' h
  have h1 : β.val * (P.h + 1) = β'.val * (P.h + 1) := congrArg Fin.val h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h1)

/-- There are exactly `m` derivative variables. -/
theorem derivSet_card {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n) :
    (derivSet P σ).card = P.m := by
  rw [derivSet, Finset.card_image_of_injective _ (pathVar_injective _)]
  have hS : Finset.univ.filter (IsStart P) = Finset.univ.image (blockStart P) := by
    ext p
    simp [IsStart]
  rw [hS, Finset.card_image_of_injective _ (blockStart_injective P), Finset.card_univ,
    Fintype.card_fin]

/-- If an `IMM` path monomial is divisible by `x^{derivSet P σ}`, the path enters every block `β`
with index `σ β`. -/
theorem enters_of_pathExp_eq {n d : Nat} [NeZero n] (P : BlockParams d) (σ : Fin P.m → Fin n)
    {π : Fin (d + 1) → Fin n} {μ : Fin (d * (n * n)) →₀ ℕ}
    (he : pathExp π = μ + subsetMono (derivSet P σ)) (β : Fin P.m) :
    π (blockStart P β).succ = σ β := by
  have hmem : pathVar (blockPath P σ) (blockStart P β) ∈ derivSet P σ := by
    simp only [derivSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨blockStart P β, ⟨β, rfl⟩, rfl⟩
  have h1 : pathExp π (pathVar (blockPath P σ) (blockStart P β)) ≠ 0 := by
    rw [he, Finsupp.add_apply, subsetMono_apply, ite_eq_left hmem]
    omega
  rw [pathVar, pathExp_apply] at h1
  have h2 : π (blockStart P β).castSucc = blockPath P σ (blockStart P β).castSucc ∧
      π (blockStart P β).succ = blockPath P σ (blockStart P β).succ := by
    by_contra hc
    exact h1 (ite_eq_right hc)
  rw [h2.2, blockPath_blockStart_succ]

/-- **The derivative identity:** over every commutative semiring,
`∂_{derivSet P σ} g_P = x^{leadSet P σ}`. -/
theorem subsetPDeriv_gPoly (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) (σ : Fin P.m → Fin n) :
    subsetPDeriv (derivSet P σ) (gPoly F n P) =
      MvPolynomial.monomial (subsetMono (leadSet P σ)) (1 : F) := by
  ext μ
  rw [subsetPDeriv_coeff, MvPolynomial.coeff_monomial]
  have hsplit := pathExp_blockPath P σ
  by_cases hμ : subsetMono (leadSet P σ) = μ
  · subst hμ
    rw [ite_eq_left rfl, add_comm, ← hsplit,
      coeff_gPoly_pathExp F n P (blockPath_isIMMPath P σ) (blockPath_goodDiag P σ), one_mul]
    refine Finset.prod_eq_one fun i hi => ?_
    have hz : subsetMono (leadSet P σ) i = 0 := by
      rw [subsetMono_apply, ite_eq_right (Finset.disjoint_left.mp
        (disjoint_derivSet_leadSet P σ) hi)]
    rw [hz]
    simp
  · rw [ite_eq_right hμ, coeff_gPoly_eq_zero, zero_mul]
    intro π hπ hg he
    have hπσ := blockPath_unique P σ hπ hg (enters_of_pathExp_eq P σ he)
    subst hπσ
    apply hμ
    rw [hsplit, add_comm] at he
    exact add_right_cancel he

/-! ## Section 4: Lead-set distances and the shifted-PD lower bound -/

/-- Number of blocks on which `σ` and `τ` differ. -/
def diffCount {m n : Nat} (σ τ : Fin m → Fin n) : Nat :=
  (Finset.univ.filter fun β => σ β ≠ τ β).card

/-- Division with remainder is injective: `β b + r = β' b + r'` with `r, r' < b` forces
`β = β'` and `r = r'`. -/
theorem blk_inj {b β β' r r' : Nat} (hr : r < b) (hr' : r' < b)
    (he : β * b + r = β' * b + r') : β = β' ∧ r = r' := by
  have hb : 0 < b := by omega
  have h1 : (r + β * b) / b = β := by
    rw [Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hr, zero_add]
  have h2 : (r' + β' * b) / b = β' := by
    rw [Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hr', zero_add]
  have hββ : β = β' := by rw [← h1, ← h2, add_comm r, add_comm r', he]
  subst hββ
  exact ⟨rfl, by omega⟩

/-- The interior layer `β (h + 1) + r + 1` (`r < h`) of block `β`. -/
def innerPos {d : Nat} (P : BlockParams d) (β : Fin P.m) (r : Fin P.h) : Fin d :=
  ⟨β.val * (P.h + 1) + r.val + 1, block_pos_lt P β (Nat.le_of_lt r.isLt)⟩

/-- Interior layers are not block starts. -/
theorem innerPos_not_start {d : Nat} (P : BlockParams d) (β : Fin P.m) (r : Fin P.h) :
    ¬ IsStart P (innerPos P β r) := by
  rintro ⟨β', h⟩
  have h1 : β'.val * (P.h + 1) + 0 = β.val * (P.h + 1) + (r.val + 1) := by
    have := congrArg Fin.val h
    simp only [blockStart, innerPos] at this
    omega
  have := (blk_inj (Nat.succ_pos _) (by have := r.isLt; omega) h1).2
  omega

/-- **Lead-set distance:** `h · #{β | σ β ≠ τ β} ≤ |leadSet τ \ leadSet σ|`. -/
theorem leadSet_sdiff_card_ge {n d : Nat} [NeZero n] (P : BlockParams d)
    (σ τ : Fin P.m → Fin n) :
    P.h * diffCount σ τ ≤ (leadSet P τ \ leadSet P σ).card := by
  classical
  let D := Finset.univ.filter fun β : Fin P.m => σ β ≠ τ β
  let f : Fin P.m × Fin P.h → Fin (d * (n * n)) := fun x => pathVar (blockPath P τ) (innerPos P x.1 x.2)
  have hval : ∀ (ρ : Fin P.m → Fin n) (β : Fin P.m) (r : Fin P.h),
      blockPath P ρ (innerPos P β r).castSucc = ρ β := by
    intro ρ β r
    have := blockPath_block P ρ β (Nat.le_of_lt r.isLt)
      (by have := block_pos_lt P β (Nat.le_of_lt r.isLt); omega)
    simpa [innerPos] using this
  have hinj : Set.InjOn f ↑(D ×ˢ (Finset.univ : Finset (Fin P.h))) := by
    rintro ⟨β, r⟩ _ ⟨β', r'⟩ _ h
    have hp := pathVar_injective _ h
    have h1 : β.val * (P.h + 1) + r.val = β'.val * (P.h + 1) + r'.val := by
      have := congrArg Fin.val hp
      simp only [innerPos] at this
      omega
    obtain ⟨hb, hr⟩ := blk_inj (by have := r.isLt; omega) (by have := r'.isLt; omega) h1
    exact Prod.ext (Fin.ext hb) (Fin.ext hr)
  have hsub : (D ×ˢ (Finset.univ : Finset (Fin P.h))).image f ⊆ leadSet P τ \ leadSet P σ := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv
    obtain ⟨⟨β, r⟩, hβ, rfl⟩ := hv
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · simp only [leadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨innerPos P β r, innerPos_not_start P β r, rfl⟩
    · simp only [leadSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and]
      intro p _ he
      have he' : immVar p (blockPath P σ p.castSucc) (blockPath P σ p.succ) =
          immVar (innerPos P β r) (blockPath P τ (innerPos P β r).castSucc)
            (blockPath P τ (innerPos P β r).succ) := he
      obtain ⟨rfl, h2, _⟩ := immVar_inj.mp he'
      rw [hval, hval] at h2
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      exact hβ h2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ,
    Fintype.card_fin] at hcard
  rw [mul_comm]
  exact hcard

/-- Generating bound: `∑_τ Q^{diffCount σ τ} ≤ (1 + n Q)^m` for `Q ≥ 0`. -/
theorem sum_pow_diffCount_le {m n : Nat} (Q : ℚ) (hQ : 0 ≤ Q) (σ : Fin m → Fin n) :
    (∑ τ : Fin m → Fin n, Q ^ diffCount σ τ) ≤ (1 + (n : ℚ) * Q) ^ m := by
  classical
  have hterm : ∀ τ : Fin m → Fin n,
      Q ^ diffCount σ τ = ∏ β : Fin m, (if σ β ≠ τ β then Q else 1) := by
    intro τ
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (β : Fin m) (v : Fin n) => if σ β ≠ v then Q else 1)]
  have hinner : ∀ β : Fin m, (∑ v : Fin n, if σ β ≠ v then Q else 1) ≤ 1 + (n : ℚ) * Q := by
    intro β
    calc (∑ v : Fin n, if σ β ≠ v then Q else 1)
        ≤ ∑ v : Fin n, ((if σ β = v then (1 : ℚ) else 0) + Q) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : σ β = v
          · rw [ite_eq_right (not_not.mpr hv), ite_eq_left hv]
            linarith
          · rw [ite_eq_left hv, ite_eq_right hv]
            linarith
      _ = 1 + (n : ℚ) * Q := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (∏ β : Fin m, ∑ v : Fin n, if σ β ≠ v then Q else 1)
      ≤ ∏ _β : Fin m, (1 + (n : ℚ) * Q) :=
        Finset.prod_le_prod₀ (fun β _ => Finset.sum_nonneg fun v _ => by split_ifs <;> linarith)
          fun β _ => hinner β
    _ = (1 + (n : ℚ) * Q) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A monomial `x^e` with coefficient `1` has lex-leading monomial `e` (for any order). -/
theorem isOrderLeading_monomial {F : Type} [CommSemiring F] [Nontrivial F] {N : Nat}
    (lt : (Fin N →₀ ℕ) → (Fin N →₀ ℕ) → Prop) (e : Fin N →₀ ℕ) :
    PNP.KayalShiftedPDDetPermLB.IsOrderLeading lt (MvPolynomial.monomial e (1 : F)) e := by
  refine ⟨?_, fun ν hν hne => ?_⟩
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    exact one_ne_zero
  · exact absurd (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)) hne

/-- **Shifted-PD lower bound for the block-restricted `IMM`:** for `N = d n²`, every field `F`,
and every shift `ℓ`, with `q = ℓ / (N + ℓ)`,
`n^m · C(N + ℓ, N) ≤ spdDim F m ℓ g_P · (1 + n q^h)^m`. -/
theorem spdDim_gPoly_lb (F : Type) [Field F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) (ℓ : Nat) :
    ((n : ℚ) ^ P.m) * (Nat.choose (d * (n * n) + ℓ) (d * (n * n)) : ℚ) ≤
      (spdDim F P.m ℓ (gPoly F n P) : ℚ) *
        (1 + (n : ℚ) * ((ℓ : ℚ) / (((d * (n * n) : ℕ) : ℚ) + ℓ)) ^ P.h) ^ P.m := by
  classical
  set N := d * (n * n) with hNdef
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hd1 : 1 ≤ d := by have := P.le_d; omega
  have hN : 1 ≤ N := by
    rw [hNdef]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  set q : ℚ := (ℓ : ℚ) / ((N : ℚ) + ℓ) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hqdef, div_le_one (by positivity)]
    have : (0 : ℚ) ≤ (N : ℚ) := by positivity
    linarith
  let A : (Fin P.m → Fin n) → Finset (Fin N →₀ ℕ) := fun σ =>
    (monosLE (Finset.univ : Finset (Fin N)) ℓ).image (fun μ => μ + subsetMono (leadSet P σ))
  set U := Finset.univ.biUnion A
  have hU_le_dim : U.card ≤ spdDim F P.m ℓ (gPoly F n P) := by
    let idx := (Finset.univ : Finset (Fin P.m → Fin n)) ×ˢ
      monosLE (Finset.univ : Finset (Fin N)) ℓ
    let gen : (Fin P.m → Fin n) × (Fin N →₀ ℕ) → MvPolynomial (Fin N) F :=
      fun p => MvPolynomial.monomial p.2 (1 : F) * subsetPDeriv (derivSet P p.1) (gPoly F n P)
    let lm : (Fin P.m → Fin n) × (Fin N →₀ ℕ) → (Fin N →₀ ℕ) :=
      fun p => p.2 + subsetMono (leadSet P p.1)
    have hU_eq : U = idx.image lm := by
      ext ν
      simp only [U, A, idx, lm, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product]
      constructor
      · rintro ⟨σ, μ, hμ, rfl⟩
        exact ⟨(σ, μ), hμ, rfl⟩
      · rintro ⟨⟨σ, μ⟩, hμ, rfl⟩
        exact ⟨σ, μ, hμ, rfl⟩
    rw [hU_eq]
    refine PNP.KayalShiftedPDDetPermLB.spdDim_ge_card_lexLeadingMonomials P.m ℓ (gPoly F n P)
      idx gen ?_ lm ?_
    · rintro ⟨σ, μ⟩ hp
      rw [Finset.mem_product, mem_monosLE] at hp
      exact monomial_mul_subsetPDeriv_mem_spdSpace hp.2.2 (derivSet_card P σ) _
    · rintro ⟨σ, μ⟩ _
      show PNP.KayalShiftedPDDetPermLB.IsLexLeading
        (MvPolynomial.monomial μ (1 : F) * subsetPDeriv (derivSet P σ) (gPoly F n P))
        (μ + subsetMono (leadSet P σ))
      rw [subsetPDeriv_gPoly, MvPolynomial.monomial_mul_monomial, one_mul]
      exact isOrderLeading_monomial _ _
  have hcs := PNP.KayalShiftedPDDetPermLB.finset_biUnion_card_cauchy_schwarz A
  set Cb : ℚ := (Nat.choose (N + ℓ) N : ℚ) with hCb
  have hCb_pos : 0 < Cb := by
    rw [hCb]
    exact_mod_cast Nat.choose_pos (by omega)
  have hcardA : ∀ σ, ((A σ).card : ℚ) = Cb := fun σ => by
    rw [PNP.KayalShiftedPDDetPermLB.card_shiftedCone _ ℓ]
  have hcard_pi : (Finset.univ : Finset (Fin P.m → Fin n)).card = n ^ P.m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsumA : (∑ σ : Fin P.m → Fin n, ((A σ).card : ℚ)) = (n : ℚ) ^ P.m * Cb := by
    simp_rw [hcardA]
    rw [Finset.sum_const, hcard_pi, nsmul_eq_mul, Nat.cast_pow]
  have hrow : ∀ σ : Fin P.m → Fin n,
      (∑ τ : Fin P.m → Fin n, (((A σ ∩ A τ).card : ℚ))) ≤
        Cb * (1 + (n : ℚ) * q ^ P.h) ^ P.m := by
    intro σ
    calc (∑ τ : Fin P.m → Fin n, (((A σ ∩ A τ).card : ℚ)))
        ≤ ∑ τ : Fin P.m → Fin n, Cb * q ^ (leadSet P τ \ leadSet P σ).card :=
          Finset.sum_le_sum fun τ _ =>
            PNP.KayalShiftedPDDetPermLB.card_shiftedCone_inter_le_rat hN (leadSet P σ)
              (leadSet P τ) ℓ
      _ ≤ ∑ τ : Fin P.m → Fin n, Cb * (q ^ P.h) ^ diffCount σ τ := by
          refine Finset.sum_le_sum fun τ _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hq0 hq1 (leadSet_sdiff_card_ge P σ τ)) hCb_pos.le
      _ = Cb * ∑ τ : Fin P.m → Fin n, (q ^ P.h) ^ diffCount σ τ := by rw [Finset.mul_sum]
      _ ≤ Cb * (1 + (n : ℚ) * q ^ P.h) ^ P.m :=
          mul_le_mul_of_nonneg_left (sum_pow_diffCount_le _ (by positivity) σ) hCb_pos.le
  have hsumInter : (∑ σ : Fin P.m → Fin n, ∑ τ : Fin P.m → Fin n, (((A σ ∩ A τ).card : ℚ))) ≤
      (n : ℚ) ^ P.m * Cb * (1 + (n : ℚ) * q ^ P.h) ^ P.m := by
    calc (∑ σ : Fin P.m → Fin n, ∑ τ : Fin P.m → Fin n, (((A σ ∩ A τ).card : ℚ)))
        ≤ ∑ _σ : Fin P.m → Fin n, Cb * (1 + (n : ℚ) * q ^ P.h) ^ P.m :=
          Finset.sum_le_sum fun σ _ => hrow σ
      _ = (n : ℚ) ^ P.m * Cb * (1 + (n : ℚ) * q ^ P.h) ^ P.m := by
          rw [Finset.sum_const, hcard_pi, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
  rw [hsumA] at hcs
  have hsumInter_nn : (0 : ℚ) ≤
      ∑ σ : Fin P.m → Fin n, ∑ τ : Fin P.m → Fin n, (((A σ ∩ A τ).card : ℚ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcomb : ((n : ℚ) ^ P.m * Cb) ^ 2 ≤
      (spdDim F P.m ℓ (gPoly F n P) : ℚ) * ((n : ℚ) ^ P.m * Cb * (1 + (n : ℚ) * q ^ P.h) ^ P.m) :=
    hcs.trans (mul_le_mul (by exact_mod_cast hU_le_dim) hsumInter hsumInter_nn (Nat.cast_nonneg _))
  have hfac_pos : (0 : ℚ) < (n : ℚ) ^ P.m * Cb := by
    have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
    positivity
  refine le_of_mul_le_mul_left ?_ hfac_pos
  calc (n : ℚ) ^ P.m * Cb * ((n : ℚ) ^ P.m * Cb) = ((n : ℚ) ^ P.m * Cb) ^ 2 := by ring
    _ ≤ (spdDim F P.m ℓ (gPoly F n P) : ℚ) *
          ((n : ℚ) ^ P.m * Cb * (1 + (n : ℚ) * q ^ P.h) ^ P.m) := hcomb
    _ = (n : ℚ) ^ P.m * Cb *
          ((spdDim F P.m ℓ (gPoly F n P) : ℚ) * (1 + (n : ℚ) * q ^ P.h) ^ P.m) := by ring

/-! ## Section 5: Parametric depth-4 lower-bound inequalities -/

/-- Restricting a circuit for `IMM_{n,d}` by `ρ_P` gives a circuit for `g_P`. -/
theorem restrict_eval_gPoly (F : Type) [CommSemiring F] (n : Nat) [NeZero n] {d : Nat}
    (P : BlockParams d) (C : SigmaPiSigmaPi F (d * (n * n))) (heval : C.eval = immPoly F n d) :
    (restrictCircuit (blockRestrict F n P) C).eval = gPoly F n P := by
  rw [restrictCircuit_eval, heval]
  rfl

/-- **Parametric lower bound, degree-sum-bounded (including homogeneous) `ΣΠΣΠ^{[t]}`:** every
`C` with `C.HasDegSumBounds d t` computing `IMM_{n,d}` satisfies, for every block choice `P` and
shift `ℓ`, `n^m · C(N + ℓ, N) ≤ s · max(1, C(2d/(t+1) + 1, m)) · C(N + ℓ + m(t - 1), N) ·
(1 + n (ℓ/(N + ℓ))^h)^m`, where `N = d n²` and `s = C.size`. -/
theorem flms_degSum_ineq (F : Type) [Field F] (n : Nat) [NeZero n] {d t : Nat}
    (P : BlockParams d) (C : SigmaPiSigmaPi F (d * (n * n))) (hC : C.HasDegSumBounds d t)
    (heval : C.eval = immPoly F n d) (ℓ : Nat) :
    ((n : ℚ) ^ P.m) * (Nat.choose (d * (n * n) + ℓ) (d * (n * n)) : ℚ) ≤
      ((C.size * (max 1 (Nat.choose (2 * d / (t + 1) + 1) P.m) *
          Nat.choose (d * (n * n) + ℓ + P.m * (t - 1)) (d * (n * n))) : ℕ) : ℚ) *
        (1 + (n : ℚ) * ((ℓ : ℚ) / (((d * (n * n) : ℕ) : ℚ) + ℓ)) ^ P.h) ^ P.m := by
  have hub := spdDim_degSum_depth4_le (restrictCircuit (blockRestrict F n P) C)
    (restrictCircuit_hasDegSumBounds (zeroOut_totalDegree_le F _) hC) P.m ℓ
  rw [restrict_eval_gPoly F n P C heval, restrictCircuit_size] at hub
  refine (spdDim_gPoly_lb F n P ℓ).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hub) (by positivity)

/-- **Parametric lower bound, `ΣΠ^{[a]}ΣΠ^{[t]}` (explicit product fan-in `a`):** the same
inequality as `flms_degSum_ineq` with `max(1, C(a, m))` in place of
`max(1, C(2d/(t+1) + 1, m))`. -/
theorem flms_fanin_ineq (F : Type) [Field F] (n : Nat) [NeZero n] {d a t : Nat}
    (P : BlockParams d) (C : SigmaPiSigmaPi F (d * (n * n))) (hC : C.HasBounds a t)
    (heval : C.eval = immPoly F n d) (ℓ : Nat) :
    ((n : ℚ) ^ P.m) * (Nat.choose (d * (n * n) + ℓ) (d * (n * n)) : ℚ) ≤
      ((C.size * (max 1 (Nat.choose a P.m) *
          Nat.choose (d * (n * n) + ℓ + P.m * (t - 1)) (d * (n * n))) : ℕ) : ℚ) *
        (1 + (n : ℚ) * ((ℓ : ℚ) / (((d * (n * n) : ℕ) : ℚ) + ℓ)) ^ P.h) ^ P.m := by
  have hub := spdDim_sigmaPiSigmaPi_le (restrictCircuit (blockRestrict F n P) C)
    (restrictCircuit_hasBounds (zeroOut_totalDegree_le F _) hC) P.m ℓ
  rw [restrict_eval_gPoly F n P C heval, restrictCircuit_size] at hub
  refine (spdDim_gPoly_lb F n P ℓ).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hub) (by positivity)

/-! ## Section 6: Choosing the shift and the `n^{Ω(d/t)}` lower bounds -/

/-- Shift-ratio bound: `C(N + ℓ + r, N) ≤ ((N + ℓ)/ℓ)^r · C(N + ℓ, N)` for `ℓ ≥ 1`. -/
theorem choose_shift_le_rat (N ℓ : Nat) (hℓ : 1 ≤ ℓ) : ∀ r : Nat,
    (Nat.choose (N + ℓ + r) N : ℚ) ≤ (((N : ℚ) + ℓ) / ℓ) ^ r * (Nat.choose (N + ℓ) N : ℚ)
  | 0 => by simp
  | r + 1 => by
      have ih := choose_shift_le_rat N ℓ hℓ r
      have hstep := Nat.choose_mul_succ_eq (N + ℓ + r) N
      rw [show N + ℓ + r + 1 - N = ℓ + r + 1 by omega] at hstep
      have hstepQ : (Nat.choose (N + ℓ + (r + 1)) N : ℚ) * ((ℓ : ℚ) + r + 1) =
          (Nat.choose (N + ℓ + r) N : ℚ) * ((N : ℚ) + ℓ + r + 1) := by
        have h := congrArg (Nat.cast : ℕ → ℚ) hstep
        push_cast at h
        rw [show N + ℓ + (r + 1) = N + ℓ + r + 1 by omega]
        linarith
      have hℓq : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
      have hden : (0 : ℚ) < (ℓ : ℚ) + r + 1 := by positivity
      have hN0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
      have hr0 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
      have hratio : ((N : ℚ) + ℓ + r + 1) ≤ (((N : ℚ) + ℓ) / ℓ) * ((ℓ : ℚ) + r + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hℓq]
        nlinarith
      have hC0 : (0 : ℚ) ≤ (Nat.choose (N + ℓ + r) N : ℚ) := Nat.cast_nonneg _
      have hQ0 : (0 : ℚ) ≤ ((N : ℚ) + ℓ) / ℓ := by positivity
      refine le_of_mul_le_mul_right ?_ hden
      calc (Nat.choose (N + ℓ + (r + 1)) N : ℚ) * ((ℓ : ℚ) + r + 1)
          = (Nat.choose (N + ℓ + r) N : ℚ) * ((N : ℚ) + ℓ + r + 1) := hstepQ
        _ ≤ (Nat.choose (N + ℓ + r) N : ℚ) * ((((N : ℚ) + ℓ) / ℓ) * ((ℓ : ℚ) + r + 1)) :=
            mul_le_mul_of_nonneg_left hratio hC0
        _ ≤ ((((N : ℚ) + ℓ) / ℓ) ^ r * (Nat.choose (N + ℓ) N : ℚ)) *
              ((((N : ℚ) + ℓ) / ℓ) * ((ℓ : ℚ) + r + 1)) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (((N : ℚ) + ℓ) / ℓ) ^ (r + 1) * (Nat.choose (N + ℓ) N : ℚ) * ((ℓ : ℚ) + r + 1) := by
            ring

/-- `((j + 1)/j)^j ≤ 3` in `ℚ`. -/
theorem succ_div_pow_le_three (j : Nat) : (((j : ℚ) + 1) / j) ^ j ≤ 3 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have h := PNP.KayalShiftedPDDetPermLB.add_one_pow_le_three_mul_pow j
    have hq : ((j : ℚ) + 1) ^ j ≤ 3 * (j : ℚ) ^ j := by exact_mod_cast h
    have hpos : (0 : ℚ) < (j : ℚ) ^ j := by positivity
    rw [div_pow, div_le_iff₀ hpos]
    exact hq

/-- **Choice of shift:** for `4 ≤ n ≤ N` and `h ≥ 1` there is `ℓ ≥ 1` with
`n ≤ ((N + ℓ)/ℓ)^h ≤ 3n`. -/
theorem exists_good_shift (N n h : Nat) (hn : 4 ≤ n) (hN : n ≤ N) (hh : 1 ≤ h) :
    ∃ ℓ : Nat, 1 ≤ ℓ ∧ (n : ℚ) ≤ (((N : ℚ) + ℓ) / ℓ) ^ h ∧
      (((N : ℚ) + ℓ) / ℓ) ^ h ≤ 3 * n := by
  classical
  let R : ℕ → ℚ := fun ℓ => (((N : ℚ) + ℓ) / ℓ) ^ h
  have hNh : 1 ≤ N * h := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hex : ∃ j : ℕ, R (j + 1) < n := by
    refine ⟨N * h - 1, ?_⟩
    have hj : ((N * h - 1 + 1 : ℕ) : ℚ) = (N : ℚ) * h := by
      rw [Nat.sub_add_cancel hNh]
      push_cast
      ring
    have hNq : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    have hhq : (0 : ℚ) < h := by exact_mod_cast hh
    have hval : ((N : ℚ) + (N : ℚ) * h) / ((N : ℚ) * h) = ((h : ℚ) + 1) / h := by
      field_simp
      ring
    show (((N : ℚ) + ((N * h - 1 + 1 : ℕ) : ℚ)) / ((N * h - 1 + 1 : ℕ) : ℚ)) ^ h < n
    rw [hj, hval]
    have h3 := succ_div_pow_le_three h
    have h3' : ((((h : ℚ) + 1) / h) ^ h) ≤ (((h : ℚ) + 1) / h) ^ h := le_rfl
    have hn4 : (4 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  set j₀ := Nat.find hex with hj₀
  have hspec : R (j₀ + 1) < n := Nat.find_spec hex
  have hmin : ∀ j < j₀, ¬ R (j + 1) < n := fun j hj => Nat.find_min hex hj
  have hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ h → (n : ℚ) ≤ R j := by
    intro j hj1 hjh
    have hjq : (0 : ℚ) < j := by exact_mod_cast hj1
    have hsplit : ((N : ℚ) + j) / j = 1 + (N : ℚ) / j := by
      rw [add_div, div_self hjq.ne', add_comm]
    have hbern := one_add_mul_le_pow (show (-2 : ℚ) ≤ (N : ℚ) / j by
      have : (0 : ℚ) ≤ (N : ℚ) / j := by positivity
      linarith) h
    have hhj : (N : ℚ) ≤ (h : ℚ) * ((N : ℚ) / j) := by
      rw [mul_div_assoc', le_div_iff₀ hjq]
      have : (j : ℚ) ≤ h := by exact_mod_cast hjh
      have : (0 : ℚ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hnN : (n : ℚ) ≤ N := by exact_mod_cast hN
    show (n : ℚ) ≤ (((N : ℚ) + j) / j) ^ h
    rw [hsplit]
    linarith
  have hhj₀ : h ≤ j₀ := by
    by_contra hlt
    push Not at hlt
    exact absurd hspec (not_lt.mpr (hsmall (j₀ + 1) (by omega) (by omega)))
  refine ⟨j₀, by omega, ?_, ?_⟩
  · have := hmin (j₀ - 1) (by omega)
    rw [not_lt, show j₀ - 1 + 1 = j₀ by omega] at this
    exact this
  · have hj₀q : (0 : ℚ) < j₀ := by exact_mod_cast (show 0 < j₀ by omega)
    have hbase : ((N : ℚ) + j₀) / j₀ ≤
        (((j₀ : ℚ) + 1) / j₀) * (((N : ℚ) + (j₀ + 1 : ℕ)) / (j₀ + 1 : ℕ)) := by
      have hj1 : (0 : ℚ) < ((j₀ + 1 : ℕ) : ℚ) := by positivity
      rw [div_mul_div_comm, div_le_div_iff₀ hj₀q (by positivity)]
      push_cast
      have : (0 : ℚ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase h
    rw [mul_pow] at hpow
    have hr1 : (1 : ℚ) ≤ ((j₀ : ℚ) + 1) / j₀ := by
      rw [le_div_iff₀ hj₀q]
      linarith
    have hfac : (((j₀ : ℚ) + 1) / j₀) ^ h ≤ 3 :=
      (pow_le_pow_right₀ hr1 hhj₀).trans (succ_div_pow_le_three j₀)
    have hR1 : R (j₀ + 1) ≤ n := hspec.le
    have hR0 : (0 : ℚ) ≤ R (j₀ + 1) := by positivity
    calc (((N : ℚ) + j₀) / j₀) ^ h
        ≤ (((j₀ : ℚ) + 1) / j₀) ^ h * R (j₀ + 1) := hpow
      _ ≤ 3 * n := mul_le_mul hfac hR1 hR0 (by norm_num)

/-- Final arithmetic: from the parametric inequality at a good shift `ℓ` with `h = 2t`, derive
`n^m ≤ 12^m · M² · s²`. -/
theorem final_arith {n N m t s M ℓ : Nat} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hlo : (n : ℚ) ≤ (((N : ℚ) + ℓ) / ℓ) ^ (2 * t))
    (hhi : (((N : ℚ) + ℓ) / ℓ) ^ (2 * t) ≤ 3 * n)
    (hineq : ((n : ℚ) ^ m) * (Nat.choose (N + ℓ) N : ℚ) ≤
      ((s * (M * Nat.choose (N + ℓ + m * (t - 1)) N) : ℕ) : ℚ) *
        (1 + (n : ℚ) * ((ℓ : ℚ) / ((N : ℚ) + ℓ)) ^ (2 * t)) ^ m) :
    n ^ m ≤ 12 ^ m * M ^ 2 * s ^ 2 := by
  set Q : ℚ := ((N : ℚ) + ℓ) / ℓ with hQdef
  have hℓq : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hQ1 : 1 ≤ Q := by
    rw [hQdef, le_div_iff₀ hℓq]
    have : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    linarith
  have hQ0 : 0 < Q := by linarith
  have hQh0 : 0 < Q ^ (2 * t) := by positivity
  have hq : (ℓ : ℚ) / ((N : ℚ) + ℓ) = Q⁻¹ := by rw [hQdef, inv_div]
  have hsmall : (n : ℚ) * ((ℓ : ℚ) / ((N : ℚ) + ℓ)) ^ (2 * t) ≤ 1 := by
    rw [hq, inv_pow, ← div_eq_mul_inv, div_le_one hQh0]
    exact hlo
  have hfac2 : (1 + (n : ℚ) * ((ℓ : ℚ) / ((N : ℚ) + ℓ)) ^ (2 * t)) ^ m ≤ 2 ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) m
  set Cb : ℚ := (Nat.choose (N + ℓ) N : ℚ) with hCb
  have hCb_pos : 0 < Cb := by
    rw [hCb]
    exact_mod_cast Nat.choose_pos (by omega)
  have hch := choose_shift_le_rat N ℓ hℓ (m * (t - 1))
  rw [← hQdef, ← hCb] at hch
  have hsM : (0 : ℚ) ≤ (s : ℚ) * M := by positivity
  have h1 : (n : ℚ) ^ m * Cb ≤ ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) * Cb := by
    refine hineq.trans ?_
    push_cast
    calc (s : ℚ) * ((M : ℚ) * (Nat.choose (N + ℓ + m * (t - 1)) N : ℚ)) *
          (1 + (n : ℚ) * ((ℓ : ℚ) / ((N : ℚ) + ℓ)) ^ (2 * t)) ^ m
        ≤ (s : ℚ) * ((M : ℚ) * (Q ^ (m * (t - 1)) * Cb)) * 2 ^ m := by
          refine mul_le_mul ?_ hfac2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ = ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) * Cb := by ring
  have h2 : (n : ℚ) ^ m ≤ (s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m :=
    le_of_mul_le_mul_right h1 hCb_pos
  have hQpow : Q ^ (m * (t - 1)) * Q ^ (m * (t - 1)) ≤ (3 * (n : ℚ)) ^ m := by
    rw [← pow_add, show m * (t - 1) + m * (t - 1) = (2 * (t - 1)) * m by ring, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    exact (pow_le_pow_right₀ hQ1 (by omega)).trans hhi
  have h3 : (n : ℚ) ^ m * (n : ℚ) ^ m ≤
      ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) * ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) :=
    mul_le_mul h2 h2 (by positivity) (by positivity)
  have h4 : ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) * ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) ≤
      ((s : ℚ) * M) ^ 2 * 4 ^ m * (3 * (n : ℚ)) ^ m := by
    have : ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) * ((s : ℚ) * M * Q ^ (m * (t - 1)) * 2 ^ m) =
        ((s : ℚ) * M) ^ 2 * 4 ^ m * (Q ^ (m * (t - 1)) * Q ^ (m * (t - 1))) := by
      rw [show (4 : ℚ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hQpow (by positivity)
  have h5 : (n : ℚ) ^ m * (n : ℚ) ^ m ≤ (n : ℚ) ^ m * (12 ^ m * (M : ℚ) ^ 2 * (s : ℚ) ^ 2) := by
    refine (h3.trans h4).trans (le_of_eq ?_)
    rw [mul_pow, show (12 : ℚ) ^ m = 4 ^ m * 3 ^ m by rw [← mul_pow]; norm_num]
    ring
  have h6 : (n : ℚ) ^ m ≤ 12 ^ m * (M : ℚ) ^ 2 * (s : ℚ) ^ 2 :=
    le_of_mul_le_mul_left h5 (by positivity)
  exact_mod_cast h6

/-- The block parameters `m = ⌊(d - 1)/(2t + 1)⌋`, `h = 2t` used for the clean bounds. -/
def stdParams (d t : Nat) (hd : 2 * t + 2 ≤ d) : BlockParams d where
  m := (d - 1) / (2 * t + 1)
  h := 2 * t
  one_le_m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  le_d := by
    have := Nat.div_mul_le_self (d - 1) (2 * t + 1)
    omega

/-- **FLMS-type lower bound, degree-sum-bounded (including homogeneous) `ΣΠΣΠ^{[t]}`:** over every
field, for `n ≥ 4`, `t ≥ 1`, `d ≥ 2t + 2` and `m = ⌊(d - 1)/(2t + 1)⌋`, every
`C : SigmaPiSigmaPi F (d n²)` with `C.HasDegSumBounds d t` computing `IMM_{n,d}` satisfies
`n^m ≤ 12^m · max(1, C(2d/(t+1) + 1, m))² · s²`. -/
theorem flms_imm_degSum_depth4_lb (F : Type) [Field F] {n d t : Nat} [NeZero n] (hn : 4 ≤ n)
    (ht : 1 ≤ t) (hd : 2 * t + 2 ≤ d) (C : SigmaPiSigmaPi F (d * (n * n)))
    (hC : C.HasDegSumBounds d t) (heval : C.eval = immPoly F n d) :
    n ^ ((d - 1) / (2 * t + 1)) ≤
      12 ^ ((d - 1) / (2 * t + 1)) *
        (max 1 (Nat.choose (2 * d / (t + 1) + 1) ((d - 1) / (2 * t + 1)))) ^ 2 * C.size ^ 2 := by
  set P := stdParams d t hd
  have hnN : n ≤ d * (n * n) := by
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have h2 : n * n ≤ d * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨ℓ, hℓ1, hlo, hhi⟩ := exists_good_shift (d * (n * n)) n (2 * t) hn hnN (by omega)
  have hineq := flms_degSum_ineq F n P C hC heval ℓ
  push_cast at hineq hlo hhi
  exact final_arith (by omega) hℓ1 (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    (by push_cast; exact hineq)

/-- **FLMS-type lower bound, `ΣΠ^{[a]}ΣΠ^{[t]}`:** under the same hypotheses with explicit product
fan-in `a` (no degree-sum assumption),
`n^m ≤ 12^m · max(1, C(a, m))² · s²`. -/
theorem flms_imm_fanin_depth4_lb (F : Type) [Field F] {n d a t : Nat} [NeZero n] (hn : 4 ≤ n)
    (ht : 1 ≤ t) (hd : 2 * t + 2 ≤ d) (C : SigmaPiSigmaPi F (d * (n * n)))
    (hC : C.HasBounds a t) (heval : C.eval = immPoly F n d) :
    n ^ ((d - 1) / (2 * t + 1)) ≤
      12 ^ ((d - 1) / (2 * t + 1)) * (max 1 (Nat.choose a ((d - 1) / (2 * t + 1)))) ^ 2 *
        C.size ^ 2 := by
  set P := stdParams d t hd
  have hnN : n ≤ d * (n * n) := by
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have h2 : n * n ≤ d * (n * n) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨ℓ, hℓ1, hlo, hhi⟩ := exists_good_shift (d * (n * n)) n (2 * t) hn hnN (by omega)
  have hineq := flms_fanin_ineq F n P C hC heval ℓ
  push_cast at hineq hlo hhi
  exact final_arith (by omega) hℓ1 (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    (by push_cast; exact hineq)

/-- `2d/(t+1) + 1 ≤ 4m + 4` for `m = ⌊(d - 1)/(2t + 1)⌋`. -/
theorem fanin_le_four_mul (d t : Nat) (hd : 1 ≤ d) :
    2 * d / (t + 1) + 1 ≤ 4 * ((d - 1) / (2 * t + 1)) + 4 := by
  set m := (d - 1) / (2 * t + 1)
  have h1 : d - 1 < m * (2 * t + 1) + (2 * t + 1) := Nat.lt_div_mul_add (by omega)
  have h2 : 2 * d / (t + 1) < 4 * m + 4 := by
    have h1' : d ≤ m * (2 * t + 1) + 2 * t + 1 := by omega
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith [h1']
  omega

/-- `max(1, C(a, k)) ≤ 2^a`. -/
theorem max_one_choose_le_two_pow (a k : Nat) : max 1 (Nat.choose a k) ≤ 2 ^ a :=
  max_le (Nat.one_le_two_pow) (Nat.choose_le_two_pow a k)

/-- **Explicit-constant lower bound:** under the hypotheses of `flms_imm_degSum_depth4_lb`,
`n^m ≤ 256 · 3072^m · s²` with `m = ⌊(d - 1)/(2t + 1)⌋`. -/
theorem flms_imm_degSum_depth4_lb_explicit (F : Type) [Field F] {n d t : Nat} [NeZero n]
    (hn : 4 ≤ n) (ht : 1 ≤ t) (hd : 2 * t + 2 ≤ d) (C : SigmaPiSigmaPi F (d * (n * n)))
    (hC : C.HasDegSumBounds d t) (heval : C.eval = immPoly F n d) :
    n ^ ((d - 1) / (2 * t + 1)) ≤ 256 * 3072 ^ ((d - 1) / (2 * t + 1)) * C.size ^ 2 := by
  set m := (d - 1) / (2 * t + 1)
  have hmain := flms_imm_degSum_depth4_lb F hn ht hd C hC heval
  have hM : (max 1 (Nat.choose (2 * d / (t + 1) + 1) m)) ^ 2 ≤ 256 * 256 ^ m := by
    have h1 := max_one_choose_le_two_pow (2 * d / (t + 1) + 1) m
    have h2 : 2 ^ (2 * d / (t + 1) + 1) ≤ 2 ^ (4 * m + 4) :=
      Nat.pow_le_pow_right (by norm_num) (fanin_le_four_mul d t (by omega))
    calc (max 1 (Nat.choose (2 * d / (t + 1) + 1) m)) ^ 2 ≤ (2 ^ (4 * m + 4)) ^ 2 :=
          Nat.pow_le_pow_left (h1.trans h2) 2
      _ = 256 * 256 ^ m := by
          rw [← pow_mul, show (4 * m + 4) * 2 = 8 * m + 8 by ring, pow_add, pow_mul]
          norm_num
          ring
  calc n ^ m ≤ 12 ^ m * (max 1 (Nat.choose (2 * d / (t + 1) + 1) m)) ^ 2 * C.size ^ 2 := hmain
    _ ≤ 12 ^ m * (256 * 256 ^ m) * C.size ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
    _ = 256 * 3072 ^ m * C.size ^ 2 := by
        rw [show (3072 : ℕ) = 12 * 256 by norm_num, mul_pow]
        ring

/-- **Clean `n^{Ω(d/t)}` lower bound:** if moreover `n ≥ 3072²`, then `n^m ≤ 2^16 · s^4`, so
`s ≥ n^{m/4} / 16` with `m = ⌊(d - 1)/(2t + 1)⌋`. At `t = ⌊√d⌋` this is `n^{Ω(√d)}`. -/
theorem flms_imm_degSum_depth4_lb_clean (F : Type) [Field F] {n d t : Nat} [NeZero n]
    (hn : 3072 ^ 2 ≤ n) (ht : 1 ≤ t) (hd : 2 * t + 2 ≤ d) (C : SigmaPiSigmaPi F (d * (n * n)))
    (hC : C.HasDegSumBounds d t) (heval : C.eval = immPoly F n d) :
    n ^ ((d - 1) / (2 * t + 1)) ≤ 2 ^ 16 * C.size ^ 4 := by
  set m := (d - 1) / (2 * t + 1)
  have hE := flms_imm_degSum_depth4_lb_explicit F (by nlinarith) ht hd C hC heval
  have hsq := Nat.mul_self_le_mul_self hE
  have hpow : 3072 ^ m * 3072 ^ m ≤ n ^ m := by
    rw [← mul_pow, show (3072 : ℕ) * 3072 = 3072 ^ 2 by norm_num]
    exact Nat.pow_le_pow_left hn m
  have hnpos : 0 < n ^ m := by positivity
  have h1 : n ^ m * n ^ m ≤ n ^ m * (2 ^ 16 * C.size ^ 4) := by
    calc n ^ m * n ^ m ≤ (256 * 3072 ^ m * C.size ^ 2) * (256 * 3072 ^ m * C.size ^ 2) := hsq
      _ = 2 ^ 16 * C.size ^ 4 * (3072 ^ m * 3072 ^ m) := by ring
      _ ≤ 2 ^ 16 * C.size ^ 4 * n ^ m := Nat.mul_le_mul_left _ hpow
      _ = n ^ m * (2 ^ 16 * C.size ^ 4) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hnpos

end PNP.FLMSShiftedPDIMMLowerBound
