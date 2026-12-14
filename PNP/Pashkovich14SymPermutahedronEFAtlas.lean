/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RationalPolyhedronBitSizeCore
import PNP.Pashkovich14SymGroupAndBochertCore
import PNP.Pashkovich14SymExtensionStructCore
import PNP.Pashkovich14PermutahedronAndCardLBTheorem

/-!
# Symmetric Extended Formulation Lower Bounds for Permutahedra and Cardinality Polytopes — Atlas

This top-level atlas packages the complete rational (`ℚ`) formalization of Kanstantsin Pashkovich,
*Tight Lower Bounds on the Sizes of Symmetric Extensions of Permutahedra and Similar Results*
(*Math. Oper. Res.* 39(4):1330–1339, 2014; `doi:10.1287/moor.2014.0659`, `arXiv:0912.3446`).

All statements and proofs operate purely over `ℚ` with zero real-analytic or measure-theoretic
dependencies, and this atlas module contains zero direct `Mathlib` imports.

## Contents Packaged in `Pashkovich14SymPermutahedronEFPackage`

1. **Permutation-group theory (Section 3):** 1-point overlap commutator 3-cycle, Jordan's 3-cycle
   theorem, Bochert's 1889 index bound, imprimitive wreath index bound (`n ≥ 8`), Pashkovich
   `Lemma 4` (`n ≥ 9`), and finite-geometry sharpness refutations at `n = 7` (`PSL(2, 7)`) and
   `n = 8` (`AGL(3, 2)`).
2. **Symmetric extension structure & Farkas obstruction (Sections 2–3):** `Lemma 1` (invariant
   polyhedral description via barycenter normalization), `Lemma 2` (reduction to
   coordinate-symmetric subspace extensions), section existence, guarded Farkas Eq. (5)–(6)
   obstruction plus its singleton `Q = {0}` sharpness refutation, `Theorem 5` (coordinate
   partition), `Theorem 6` (binary `0/1` section identities), and the `n = 3` sharpness
   counterexample for binary even permutations.
3. **Permutahedron `Π_n` (Section 4):** rational Birkhoff–von Neumann theorem, explicit `Θ(n^2)`
   Birkhoff symmetric extended formulation and subspace extension, `n! ≤ 2^f` (`Ω(n log n)`)
   non-symmetric lower bound, `Lemma 8`, `G_w` transitivity (`n ≥ 4`) and its `n = 3, w = 2`
   sharpness refutation, and `Theorem 7` (`≥ n(n - 1) / 2` for `n ≥ 9`).
4. **Cardinality polytope `P_card(n)` (Section 5):** rational hypersimplex convex-hull theorem,
   explicit Balas Eq. (3) `Θ(n^2)` symmetric extended formulation, `n!` pairwise-distinct exposed
   faces and `n! ≤ 2^f` (`Ω(n log n)`) non-symmetric lower bound, `Lemma 10`, formal refutations
   of the literal printed Section 5 inequality and intersection typos, and repaired `Theorem 9`
   (`≥ n(n - 1) / 2` for `n ≥ 9`).
-/

namespace PNP.Pashkovich14SymPermutahedronEFAtlas

open Equiv Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.Pashkovich14SymGroupAndBochertCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.Pashkovich14PermutahedronAndCardLBTheorem
open scoped PNP.Pashkovich14SymExtensionStructCore
open scoped PNP.Pashkovich14PermutahedronAndCardLBTheorem

/-- **Master formalization package for Pashkovich (2014):** bundles every lemma, theorem, tight
`Θ(n^2)` symmetric upper bound, `n! ≤ 2^f` non-symmetric lower bound, and sharpness/erratum
refutation across Sections 1–5 over pure `ℚ`. -/
structure Pashkovich14SymPermutahedronEFPackage : Prop where
  -- One-point support overlap commutator yields a 3-cycle.
  commutator_three_cycle :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] {g h : Perm α} {x : α},
      g.support ∩ h.support = {x} → (g * h * g⁻¹ * h⁻¹).IsThreeCycle
  -- Jordan's 3-cycle theorem: a primitive subgroup containing a 3-cycle contains `A_α`.
  jordan_three_cycle :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α)),
      MulAction.IsPreprimitive G α →
      ∀ {c : Perm α}, c.IsThreeCycle → c ∈ G → alternatingGroup α ≤ G
  -- Bochert (1889): primitive subgroup not containing `A_n` has index `≥ ⌊(n + 1) / 2⌋!`.
  bochert_1889 :
    ∀ {n : ℕ} (G : Subgroup (Perm (Fin n))),
      MulAction.IsPreprimitive G (Fin n) → ¬ alternatingGroup (Fin n) ≤ G →
      ((n + 1) / 2).factorial ≤ G.index
  -- Imprimitive transitive subgroup of `A_n` (`n ≥ 8`) has index `≥ C(n, 2)`.
  imprimitive_index_ge_choose_two :
    ∀ {n : ℕ} (_ : 8 ≤ n) (H : Subgroup (alternatingGroup (Fin n)))
      [MulAction.IsPretransitive H (Fin n)],
      ¬ MulAction.IsPreprimitive H (Fin n) → n.choose 2 ≤ H.index
  -- Pashkovich `Lemma 4` (`n ≥ 9`): small-index subgroup of `S_n` contains a point stabilizer
  -- in `A_n`, uniquely so if it does not contain `A_n`.
  lemma4_subgroup :
    ∀ {n : ℕ} (_ : 9 ≤ n) (U : Subgroup (Perm (Fin n))), U.index < n.choose 2 →
      (∃ v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ U) ∧
      (¬ alternatingGroup (Fin n) ≤ U →
        ∃! v : Fin n, ∀ π ∈ alternatingGroup (Fin n), π v = v → π ∈ U)
  -- Sharpness of `Lemma 4` at `n = 7`: `PSL(2, 7) ≤ A_7` has index `15 < C(7, 2) = 21`.
  lemma4_sharpness_n7 :
    ∃ H : Subgroup (alternatingGroup (Fin 7)),
      MulAction.IsPreprimitive H (Fin 7) ∧
      Nat.card H = 168 ∧ H.index = 15 ∧ H.index < Nat.choose 7 2 ∧ H ≠ ⊤ ∧
      ∀ v : Fin 7, ¬ (MulAction.stabilizer (alternatingGroup (Fin 7)) v ≤ H)
  -- Sharpness of `Lemma 4` at `n = 8`: `AGL(3, 2) ≤ A_8` has index `15 < C(8, 2) = 28`.
  lemma4_sharpness_n8 :
    ∃ H : Subgroup (alternatingGroup (Fin 8)),
      MulAction.IsPreprimitive H (Fin 8) ∧
      Nat.card H = 1344 ∧ H.index = 15 ∧ H.index < Nat.choose 8 2 ∧ H ≠ ⊤ ∧
      ∀ v : Fin 8, ¬ (MulAction.stabilizer (alternatingGroup (Fin 8)) v ≤ H)
  -- Pashkovich `Lemma 1`: every symmetric extended formulation admits a `G`-invariant rational
  -- polyhedron lifting `G` on `X`.
  lemma1_invariant_formulation :
    ∀ {G : Type*} [Group G] {m d f : ℕ} {X : Set (Fin m → ℚ)} [MulAction G (Fin m → ℚ)]
      {P : Set (Fin m → ℚ)} (E : SymExtendedFormulation G X P d f),
      IsRationalPolyhedron E.polyhedron ∧
      ∀ π : G, ∃ κ : AffineAuto d,
        κ.apply '' E.polyhedron = E.polyhedron ∧
        ∀ y, E.proj y ∈ X → E.proj (κ.apply y) = π • E.proj y
  -- Pashkovich `Lemma 2`: every symmetric extension of size `f` of a nontrivial polytope `P`
  -- yields a coordinate-symmetric subspace extension in dimension `f`.
  lemma2_subspace_reduction :
    ∀ {G : Type*} [Group G] {m d f : ℕ} {X : Set (Fin m → ℚ)} [MulAction G (Fin m → ℚ)]
      {P : Set (Fin m → ℚ)} (_ : SymExtension G X P d f),
      (∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂) →
      Nonempty (CoordSymSubspaceExtension G X P f)
  -- Every coordinate-symmetric subspace extension admits a coordinate-symmetric section on `X`.
  exists_coord_sym_section :
    ∀ {G : Type*} [Group G] {m d : ℕ} {X : Set (Fin m → ℚ)} [MulAction G (Fin m → ℚ)]
      (hXinv : ∀ (π : G) {x : Fin m → ℚ}, x ∈ X → π • x ∈ X)
      {P : Set (Fin m → ℚ)} (_ : X ⊆ P) (E : CoordSymSubspaceExtension G X P d),
      Nonempty (CoordSymSection G X hXinv E.toSubspaceExtension.Q E.proj)
  -- Farkas Eq. (5)–(6) obstruction under `∑ λ_x ≥ 0`.
  farkas_eq5_eq6_sum_nonneg :
    ∀ {m d : ℕ} {P : Set (Fin m → ℚ)} (E : SubspaceExtension P d)
      (X_fin : Finset (Fin m → ℚ)) (s : (Fin m → ℚ) → Fin d → ℚ),
      (∀ x ∈ X_fin, s x ∈ E.Q) → (∀ x ∈ X_fin, E.proj (s x) = x) →
      ∀ (a : Fin m → ℚ) (b : ℚ), (∀ x ∈ P, a ⬝ᵥ x ≤ b) →
      ∀ (lam : (Fin m → ℚ) → ℚ),
        0 ≤ ∑ x ∈ X_fin, lam x →
        (∀ j : Fin d, 0 ≤ ∑ x ∈ X_fin, s x j * lam x) →
        0 ≤ ∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x
  -- Farkas Eq. (5)–(6) obstruction under `Q ≠ {0}` (without assuming `∑ λ_x ≥ 0`).
  farkas_eq5_eq6_ne_zero :
    ∀ {m d : ℕ} {P : Set (Fin m → ℚ)} (E : SubspaceExtension P d),
      (∃ y₁ ∈ E.Q, y₁ ≠ 0) →
      ∀ (X_fin : Finset (Fin m → ℚ)) (s : (Fin m → ℚ) → Fin d → ℚ),
        (∀ x ∈ X_fin, s x ∈ E.Q) → (∀ x ∈ X_fin, E.proj (s x) = x) →
        ∀ (a : Fin m → ℚ) (b : ℚ), (∀ x ∈ P, a ⬝ᵥ x ≤ b) →
        ∀ (lam : (Fin m → ℚ) → ℚ),
          (∀ j : Fin d, 0 ≤ ∑ x ∈ X_fin, s x j * lam x) →
          0 ≤ ∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x
  -- Refutation of unguarded Farkas Eq. (5)–(6) at the degenerate singleton `Q = {0}`.
  farkas_singleton_zero_refutation :
    ∃ (E : SubspaceExtension ({(0 : Fin 1 → ℚ)} : Set (Fin 1 → ℚ)) 1)
      (X_fin : Finset (Fin 1 → ℚ)) (s : (Fin 1 → ℚ) → Fin 1 → ℚ)
      (a : Fin 1 → ℚ) (b : ℚ) (lam : (Fin 1 → ℚ) → ℚ),
      (∀ x ∈ X_fin, s x ∈ E.Q ∧ E.proj (s x) = x) ∧
      (∀ x ∈ ({(0 : Fin 1 → ℚ)} : Set (Fin 1 → ℚ)), a ⬝ᵥ x ≤ b) ∧
      (∀ j : Fin 1, 0 ≤ ∑ x ∈ X_fin, s x j * lam x) ∧
      (∑ x ∈ X_fin, (b - a ⬝ᵥ x) * lam x < 0)
  -- Pashkovich `Theorem 5`: for `n ≥ 9` and `2 * d < n * (n - 1)`, any `S_n`-coordinate-symmetric
  -- section decomposes into `A_n`-invariant coordinates `B` and `ι < (n - 1) / 2` equivariant
  -- `n`-tuples `a_{i, v}`.
  theorem5_section_partition :
    ∀ {n m d : ℕ} (_ : 9 ≤ n) (_ : 2 * d < n * (n - 1)) {X : Set (Fin (n + m) → ℚ)}
      (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
      {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
      (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj),
      Nonempty (SectionPartition hXinv s)
  -- Pashkovich `Theorem 6`: binary `0/1` section coordinates satisfy Eqs. (10)–(11).
  theorem6_binary_section :
    ∀ {n m d : ℕ} (_ : 9 ≤ n) (_ : 2 * d < n * (n - 1)) {X : Set (Fin (n + m) → ℚ)}
      (hXinv : ∀ (π : Perm (Fin n)) {x}, x ∈ X → permFirstN π x ∈ X)
      (_ : ∀ x ∈ X, ∀ v : Fin n, x (Fin.castAdd m v) = 0 ∨ x (Fin.castAdd m v) = 1)
      {Q : Set (Fin d → ℚ)} {proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + m) → ℚ)}
      (s : CoordSymSection (Perm (Fin n)) X hXinv Q proj),
      ∃ part : SectionPartition hXinv s,
        (∀ (x : X) (i : Fin part.iota) (v w : Fin n),
          x.val (Fin.castAdd m v) = x.val (Fin.castAdd m w) →
            s.toFun x (part.a i v) = s.toFun x (part.a i w)) ∧
        (∀ (x y : X) (b : Fin d), b ∈ part.B →
          (∃ π : alternatingGroup (Fin n), x.val = permFirstN π.val y.val) →
            s.toFun x b = s.toFun y b)
  -- Sharpness counterexample at `n = 3`: binary vector `(1, 1, 0)` has no even fixing
  -- permutation mapping `0 ↦ 1`.
  binary_even_perm_sharpness_n3 :
    let x : Fin 3 → ℚ := ![1, 1, 0]
    (∀ u : Fin 3, x u = 0 ∨ x u = 1) ∧ x 0 = x 1 ∧
    ¬ ∃ π : alternatingGroup (Fin 3), (∀ u : Fin 3, x (π.val⁻¹ u) = x u) ∧ π.val 0 = 1
  -- Birkhoff–von Neumann theorem over `ℚ`: every doubly stochastic rational matrix lies in the
  -- rational convex hull of permutation matrices.
  birkhoff_von_neumann :
    ∀ {n : ℕ} (z : Fin (n * n) → ℚ),
      (∀ idx, 0 ≤ z idx) →
      (∀ i : Fin n, ∑ v : Fin n, z (finProdFinEquiv (i, v)) = 1) →
      (∀ v : Fin n, ∑ i : Fin n, z (finProdFinEquiv (i, v)) = 1) →
      z ∈ convexHull ℚ (Set.range (permMatrixVec n))
  -- Birkhoff `Θ(n^2)` symmetric extended formulation and subspace extension of `Π_n`.
  birkhoff_sym_ef_ub :
    ∀ n : ℕ,
      Nonempty (SymExtendedFormulation (Perm (Fin n))
        (permutahedronVerts n) (permutahedron n) (n * n) (n * n)) ∧
      Nonempty (CoordSymSubspaceExtension (Perm (Fin n))
        (permutahedronVerts n) (permutahedron n) (n * n))
  -- Non-symmetric `n! ≤ 2^f` (`Ω(n log n)`) lower bound for any polyhedral extension of `Π_n`.
  permutahedron_nonsym_lb :
    ∀ {n d k f : ℕ} (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
      (A_le : Matrix (Fin f) (Fin d) ℚ) (b_le : Fin f → ℚ)
      (proj : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ)),
      proj '' {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} = permutahedron n →
      n.factorial ≤ 2 ^ f
  -- Pashkovich `Lemma 8` (Section 4 combinatorial selection lemma).
  lemma8_permutahedron_combinatorial :
    ∀ {n ι : ℕ} (_ : 2 ≤ n) (_ : 2 * ι < n - 1) (f : Fin ι → Fin n → ℚ),
      (∀ i v, 0 ≤ f i v) →
      ∃ (w : ℕ) (_ : 1 ≤ w) (hwn : w < n),
        ∀ i : Fin ι,
          (0 < f i ⟨w - 1, by omega⟩ →
            0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => w ≤ u.val), f i v) ∧
          (0 < f i ⟨w, hwn⟩ →
            0 < ∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < w), f i v)
  -- Transitivity of `G_w` on both blocks `{u < w}` and `{w ≤ u}` for `n ≥ 4`, plus sharpness at
  -- `n = 3, w = 2`.
  gw_transitivity_and_sharpness :
    (∀ {n w : ℕ}, 4 ≤ n → w < n → ∀ {v₁ v₂ : Fin n}, v₁.val < w → v₂.val < w →
      ∃ π ∈ Gw n w, π v₁ = v₂) ∧
    (∀ {n w : ℕ}, 4 ≤ n → 1 ≤ w → ∀ {v₁ v₂ : Fin n}, w ≤ v₁.val → w ≤ v₂.val →
      ∃ π ∈ Gw n w, π v₁ = v₂) ∧
    (¬ ∃ π ∈ Gw 3 2, π 0 = 1)
  -- Pashkovich `Theorem 7` (Section 4): for `n ≥ 9`, every `S_n`-symmetric extension (and
  -- coordinate-symmetric subspace extension) of `Π_n` has size `≥ n * (n - 1) / 2`.
  theorem7_permutahedron_lb :
    (∀ {n d : ℕ}, 9 ≤ n → 2 * d < n * (n - 1) →
      ¬ Nonempty (CoordSymSubspaceExtension (Perm (Fin n))
        (permutahedronVerts n) (permutahedron n) d)) ∧
    (∀ {n d f : ℕ}, 9 ≤ n → 2 * f < n * (n - 1) →
      ¬ Nonempty (SymExtension (Perm (Fin n))
        (permutahedronVerts n) (permutahedron n) d f))
  -- Rational hypersimplex convex-hull theorem (used to verify the Balas formulation).
  hypersimplex_convex_hull :
    ∀ {n k : ℕ} (w : Fin n → ℚ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → (∑ i : Fin n, w i = (k : ℚ)) →
      w ∈ convexHull ℚ {u : Fin n → ℚ | ∃ W : Finset (Fin n), W.card = k ∧
        u = fun i => if i ∈ W then 1 else 0}
  -- Balas Eq. (3) `Θ(n^2)` symmetric extended formulation of `P_card(n)`.
  balas_sym_ef_ub :
    ∀ n : ℕ,
      Nonempty (SymExtendedFormulation (Perm (Fin n)) (cardPolytopeVerts n) (cardPolytope n)
        (n * (n + 1) + (n + 1)) (n * (n + 1) + n * (n + 1)))
  -- `P_card(n)` has `n!` pairwise-distinct nonempty exposed faces, forcing `n! ≤ 2^f`
  -- (`Ω(n log n)`) for any (even non-symmetric) polyhedral extension.
  card_polytope_nfact_faces_and_nonsym_lb :
    (∀ n : ℕ, Function.Injective (cardFace n)) ∧
    (∀ {n d k f : ℕ} (A_eq : Matrix (Fin k) (Fin d) ℚ) (b_eq : Fin k → ℚ)
      (A_le : Matrix (Fin f) (Fin d) ℚ) (b_le : Fin f → ℚ)
      (proj : (Fin d → ℚ) →ₗ[ℚ] (Fin (n + (n + 1)) → ℚ)),
      proj '' {y | A_eq *ᵥ y = b_eq ∧ A_le *ᵥ y ≤ b_le} = cardPolytope n →
      n.factorial ≤ 2 ^ f)
  -- Pashkovich `Lemma 10` (Section 5 combinatorial selection lemma).
  lemma10_card_combinatorial :
    ∀ {n ι : ℕ} (_ : 2 * ι < n - 1) (c0 c1 : Fin ι → Fin (n + 1) → ℚ),
      (∀ i k, 0 ≤ c0 i k) → (∀ i k, 0 ≤ c1 i k) →
      ∃ (kStar : ℕ) (_ : 1 ≤ kStar) (_ : kStar < n),
        ∀ i : Fin ι,
          (0 < c0 i ⟨kStar, by omega⟩ ∨ 0 < c1 i ⟨kStar, by omega⟩) →
          0 < (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < kStar), c0 i k) +
              (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => kStar < j.val), c1 i k)
  -- Formal refutations of the two literal Section 5 typos (invalid printed inequality on
  -- `W = Finset.univ` and empty printed intersection `[k* - 1] ∩ {k* + 1}`).
  card_section5_errata_refutations :
    (∀ {n kStar : ℕ} (_ : 1 ≤ kStar) (_ : kStar < n),
      let literalLhs : (Fin (n + (n + 1)) → ℚ) → ℚ := fun xz =>
        (∑ v ∈ Finset.univ.filter (fun u : Fin n => u.val < kStar), xz (Fin.castAdd (n + 1) v)) -
        (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < kStar),
          ((k.val + 1 : ℕ) : ℚ) * xz (Fin.natAdd n k)) -
        (∑ k ∈ Finset.univ.filter (fun j : Fin (n + 1) => kStar ≤ j.val ∧ j.val < n),
          (kStar : ℚ) * xz (Fin.natAdd n k))
      literalLhs (cardVertex n Finset.univ) = (kStar : ℚ) ∧
      0 < literalLhs (cardVertex n Finset.univ) ∧
      literalLhs (cardVertex n ∅) = -1) ∧
    (∀ {n kStar : ℕ} (_ : 1 ≤ kStar) (hkn : kStar < n),
      let litW : Finset (Fin n) :=
        (Finset.univ.filter fun u : Fin n => u.val < kStar - 1) ∩ {⟨kStar, hkn⟩}
      let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.val < kStar
      litW = ∅ ∧ -(cardEq2Coeffs n S ⬝ᵥ cardVertex n litW) = 0)
  -- Pashkovich `Theorem 9` (Section 5, repaired): for `n ≥ 9`, every `S_n`-symmetric extension
  -- (and coordinate-symmetric subspace extension) of `P_card(n)` has size `≥ n * (n - 1) / 2`.
  theorem9_card_lb :
    (∀ {n d : ℕ}, 9 ≤ n → 2 * d < n * (n - 1) →
      ¬ Nonempty (CoordSymSubspaceExtension (Perm (Fin n))
        (cardPolytopeVerts n) (cardPolytope n) d)) ∧
    (∀ {n d f : ℕ}, 9 ≤ n → 2 * f < n * (n - 1) →
      ¬ Nonempty (SymExtension (Perm (Fin n))
        (cardPolytopeVerts n) (cardPolytope n) d f))

/-- **Master atlas theorem:** constructs the complete `Pashkovich14SymPermutahedronEFPackage`
witness over pure `ℚ`. -/
theorem pashkovich14_sym_permutahedron_ef_atlas : Pashkovich14SymPermutahedronEFPackage where
  commutator_three_cycle := commutator_isThreeCycle_of_inter_support_eq_singleton
  jordan_three_cycle := jordan_three_cycle_alternatingGroup_le
  bochert_1889 := bochert_index_lower_bound
  imprimitive_index_ge_choose_two := fun hn H _ hnotprim =>
    imprimitive_alternating_index_ge_choose_two hn H hnotprim
  lemma4_subgroup := pashkovich_lemma4_subgroup
  lemma4_sharpness_n7 := psl27_refutes_lemma4_at_7
  lemma4_sharpness_n8 := agl32_refutes_lemma4_at_8
  lemma1_invariant_formulation := lemma1_symExtendedFormulation_to_invariant
  lemma2_subspace_reduction := lemma2_symExtension_to_coordSymSubspace
  exists_coord_sym_section := exists_coordSymSection
  farkas_eq5_eq6_sum_nonneg := farkas_eq5_eq6_unsat_of_sum_nonneg
  farkas_eq5_eq6_ne_zero := farkas_eq5_eq6_unsat_of_ne_zero
  farkas_singleton_zero_refutation := singleton_zero_refutes_unguarded_eq5_eq6
  theorem5_section_partition := pashkovich_theorem5
  theorem6_binary_section := pashkovich_theorem6
  binary_even_perm_sharpness_n3 := binary_even_perm_fails_at_3
  birkhoff_von_neumann := birkhoff_von_neumann_rat
  birkhoff_sym_ef_ub := fun n =>
    ⟨⟨birkhoff_symExtendedFormulation n⟩, ⟨birkhoff_coordSymSubspaceExtension n⟩⟩
  permutahedron_nonsym_lb := permutahedron_nonsym_extension_lb
  lemma8_permutahedron_combinatorial := pashkovich_lemma8
  gw_transitivity_and_sharpness := ⟨Gw_trans_lt, Gw_trans_ge, Gw_trans_fails_at_3_2⟩
  theorem7_permutahedron_lb :=
    ⟨pashkovich_theorem7_subspace, pashkovich_theorem7_symExtension⟩
  hypersimplex_convex_hull := hypersimplex_convexHull_rat
  balas_sym_ef_ub := fun n => ⟨balas_symExtendedFormulation n⟩
  card_polytope_nfact_faces_and_nonsym_lb :=
    ⟨cardFace_injective, cardPolytope_nonsym_extension_lb⟩
  lemma10_card_combinatorial := pashkovich_lemma10
  card_section5_errata_refutations :=
    ⟨pashkovich14_e1_literal_L630_invalid, pashkovich14_e2_literal_inter_empty⟩
  theorem9_card_lb :=
    ⟨pashkovich_theorem9_subspace, pashkovich_theorem9_symExtension⟩

end PNP.Pashkovich14SymPermutahedronEFAtlas
