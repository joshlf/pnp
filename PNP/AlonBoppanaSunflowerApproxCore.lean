/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneKWAndRazborovBarrier
import Mathlib.Data.Nat.Log

/-!
# Alon & Boppana (1987) Sharp Sunflower Approximator Algebra & Exponential Clique–Coloring Lower Bound

This module develops the Alon–Boppana (1987) monotone approximator algebra on top of the
Erdős–Rado sunflower and plucking machinery in `PNP.MonotoneKWAndRazborovBarrier`, and sharpens the
exponential monotone circuit lower bound for `Clique(n, k)` and generalized `Clique–Coloring(n, k, s)`:

1. **Choice-Free Erdős–Rado Sunflower & `ABApproximator` Algebra:**
   - Packages the choice-free Erdős–Rado sunflower lemma (`ab_erdos_rado_sunflower`, threshold
     `ℓ! * (p - 1)^ℓ`, together with the `ℓ! * p^ℓ` corollary `ab_erdos_rado_sunflower_pow`).
   - Defines `ABApproximator n ℓ p` (families of `≤ m = ℓ! * (p - 1)^ℓ` cliques of size `≤ ℓ`),
     their monotone graph evaluation `ABApproximator.evalGraph`, base constructors (`bot`, `top`,
     `ofEdge`), and explicit plucking operations `ABJoinWitness` (`⊔_approx`) and `ABMeetWitness`
     (`⊓_approx`) with exact finite counting error bounds on cliques and colorings.

2. **Generalized `Clique–Coloring(n, k, s)` Separation & Master Dichotomy:**
   - Defines `isColorable n s z` (arbitrary `s`-colorable subgraphs on `n` vertices) and proves
     exact equivalence between separating canonical `(cliqueAssign, coloringAssign)` witnesses and
     separating all `k`-clique graphs from all `s`-colorable graphs for monotone functions.
   - Proves the generalized `(n, k, s, ℓ, p)` Alon–Boppana master dichotomy
     (`alon_boppana_general_master_bound`) for every `2 ≤ p`, `2 ≤ ℓ`, `ℓ + 1 ≤ k ≤ n`, and
     `2 * ℓ.choose 2 ≤ s`.

3. **Sharp Exponential Monotone Circuit Lower Bound (`2^{Ω((n / log² n)^{1/6})}`, `k = Θ((n / log² n)^{1/3})`):**
   - Optimizing the sunflower petal parameter to `p = 10 * t * (Nat.log 2 t + 2)` (replacing the
     coarser `p = 8 * t^2` choice in `MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound`)
     tightens the vertex threshold from `256 * t^8` to `512 * t^6 * (Nat.log 2 t + 2)^2`, giving
     `2 ^ t ≤ C.size` for `k = t^2 + 1 = Θ((n / log² n)^{1/3})` and any `s ≥ t^2`
     (`alon_boppana_clique_coloring_monotone_lb`, `alon_boppana_clique_monotone_lb`,
     `alon_boppana_any_monotone_separator_lb`, and `alon_boppana_superpoly_clique_coloring_lb`).

## Literature References

- **Noga Alon & Ravi B. Boppana (1987):** *The Monotone Circuit Complexity of Boolean Functions*,
  *Combinatorica* 7(1):1–22, 1987, `doi:10.1007/BF02579196`.
- **Alexander A. Razborov (1985):** *Lower bounds on the monotone complexity of some Boolean
  functions*, *Doklady Akademii Nauk SSSR* 281(4):798–801, 1985.
- **Paul Erdős & Richard Rado (1960):** *Intersection theorems for systems of sets*,
  *Journal of the London Mathematical Society* s1-35(1):85–90, 1960.
-/

namespace PNP.AlonBoppanaSunflowerApproxCore

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier

section SunflowerAndApproximatorAlgebra

/-! ## Section 1: Choice-Free Erdős–Rado Sunflower & Alon–Boppana Approximator Algebra -/

/-- **Choice-Free Erdős–Rado Sunflower Lemma (`ab_erdos_rado_sunflower`):**
Any finite family `F` of sets of size `≤ ℓ` with `F.card > ℓ! * (p - 1)^ℓ` (`1 ≤ p`) contains a
`p`-petal sunflower `S ⊆ F` with common core `core`. Directly re-exports the constructive proof
from `PNP.MonotoneKWAndRazborovBarrier`. -/
theorem ab_erdos_rado_sunflower {α : Type*} [DecidableEq α]
    (ℓ p : Nat) (hp : 1 ≤ p) (F : Finset (Finset α))
    (hcard : ∀ A ∈ F, A.card ≤ ℓ)
    (hbig : ℓ.factorial * (p - 1) ^ ℓ < F.card) :
    ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core :=
  erdos_rado_sunflower ℓ p hp F hcard hbig

/-- Loose-threshold Erdős–Rado corollary (`ℓ! * p^ℓ < F.card` implies existence of a `p`-sunflower). -/
theorem ab_erdos_rado_sunflower_pow {α : Type*} [DecidableEq α]
    (ℓ p : Nat) (hp : 1 ≤ p) (F : Finset (Finset α))
    (hcard : ∀ A ∈ F, A.card ≤ ℓ)
    (hbig : ℓ.factorial * p ^ ℓ < F.card) :
    ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core := by
  have hle : ℓ.factorial * (p - 1) ^ ℓ ≤ ℓ.factorial * p ^ ℓ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le p 1) ℓ)
  exact ab_erdos_rado_sunflower ℓ p hp F hcard (Nat.lt_of_le_of_lt hle hbig)

/-- **Alon–Boppana Approximator (`ABApproximator n ℓ p`):**
A finite family `cliques` of at most `m = sunflowerThreshold ℓ p = ℓ! * (p - 1)^ℓ` vertex subsets
on `Fin n`, each of cardinality at most `ℓ`, representing the disjunction of their clique
indicators. -/
structure ABApproximator (n ℓ p : Nat) where
  -- Underlying finite family of small vertex sets.
  cliques : Finset (Finset (Fin n))
  -- Validity invariant: `cliques.card ≤ sunflowerThreshold ℓ p` and every `X ∈ cliques` has `X.card ≤ ℓ`.
  valid : ValidApprox ℓ p cliques

/-- Evaluate an `ABApproximator` on a `k`-clique subset `S`: true iff some `X ∈ A.cliques` satisfies `X ⊆ S`. -/
def ABApproximator.evalClique {n ℓ p : Nat} (A : ABApproximator n ℓ p) (S : Finset (Fin n)) : Bool :=
  approxClique A.cliques S

/-- Evaluate an `ABApproximator` on a vertex coloring `col`: true iff some `X ∈ A.cliques` is rainbow. -/
def ABApproximator.evalColor {n ℓ p c : Nat} (A : ABApproximator n ℓ p) (col : Fin n → Fin c) : Bool :=
  approxColor A.cliques col

/-- Evaluate an `ABApproximator` on an arbitrary graph edge assignment `z : Assignment (n * n)`:
true iff some `X ∈ A.cliques` forms a clique in `z`. -/
def ABApproximator.evalGraph {n ℓ p : Nat} (A : ABApproximator n ℓ p) (z : Assignment (n * n)) : Bool :=
  decide (∃ X ∈ A.cliques, ∀ u ∈ X, ∀ v ∈ X, u ≠ v → z (edgeVar n u v) = true)

/-- Monotonicity of `ABApproximator.evalGraph`: adding edges preserves acceptance. -/
theorem ABApproximator.evalGraph_monotone {n ℓ p : Nat} (A : ABApproximator n ℓ p)
    {z₁ z₂ : Assignment (n * n)} (hle : ∀ e, z₁ e = true → z₂ e = true)
    (h1 : A.evalGraph z₁ = true) : A.evalGraph z₂ = true := by
  obtain ⟨X, hXA, hclq⟩ := of_decide_eq_true h1
  exact decide_eq_true ⟨X, hXA, fun u hu v hv huv => hle _ (hclq u hu v hv huv)⟩

/-- On a canonical clique input `cliqueAssign S`, `A.evalGraph` agrees with `A.evalClique S`
whenever every set in `A.cliques` has size `≠ 1` (or for any `X` with `X.card ≥ 2`, `X ⊆ S` iff
`X` is a clique in `cliqueAssign S`). Here we state the exact equivalence for all non-singleton
families. -/
theorem ABApproximator.evalGraph_cliqueAssign {n ℓ p : Nat} (A : ABApproximator n ℓ p)
    (hno1 : ∀ X ∈ A.cliques, X.card ≠ 1) (S : Finset (Fin n)) :
    A.evalGraph (cliqueAssign S) = A.evalClique S := by
  apply Bool.eq_iff_iff.mpr
  simp only [ABApproximator.evalGraph, ABApproximator.evalClique, approxClique, decide_eq_true_eq]
  constructor
  · rintro ⟨X, hXA, hclq⟩
    refine ⟨X, hXA, fun u hu => ?_⟩
    have hcard_ne1 := hno1 X hXA
    have hcard_pos : 0 < X.card := Finset.card_pos.mpr ⟨u, hu⟩
    have hcard_ge2 : 2 ≤ X.card := by omega
    have hne : (X.erase u).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
    obtain ⟨v, hv⟩ := hne
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hvX : v ∈ X := Finset.mem_of_mem_erase hv
    exact ((cliqueAssign_edgeVar S u v).mp (hclq u hu v hvX hvu.symm)).1
  · rintro ⟨X, hXA, hXS⟩
    exact ⟨X, hXA, fun u hu v hv huv => (cliqueAssign_edgeVar S u v).mpr ⟨hXS hu, hXS hv, huv⟩⟩

/-- On every canonical coloring input `coloringAssign col`, `A.evalGraph` agrees identically with
`A.evalColor col` (without any restriction on set sizes). -/
theorem ABApproximator.evalGraph_coloringAssign {n ℓ p c : Nat} (A : ABApproximator n ℓ p)
    (col : Fin n → Fin c) :
    A.evalGraph (coloringAssign col) = A.evalColor col := by
  apply Bool.eq_iff_iff.mpr
  unfold ABApproximator.evalGraph ABApproximator.evalColor approxColor
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨X, hXA, hclq⟩
    exact ⟨X, hXA, fun u hu v hv huv => (coloringAssign_edgeVar col u v).mp (hclq u hu v hv huv)⟩
  · rintro ⟨X, hXA, hrain⟩
    exact ⟨X, hXA, fun u hu v hv huv => (coloringAssign_edgeVar col u v).mpr (hrain u hu v hv huv)⟩

/-- Constant-`false` approximator `⊥` (empty clique family `∅`). -/
def ABApproximator.bot (n ℓ p : Nat) : ABApproximator n ℓ p where
  cliques := ∅
  valid := ⟨Nat.zero_le _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- Constant-`true` approximator `⊤` (singleton `{∅}`, valid for `2 ≤ p`). -/
def ABApproximator.top (n ℓ p : Nat) (hp : 2 ≤ p) : ABApproximator n ℓ p where
  cliques := {∅}
  valid := by
    have hm1 : 1 ≤ sunflowerThreshold ℓ p :=
      Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
    refine ⟨by simpa using hm1, fun X hX => ?_⟩
    rw [Finset.mem_singleton.mp hX, Finset.card_empty]
    exact Nat.zero_le ℓ

/-- Single-edge input approximator for edge index `e : Fin (n * n)` (matching `approxOfWire`). -/
def ABApproximator.ofEdge (n ℓ p : Nat) (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p)
    (e : Fin (n * n)) : ABApproximator n ℓ p where
  cliques := approxOfWire ([] : List (Finset (Finset (Fin n)))) (.var e)
  valid := approxOfWire_valid hℓ hp [] (fun _ h => by cases h) (.var e)

/-- Witness bundle for the Alon–Boppana approximate disjunction `A ⊔_approx B` (plucked union):
introduces zero false negatives on `k`-cliques and at most `m^2 * c^n / 2^p` false positives on
`c`-colorings. -/
structure ABJoinWitness {n k c ℓ p : Nat}
    (A B : ABApproximator n ℓ p) where
  -- Resulting valid approximator after sunflower plucking `A.cliques ∪ B.cliques`.
  out : ABApproximator n ℓ p
  -- Set of `c`-colorings on which `out` introduces a false positive over `A || B`.
  negErr : Finset (Fin n → Fin c)
  -- Exact negative-error counting bound `negErr.card * 2^p ≤ m^2 * c^n`.
  negErr_card_le : negErr.card * 2 ^ p ≤ (sunflowerThreshold ℓ p) ^ 2 * c ^ n
  -- Zero false negatives on `k`-cliques: `(A || B) = true → out = true`.
  pos_exact : ∀ S ∈ allKCliques n k,
    (A.evalClique S || B.evalClique S) = true → out.evalClique S = true
  -- False-positive containment on `c`-colorings.
  neg_err_mem : ∀ col : Fin n → Fin c,
    out.evalColor col = true → (A.evalColor col || B.evalColor col) = false → col ∈ negErr

/-- Witness bundle for the Alon–Boppana approximate conjunction `A ⊓_approx B` (pairwise union,
truncation to size `≤ ℓ`, and sunflower plucking): bounds both positive clique errors and negative
coloring errors explicitly in `Nat`. -/
structure ABMeetWitness {n k c ℓ p : Nat}
    (A B : ABApproximator n ℓ p) where
  -- Resulting valid approximator after pairwise union, `≤ ℓ` truncation, and plucking.
  out : ABApproximator n ℓ p
  -- Set of `k`-cliques on which `out` introduces a false negative under `A && B`.
  posErr : Finset (Finset (Fin n))
  -- Set of `c`-colorings on which `out` introduces a false positive over `A && B`.
  negErr : Finset (Fin n → Fin c)
  -- Exact positive-error counting bound `posErr.card ≤ m^2 * choose(n - (ℓ + 1), k - (ℓ + 1))`.
  posErr_card_le : posErr.card ≤ (sunflowerThreshold ℓ p) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))
  -- Exact negative-error counting bound `negErr.card * 2^p ≤ m^2 * c^n`.
  negErr_card_le : negErr.card * 2 ^ p ≤ (sunflowerThreshold ℓ p) ^ 2 * c ^ n
  -- False-negative containment on `k`-cliques.
  pos_err_mem : ∀ S ∈ allKCliques n k,
    (A.evalClique S && B.evalClique S) = true → out.evalClique S = false → S ∈ posErr
  -- False-positive containment on `c`-colorings.
  neg_err_mem : ∀ col : Fin n → Fin c,
    out.evalColor col = true → (A.evalColor col && B.evalColor col) = false → col ∈ negErr

/-- Existence of the approximate disjunction `A ⊔_approx B` witness for any valid approximators. -/
theorem ABApproximator.exists_joinApprox {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (h2l : 2 * ℓ.choose 2 ≤ c)
    (A B : ABApproximator n ℓ p) :
    Nonempty (ABJoinWitness (k := k) (c := c) A B) := by
  let m := sunflowerThreshold ℓ p
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  let U := A.cliques ∪ B.cliques
  have hUsize : ∀ X ∈ U, X.card ≤ ℓ := by
    intro X hX
    rcases Finset.mem_union.mp hX with h | h
    · exact A.valid.2 X h
    · exact B.valid.2 X h
  have hUcard : U.card ≤ 2 * m := by
    calc U.card ≤ A.cliques.card + B.cliques.card := Finset.card_union_le _ _
      _ ≤ m + m := Nat.add_le_add A.valid.1 B.valid.1
      _ = 2 * m := by omega
  obtain ⟨A', steps, bads, hch, hval, hsteps⟩ :=
    exists_pluckChain c ℓ p hp U.card U (Nat.le_refl _) hUsize
  have hsteps_m2 : steps ≤ m ^ 2 := by
    have h1 : steps ≤ m := by omega
    have h2 : m ≤ m * m := Nat.le_mul_of_pos_right m hm1
    rw [Nat.pow_two]; exact Nat.le_trans h1 h2
  refine ⟨⟨⟨A', hval⟩, bads,
    Nat.le_trans (hch.bads_card_le_two_pow hp h2l hUsize) (Nat.mul_le_mul_right _ hsteps_m2),
    fun S _ hor => ?_, fun col hA'T horF => ?_⟩⟩
  · have hUT : approxClique U S = true := by
      rcases Bool.or_eq_true_iff.mp hor with h1 | h2
      · obtain ⟨X, hXA, hXS⟩ := of_decide_eq_true h1
        exact decide_eq_true ⟨X, Finset.mem_union_left B.cliques hXA, hXS⟩
      · obtain ⟨X, hXB, hXS⟩ := of_decide_eq_true h2
        exact decide_eq_true ⟨X, Finset.mem_union_right A.cliques hXB, hXS⟩
    exact hch.pos_mono hp S hUT
  · have hUF : approxColor U col = false := by
      cases hU : approxColor U col with
      | false => rfl
      | true =>
          obtain ⟨X, hXU, hrain⟩ := of_decide_eq_true hU
          rcases Finset.mem_union.mp hXU with hXA | hXB
          · have h1 : A.evalColor col = true := decide_eq_true ⟨X, hXA, hrain⟩
            simp [h1] at horF
          · have h2 : B.evalColor col = true := decide_eq_true ⟨X, hXB, hrain⟩
            simp [h2] at horF
    exact hch.neg_err_mem col hA'T hUF

/-- Existence of the approximate conjunction `A ⊓_approx B` witness for any valid approximators. -/
theorem ABApproximator.exists_meetApprox {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ c)
    (A B : ABApproximator n ℓ p) :
    Nonempty (ABMeetWitness (k := k) (c := c) A B) := by
  obtain ⟨A', posErr, negErr, hval, hposCard, hnegCard, hpos, hneg⟩ :=
    approx_gate_exists (c := c) hp hℓk hkn h2l A.valid B.valid false
  refine ⟨⟨⟨A', hval⟩, posErr, negErr, hposCard, hnegCard, ?_, ?_⟩⟩
  · intro S hSk hand hA'F
    exact hpos S hSk (by simpa only [Bool.false_eq_true, ↓reduceIte, ABApproximator.evalClique] using hand) hA'F
  · intro col hA'T handF
    exact hneg col hA'T (by simpa only [Bool.false_eq_true, ↓reduceIte, ABApproximator.evalColor] using handF)

end SunflowerAndApproximatorAlgebra

section GeneralizedCliqueColoring

/-! ## Section 2: Generalized `Clique–Coloring(n, k, s)` & Master Dichotomy -/

/-- Proper `s`-colorability of an `n`-vertex graph assignment `z : Assignment (n * n)`:
there exists `col : Fin n → Fin s` assigning distinct colors to endpoints of every edge in `z`. -/
def isColorable (n s : Nat) (z : Assignment (n * n)) : Prop :=
  ∃ col : Fin n → Fin s, ∀ u v : Fin n, z (edgeVar n u v) = true → col u ≠ col v

/-- Every canonical complete `s`-partite coloring assignment `coloringAssign col` is `s`-colorable. -/
theorem isColorable_coloringAssign {n s : Nat} (col : Fin n → Fin s) :
    isColorable n s (coloringAssign col) :=
  ⟨col, fun u v h => (coloringAssign_edgeVar col u v).mp h⟩

/-- Every `s`-colorable graph `z` is pointwise dominated by `coloringAssign col` for its coloring `col`. -/
theorem le_coloringAssign_of_isColorable {n s : Nat} {z : Assignment (n * n)}
    (hcol : isColorable n s z) :
    ∃ col : Fin n → Fin s, ∀ e : Fin (n * n), z e = true → coloringAssign col e = true := by
  obtain ⟨col, hvalid⟩ := hcol
  refine ⟨col, fun e he => ?_⟩
  have he' : z (edgeVar n (edgeSrc e) (edgeDst e)) = true := by
    rwa [edgeVar_edgeSrc_edgeDst]
  have hne : col (edgeSrc e) ≠ col (edgeDst e) := hvalid (edgeSrc e) (edgeDst e) he'
  rw [← edgeVar_edgeSrc_edgeDst e]
  exact (coloringAssign_edgeVar col (edgeSrc e) (edgeDst e)).mpr hne

/-- Every graph `z` containing a `k`-clique pointwise dominates `cliqueAssign S` for that `k`-clique `S`. -/
theorem cliqueAssign_le_of_hasClique {n k : Nat} {z : Assignment (n * n)}
    (hclq : hasClique n k z) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ e : Fin (n * n), cliqueAssign S e = true → z e = true := by
  obtain ⟨S, hcard, hS⟩ := hclq
  refine ⟨S, hcard, fun e he => ?_⟩
  rw [← edgeVar_edgeSrc_edgeDst e] at he ⊢
  obtain ⟨hu, hv, huv⟩ := (cliqueAssign_edgeVar S (edgeSrc e) (edgeDst e)).mp he
  exact hS (edgeSrc e) hu (edgeDst e) hv huv

/-- Finite pigeonhole disjointness: no `s`-colorable graph contains a `k`-clique whenever `s < k`. -/
theorem not_hasClique_of_isColorable {n k s : Nat} (hsk : s < k) {z : Assignment (n * n)}
    (hcol : isColorable n s z) : ¬ hasClique n k z := by
  obtain ⟨col, hle⟩ := le_coloringAssign_of_isColorable hcol
  rintro ⟨S, hcard, hclq⟩
  have hinj : Set.InjOn col (S : Set (Fin n)) := by
    intro u hu v hv heq
    by_cases huv : u = v
    · exact huv
    · exfalso
      have h1 : coloringAssign col (edgeVar n u v) = true := hle _ (hclq u hu v hv huv)
      exact (coloringAssign_edgeVar col u v).mp h1 heq
  have hle_card : S.card ≤ (Finset.univ : Finset (Fin s)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hle_card
  omega

/-- Monotone circuit separation of `k`-cliques from `s`-colorings (`Clique–Coloring(n, k, s)`):
`C` accepts every `cliqueAssign S` (`S.card = k`) and rejects every `coloringAssign col`
(`col : Fin n → Fin s`). -/
def SeparatesCliqueSColoring (n k s : Nat) (C : MonotoneCircuit (n * n)) : Prop :=
  (∀ S : Finset (Fin n), S.card = k → C.eval (cliqueAssign S) = true) ∧
  (∀ col : Fin n → Fin s, C.eval (coloringAssign col) = false)

/-- Graph-level separation of all `k`-clique graphs from all `s`-colorable graphs by a Boolean
function `f : Assignment (n * n) → Bool`. -/
def SeparatesCliqueSColoringFn (n k s : Nat) (f : Assignment (n * n) → Bool) : Prop :=
  (∀ z : Assignment (n * n), hasClique n k z → f z = true) ∧
  (∀ z : Assignment (n * n), isColorable n s z → f z = false)

/-- Monotonicity of any `MonotoneCircuit` evaluation (pointwise in input bits). -/
theorem monotoneCircuit_eval_mono {m : Nat} (C : MonotoneCircuit m)
    {z₁ z₂ : Assignment m} (hle : ∀ i : Fin m, z₁ i = true → z₂ i = true)
    (h1 : C.eval z₁ = true) : C.eval z₂ = true := by
  have hwire : ∀ (vals₁ vals₂ : List Bool),
      vals₁.length = vals₂.length →
      (∀ idx, idx < vals₁.length → vals₁.getD idx false = true → vals₂.getD idx false = true) →
      ∀ w : MonoWire m, w.eval z₁ vals₁ = true → w.eval z₂ vals₂ = true := by
    intro vals₁ vals₂ hlen hvals w hw
    cases w with
    | const b => exact hw
    | var v => exact hle v hw
    | gate idx =>
        by_cases hlt : idx < vals₁.length
        · exact hvals idx hlt hw
        · have hnone : vals₁[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
          simp only [MonoWire.eval, List.getD_eq_getElem?_getD, hnone, Option.getD_none] at hw
          cases hw
  have hgates : ∀ (gs : List (MonoGate m)) (acc₁ acc₂ : List Bool),
      acc₁.length = acc₂.length →
      (∀ idx, idx < acc₁.length → acc₁.getD idx false = true → acc₂.getD idx false = true) →
      (evalMonoGates z₁ gs acc₁).length = (evalMonoGates z₂ gs acc₂).length ∧
      ∀ idx, idx < (evalMonoGates z₁ gs acc₁).length →
        (evalMonoGates z₁ gs acc₁).getD idx false = true →
        (evalMonoGates z₂ gs acc₂).getD idx false = true := by
    intro gs
    induction gs with
    | nil =>
        intro acc₁ acc₂ hlen hinv
        exact ⟨hlen, hinv⟩
    | cons g gs ih =>
        intro acc₁ acc₂ hlen hinv
        simp only [evalMonoGates, List.foldl_cons] at ih ⊢
        have hg : g.eval z₁ acc₁ = true → g.eval z₂ acc₂ = true := by
          cases g with
          | and l r =>
              intro h
              have ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
              exact Bool.and_eq_true_iff.mpr ⟨hwire acc₁ acc₂ hlen hinv l hl,
                hwire acc₁ acc₂ hlen hinv r hr⟩
          | or l r =>
              intro h
              rcases Bool.or_eq_true_iff.mp h with hl | hr
              · exact Bool.or_eq_true_iff.mpr (Or.inl (hwire acc₁ acc₂ hlen hinv l hl))
              · exact Bool.or_eq_true_iff.mpr (Or.inr (hwire acc₁ acc₂ hlen hinv r hr))
        apply ih
        · simp [hlen]
        · intro idx hlt hget
          have hlen1 : (acc₁ ++ [g.eval z₁ acc₁]).length = acc₁.length + 1 := by simp
          rw [hlen1] at hlt
          by_cases hlt' : idx < acc₁.length
          · have h1' : (acc₁ ++ [g.eval z₁ acc₁]).getD idx false = acc₁.getD idx false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
            have h2' : (acc₂ ++ [g.eval z₂ acc₂]).getD idx false = acc₂.getD idx false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : idx < acc₂.length)]
            rw [h1'] at hget
            rw [h2']
            exact hinv idx hlt' hget
          · have heq : idx = acc₁.length := by omega
            subst heq
            have h1' : (acc₁ ++ [g.eval z₁ acc₁]).getD acc₁.length false = g.eval z₁ acc₁ := by
              simp [List.getD_eq_getElem?_getD]
            have h2' : (acc₂ ++ [g.eval z₂ acc₂]).getD acc₁.length false = g.eval z₂ acc₂ := by
              rw [hlen]; simp [List.getD_eq_getElem?_getD]
            rw [h1'] at hget
            rw [h2']
            exact hg hget
  have ⟨hlen, hinv⟩ := hgates C.gates [] [] rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))
  exact hwire _ _ hlen hinv C.output h1

/-- Equivalence between canonical `(cliqueAssign, coloringAssign)` separation and full graph-level
`Clique–Coloring(n, k, s)` separation for any monotone function `f`. -/
theorem separatesCliqueSColoringFn_iff_canonical {n k s : Nat}
    {f : Assignment (n * n) → Bool}
    (hmono : ∀ z₁ z₂, (∀ e, z₁ e = true → z₂ e = true) → f z₁ = true → f z₂ = true) :
    SeparatesCliqueSColoringFn n k s f ↔
      ((∀ S : Finset (Fin n), S.card = k → f (cliqueAssign S) = true) ∧
       (∀ col : Fin n → Fin s, f (coloringAssign col) = false)) := by
  constructor
  · rintro ⟨hpos, hneg⟩
    exact ⟨fun S hS => hpos _ (hasClique_cliqueAssign hS),
           fun col => hneg _ (isColorable_coloringAssign col)⟩
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun z hclq => ?_, fun z hcol => ?_⟩
    · obtain ⟨S, hcard, hle⟩ := cliqueAssign_le_of_hasClique hclq
      exact hmono _ _ hle (hpos S hcard)
    · obtain ⟨col, hle⟩ := le_coloringAssign_of_isColorable hcol
      cases hf : f z with
      | false => rfl
      | true =>
          have hT := hmono z (coloringAssign col) hle hf
          rw [hneg col] at hT
          cases hT

/-- For any `MonotoneCircuit (n * n)`, `SeparatesCliqueSColoring n k s C` is equivalent to
`SeparatesCliqueSColoringFn n k s C.eval`. -/
theorem separatesCliqueSColoring_iff_fn {n k s : Nat} (C : MonotoneCircuit (n * n)) :
    SeparatesCliqueSColoring n k s C ↔ SeparatesCliqueSColoringFn n k s C.eval :=
  (separatesCliqueSColoringFn_iff_canonical (fun _ _ hle h => monotoneCircuit_eval_mono C hle h)).symm

/-- Any monotone circuit computing `hasClique n k` separates `k`-cliques from `s`-colorings
for every `s < k`. -/
theorem separatesCliqueSColoring_of_computesClique {n k s : Nat} (hsk : s < k)
    {C : MonotoneCircuit (n * n)} (hC : ComputesClique n k C) :
    SeparatesCliqueSColoring n k s C := by
  refine ⟨fun S hS => (hC _).mpr (hasClique_cliqueAssign hS), fun col => ?_⟩
  cases h : C.eval (coloringAssign col) with
  | false => rfl
  | true =>
      exact False.elim (not_hasClique_of_isColorable hsk (isColorable_coloringAssign col) ((hC _).mp h))

/-- Monotonicity of `SeparatesCliqueSColoring` in `s`: separating `k`-cliques from `s₂`-colorings
implies separating them from `s₁`-colorings whenever `s₁ ≤ s₂`. -/
theorem separatesCliqueSColoring_mono_s {n k s₁ s₂ : Nat} (hs : s₁ ≤ s₂)
    {C : MonotoneCircuit (n * n)} (hsep : SeparatesCliqueSColoring n k s₂ C) :
    SeparatesCliqueSColoring n k s₁ C := by
  refine ⟨hsep.1, fun col => ?_⟩
  let col' : Fin n → Fin s₂ := fun u => Fin.castLE hs (col u)
  have heq : coloringAssign col = coloringAssign col' := by
    funext e
    simp only [coloringAssign, col']
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ne_eq, Fin.ext_iff, Fin.val_castLE]
  rw [heq]
  exact hsep.2 col'

/-- Gate-by-gate approximation invariant for arbitrary color count `s` (`evalMonoGates_approx_gen`),
built directly on the public `approx_gate_exists` lemma from `MonotoneKWAndRazborovBarrier`. -/
private theorem evalMonoGates_approx_gen {n k s ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ s) :
    ∀ (gs : List (MonoGate (n * n)))
      (prev : List (Finset (Finset (Fin n))))
      (posErr : Finset (Finset (Fin n)))
      (negErr : Finset (Fin n → Fin s)),
      (∀ A ∈ prev, ValidApprox ℓ p A) →
      let m := sunflowerThreshold ℓ p
      ∃ (res : List (Finset (Finset (Fin n))))
        (posErr' : Finset (Finset (Fin n)))
        (negErr' : Finset (Fin n → Fin s)),
        res.length = prev.length + gs.length ∧
        posErr ⊆ posErr' ∧
        negErr ⊆ negErr' ∧
        (∀ A ∈ res, ValidApprox ℓ p A) ∧
        posErr'.card ≤ posErr.card + gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr'.card * 2 ^ p ≤ negErr.card * 2 ^ p + gs.length * m ^ 2 * s ^ n ∧
        (∀ S ∈ allKCliques n k, S ∉ posErr' →
          ∀ vals : List Bool, vals.length = prev.length →
          (∀ idx, idx < prev.length → vals.getD idx false = true →
            approxClique (prev.getD idx ∅) S = true) →
          ∀ idx, idx < res.length →
            (evalMonoGates (cliqueAssign S) gs vals).getD idx false = true →
            approxClique (res.getD idx ∅) S = true) ∧
        (∀ col : Fin n → Fin s, col ∉ negErr' →
          ∀ vals : List Bool, vals.length = prev.length →
          (∀ idx, idx < prev.length → approxColor (prev.getD idx ∅) col = true →
            vals.getD idx false = true) →
          ∀ idx, idx < res.length →
            approxColor (res.getD idx ∅) col = true →
            (evalMonoGates (coloringAssign col) gs vals).getD idx false = true) := by
  intro gs
  induction gs with
  | nil =>
      intro prev posErr negErr hprev
      refine ⟨prev, posErr, negErr, by simp, Finset.Subset.refl _, Finset.Subset.refl _,
        hprev, by simp, by simp, ?_, ?_⟩
      · intro S _ _ vals _ hinv idx hidx hval
        exact hinv idx hidx hval
      · intro col _ vals _ hinv idx hidx hcol
        exact hinv idx hidx hcol
  | cons g gs ih =>
      intro prev posErr negErr hprev
      let m := sunflowerThreshold ℓ p
      let wL : MonoWire (n * n) := match g with | .and l _ => l | .or l _ => l
      let wR : MonoWire (n * n) := match g with | .and _ r => r | .or _ r => r
      let isOr : Bool := match g with | .and _ _ => false | .or _ _ => true
      have hAL : ValidApprox ℓ p (approxOfWire prev wL) := approxOfWire_valid hℓ hp prev hprev wL
      have hAR : ValidApprox ℓ p (approxOfWire prev wR) := approxOfWire_valid hℓ hp prev hprev wR
      obtain ⟨A', pe, ne, hA'val, hpeCard, hneCard, hpeSpec, hneSpec⟩ :=
        approx_gate_exists (c := s) hp hℓk hkn h2l hAL hAR isOr
      let prev1 := prev ++ [A']
      have hprev1_val : ∀ A ∈ prev1, ValidApprox ℓ p A := by
        intro A hA
        rcases List.mem_append.mp hA with h | h
        · exact hprev A h
        · rw [List.mem_singleton.mp h]; exact hA'val
      obtain ⟨res, posErr', negErr', hresLen, hposSub, hnegSub, hresVal,
        hposCard, hnegCard, hposInv, hnegInv⟩ :=
        ih prev1 (posErr ∪ pe) (negErr ∪ ne) hprev1_val
      have hlen1 : prev1.length = prev.length + 1 := by simp [prev1]
      refine ⟨res, posErr', negErr', by rw [hresLen, hlen1, List.length_cons]; omega,
        Finset.Subset.trans Finset.subset_union_left hposSub,
        Finset.Subset.trans Finset.subset_union_left hnegSub,
        hresVal, ?_, ?_, ?_, ?_⟩
      · have hu : (posErr ∪ pe).card ≤ posErr.card + pe.card := Finset.card_union_le _ _
        have hstep : (posErr ∪ pe).card ≤ posErr.card + m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) :=
          Nat.le_trans hu (Nat.add_le_add_left hpeCard _)
        calc posErr'.card
            ≤ (posErr ∪ pe).card + gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := hposCard
          _ ≤ (posErr.card + m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))) +
              gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) :=
            Nat.add_le_add_right hstep _
          _ = posErr.card + (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
      · have hu : (negErr ∪ ne).card ≤ negErr.card + ne.card := Finset.card_union_le _ _
        have h1 : (negErr ∪ ne).card * 2 ^ p ≤ negErr.card * 2 ^ p + ne.card * 2 ^ p := by
          calc (negErr ∪ ne).card * 2 ^ p ≤ (negErr.card + ne.card) * 2 ^ p := Nat.mul_le_mul_right _ hu
            _ = negErr.card * 2 ^ p + ne.card * 2 ^ p := Nat.add_mul _ _ _
        have hstep : (negErr ∪ ne).card * 2 ^ p ≤ negErr.card * 2 ^ p + m ^ 2 * s ^ n :=
          Nat.le_trans h1 (Nat.add_le_add_left hneCard _)
        calc negErr'.card * 2 ^ p
            ≤ (negErr ∪ ne).card * 2 ^ p + gs.length * m ^ 2 * s ^ n := hnegCard
          _ ≤ (negErr.card * 2 ^ p + m ^ 2 * s ^ n) + gs.length * m ^ 2 * s ^ n :=
            Nat.add_le_add_right hstep _
          _ = negErr.card * 2 ^ p + (gs.length + 1) * m ^ 2 * s ^ n := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
      · intro S hSk hSnot vals hvalsLen hinv
        have hSnotPe : S ∉ pe := fun h => hSnot (hposSub (Finset.mem_union_right posErr h))
        have hinv' : ∀ idx, idx < vals.length → vals.getD idx false = true →
            approxClique (prev.getD idx ∅) S = true := fun idx hi => hinv idx (by omega)
        have hstep_ok : ∀ idx, idx < prev1.length →
            (vals ++ [g.eval (cliqueAssign S) vals]).getD idx false = true →
            approxClique (prev1.getD idx ∅) S = true := by
          intro idx hidx hval
          rw [hlen1] at hidx
          by_cases hlt : idx < prev.length
          · have h1 : (vals ++ [g.eval (cliqueAssign S) vals]).getD idx false = vals.getD idx false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : idx < vals.length)]
            have h2 : prev1.getD idx ∅ = prev.getD idx ∅ := by
              simp [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [h1] at hval; rw [h2]; exact hinv idx hlt hval
          · have heq : idx = prev.length := by omega
            subst heq
            have h1 : (vals ++ [g.eval (cliqueAssign S) vals]).getD prev.length false =
                g.eval (cliqueAssign S) vals := by
              rw [← hvalsLen]; simp [List.getD_eq_getElem?_getD]
            have h2 : prev1.getD prev.length ∅ = A' := by
              simp [prev1, List.getD_eq_getElem?_getD]
            rw [h1] at hval; rw [h2]
            have hcomb : (if isOr then approxClique (approxOfWire prev wL) S ||
                approxClique (approxOfWire prev wR) S
              else approxClique (approxOfWire prev wL) S &&
                approxClique (approxOfWire prev wR) S) = true := by
              cases g with
              | and l r =>
                  dsimp only [wL, wR, isOr]
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
                  have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hval
                  exact ⟨approxOfWire_clique_exact prev vals S hvalsLen hinv' l hL,
                    approxOfWire_clique_exact prev vals S hvalsLen hinv' r hR⟩
              | or l r =>
                  dsimp only [wL, wR, isOr]
                  simp only [↓reduceIte, Bool.or_eq_true]
                  rcases Bool.or_eq_true_iff.mp hval with hL | hR
                  · exact Or.inl (approxOfWire_clique_exact prev vals S hvalsLen hinv' l hL)
                  · exact Or.inr (approxOfWire_clique_exact prev vals S hvalsLen hinv' r hR)
            cases hA' : approxClique A' S with
            | true => rfl
            | false => exact False.elim (hSnotPe (hpeSpec S hSk hcomb hA'))
        exact hposInv S hSk hSnot (vals ++ [g.eval (cliqueAssign S) vals])
          (by simp [prev1, hvalsLen]) hstep_ok
      · intro col hcolNot vals hvalsLen hinv
        have hcolNotNe : col ∉ ne := fun h => hcolNot (hnegSub (Finset.mem_union_right negErr h))
        have hinv' : ∀ idx, idx < vals.length → approxColor (prev.getD idx ∅) col = true →
            vals.getD idx false = true := fun idx hi => hinv idx (by omega)
        have hstep_ok : ∀ idx, idx < prev1.length →
            approxColor (prev1.getD idx ∅) col = true →
            (vals ++ [g.eval (coloringAssign col) vals]).getD idx false = true := by
          intro idx hidx hcolT
          rw [hlen1] at hidx
          by_cases hlt : idx < prev.length
          · have h1 : (vals ++ [g.eval (coloringAssign col) vals]).getD idx false = vals.getD idx false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : idx < vals.length)]
            have h2 : prev1.getD idx ∅ = prev.getD idx ∅ := by
              simp [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            rw [h2] at hcolT; rw [h1]; exact hinv idx hlt hcolT
          · have heq : idx = prev.length := by omega
            subst heq
            have h1 : (vals ++ [g.eval (coloringAssign col) vals]).getD prev.length false =
                g.eval (coloringAssign col) vals := by
              rw [← hvalsLen]; simp [List.getD_eq_getElem?_getD]
            have h2 : prev1.getD prev.length ∅ = A' := by
              simp [prev1, List.getD_eq_getElem?_getD]
            rw [h2] at hcolT; rw [h1]
            have hcomb : (if isOr then approxColor (approxOfWire prev wL) col ||
                approxColor (approxOfWire prev wR) col
              else approxColor (approxOfWire prev wL) col &&
                approxColor (approxOfWire prev wR) col) = true := by
              cases h : (if isOr then approxColor (approxOfWire prev wL) col ||
                  approxColor (approxOfWire prev wR) col
                else approxColor (approxOfWire prev wL) col &&
                  approxColor (approxOfWire prev wR) col) with
              | true => rfl
              | false => exact False.elim (hcolNotNe (hneSpec col hcolT h))
            cases g with
            | and l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcomb
                have hL := approxOfWire_color_exact prev vals col hvalsLen hinv' l hcomb.1
                have hR := approxOfWire_color_exact prev vals col hvalsLen hinv' r hcomb.2
                simp [MonoGate.eval, hL, hR]
            | or l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [↓reduceIte, Bool.or_eq_true] at hcomb
                rcases hcomb with hL' | hR'
                · have hL := approxOfWire_color_exact prev vals col hvalsLen hinv' l hL'
                  simp [MonoGate.eval, hL]
                · have hR := approxOfWire_color_exact prev vals col hvalsLen hinv' r hR'
                  simp [MonoGate.eval, hR]
        exact hnegInv col hcolNot (vals ++ [g.eval (coloringAssign col) vals])
          (by simp [prev1, hvalsLen]) hstep_ok

/-- **Generalized Alon–Boppana Master Dichotomy (`alon_boppana_general_master_bound`):**
For any `n, k, s, ℓ, p` with `2 ≤ p`, `2 ≤ ℓ`, `ℓ + 1 ≤ k ≤ n`, and `2 * ℓ.choose 2 ≤ s`,
let `m = sunflowerThreshold ℓ p = ℓ! * (p - 1)^ℓ`. Any `MonotoneCircuit (n * n)` separating
`k`-cliques from `s`-colorings satisfies either
`n ^ (ℓ + 1) ≤ C.size * m ^ 2 * k ^ (ℓ + 1)` or `2 ^ (p - 1) ≤ C.size * m ^ 2`. -/
theorem alon_boppana_general_master_bound {n k s ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ s)
    {C : MonotoneCircuit (n * n)} (hsep : SeparatesCliqueSColoring n k s C) :
    let m := sunflowerThreshold ℓ p
    n ^ (ℓ + 1) ≤ C.size * m ^ 2 * k ^ (ℓ + 1) ∨
    2 ^ (p - 1) ≤ C.size * m ^ 2 := by
  intro m
  obtain ⟨res, posErr, negErr, hresLen, _, _, hresVal, hposCard, hnegCard, hposInv, hnegInv⟩ :=
    evalMonoGates_approx_gen (s := s) hp hℓ hℓk hkn h2l C.gates [] ∅ ∅
      (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty] at hresLen hposCard
  simp only [Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hnegCard
  let Aout := approxOfWire res C.output
  have hAout_val : ValidApprox ℓ p Aout := approxOfWire_valid hℓ hp res hresVal C.output
  by_cases hAempty : Aout = ∅
  · left
    have hall_err : allKCliques n k ⊆ posErr := by
      intro S hSk
      by_contra hnot
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
      have hCT : C.eval (cliqueAssign S) = true := hsep.1 S hScard
      have hvals_len : (evalMonoGates (cliqueAssign S) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hposInv S hSk hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxClique Aout S = true :=
        approxOfWire_clique_exact res (evalMonoGates (cliqueAssign S) C.gates []) S
          hvals_len (fun idx hi => hgate_ok idx (by omega)) C.output hCT
      rw [hAempty] at hAoutT
      obtain ⟨X, hX, _⟩ := of_decide_eq_true hAoutT
      exact Finset.notMem_empty X hX
    have hchoose_le : n.choose k ≤ C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      calc n.choose k = (allKCliques n k).card := (card_allKCliques n k).symm
        _ ≤ posErr.card := Finset.card_le_card hall_err
        _ ≤ C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := hposCard
    have hchoose_pos : 0 < n.choose k := Nat.choose_pos hkn
    have hmul : n ^ (ℓ + 1) * n.choose k ≤ (C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by
      calc n ^ (ℓ + 1) * n.choose k
          ≤ n ^ (ℓ + 1) * (C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))) :=
            Nat.mul_le_mul_left _ hchoose_le
        _ = (C.size * m ^ 2) * (n ^ (ℓ + 1) * (n - (ℓ + 1)).choose (k - (ℓ + 1))) := by ac_rfl
        _ ≤ (C.size * m ^ 2) * (k ^ (ℓ + 1) * n.choose k) :=
            Nat.mul_le_mul_left _ (pow_mul_choose_sub_le hℓk hkn)
        _ = (C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  · right
    have hAne : Aout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    obtain ⟨X, hXA⟩ := hAne
    have hXsize : X.card ≤ ℓ := hAout_val.2 X hXA
    have hrain_sub : Finset.univ.filter (fun col : Fin n → Fin s => isRainbow col X) ⊆ negErr := by
      intro col hcol
      have hrain : isRainbow col X := (Finset.mem_filter.mp hcol).2
      by_contra hnot
      have hvals_len : (evalMonoGates (coloringAssign col) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hnegInv col hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxColor Aout col = true := decide_eq_true ⟨X, hXA, hrain⟩
      have hCT : C.eval (coloringAssign col) = true :=
        approxOfWire_color_exact res (evalMonoGates (coloringAssign col) C.gates []) col
          hvals_len (fun idx hi => hgate_ok idx (by omega)) C.output hAoutT
      rw [hsep.2 col] at hCT
      cases hCT
    have hhalf : s ^ n ≤ 2 * negErr.card := by
      calc s ^ n ≤ 2 * (Finset.univ.filter (fun col : Fin n → Fin s => isRainbow col X)).card :=
            card_rainbow_ge_half h2l X hXsize
        _ ≤ 2 * negErr.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hrain_sub)
    have hpow_split : 2 ^ p = 2 ^ (p - 1) * 2 := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Nat.pow_succ]
    have hs_pos : 0 < s := by
      have hch : 1 ≤ ℓ.choose 2 := by
        rw [Nat.choose_two_right]
        have h1 : 2 ≤ ℓ * (ℓ - 1) := by
          have : 1 ≤ ℓ - 1 := by omega
          exact Nat.mul_le_mul hℓ this
        omega
      omega
    have hsn_pos : 0 < s ^ n := Nat.pow_pos hs_pos
    have hmul : 2 ^ (p - 1) * s ^ n ≤ (C.size * m ^ 2) * s ^ n := by
      calc 2 ^ (p - 1) * s ^ n ≤ 2 ^ (p - 1) * (2 * negErr.card) := Nat.mul_le_mul_left _ hhalf
        _ = negErr.card * (2 ^ (p - 1) * 2) := by ac_rfl
        _ = negErr.card * 2 ^ p := by rw [← hpow_split]
        _ ≤ (C.size * m ^ 2) * s ^ n := hnegCard
    exact Nat.le_of_mul_le_mul_right hmul hsn_pos

end GeneralizedCliqueColoring

section SharpExponentialLowerBound

/-! ## Section 3: Alon–Boppana (1987) Sharp Exponential Monotone Circuit Lower Bound -/

/-- Vertex-count threshold `512 * t^6 * (Nat.log 2 t + 2)^2` for the sharpened Alon–Boppana
`2^{Ω((n / log² n)^{1/6})}` lower bound with clique parameter `k = t^2 + 1 = Θ((n / log² n)^{1/3})`. -/
def abVertexThreshold (t : Nat) : Nat :=
  512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2

private theorem ab_factorial_le_pow (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      exact Nat.mul_le_mul_left (t + 1) (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ t) t))

private theorem ab_le_two_pow_pred {r : Nat} (hr : 1 ≤ r) : r ≤ 2 ^ (r - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
      cases r with
      | zero => simp
      | succ r =>
          have h := ih (by omega)
          simp only [Nat.add_sub_cancel] at h ⊢
          rw [Nat.pow_succ']
          omega

/-- **Alon–Boppana (1987) Sharp Exponential Monotone Circuit Lower Bound for `Clique–Coloring(n, k, s)`
(`alon_boppana_clique_coloring_monotone_lb`):**
For every `t ≥ 2`, `n ≥ abVertexThreshold t = 512 * t^6 * (Nat.log 2 t + 2)^2`, `k = t^2 + 1`
(so `k = Θ((n / log² n)^{1/3})`), and any color count `s ≥ t^2` (in particular `s = k - 1 = t^2`):
every `MonotoneCircuit (n * n)` separating `k`-cliques from `s`-colorings has exponential size
`2 ^ t ≤ C.size` (`2^{Ω((n / log² n)^{1/6})}`), strictly strengthening the `256 * t^8` (`2^{Ω(n^{1/8})}`)
bound of `MonotoneKWAndRazborovBarrier.razborov_alon_boppana_exp_bound`. -/
theorem alon_boppana_clique_coloring_monotone_lb {t n s : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n) (hs : t ^ 2 ≤ s)
    {C : MonotoneCircuit (n * n)} (hsep : SeparatesCliqueSColoring n (t ^ 2 + 1) s C) :
    2 ^ t ≤ C.size := by
  let k := t ^ 2 + 1
  let ℓ := t
  let r := Nat.log 2 t + 2
  let p := 10 * t * r
  have hr_ge3 : 3 ≤ r := by
    have hlog1 : 1 ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    dsimp only [r]; omega
  have hp : 2 ≤ p := by
    dsimp only [p]
    rw [Nat.mul_assoc]
    have htr : 6 ≤ t * r := Nat.mul_le_mul ht hr_ge3
    omega
  have hℓk : ℓ + 1 ≤ k := by
    have : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right t (by omega)
    dsimp only [ℓ, k]; omega
  have hkt2 : k ≤ 2 * t ^ 2 := by
    have : 1 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (by omega) (by omega)
    dsimp only [k]; omega
  have h2t2_le_thresh : 2 * t ^ 2 ≤ abVertexThreshold t := by
    dsimp only [abVertexThreshold]
    have ht26 : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have hr2 : 1 ≤ (Nat.log 2 t + 2) ^ 2 := Nat.pow_pos (by omega)
    have h1 : 2 * t ^ 2 ≤ 512 * t ^ 6 := by omega
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hr2)
  have hkn : k ≤ n := Nat.le_trans hkt2 (Nat.le_trans h2t2_le_thresh hn)
  have h2l : 2 * ℓ.choose 2 ≤ s := by
    dsimp only [ℓ]
    rw [Nat.choose_two_right]
    have hdiv : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le (t * (t - 1)) 2
    have hmul : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    rw [← Nat.pow_two] at hmul
    exact Nat.le_trans hdiv (Nat.le_trans hmul hs)
  let m := sunflowerThreshold ℓ p
  have hm_pos : 0 < m := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  have hm_le : m ≤ (10 * t ^ 2 * r) ^ t := by
    calc m = t.factorial * (p - 1) ^ t := rfl
      _ ≤ t ^ t * p ^ t :=
          Nat.mul_le_mul (ab_factorial_le_pow t) (Nat.pow_le_pow_left (Nat.sub_le p 1) t)
      _ = (t * p) ^ t := (Nat.mul_pow t p t).symm
      _ = (10 * t ^ 2 * r) ^ t := by
          have htp : t * p = 10 * t ^ 2 * r := by
            dsimp only [p]; rw [Nat.pow_two]; ac_rfl
          rw [htp]
  have hm2_le : m ^ 2 ≤ (100 * t ^ 4 * r ^ 2) ^ t := by
    calc m ^ 2 ≤ ((10 * t ^ 2 * r) ^ t) ^ 2 := Nat.pow_le_pow_left hm_le 2
      _ = ((10 * t ^ 2 * r) ^ 2) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      _ = (100 * t ^ 4 * r ^ 2) ^ t := by
          have hsq : (10 * t ^ 2 * r) ^ 2 = 100 * t ^ 4 * r ^ 2 := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
          rw [hsq]
  rcases alon_boppana_general_master_bound hp ht hℓk hkn h2l hsep with hA | hB
  · have hbase : 2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2) ≤ abVertexThreshold t := by
      have hpow6 : t ^ 4 * t ^ 2 = t ^ 6 := (Nat.pow_add t 4 2).symm
      have heq : 2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2) = 400 * t ^ 6 * r ^ 2 := by
        calc 2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2)
            = (2 * 100 * 2) * (t ^ 4 * t ^ 2) * r ^ 2 := by ac_rfl
          _ = 400 * t ^ 6 * r ^ 2 := by rw [hpow6]
      rw [heq]
      dsimp only [abVertexThreshold, r]
      have h400 : 400 * t ^ 6 ≤ 512 * t ^ 6 := Nat.mul_le_mul_right _ (by decide)
      exact Nat.mul_le_mul_right _ h400
    have hstep : 2 ^ t * (m ^ 2 * k ^ (t + 1)) ≤ n ^ (t + 1) := by
      calc 2 ^ t * (m ^ 2 * k ^ (t + 1))
          ≤ 2 ^ t * ((100 * t ^ 4 * r ^ 2) ^ t * (2 * t ^ 2) ^ (t + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hm2_le (Nat.pow_le_pow_left hkt2 _))
        _ = (2 * t ^ 2) * (2 ^ t * (100 * t ^ 4 * r ^ 2) ^ t * (2 * t ^ 2) ^ t) := by
            rw [show (2 * t ^ 2) ^ (t + 1) = (2 * t ^ 2) * (2 * t ^ 2) ^ t from Nat.pow_succ']
            ac_rfl
        _ = (2 * t ^ 2) * (2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2)) ^ t := by
            rw [← Nat.mul_pow, ← Nat.mul_pow]
        _ ≤ abVertexThreshold t * (abVertexThreshold t) ^ t :=
            Nat.mul_le_mul h2t2_le_thresh (Nat.pow_le_pow_left hbase t)
        _ = (abVertexThreshold t) ^ (t + 1) := Nat.pow_succ'.symm
        _ ≤ n ^ (t + 1) := Nat.pow_le_pow_left hn (t + 1)
    have hpos_rhs : 0 < m ^ 2 * k ^ (t + 1) :=
      Nat.mul_pos (Nat.pow_pos hm_pos) (Nat.pow_pos (by dsimp only [k]; omega))
    have hA' : n ^ (t + 1) ≤ C.size * (m ^ 2 * k ^ (t + 1)) := by
      simpa only [Nat.mul_assoc] using hA
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep hA') hpos_rhs
  · have ht_lt : t < 2 ^ (r - 1) := by
      have h1 : r - 1 = Nat.log 2 t + 1 := by dsimp only [r]; omega
      rw [h1]
      exact Nat.lt_pow_succ_log_self (by decide) t
    have ht_le : t ≤ 2 ^ (r - 1) := Nat.le_of_lt ht_lt
    have hr_le : r ≤ 2 ^ (r - 1) := ab_le_two_pow_pred (by omega)
    have hbase2 : 10 * t ^ 2 * r ≤ 2 ^ (4 * r) := by
      have ht2_le : t ^ 2 ≤ 2 ^ (2 * (r - 1)) := by
        calc t ^ 2 ≤ (2 ^ (r - 1)) ^ 2 := Nat.pow_le_pow_left ht_le 2
          _ = 2 ^ ((r - 1) * 2) := (Nat.pow_mul 2 (r - 1) 2).symm
          _ = 2 ^ (2 * (r - 1)) := by rw [Nat.mul_comm]
      have h10 : 10 ≤ 2 ^ 4 := by decide
      have hexp : 4 + 2 * (r - 1) + (r - 1) ≤ 4 * r := by omega
      calc 10 * t ^ 2 * r
          ≤ 2 ^ 4 * 2 ^ (2 * (r - 1)) * 2 ^ (r - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul h10 ht2_le) hr_le
        _ = 2 ^ (4 + 2 * (r - 1) + (r - 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (4 * r) := Nat.pow_le_pow_right (by omega) hexp
    have hm_pow2 : m ≤ 2 ^ (4 * r * t) := by
      calc m ≤ (10 * t ^ 2 * r) ^ t := hm_le
        _ ≤ (2 ^ (4 * r)) ^ t := Nat.pow_le_pow_left hbase2 t
        _ = 2 ^ (4 * r * t) := (Nat.pow_mul 2 (4 * r) t).symm
    have hm2_pow2 : m ^ 2 ≤ 2 ^ (8 * r * t) := by
      calc m ^ 2 ≤ (2 ^ (4 * r * t)) ^ 2 := Nat.pow_le_pow_left hm_pow2 2
        _ = 2 ^ (4 * r * t * 2) := (Nat.pow_mul 2 (4 * r * t) 2).symm
        _ = 2 ^ (8 * r * t) := by
            have : 4 * r * t * 2 = 8 * r * t := by ring
            rw [this]
    have hexp_le : t + 8 * r * t ≤ p - 1 := by
      have hrt : 3 * t ≤ r * t := Nat.mul_le_mul_right t hr_ge3
      have h8 : 8 * r * t = 8 * (r * t) := by ring
      have hpr : p = 10 * (r * t) := by dsimp only [p]; ring
      omega
    have hmul : 2 ^ t * m ^ 2 ≤ C.size * m ^ 2 := by
      calc 2 ^ t * m ^ 2 ≤ 2 ^ t * 2 ^ (8 * r * t) := Nat.mul_le_mul_left _ hm2_pow2
        _ = 2 ^ (t + 8 * r * t) := (Nat.pow_add 2 t (8 * r * t)).symm
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hexp_le
        _ ≤ C.size * m ^ 2 := hB
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hm_pos)

/-- Sharp exponential monotone circuit lower bound for `CLIQUE(n, k)` (`k = t^2 + 1`):
immediate corollary of `alon_boppana_clique_coloring_monotone_lb` with `s = t^2 = k - 1`. -/
theorem alon_boppana_clique_monotone_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n)
    {C : MonotoneCircuit (n * n)} (hC : ComputesClique n (t ^ 2 + 1) C) :
    2 ^ t ≤ C.size :=
  alon_boppana_clique_coloring_monotone_lb ht hn (Nat.le_refl _)
    (separatesCliqueSColoring_of_computesClique (by omega) hC)

/-- **Any-Separator Exponential Lower Bound (`alon_boppana_any_monotone_separator_lb`):**
For ANY Boolean function `f : Assignment (n * n) → Bool` separating `k`-cliques (`k = t^2 + 1`)
from `s`-colorable graphs (`t^2 ≤ s`) at `n ≥ abVertexThreshold t`, every `MonotoneCircuit (n * n)`
computing `f` has exponential size `2 ^ t ≤ C.size`. -/
theorem alon_boppana_any_monotone_separator_lb {t n s : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n) (hs : t ^ 2 ≤ s)
    {f : Assignment (n * n) → Bool}
    (hf : SeparatesCliqueSColoringFn n (t ^ 2 + 1) s f)
    {C : MonotoneCircuit (n * n)} (hC : ∀ z, C.eval z = f z) :
    2 ^ t ≤ C.size := by
  apply alon_boppana_clique_coloring_monotone_lb ht hn hs
  refine ⟨fun S hS => ?_, fun col => ?_⟩
  · rw [hC]; exact hf.1 _ (hasClique_cliqueAssign hS)
  · rw [hC]; exact hf.2 _ (isColorable_coloringAssign col)

private theorem ab_mul_pow_lt_two_pow :
    ∀ (e c : Nat), ∃ T : Nat, ∀ t : Nat, T ≤ t → c * t ^ e < 2 ^ t := by
  intro e
  induction e with
  | zero =>
      intro c
      refine ⟨c + 1, fun t ht => ?_⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_trans (by omega) Nat.lt_two_pow_self
  | succ e ih =>
      intro c
      obtain ⟨T₁, hT₁⟩ := ih (c * 3 ^ (e + 1))
      refine ⟨2 * max T₁ 1, fun t ht => ?_⟩
      let u := t / 2
      have huT : T₁ ≤ u := by dsimp only [u]; omega
      have hu1 : 1 ≤ u := by dsimp only [u]; omega
      have htu : t ≤ 3 * u := by dsimp only [u]; omega
      have h2u : 2 * u ≤ t := by dsimp only [u]; omega
      have h1 : c * t ^ (e + 1) ≤ (c * 3 ^ (e + 1)) * u ^ (e + 1) := by
        calc c * t ^ (e + 1) ≤ c * (3 * u) ^ (e + 1) :=
              Nat.mul_le_mul_left c (Nat.pow_le_pow_left htu _)
          _ = c * (3 ^ (e + 1) * u ^ (e + 1)) := by rw [Nat.mul_pow]
          _ = (c * 3 ^ (e + 1)) * u ^ (e + 1) := (Nat.mul_assoc _ _ _).symm
      have h2 : (c * 3 ^ (e + 1)) * u ^ e < 2 ^ u := hT₁ u huT
      have h3 : u < 2 ^ u := Nat.lt_two_pow_self
      have h4 : (c * 3 ^ (e + 1)) * u ^ (e + 1) < 2 ^ u * 2 ^ u := by
        rw [Nat.pow_succ u e, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul'' h2 h3
      have h5 : 2 ^ u * 2 ^ u ≤ 2 ^ t := by
        rw [← Nat.pow_add, show u + u = 2 * u by omega]
        exact Nat.pow_le_pow_right (by omega) h2u
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h4 h5)

/-- **Superpolynomial Separation Against Every Polynomial Degree (`alon_boppana_superpoly_clique_coloring_lb`):**
For every polynomial bound `A * (n * n + 2) ^ d`, there exist `t ≥ 2` and `n = abVertexThreshold t`
such that every `MonotoneCircuit (n * n)` separating `(t^2 + 1)`-cliques from `t^2`-colorings
strictly exceeds `A * (n * n + 2) ^ d`. -/
theorem alon_boppana_superpoly_clique_coloring_lb (A d : Nat) :
    ∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ C : MonotoneCircuit (n * n),
        SeparatesCliqueSColoring n (t ^ 2 + 1) (t ^ 2) C →
        A * (n * n + 2) ^ d < C.size := by
  obtain ⟨T, hT⟩ := ab_mul_pow_lt_two_pow (16 * d) (A * 4096 ^ (2 * d))
  let t := max T 2
  have ht2 : 2 ≤ t := le_max_right T 2
  have htT : T ≤ t := le_max_left T 2
  refine ⟨t, ht2, fun C hsep => ?_⟩
  have hlb : 2 ^ t ≤ C.size :=
    alon_boppana_clique_coloring_monotone_lb ht2 (Nat.le_refl _) (Nat.le_refl _) hsep
  have hlog_le : Nat.log 2 t + 2 ≤ 2 * t := by
    have hlt : Nat.log 2 t < t := Nat.log_lt_self 2 (by omega)
    omega
  have hn_le : abVertexThreshold t ≤ 2048 * t ^ 8 := by
    dsimp only [abVertexThreshold]
    have hsq : (Nat.log 2 t + 2) ^ 2 ≤ 4 * t ^ 2 := by
      calc (Nat.log 2 t + 2) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left hlog_le 2
        _ = 4 * t ^ 2 := by rw [Nat.mul_pow]
    have hpow8 : t ^ 6 * t ^ 2 = t ^ 8 := (Nat.pow_add t 6 2).symm
    calc 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2
        ≤ 512 * t ^ 6 * (4 * t ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = (512 * 4) * (t ^ 6 * t ^ 2) := by ac_rfl
      _ = 2048 * t ^ 8 := by rw [hpow8]
  have hn2_le : abVertexThreshold t * abVertexThreshold t + 2 ≤ 4096 ^ 2 * t ^ 16 := by
    have ht8_pos : 1 ≤ t ^ 8 := Nat.pow_pos (by omega)
    have hn_le2 : abVertexThreshold t + 2 ≤ 4096 * t ^ 8 := by omega
    have h1 : abVertexThreshold t * abVertexThreshold t + 2 ≤ (4096 * t ^ 8) ^ 2 := by
      have hprod : abVertexThreshold t * abVertexThreshold t ≤ (2048 * t ^ 8) * (2048 * t ^ 8) :=
        Nat.mul_le_mul hn_le hn_le
      have hsq1 : (2048 * t ^ 8) * (2048 * t ^ 8) = 2048 ^ 2 * t ^ 16 := by
        rw [← Nat.pow_two, Nat.mul_pow, ← Nat.pow_mul]
      have hsq2 : (4096 * t ^ 8) ^ 2 = 4096 ^ 2 * t ^ 16 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have ht16 : 1 ≤ t ^ 16 := Nat.pow_pos (by omega)
      rw [hsq1] at hprod; rw [hsq2]; omega
    rwa [Nat.mul_pow, ← Nat.pow_mul] at h1
  have hpoly : A * (abVertexThreshold t * abVertexThreshold t + 2) ^ d ≤
      (A * 4096 ^ (2 * d)) * t ^ (16 * d) := by
    calc A * (abVertexThreshold t * abVertexThreshold t + 2) ^ d
        ≤ A * (4096 ^ 2 * t ^ 16) ^ d := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn2_le d)
      _ = A * ((4096 ^ 2) ^ d * (t ^ 16) ^ d) := by rw [Nat.mul_pow]
      _ = A * (4096 ^ (2 * d) * t ^ (16 * d)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ = (A * 4096 ^ (2 * d)) * t ^ (16 * d) := (Nat.mul_assoc _ _ _).symm
  exact Nat.lt_of_le_of_lt hpoly (Nat.lt_of_lt_of_le (hT t htT) hlb)

end SharpExponentialLowerBound

end PNP.AlonBoppanaSunflowerApproxCore

