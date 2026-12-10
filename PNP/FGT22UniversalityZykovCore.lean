/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `d`-Universality Dimension, Zykov's Clique Theorem, and Exact Hypergraph Independent Sets

This module formalizes Section 2 of Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard,
*A Variant of the VC-Dimension with Applications to Depth-3 Circuits*, *13th Innovations in
Theoretical Computer Science Conference (ITCS 2022)*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
(`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; preprint `https://arxiv.org/abs/2111.09671`):

1. **Trace, Shattering, VC-Dimension, and Repaired `d`-Universality (`Definitions 1–3`):**
   - Defines `trace`, `Shattered`, `vcDim`, the verbatim `IsDUniversalRaw` / `uDimRaw`, and the
     repaired `IsDUniversal` / `uDim` (requiring every `J ⊆ I` with `|J| ≤ d`, equivalently
     `|J| = min |I| d`, to be shattered on nonempty `F`).
   - Proves that `IsDUniversal` agrees identically with `IsDUniversalRaw` whenever `1 ≤ d ≤ |I|`,
     restores `vcDim F ≤ uDim F d` unconditionally for all `d`, and witnesses the `VC = 1`
     failure of verbatim Definition 3 on `φ₀` (`fgt22_e1_raw_def3_vc1_counterexample`).
2. **Frankl Squashing (`Lemma 4`) and Clique Equivalence (`Lemma 5`):**
   - Implements Frankl's squashing operator `squash F i`, proves cardinality preservation, strict
     total-size drop when non-downward-closed, and preservation of `¬HasPropU`, yielding
     `fgt22_lemma4_downward_closed_extremal`.
   - Defines `d`-uniform hypergraphs (`UniformHypergraph`), cliques, independent sets, and
     transversals, and proves `fgt22_lemma5_u_eq_k` (`u(n, r, d) = k(n, r, d)` for `d - 1 ≤ r`)
     together with Equation (1) (`i(n, r, d) = k(n, n - r, d)`).
3. **Self-Contained Zykov Symmetrization (`Theorem 6`) and `U₂` Bound (`Theorem 7`):**
   - Proves Zykov's clique-count generalization of Turán's theorem from first principles via
     twin-class cloning (`zykovCloneClass`), strict coarsening of the twin relation, complete
     multipartite balancing to `turanCliqueCount n r`, and AM-GM (`r ^ r * k(G) ≤ (n + r) ^ r`).
   - Deduces `Theorem 7` (`u(n, r, 2) = k(T_{n, r}) ≤ (n / r + 1) ^ r`) and exhibits the explicit
     `r > n / 2` separation from the Sauer–Shelah lemma on the half-weight Hamming ball.
4. **Repaired Chebyshev Inequality (`Lemma 11`), Downward-Monotone Expectation (`Lemma 9`),
   and Exact Hypergraph Independent Sets (`Lemma 12`, `Theorem 8`, `Theorem 13`):**
   - States and proves repaired `Lemma 11` for **non-increasing** sequences via the direct
     Chebyshev double sum (plus an explicit counterexample for non-decreasing sequences).
   - Proves `Claim 10`, `Lemma 9` (with exact uniform equality characterization), `Lemma 12`,
     `Theorem 8` (`i(n, r, d) = 2 ^ (n - r * d) * (2 ^ d - 1) ^ r` for `r * d ≤ n`, with disjoint
     hyperedges as the unique extremal structure), `Theorem 13` (`u(n, r, d)` for
     `(n - r) * d ≤ n`), and conditional `Conjecture 14` / `Theorem 15`.

## References

- Peter Frankl, Svyatoslav Gryaznov, and Navid Talebanfard (2022), *A Variant of the VC-Dimension
  with Applications to Depth-3 Circuits*, *ITCS 2022*, LIPIcs Vol. 215, Art. 72, pp. 72:1–72:19
  (`https://doi.org/10.4230/LIPIcs.ITCS.2022.72`; `https://arxiv.org/abs/2111.09671`).
- Peter Frankl (1983), *On the trace of finite sets*, *J. Combin. Theory Ser. A* 34(1):41–45
  (`https://doi.org/10.1016/0097-3165(83)90038-9`).
- Norbert Sauer (1971), *A generalization of a theorem of Turán*, *J. Combin. Theory Ser. B*
  10(2):109–112 (`https://doi.org/10.1016/0095-8956(71)90071-2`).
- Alexander A. Zykov (1949), *On some properties of linear complexes*, *Mat. Sbornik*
  66(2):163–188.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FGT22UniversalityZykovCore

open scoped BigOperators
open Finset

/-! ## Section 1: Trace, Shattering, VC-Dimension, and Repaired `d`-Universality -/

/-- A set system (family of subsets) on `[n] = Fin n`. -/
abbrev SetFamily (n : ℕ) := Finset (Finset (Fin n))

/-- Bijection between Boolean assignments `Fin n → Bool` and subsets `Finset (Fin n)`. -/
def assignmentToFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun σ := Finset.univ.filter fun i => σ i = true
  invFun S := fun i => decide (i ∈ S)
  left_inv σ := by
    funext i
    simp
  right_inv S := by
    ext i
    simp

/-- Membership in `assignmentToFinset n σ`. -/
@[simp] theorem mem_assignmentToFinset {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    i ∈ assignmentToFinset n σ ↔ σ i = true := by
  simp [assignmentToFinset]

/-- Definition 1: the trace `Tr_F(I) = {A ∩ I : A ∈ F}` of a set system `F` on `I ⊆ Fin n`. -/
def trace {n : ℕ} (F : SetFamily n) (I : Finset (Fin n)) : SetFamily n :=
  F.image (· ∩ I)

/-- Every element of `trace F I` is a subset of `I`. -/
theorem trace_subset_powerset {n : ℕ} (F : SetFamily n) (I : Finset (Fin n)) :
    trace F I ⊆ I.powerset := by
  intro S hS
  rcases mem_image.1 hS with ⟨A, _, rfl⟩
  exact mem_powerset.2 inter_subset_right

/-- Cardinality of `trace F I` is at most `2 ^ |I|`. -/
theorem card_trace_le {n : ℕ} (F : SetFamily n) (I : Finset (Fin n)) :
    (trace F I).card ≤ 2 ^ I.card := by
  calc (trace F I).card ≤ I.powerset.card := card_le_card (trace_subset_powerset F I)
    _ = 2 ^ I.card := card_powerset I

/-- Definition 2: `I` is shattered by `F` iff `|Tr_F(I)| = 2 ^ |I|`. -/
def Shattered {n : ℕ} (F : SetFamily n) (I : Finset (Fin n)) : Prop :=
  (trace F I).card = 2 ^ I.card

/-- Decidability of `Shattered`. -/
instance instDecidableShattered {n : ℕ} (F : SetFamily n) (I : Finset (Fin n)) :
    Decidable (Shattered F I) := by
  unfold Shattered; infer_instance

/-- `I` is shattered by `F` iff every subset `S ⊆ I` appears in `trace F I`. -/
theorem shattered_iff_forall_subset {n : ℕ} {F : SetFamily n} {I : Finset (Fin n)} :
    Shattered F I ↔ ∀ S ⊆ I, S ∈ trace F I := by
  constructor
  · intro hS S hSI
    have heq : trace F I = I.powerset :=
      eq_of_subset_of_card_le (trace_subset_powerset F I) (by rw [card_powerset, hS])
    rw [heq]
    exact mem_powerset.2 hSI
  · intro h
    have heq : trace F I = I.powerset :=
      Subset.antisymm (trace_subset_powerset F I)
        (fun S hS => h S (mem_powerset.1 hS))
    rw [Shattered, heq, card_powerset]

/-- `Shattered F I` in terms of existence of `A ∈ F` with `A ∩ I = S`. -/
theorem shattered_iff_exists_inter {n : ℕ} {F : SetFamily n} {I : Finset (Fin n)} :
    Shattered F I ↔ ∀ S ⊆ I, ∃ A ∈ F, A ∩ I = S := by
  rw [shattered_iff_forall_subset]
  simp [trace]

/-- The empty set is shattered by `F` iff `F` is nonempty. -/
theorem shattered_empty_iff {n : ℕ} {F : SetFamily n} :
    Shattered F ∅ ↔ F.Nonempty := by
  rw [shattered_iff_exists_inter]
  constructor
  · intro h
    obtain ⟨A, hA, _⟩ := h ∅ (Subset.refl ∅)
    exact ⟨A, hA⟩
  · rintro ⟨A, hA⟩ S hS
    rw [subset_empty.1 hS]
    exact ⟨A, hA, inter_empty A⟩

/-- Shattering is downward closed under taking subsets of `I`. -/
theorem Shattered.subset {n : ℕ} {F : SetFamily n} {I J : Finset (Fin n)}
    (hI : Shattered F I) (hJI : J ⊆ I) : Shattered F J := by
  rw [shattered_iff_exists_inter] at hI ⊢
  intro S hSJ
  obtain ⟨A, hA, hAI⟩ := hI S (hSJ.trans hJI)
  refine ⟨A, hA, ?_⟩
  calc A ∩ J = A ∩ (I ∩ J) := by rw [inter_eq_right.2 hJI]
    _ = (A ∩ I) ∩ J := (inter_assoc A I J).symm
    _ = S ∩ J := by rw [hAI]
    _ = S := inter_eq_left.2 hSJ

/-- Shattering is monotone in the family `F`. -/
theorem Shattered.mono {n : ℕ} {F G : SetFamily n} {I : Finset (Fin n)}
    (hFG : F ⊆ G) (hI : Shattered F I) : Shattered G I := by
  rw [shattered_iff_exists_inter] at hI ⊢
  intro S hS
  obtain ⟨A, hA, hAI⟩ := hI S hS
  exact ⟨A, hFG hA, hAI⟩

/-- If `I` is shattered by `F`, then `2 ^ |I| ≤ |F|`. -/
theorem Shattered.two_pow_card_le {n : ℕ} {F : SetFamily n} {I : Finset (Fin n)}
    (hI : Shattered F I) : 2 ^ I.card ≤ F.card := by
  calc 2 ^ I.card = (trace F I).card := hI.symm
    _ ≤ F.card := card_image_le

/-- Helper: extend a subset `K ⊆ I` (`|K| ≤ m ≤ |I|`) to an intermediate subset of size `m`. -/
private theorem exists_intermediate_card {n : ℕ} {K I : Finset (Fin n)} {m : ℕ}
    (hKm : K.card ≤ m) (hmI : m ≤ I.card) (hKI : K ⊆ I) :
    ∃ J : Finset (Fin n), K ⊆ J ∧ J ⊆ I ∧ J.card = m := by
  have hdiff : m - K.card ≤ (I \ K).card := by
    rw [card_sdiff_of_subset hKI]; omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint K D :=
    Disjoint.mono_right hDsub disjoint_sdiff
  refine ⟨K ∪ D, subset_union_left, union_subset hKI (hDsub.trans sdiff_subset), ?_⟩
  rw [card_union_of_disjoint hdisj, hDcard]
  omega

/-- Maximum cardinality of a family of subsets satisfying a decidable predicate, or `0` if none. -/
def maxCardSatisfying {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] : ℕ :=
  (Finset.univ.filter P).sup Finset.card

/-- If `I` satisfies `P`, then `I.card ≤ maxCardSatisfying P`. -/
theorem le_maxCardSatisfying {n : ℕ} {P : Finset (Fin n) → Prop} [DecidablePred P]
    {I : Finset (Fin n)} (hI : P I) : I.card ≤ maxCardSatisfying P :=
  Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ I, hI⟩)

/-- If some subset satisfies `P`, then some `I` achieves `I.card = maxCardSatisfying P`. -/
theorem exists_maxCardSatisfying {n : ℕ} {P : Finset (Fin n) → Prop} [DecidablePred P]
    (h : ∃ I : Finset (Fin n), P I) :
    ∃ I : Finset (Fin n), P I ∧ I.card = maxCardSatisfying P := by
  obtain ⟨I₀, hI₀⟩ := h
  have hne : (Finset.univ.filter P).Nonempty := ⟨I₀, mem_filter.2 ⟨mem_univ I₀, hI₀⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (mem_filter.1 hI).2, hmax.symm⟩

/-- If no subset satisfies `P`, then `maxCardSatisfying P = 0`. -/
theorem maxCardSatisfying_eq_zero {n : ℕ} {P : Finset (Fin n) → Prop} [DecidablePred P]
    (h : ∀ I : Finset (Fin n), ¬ P I) : maxCardSatisfying P = 0 := by
  have hempty : Finset.univ.filter P = ∅ := filter_eq_empty_iff.2 fun I _ => h I
  simp [maxCardSatisfying, hempty]

/-- `maxCardSatisfying P` is always at most `n`. -/
theorem maxCardSatisfying_le {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    maxCardSatisfying P ≤ n := by
  by_cases h : ∃ I : Finset (Fin n), P I
  · obtain ⟨I, _, hcard⟩ := exists_maxCardSatisfying h
    rw [← hcard]
    exact (card_le_univ I).trans (by simp)
  · push Not at h
    rw [maxCardSatisfying_eq_zero h]
    exact Nat.zero_le n

/-- Definition 2: VC-dimension `VC(F)` is the maximum size of a shattered subset of `Fin n`. -/
def vcDim {n : ℕ} (F : SetFamily n) : ℕ :=
  maxCardSatisfying (Shattered F)

/-- Any shattered subset has size at most `vcDim F`. -/
theorem Shattered.card_le_vcDim {n : ℕ} {F : SetFamily n} {I : Finset (Fin n)}
    (hI : Shattered F I) : I.card ≤ vcDim F :=
  le_maxCardSatisfying hI

/-- Every nonempty set system `F` has a shattered subset of size `vcDim F`. -/
theorem exists_shattered_eq_vcDim {n : ℕ} {F : SetFamily n} (hF : F.Nonempty) :
    ∃ I : Finset (Fin n), Shattered F I ∧ I.card = vcDim F :=
  exists_maxCardSatisfying ⟨∅, shattered_empty_iff.2 hF⟩

/-- Verbatim Definition 3 (raw): `I` is `d`-universal iff `|I| ≥ d` and every `d`-subset of `I`
is shattered. This verbatim condition breaks `VC(S) ≤ U₂(S)` when `VC(S) = 1`. -/
def IsDUniversalRaw {n : ℕ} (F : SetFamily n) (d : ℕ) (I : Finset (Fin n)) : Prop :=
  d ≤ I.card ∧ ∀ J ⊆ I, J.card = d → Shattered F J

/-- Decidability of `IsDUniversalRaw`. -/
instance instDecidableIsDUniversalRaw {n : ℕ} (F : SetFamily n) (d : ℕ) (I : Finset (Fin n)) :
    Decidable (IsDUniversalRaw F d I) :=
  decidable_of_iff (d ≤ I.card ∧ ∀ J ∈ I.powerset, J.card = d → Shattered F J)
    (by simp [IsDUniversalRaw, mem_powerset])

/-- Raw `d`-universality dimension under verbatim Definition 3. -/
def uDimRaw {n : ℕ} (F : SetFamily n) (d : ℕ) : ℕ :=
  maxCardSatisfying (IsDUniversalRaw F d)

/-- Repaired Definition 3: `I` is `d`-universal for `F` iff `F` is nonempty and every subset
`J ⊆ I` of size at most `d` is shattered. This matches verbatim Definition 3 whenever
`1 ≤ d ≤ |I|` and restores `VC(F) ≤ U_d(F)` unconditionally for `VC(F) ∈ {0, 1}`. -/
def IsDUniversal {n : ℕ} (F : SetFamily n) (d : ℕ) (I : Finset (Fin n)) : Prop :=
  F.Nonempty ∧ ∀ J ⊆ I, J.card ≤ d → Shattered F J

/-- Decidability of `IsDUniversal`. -/
instance instDecidableIsDUniversal {n : ℕ} (F : SetFamily n) (d : ℕ) (I : Finset (Fin n)) :
    Decidable (IsDUniversal F d I) :=
  decidable_of_iff (F.Nonempty ∧ ∀ J ∈ I.powerset, J.card ≤ d → Shattered F J)
    (by simp [IsDUniversal, mem_powerset])

/-- Equivalent `min |I| d` characterization of repaired `IsDUniversal`. -/
theorem isDUniversal_iff_min_card {n : ℕ} {F : SetFamily n} {d : ℕ} {I : Finset (Fin n)} :
    IsDUniversal F d I ↔ F.Nonempty ∧ ∀ J ⊆ I, J.card = min I.card d → Shattered F J := by
  constructor
  · rintro ⟨hF, h⟩
    exact ⟨hF, fun J hJI hJ => h J hJI (hJ ▸ min_le_right _ _)⟩
  · rintro ⟨hF, h⟩
    refine ⟨hF, fun K hKI hKd => ?_⟩
    have hKmin : K.card ≤ min I.card d := le_min (card_le_card hKI) hKd
    obtain ⟨J, hKJ, hJI, hJcard⟩ :=
      exists_intermediate_card hKmin (min_le_left _ _) hKI
    exact (h J hJI hJcard).subset hKJ

/-- Repaired `IsDUniversal` coincides identically with verbatim Definition 3 whenever
`1 ≤ d ≤ |I|`. -/
theorem isDUniversal_iff_raw_of_le {n : ℕ} {F : SetFamily n} {d : ℕ} {I : Finset (Fin n)}
    (_hd : 1 ≤ d) (hI : d ≤ I.card) :
    IsDUniversal F d I ↔ IsDUniversalRaw F d I := by
  rw [isDUniversal_iff_min_card, min_eq_right hI]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨hI, h⟩
  · rintro ⟨_, h⟩
    refine ⟨?_, h⟩
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hI
    have hsh := h J hJI hJcard
    exact shattered_empty_iff.1 (hsh.subset (empty_subset J))

/-- Every shattered set is `d`-universal for every `d`. -/
theorem Shattered.isDUniversal {n : ℕ} {F : SetFamily n} {I : Finset (Fin n)}
    (hI : Shattered F I) (d : ℕ) : IsDUniversal F d I :=
  ⟨shattered_empty_iff.1 (hI.subset (empty_subset I)), fun _ hJI _ => hI.subset hJI⟩

/-- `IsDUniversal` is downward closed in `I`. -/
theorem IsDUniversal.subset {n : ℕ} {F : SetFamily n} {d : ℕ} {I K : Finset (Fin n)}
    (hI : IsDUniversal F d I) (hKI : K ⊆ I) : IsDUniversal F d K :=
  ⟨hI.1, fun J hJK hJd => hI.2 J (hJK.trans hKI) hJd⟩

/-- `IsDUniversal` is monotone in the family `F`. -/
theorem IsDUniversal.mono {n : ℕ} {F G : SetFamily n} {d : ℕ} {I : Finset (Fin n)}
    (hFG : F ⊆ G) (hI : IsDUniversal F d I) : IsDUniversal G d I :=
  ⟨hI.1.mono hFG, fun J hJI hJd => (hI.2 J hJI hJd).mono hFG⟩

/-- Repaired `d`-universality dimension `U_d(F)`: size of the largest `d`-universal subset. -/
def uDim {n : ℕ} (F : SetFamily n) (d : ℕ) : ℕ :=
  maxCardSatisfying (IsDUniversal F d)

/-- Any `d`-universal subset has size at most `uDim F d`. -/
theorem IsDUniversal.card_le_uDim {n : ℕ} {F : SetFamily n} {d : ℕ} {I : Finset (Fin n)}
    (hI : IsDUniversal F d I) : I.card ≤ uDim F d :=
  le_maxCardSatisfying hI

/-- Unconditional inequality `VC(F) ≤ U_d(F)` for all set systems `F` and all `d`
(restored for `VC(F) ∈ {0, 1}` by repaired Definition 3). -/
theorem vcDim_le_uDim {n : ℕ} (F : SetFamily n) (d : ℕ) : vcDim F ≤ uDim F d := by
  by_cases hF : F.Nonempty
  · obtain ⟨I, hI, hcard⟩ := exists_shattered_eq_vcDim hF
    rw [← hcard]
    exact (hI.isDUniversal d).card_le_uDim
  · have hno : ∀ I : Finset (Fin n), ¬ Shattered F I := fun I hI =>
      hF (shattered_empty_iff.1 (hI.subset (empty_subset I)))
    rw [vcDim, maxCardSatisfying_eq_zero hno]
    exact Nat.zero_le _

/-- Property `U(r, d)`: `F` admits a `d`-universal subset of size `r`. -/
def HasPropU {n : ℕ} (F : SetFamily n) (r d : ℕ) : Prop :=
  ∃ I : Finset (Fin n), I.card = r ∧ IsDUniversal F d I

/-- Decidability of `HasPropU`. -/
instance instDecidableHasPropU {n : ℕ} (F : SetFamily n) (r d : ℕ) :
    Decidable (HasPropU F r d) :=
  decidable_of_iff (∃ I ∈ (Finset.univ : Finset (Finset (Fin n))), I.card = r ∧ IsDUniversal F d I)
    (by simp [HasPropU])

/-- `HasPropU F r d` is equivalent to `r ≤ uDim F d` whenever `F` is nonempty (and `r ≥ 1`
always forces `F.Nonempty`). -/
theorem hasPropU_iff_le_uDim {n : ℕ} {F : SetFamily n} {r d : ℕ} (hF : F.Nonempty) :
    HasPropU F r d ↔ r ≤ uDim F d := by
  constructor
  · rintro ⟨I, rfl, hI⟩
    exact hI.card_le_uDim
  · intro hr
    obtain ⟨I, hI, hcard⟩ := exists_maxCardSatisfying (P := IsDUniversal F d)
      ⟨∅, hF, fun J hJ _ => by rw [subset_empty.1 hJ]; exact shattered_empty_iff.2 hF⟩
    have hrI : r ≤ I.card := hcard ▸ hr
    obtain ⟨K, hKI, hKcard⟩ := Finset.exists_subset_card_eq hrI
    exact ⟨K, hKcard, hI.subset hKI⟩

/-- If `uDim F d = 0` and `1 ≤ d`, then `|F| ≤ 1` (no singleton is shattered). -/
theorem card_le_one_of_uDim_eq_zero {n : ℕ} {F : SetFamily n} {d : ℕ}
    (_hd : 1 ≤ d) (hu : uDim F d = 0) : F.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro A hA B hB
  by_contra hne
  have hdiff : ∃ i : Fin n, (i ∈ A ∧ i ∉ B) ∨ (i ∉ A ∧ i ∈ B) := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact ⟨fun hiA => (hall i).1 hiA, fun hiB => by_contra fun hiA => (hall i).2 hiA hiB⟩
  obtain ⟨i, hi⟩ := hdiff
  have hsh : Shattered F {i} := by
    rw [shattered_iff_exists_inter]
    intro S hS
    rw [subset_singleton_iff] at hS
    rcases hi with ⟨hiA, hiB⟩ | ⟨hiA, hiB⟩
    · rcases hS with rfl | rfl
      · exact ⟨B, hB, by ext x; simp [hiB]⟩
      · exact ⟨A, hA, by ext x; simp [hiA]⟩
    · rcases hS with rfl | rfl
      · exact ⟨A, hA, by ext x; simp [hiA]⟩
      · exact ⟨B, hB, by ext x; simp [hiB]⟩
  have h1 : 1 ≤ uDim F d := by
    have hcard : ({i} : Finset (Fin n)).card = 1 := card_singleton i
    rw [← hcard]
    exact (hsh.isDUniversal d).card_le_uDim
  omega

/-- Concrete set system `F₀ = sat((x₀ ∨ x₁) ∧ (¬x₁ ∨ x₂) ∧ (¬x₂ ∨ ¬x₃))` on `Fin 4`. -/
def fgt22E1Family : SetFamily 4 :=
  {{(0 : Fin 4)}, {(0 : Fin 4), 3}, {(0 : Fin 4), 2}, {(1 : Fin 4), 2}, {(0 : Fin 4), 1, 2}}

/-- Counterexample to verbatim Definition 3 (`|I| ≥ d`) at `VC = 1`: on `fgt22E1Family`
(the 5 satisfying assignments of `(x₀ ∨ x₁) ∧ (¬x₁ ∨ x₂) ∧ (¬x₂ ∨ ¬x₃)`), every singleton is
shattered and no pair is shattered, so `vcDim = 1` and repaired `uDim = 1`, whereas verbatim
`uDimRaw = 0 ≠ 1`. -/
theorem fgt22_e1_raw_def3_vc1_counterexample :
    fgt22E1Family.card = 5 ∧
    vcDim fgt22E1Family = 1 ∧
    uDimRaw fgt22E1Family 2 = 0 ∧
    uDim fgt22E1Family 2 = 1 := by
  decide

/-! ## Section 2: Frankl Squashing (`Lemma 4`) and Hypergraph Clique Equivalence (`Lemma 5`) -/

/-- A set system `F` is downward closed if every subset of a member of `F` belongs to `F`. -/
def IsDownwardClosed {n : ℕ} (F : SetFamily n) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ A, B ∈ F

/-- Frankl's elementary squashing step on a single member `B` along coordinate `i`. -/
def squashElem {n : ℕ} (F : SetFamily n) (i : Fin n) (B : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ B ∧ B.erase i ∉ F then B.erase i else B

/-- Frankl's squashing operator `F' = {B' : B ∈ F}` along coordinate `i`. -/
def squash {n : ℕ} (F : SetFamily n) (i : Fin n) : SetFamily n :=
  F.image (squashElem F i)

/-- `squashElem F i` is injective on `F`. -/
theorem squashElem_injOn {n : ℕ} (F : SetFamily n) (i : Fin n) :
    Set.InjOn (squashElem F i) (F : Set (Finset (Fin n))) := by
  intro A hA B hB hEq
  dsimp only [squashElem] at hEq
  split_ifs at hEq with h1 h2 h2
  · have hiA : i ∈ A := h1.1
    have hiB : i ∈ B := h2.1
    calc A = insert i (A.erase i) := (insert_erase hiA).symm
      _ = insert i (B.erase i) := by rw [hEq]
      _ = B := insert_erase hiB
  · exact absurd (hEq ▸ hB) h1.2
  · exact absurd (hEq.symm ▸ hA) h2.2
  · exact hEq

/-- Frankl squashing preserves the cardinality of `F`. -/
theorem card_squash {n : ℕ} (F : SetFamily n) (i : Fin n) : (squash F i).card = F.card :=
  card_image_of_injOn (squashElem_injOn F i)

/-- If some `A ∈ F` has `i ∈ A` and `A.erase i ∉ F`, squashing strictly decreases `∑ |C|`. -/
theorem sum_card_squash_lt {n : ℕ} {F : SetFamily n} {i : Fin n} {A : Finset (Fin n)}
    (hA : A ∈ F) (hiA : i ∈ A) (herase : A.erase i ∉ F) :
    ∑ C ∈ squash F i, C.card < ∑ C ∈ F, C.card := by
  rw [squash, Finset.sum_image (fun x hx y hy hxy => squashElem_injOn F i hx hy hxy)]
  refine Finset.sum_lt_sum ?_ ⟨A, hA, ?_⟩
  · intro B _
    dsimp only [squashElem]
    split_ifs
    · exact card_erase_le
    · exact le_rfl
  · dsimp only [squashElem]
    rw [ite_eq_left_iff.2 (fun h => absurd ⟨hiA, herase⟩ h)]
    exact card_erase_lt_of_mem hiA

/-- If `E ∈ squash F i` still contains `i`, then both `E ∈ F` and `E.erase i ∈ F`. -/
theorem mem_and_erase_mem_of_mem_squash {n : ℕ} {F : SetFamily n} {i : Fin n} {E : Finset (Fin n)}
    (hE : E ∈ squash F i) (hiE : i ∈ E) : E ∈ F ∧ E.erase i ∈ F := by
  rcases mem_image.1 hE with ⟨B, hB, hEB⟩
  dsimp only [squashElem] at hEB
  split_ifs at hEB with hcond
  · rw [← hEB] at hiE
    exact absurd hiE (notMem_erase i B)
  · subst hEB
    refine ⟨hB, ?_⟩
    by_contra hnot
    exact hcond ⟨hiE, hnot⟩

/-- Frankl squashing never creates new shattered sets: if `K` is shattered by `squash F i`,
then `K` is already shattered by `F`. -/
theorem shattered_of_squash {n : ℕ} {F : SetFamily n} {i : Fin n} {K : Finset (Fin n)}
    (hK : Shattered (squash F i) K) : Shattered F K := by
  rw [shattered_iff_exists_inter] at hK ⊢
  by_cases hiK : i ∈ K
  · intro T hTK
    by_cases hiT : i ∈ T
    · obtain ⟨E, hE, hEK⟩ := hK T hTK
      have hiE : i ∈ E := (mem_inter.1 (hEK.symm ▸ hiT)).1
      exact ⟨E, (mem_and_erase_mem_of_mem_squash hE hiE).1, hEK⟩
    · have hinsK : insert i T ⊆ K := insert_subset hiK hTK
      obtain ⟨E, hE, hEK⟩ := hK (insert i T) hinsK
      have hiE : i ∈ E := (mem_inter.1 (hEK.symm ▸ mem_insert_self i T)).1
      refine ⟨E.erase i, (mem_and_erase_mem_of_mem_squash hE hiE).2, ?_⟩
      calc E.erase i ∩ K = (E ∩ K).erase i := by ext x; simp [and_assoc]
        _ = (insert i T).erase i := by rw [hEK]
        _ = T := erase_insert hiT
  · intro T hTK
    obtain ⟨E, hE, hEK⟩ := hK T hTK
    rcases mem_image.1 hE with ⟨B, hB, rfl⟩
    refine ⟨B, hB, ?_⟩
    dsimp only [squashElem] at hEK
    split_ifs at hEK
    · rw [← hEK]
      ext x
      simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨hxB, hxK⟩
        exact ⟨⟨fun hx => hiK (hx ▸ hxK), hxB⟩, hxK⟩
      · rintro ⟨⟨_, hxB⟩, hxK⟩
        exact ⟨hxB, hxK⟩
    · exact hEK

/-- Frankl squashing preserves `¬HasPropU`: any `d`-universal set for `squash F i` is already
`d`-universal for `F`. -/
theorem isDUniversal_of_squash {n : ℕ} {F : SetFamily n} {i : Fin n} {d : ℕ} {I : Finset (Fin n)}
    (hI : IsDUniversal (squash F i) d I) : IsDUniversal F d I := by
  refine ⟨?_, fun J hJI hJd => shattered_of_squash (hI.2 J hJI hJd)⟩
  rcases hI.1 with ⟨E, hE⟩
  rcases mem_image.1 hE with ⟨B, hB, _⟩
  exact ⟨B, hB⟩

/-- **Lemma 4 (Frankl squashing):** Any family `F` without property `U(r + 1, d)` can be replaced
by a downward-closed family `G` of the same cardinality without property `U(r + 1, d)`. -/
theorem fgt22_lemma4_downward_closed_extremal {n r d : ℕ} (F : SetFamily n)
    (hF : ¬ HasPropU F (r + 1) d) :
    ∃ G : SetFamily n, IsDownwardClosed G ∧ G.card = F.card ∧ ¬ HasPropU G (r + 1) d := by
  let cand : Finset (SetFamily n) :=
    Finset.univ.filter fun G => G.card = F.card ∧ ¬ HasPropU G (r + 1) d
  have hFmem : F ∈ cand := mem_filter.2 ⟨mem_univ F, rfl, hF⟩
  obtain ⟨G, hGmem, hGmin⟩ := cand.exists_min_image (fun H => ∑ C ∈ H, C.card) ⟨F, hFmem⟩
  rcases mem_filter.1 hGmem with ⟨_, hGcard, hGnoU⟩
  refine ⟨G, ?_, hGcard, hGnoU⟩
  -- Show `G` is closed under single-element deletions, hence downward closed.
  have herase : ∀ A ∈ G, ∀ i ∈ A, A.erase i ∈ G := by
    intro A hA i hiA
    by_contra hnot
    have hsq_card : (squash G i).card = F.card := (card_squash G i).trans hGcard
    have hsq_noU : ¬ HasPropU (squash G i) (r + 1) d := by
      rintro ⟨I, hIcard, hI⟩
      exact hGnoU ⟨I, hIcard, isDUniversal_of_squash hI⟩
    have hsq_mem : squash G i ∈ cand := mem_filter.2 ⟨mem_univ _, hsq_card, hsq_noU⟩
    have hlt := sum_card_squash_lt hA hiA hnot
    exact not_lt.2 (hGmin (squash G i) hsq_mem) hlt
  intro A hA B hBA
  -- Induct on `|A \ B|`.
  suffices ∀ k : ℕ, ∀ A' ∈ G, ∀ B' ⊆ A', (A' \ B').card = k → B' ∈ G from
    this (A \ B).card A hA B hBA rfl
  intro k
  induction k with
  | zero =>
    intro A' hA' B' hB'A' hcard0
    have hdiff : A' \ B' = ∅ := card_eq_zero.1 hcard0
    have hAB' : A' ⊆ B' := sdiff_eq_empty_iff_subset.1 hdiff
    have hEq : B' = A' := Subset.antisymm hB'A' hAB'
    exact hEq ▸ hA'
  | succ k ih =>
    intro A' hA' B' hB'A' hcard
    have hne : (A' \ B').Nonempty := card_pos.1 (by omega)
    obtain ⟨i, hi⟩ := hne
    rcases mem_sdiff.1 hi with ⟨hiA', hiB'⟩
    have hA'' : A'.erase i ∈ G := herase A' hA' i hiA'
    have hB'sub : B' ⊆ A'.erase i := subset_erase.2 ⟨hB'A', hiB'⟩
    have hdiff_eq : A'.erase i \ B' = (A' \ B').erase i := by
      ext x; simp only [mem_sdiff, mem_erase]; tauto
    have hcard' : (A'.erase i \ B').card = k := by
      rw [hdiff_eq, card_erase_of_mem hi, hcard]; omega
    exact ih (A'.erase i) hA'' B' hB'sub hcard'

/-- A `d`-uniform hypergraph on vertex set `V ⊆ Fin n` (default `V = Finset.univ`). -/
structure UniformHypergraphOn {n : ℕ} (V : Finset (Fin n)) (d : ℕ) where
  -- The finite family of hyperedges.
  edges : Finset (Finset (Fin n))
  -- Every hyperedge lies in `V` and has cardinality `d`.
  uniform : ∀ e ∈ edges, e ⊆ V ∧ e.card = d

/-- A `d`-uniform hypergraph on `Fin n`. -/
abbrev UniformHypergraph (n d : ℕ) := UniformHypergraphOn (Finset.univ : Finset (Fin n)) d

/-- `S ⊆ V` is a clique in `H` if every `d`-subset of `S` is a hyperedge of `H`. -/
def IsCliqueOn {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (S : Finset (Fin n)) : Prop :=
  S ⊆ V ∧ ∀ e ⊆ S, e.card = d → e ∈ H.edges

/-- Decidability of `IsCliqueOn`. -/
instance instDecidableIsCliqueOn {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (S : Finset (Fin n)) : Decidable (IsCliqueOn H S) :=
  decidable_of_iff (S ⊆ V ∧ ∀ e ∈ S.powerset, e.card = d → e ∈ H.edges)
    (by simp [IsCliqueOn, mem_powerset])

/-- The finite set of all cliques of `H`. -/
def cliquesOn {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) : SetFamily n :=
  V.powerset.filter (IsCliqueOn H)

/-- `H` is `K_t^d`-free if it has no clique of size `t`. -/
def KCliqueFree {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (t : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = t → ¬ IsCliqueOn H S

/-- `S ⊆ V` is an independent set in `H` if `S` contains no hyperedge of `H`. -/
def IsIndepSetOn {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (S : Finset (Fin n)) : Prop :=
  S ⊆ V ∧ ∀ e ∈ H.edges, ¬ e ⊆ S

/-- Decidability of `IsIndepSetOn`. -/
instance instDecidableIsIndepSetOn {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (S : Finset (Fin n)) : Decidable (IsIndepSetOn H S) := by
  unfold IsIndepSetOn; infer_instance

/-- The finite set of all independent sets of `H`. -/
def indepSetsOn {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) : SetFamily n :=
  V.powerset.filter (IsIndepSetOn H)

/-- `T ⊆ V` is a transversal (hitting set) of `H` if it meets every hyperedge of `H`. -/
def IsTransversalOn {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (T : Finset (Fin n)) : Prop :=
  T ⊆ V ∧ ∀ e ∈ H.edges, (e ∩ T).Nonempty

/-- `H` has no transversal of size `< r` (equivalently, no transversal of size `≤ r - 1`). -/
def NoSmallTransversal {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (r : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card < r → ¬ IsTransversalOn H T

/-- Complement of a `d`-uniform hypergraph `H` on `V`: all `d`-subsets of `V` not in `H.edges`. -/
def complementHypergraph {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) : UniformHypergraphOn V d where
  edges := (V.powersetCard d).filter (· ∉ H.edges)
  uniform e he := by
    rcases mem_filter.1 he with ⟨hpow, _⟩
    exact mem_powersetCard.1 hpow

/-- Cliques of `H` are identical to independent sets of `complementHypergraph H`. -/
theorem cliquesOn_eq_indepSetsOn_complement {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) :
    cliquesOn H = indepSetsOn (complementHypergraph H) := by
  ext S
  rw [cliquesOn, indepSetsOn, mem_filter, mem_filter, mem_powerset]
  dsimp only [IsCliqueOn, IsIndepSetOn, complementHypergraph]
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨hSV, _, hcl⟩
    refine ⟨hSV, hSV, fun e ⟨⟨_, hed⟩, hnot⟩ heS => hnot (hcl e heS hed)⟩
  · rintro ⟨hSV, _, hind⟩
    refine ⟨hSV, hSV, fun e heS hed => ?_⟩
    by_contra hnot
    exact hind e ⟨⟨heS.trans hSV, hed⟩, hnot⟩ heS

/-- Complementing twice recovers `H`. -/
theorem complementHypergraph_involutive {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) :
    complementHypergraph (complementHypergraph H) = H := by
  cases H with
  | mk edges uniform =>
    simp only [complementHypergraph, UniformHypergraphOn.mk.injEq]
    ext e
    simp only [mem_filter, mem_powersetCard, not_and, Classical.not_not]
    constructor
    · rintro ⟨he, h⟩; exact h he
    · intro he; exact ⟨uniform e he, fun _ => he⟩

/-- Extremal function `u(n, r, d)`: maximum `|F|` over `F ⊆ 2^{[n]}` with `¬HasPropU F (r + 1) d`. -/
def uExtremal (n r d : ℕ) : ℕ :=
  (Finset.univ.filter fun F : SetFamily n => ¬ HasPropU F (r + 1) d).sup Finset.card

/-- Every family `F` with `¬HasPropU F (r + 1) d` satisfies `F.card ≤ uExtremal n r d`. -/
theorem card_le_uExtremal {n r d : ℕ} {F : SetFamily n} (hF : ¬ HasPropU F (r + 1) d) :
    F.card ≤ uExtremal n r d :=
  Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ F, hF⟩)

/-- There exists a family `F` with `¬HasPropU F (r + 1) d` achieving `F.card = uExtremal n r d`. -/
theorem exists_uExtremal_witness (n r d : ℕ) :
    ∃ F : SetFamily n, ¬ HasPropU F (r + 1) d ∧ F.card = uExtremal n r d := by
  have h0 : ¬ HasPropU (∅ : SetFamily n) (r + 1) d := by
    rintro ⟨I, _, hI⟩
    exact Finset.not_nonempty_empty hI.1
  have hne : (Finset.univ.filter fun G : SetFamily n => ¬ HasPropU G (r + 1) d).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ ∅, h0⟩⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨F, (mem_filter.1 hF).2, hmax.symm⟩

/-- Extremal function `k(n, r, d)`: maximum number of cliques in a `K_{r+1}^d`-free `d`-graph on
`Fin n`. -/
noncomputable def kExtremal (n r d : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ H : UniformHypergraph n d, KCliqueFree H (r + 1) ∧ (cliquesOn H).card = c}

/-- Every `K_{r+1}^d`-free `d`-graph has at most `kExtremal n r d` cliques. -/
theorem card_cliques_le_kExtremal {n r d : ℕ} (H : UniformHypergraph n d)
    (hH : KCliqueFree H (r + 1)) : (cliquesOn H).card ≤ kExtremal n r d := by
  apply le_csSup
  · refine ⟨2 ^ n, ?_⟩
    rintro c ⟨H', _, rfl⟩
    calc (cliquesOn H').card ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
          card_le_card (filter_subset _ _)
      _ = 2 ^ n := by rw [card_powerset, card_univ, Fintype.card_fin]
  · exact ⟨H, hH, rfl⟩

/-- Extremal function `i(n, r, d)`: maximum number of independent sets in a `d`-graph on `Fin n`
with no transversal of size `< r`. -/
noncomputable def iExtremal (n r d : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ H : UniformHypergraph n d, NoSmallTransversal H r ∧ (indepSetsOn H).card = c}

/-- Every `d`-graph on `Fin n` with no transversal of size `< r` has at most `iExtremal n r d`
independent sets. -/
theorem card_indepSets_le_iExtremal {n r d : ℕ} (H : UniformHypergraph n d)
    (hH : NoSmallTransversal H r) : (indepSetsOn H).card ≤ iExtremal n r d := by
  apply le_csSup
  · refine ⟨2 ^ n, ?_⟩
    rintro c ⟨H', _, rfl⟩
    calc (indepSetsOn H').card ≤ (Finset.univ : Finset (Fin n)).powerset.card :=
          card_le_card (filter_subset _ _)
      _ = 2 ^ n := by rw [card_powerset, card_univ, Fintype.card_fin]
  · exact ⟨H, hH, rfl⟩

/-- Every `K_{r+1}^d`-free `d`-graph's clique family avoids `U(r + 1, d)` (for `1 ≤ d` and
`d - 1 ≤ r`). -/
theorem cliquesOn_not_hasPropU {n r d : ℕ} (_hd : 1 ≤ d) (_hr : d - 1 ≤ r)
    (H : UniformHypergraph n d) (hH : KCliqueFree H (r + 1)) :
    ¬ HasPropU (cliquesOn H) (r + 1) d := by
  rintro ⟨I, hIcard, hIuniv⟩
  apply hH I hIcard
  refine ⟨subset_univ I, fun e heI hed => ?_⟩
  have hsh : Shattered (cliquesOn H) e := hIuniv.2 e heI (le_of_eq hed)
  obtain ⟨A, hA, hAe⟩ := (shattered_iff_exists_inter.1 hsh) e (Subset.refl e)
  have heA : e ⊆ A := by
    intro x hx
    exact (mem_inter.1 (hAe.symm ▸ hx)).1
  have hAcl : IsCliqueOn H A := (mem_filter.1 hA).2
  exact hAcl.2 e heA hed

/-- Every family `F` with `¬HasPropU F (r + 1) d` (`1 ≤ d`, `d - 1 ≤ r`) satisfies
`|F| ≤ (cliquesOn H).card` for some `K_{r+1}^d`-free `d`-graph `H`. -/
theorem exists_kCliqueFree_card_ge {n r d : ℕ} (hd : 1 ≤ d) (hr : d - 1 ≤ r)
    (F : SetFamily n) (hF : ¬ HasPropU F (r + 1) d) :
    ∃ H : UniformHypergraph n d, KCliqueFree H (r + 1) ∧ F.card ≤ (cliquesOn H).card := by
  obtain ⟨G, hGdown, hGcard, hGnoU⟩ := fgt22_lemma4_downward_closed_extremal F hF
  by_cases hGne : G.Nonempty
  · let H : UniformHypergraph n d :=
      { edges := G.filter fun S => S.card = d
        uniform := fun e he => ⟨subset_univ e, (mem_filter.1 he).2⟩ }
    refine ⟨H, ?_, ?_⟩
    · intro S hScard hScl
      apply hGnoU
      refine ⟨S, hScard, hGne, fun K hKS hKd => ?_⟩
      have hdS : d ≤ S.card := by omega
      have hKmin : K.card ≤ d := hKd
      obtain ⟨e, hKe, heS, hecard⟩ :=
        exists_intermediate_card hKmin hdS hKS
      have heG : e ∈ G := (mem_filter.1 (hScl.2 e heS hecard)).1
      rw [shattered_iff_exists_inter]
      intro T hTK
      exact ⟨T, hGdown e heG T (hTK.trans hKe), inter_eq_left.2 hTK⟩
    · rw [← hGcard]
      apply card_le_card
      intro S hSG
      refine mem_filter.2 ⟨mem_powerset.2 (subset_univ S), subset_univ S, fun e heS hed => ?_⟩
      exact mem_filter.2 ⟨hGdown S hSG e heS, hed⟩
  · have hG0 : G.card = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hGne)
    let H : UniformHypergraph n d :=
      { edges := ∅, uniform := fun _ he => (notMem_empty _ he).elim }
    refine ⟨H, ?_, by omega⟩
    intro S hScard hScl
    have hdS : d ≤ S.card := by omega
    obtain ⟨e, heS, hecard⟩ := Finset.exists_subset_card_eq hdS
    exact notMem_empty e (hScl.2 e heS hecard)

/-- **Lemma 5:** For all `1 ≤ d` and `d - 1 ≤ r`, `u(n, r, d) = k(n, r, d)`. -/
theorem fgt22_lemma5_u_eq_k {n r d : ℕ} (hd : 1 ≤ d) (hr : d - 1 ≤ r) :
    uExtremal n r d = kExtremal n r d := by
  apply le_antisymm
  · obtain ⟨F, hFnoU, hFcard⟩ := exists_uExtremal_witness n r d
    obtain ⟨H, hHfree, hFH⟩ := exists_kCliqueFree_card_ge hd hr F hFnoU
    rw [← hFcard]
    exact hFH.trans (card_cliques_le_kExtremal H hHfree)
  · apply csSup_le
    · let H0 : UniformHypergraph n d :=
        { edges := ∅, uniform := fun _ he => (notMem_empty _ he).elim }
      refine ⟨(cliquesOn H0).card, H0, ?_, rfl⟩
      intro S hScard hScl
      obtain ⟨e, heS, hecard⟩ := Finset.exists_subset_card_eq (by omega : d ≤ S.card)
      exact notMem_empty e (hScl.2 e heS hecard)
    · rintro c ⟨H, hHfree, rfl⟩
      exact card_le_uExtremal (cliquesOn_not_hasPropU hd hr H hHfree)

/-- **Equation (1):** For `1 ≤ r ≤ n`, `i(n, r, d) = k(n, n - r, d)`. -/
theorem fgt22_eq1_i_eq_k {n r d : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    iExtremal n r d = kExtremal n (n - r) d := by
  have hiff : ∀ H : UniformHypergraph n d,
      NoSmallTransversal H r ↔ KCliqueFree (complementHypergraph H) (n - r + 1) := by
    intro H
    constructor
    · intro hno S hScard hScl
      have hSind : IsIndepSetOn H S := by
        have hmem : S ∈ indepSetsOn H := by
          rw [← complementHypergraph_involutive H, ← cliquesOn_eq_indepSetsOn_complement]
          exact mem_filter.2 ⟨mem_powerset.2 (subset_univ S), hScl⟩
        exact (mem_filter.1 hmem).2
      have hTcard : (Finset.univ \ S).card < r := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hScard]
        omega
      refine hno (Finset.univ \ S) hTcard ⟨subset_univ _, fun e he => ?_⟩
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      apply hSind.2 e he
      intro x hxe
      by_contra hxS
      have hx : x ∈ e ∩ (Finset.univ \ S) :=
        mem_inter.2 ⟨hxe, mem_sdiff.2 ⟨mem_univ x, hxS⟩⟩
      exact notMem_empty x (hempty ▸ hx)
    · intro hfree T hTcard hTtr
      have hScard : n - r + 1 ≤ (Finset.univ \ T).card := by
        rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hST, hSlen⟩ := Finset.exists_subset_card_eq hScard
      apply hfree S hSlen
      have hSind : IsIndepSetOn H S := by
        refine ⟨subset_univ S, fun e he heS => ?_⟩
        obtain ⟨x, hx⟩ := hTtr.2 e he
        rcases mem_inter.1 hx with ⟨hxe, hxT⟩
        have hxST : x ∈ Finset.univ \ T := hST (heS hxe)
        exact (mem_sdiff.1 hxST).2 hxT
      have hmem : S ∈ cliquesOn (complementHypergraph H) := by
        rw [cliquesOn_eq_indepSetsOn_complement, complementHypergraph_involutive]
        exact mem_filter.2 ⟨mem_powerset.2 (subset_univ S), hSind⟩
      exact (mem_filter.1 hmem).2
  unfold iExtremal kExtremal
  congr 1
  ext c
  constructor
  · rintro ⟨H, hH, rfl⟩
    refine ⟨complementHypergraph H, (hiff H).1 hH, ?_⟩
    rw [cliquesOn_eq_indepSetsOn_complement, complementHypergraph_involutive]
  · rintro ⟨H, hH, rfl⟩
    refine ⟨complementHypergraph H, (hiff (complementHypergraph H)).2 ?_, ?_⟩
    · rwa [complementHypergraph_involutive]
    · rw [← cliquesOn_eq_indepSetsOn_complement]

/-! ## Section 3: Self-Contained Zykov Symmetrization (`Theorem 6`) and `U₂` Bound (`Theorem 7`) -/

/-- Decidable finite simple graph on `Fin n` used for Zykov symmetrization. -/
structure Graph2 (n : ℕ) where
  -- Symmetric irreflexive Boolean adjacency matrix.
  adj : Fin n → Fin n → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u, adj u u = false

namespace Graph2

/-- `S` is a clique in `G` iff every pair of distinct vertices in `S` is adjacent. -/
def IsClique {n : ℕ} (G : Graph2 n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true

/-- Decidability of `Graph2.IsClique`. -/
instance instDecidableIsClique {n : ℕ} (G : Graph2 n) (S : Finset (Fin n)) :
    Decidable (G.IsClique S) := by
  unfold IsClique; infer_instance

/-- All cliques of `G` (including `∅`). -/
def cliques {n : ℕ} (G : Graph2 n) : SetFamily n :=
  Finset.univ.filter G.IsClique

/-- Total number of cliques `k(G)` in `G`. -/
def cliqueCount {n : ℕ} (G : Graph2 n) : ℕ :=
  G.cliques.card

/-- Number of cliques of `G` containing vertex `v`. -/
def cliqueCountThrough {n : ℕ} (G : Graph2 n) (v : Fin n) : ℕ :=
  (G.cliques.filter (v ∈ ·)).card

/-- `G` is `K_{r+1}`-free if every clique has size at most `r`. -/
def CliqueFree {n : ℕ} (G : Graph2 n) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin n), G.IsClique S → S.card ≤ r

/-- Two vertices are non-adjacent twins if they are non-adjacent and share identical neighborhoods. -/
def twin {n : ℕ} (G : Graph2 n) (u v : Fin n) : Prop :=
  G.adj u v = false ∧ ∀ w : Fin n, G.adj u w = G.adj v w

/-- Decidability of `twin`. -/
instance instDecidableTwin {n : ℕ} (G : Graph2 n) (u v : Fin n) : Decidable (G.twin u v) := by
  unfold twin; infer_instance

/-- `twin` is reflexive. -/
theorem twin_refl {n : ℕ} (G : Graph2 n) (u : Fin n) : G.twin u u :=
  ⟨G.loopless u, fun _ => rfl⟩

/-- `twin` is symmetric. -/
theorem twin_symm {n : ℕ} {G : Graph2 n} {u v : Fin n} (h : G.twin u v) : G.twin v u :=
  ⟨by rw [G.symm]; exact h.1, fun w => (h.2 w).symm⟩

/-- `twin` is transitive. -/
theorem twin_trans {n : ℕ} {G : Graph2 n} {u v w : Fin n}
    (h1 : G.twin u v) (h2 : G.twin v w) : G.twin u w :=
  ⟨by rw [h1.2 w]; exact h2.1, fun z => (h1.2 z).trans (h2.2 z)⟩

/-- Twin equivalence class of vertex `u`. -/
def twinClass {n : ℕ} (G : Graph2 n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (G.twin u)

/-- Membership in `twinClass G u`. -/
@[simp] theorem mem_twinClass {n : ℕ} (G : Graph2 n) (u x : Fin n) :
    x ∈ G.twinClass u ↔ G.twin u x := by
  simp [twinClass]

/-- Every vertex lies in its own twin class. -/
theorem self_mem_twinClass {n : ℕ} (G : Graph2 n) (u : Fin n) : u ∈ G.twinClass u :=
  (mem_twinClass G u u).2 (twin_refl G u)

/-- Any two vertices in the same twin class are non-adjacent. -/
theorem adj_false_of_mem_twinClass {n : ℕ} {G : Graph2 n} {u x y : Fin n}
    (hx : x ∈ G.twinClass u) (hy : y ∈ G.twinClass u) : G.adj x y = false :=
  (twin_trans (twin_symm ((mem_twinClass G u x).1 hx)) ((mem_twinClass G u y).1 hy)).1

/-- Number of ordered non-twin pairs in `G` (strictly decreases under `zykovCloneClass`). -/
def nonTwinPairs {n : ℕ} (G : Graph2 n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => ¬ G.twin p.1 p.2).card

/-- Zykov twin-class cloning: replace the entire twin class `C = twinClass G u` by clones of `v`
(assuming `G.adj u v = false`). -/
def zykovCloneClass {n : ℕ} (G : Graph2 n) (u v : Fin n) : Graph2 n where
  adj a b :=
    if a ∈ G.twinClass u then
      if b ∈ G.twinClass u then false else G.adj v b
    else
      if b ∈ G.twinClass u then G.adj a v else G.adj a b
  symm a b := by
    by_cases ha : a ∈ G.twinClass u <;> by_cases hb : b ∈ G.twinClass u <;>
      simp [ha, hb, G.symm]
  loopless a := by
    by_cases ha : a ∈ G.twinClass u <;> simp [ha, G.loopless]

/-- Every twin vertex `x ∈ twinClass G u` has the same `cliqueCountThrough` as `u`. -/
theorem cliqueCountThrough_eq_of_twin {n : ℕ} {G : Graph2 n} {u x : Fin n}
    (hux : G.twin u x) : G.cliqueCountThrough x = G.cliqueCountThrough u := by
  by_cases hEq : u = x
  · subst hEq; rfl
  · apply Finset.card_bij (fun S _ => insert u (S.erase x))
    · intro S hS
      rcases mem_filter.1 hS with ⟨hScl, hxS⟩
      have hScl' := (mem_filter.1 hScl).2
      have huNotS : u ∉ S := fun huS => by
        have hadj := hScl' u huS x hxS hEq
        rw [hux.1] at hadj; exact Bool.false_ne_true hadj
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_insert_self u _⟩
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · rcases mem_erase.1 hb' with ⟨hbx, hbS⟩
        rw [hux.2 b]
        exact hScl' x hxS b hbS (Ne.symm hbx)
      · rcases mem_erase.1 ha' with ⟨hax, haS⟩
        rw [G.symm, hux.2 a, G.symm]
        exact hScl' a haS x hxS hax
      · exact hScl' a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hab
    · intro S₁ hS₁ S₂ hS₂ hEqIns
      have hx₁ : x ∈ S₁ := (mem_filter.1 hS₁).2
      have hx₂ : x ∈ S₂ := (mem_filter.1 hS₂).2
      have hu₁ : u ∉ S₁ := fun hu => by
        have h := (mem_filter.1 (mem_filter.1 hS₁).1).2 u hu x hx₁ hEq
        rw [hux.1] at h; exact Bool.false_ne_true h
      have hu₂ : u ∉ S₂ := fun hu => by
        have h := (mem_filter.1 (mem_filter.1 hS₂).1).2 u hu x hx₂ hEq
        rw [hux.1] at h; exact Bool.false_ne_true h
      have herase : S₁.erase x = S₂.erase x := by
        have h1 : (insert u (S₁.erase x)).erase u = S₁.erase x :=
          erase_insert (fun h => hu₁ (mem_erase.1 h).2)
        have h2 : (insert u (S₂.erase x)).erase u = S₂.erase x :=
          erase_insert (fun h => hu₂ (mem_erase.1 h).2)
        rw [← h1, hEqIns, h2]
      calc S₁ = insert x (S₁.erase x) := (insert_erase hx₁).symm
        _ = insert x (S₂.erase x) := by rw [herase]
        _ = S₂ := insert_erase hx₂
    · intro T hT
      rcases mem_filter.1 hT with ⟨hTcl, huT⟩
      have hTcl' := (mem_filter.1 hTcl).2
      have hxNotT : x ∉ T := fun hxT => by
        have h := hTcl' u huT x hxT hEq
        rw [hux.1] at h; exact Bool.false_ne_true h
      refine ⟨insert x (T.erase u), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
        mem_insert_self x _⟩, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · rcases mem_erase.1 hb' with ⟨hbu, hbT⟩
          rw [← hux.2 b]
          exact hTcl' u huT b hbT (Ne.symm hbu)
        · rcases mem_erase.1 ha' with ⟨hau, haT⟩
          rw [G.symm, ← hux.2 a, G.symm]
          exact hTcl' a haT u huT hau
        · exact hTcl' a (mem_erase.1 ha').2 b (mem_erase.1 hb').2 hab
      · rw [erase_insert (fun h => hxNotT (mem_erase.1 h).2), insert_erase huT]

/-- `zykovCloneClass` adjacency when both endpoints lie in `twinClass G u`. -/
private theorem zykovCloneClass_adj_mm {n : ℕ} {G : Graph2 n} {u v a b : Fin n}
    (ha : a ∈ G.twinClass u) (hb : b ∈ G.twinClass u) :
    (G.zykovCloneClass u v).adj a b = false := by
  dsimp only [zykovCloneClass]; simp only [ha, hb, ↓reduceIte]

/-- `zykovCloneClass` adjacency when left lies in `twinClass G u` and right does not. -/
private theorem zykovCloneClass_adj_mn {n : ℕ} {G : Graph2 n} {u v a b : Fin n}
    (ha : a ∈ G.twinClass u) (hb : b ∉ G.twinClass u) :
    (G.zykovCloneClass u v).adj a b = G.adj v b := by
  dsimp only [zykovCloneClass]; simp only [ha, hb, ↓reduceIte]

/-- `zykovCloneClass` adjacency when left is outside `twinClass G u` and right is inside. -/
private theorem zykovCloneClass_adj_nm {n : ℕ} {G : Graph2 n} {u v a b : Fin n}
    (ha : a ∉ G.twinClass u) (hb : b ∈ G.twinClass u) :
    (G.zykovCloneClass u v).adj a b = G.adj a v := by
  dsimp only [zykovCloneClass]; simp only [ha, hb, ↓reduceIte]

/-- `zykovCloneClass` adjacency when both endpoints lie outside `twinClass G u`. -/
private theorem zykovCloneClass_adj_nn {n : ℕ} {G : Graph2 n} {u v a b : Fin n}
    (ha : a ∉ G.twinClass u) (hb : b ∉ G.twinClass u) :
    (G.zykovCloneClass u v).adj a b = G.adj a b := by
  dsimp only [zykovCloneClass]; simp only [ha, hb, ↓reduceIte]

/-- `zykovCloneClass` preserves `K_{r+1}`-freeness when `G.adj u v = false`. -/
theorem cliqueFree_zykovCloneClass {n r : ℕ} {G : Graph2 n} {u v : Fin n}
    (hfree : G.CliqueFree r) (_huv : G.adj u v = false) :
    (G.zykovCloneClass u v).CliqueFree r := by
  intro S hS
  by_cases hvC : v ∈ G.twinClass u
  · have hEqAdj : ∀ a b : Fin n, (G.zykovCloneClass u v).adj a b = G.adj a b := by
      intro a b
      by_cases ha : a ∈ G.twinClass u
      · by_cases hb : b ∈ G.twinClass u
        · rw [zykovCloneClass_adj_mm ha hb, adj_false_of_mem_twinClass ha hb]
        · rw [zykovCloneClass_adj_mn ha hb]
          have hav := twin_trans (twin_symm ((mem_twinClass G u a).1 ha))
            ((mem_twinClass G u v).1 hvC)
          exact (hav.2 b).symm
      · by_cases hb : b ∈ G.twinClass u
        · rw [zykovCloneClass_adj_nm ha hb]
          have hbv := twin_trans (twin_symm ((mem_twinClass G u b).1 hb))
            ((mem_twinClass G u v).1 hvC)
          rw [G.symm a v, ← hbv.2 a, G.symm]
        · rw [zykovCloneClass_adj_nn ha hb]
    apply hfree S
    intro a ha b hb hab
    rw [← hEqAdj a b]
    exact hS a ha b hb hab
  · by_cases hdisj : Disjoint S (G.twinClass u)
    · apply hfree S
      intro a ha b hb hab
      have haC : a ∉ G.twinClass u := disjoint_left.1 hdisj ha
      have hbC : b ∉ G.twinClass u := disjoint_left.1 hdisj hb
      rw [← zykovCloneClass_adj_nn haC hbC]
      exact hS a ha b hb hab
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨x, hxS, hxC⟩ := hdisj
      have huniq : ∀ y ∈ S, y ∈ G.twinClass u → y = x := by
        intro y hyS hyC
        by_contra hyx
        have hadj := hS y hyS x hxS hyx
        rw [zykovCloneClass_adj_mm hyC hxC] at hadj
        exact Bool.false_ne_true hadj
      have hvNotS : v ∉ S := fun hvS => by
        have hxv : x ≠ v := fun h => hvC (h ▸ hxC)
        have hadj := hS x hxS v hvS hxv
        rw [zykovCloneClass_adj_mn hxC hvC, G.loopless] at hadj
        exact Bool.false_ne_true hadj
      have hcl : G.IsClique (insert v (S.erase x)) := by
        intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · rcases mem_erase.1 hb' with ⟨hbx, hbS⟩
          have hbC : b ∉ G.twinClass u := fun h => hbx (huniq b hbS h)
          rw [← zykovCloneClass_adj_mn hxC hbC]
          exact hS x hxS b hbS (Ne.symm hbx)
        · rcases mem_erase.1 ha' with ⟨hax, haS⟩
          have haC : a ∉ G.twinClass u := fun h => hax (huniq a haS h)
          rw [← zykovCloneClass_adj_nm haC hxC]
          exact hS a haS x hxS hax
        · rcases mem_erase.1 ha' with ⟨hax, haS⟩
          rcases mem_erase.1 hb' with ⟨hbx, hbS⟩
          have haC : a ∉ G.twinClass u := fun h => hax (huniq a haS h)
          have hbC : b ∉ G.twinClass u := fun h => hbx (huniq b hbS h)
          rw [← zykovCloneClass_adj_nn haC hbC]
          exact hS a haS b hbS hab
      have hcard : (insert v (S.erase x)).card = S.card := by
        rw [card_insert_of_notMem (fun h => hvNotS (mem_erase.1 h).2),
          card_erase_add_one hxS]
      rw [← hcard]
      exact hfree _ hcl

/-- Helper: decompose `cliqueCount H` along an independent set `C`. -/
private theorem cliqueCount_eq_disjoint_add_sum {n : ℕ} (H : Graph2 n) (C : Finset (Fin n))
    (hC : ∀ x ∈ C, ∀ y ∈ C, H.adj x y = false) :
    H.cliqueCount = (H.cliques.filter (fun S => Disjoint S C)).card +
      ∑ x ∈ C, H.cliqueCountThrough x := by
  have hpart : H.cliques = (H.cliques.filter (fun S => Disjoint S C)) ∪
      C.biUnion (fun x => H.cliques.filter (x ∈ ·)) := by
    ext S
    simp only [mem_union, mem_filter, mem_biUnion]
    constructor
    · intro hS
      by_cases hd : Disjoint S C
      · exact Or.inl ⟨hS, hd⟩
      · rw [Finset.not_disjoint_iff] at hd
        obtain ⟨x, hxS, hxC⟩ := hd
        exact Or.inr ⟨x, hxC, hS, hxS⟩
    · rintro (⟨hS, _⟩ | ⟨_, _, hS, _⟩) <;> exact hS
  have hdisj1 : Disjoint (H.cliques.filter (fun S => Disjoint S C))
      (C.biUnion (fun x => H.cliques.filter (x ∈ ·))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases mem_biUnion.1 hS2 with ⟨x, hxC, hSx⟩
    exact disjoint_left.1 (mem_filter.1 hS1).2 (mem_filter.1 hSx).2 hxC
  have hpw : (C : Set (Fin n)).PairwiseDisjoint (fun x => H.cliques.filter (x ∈ ·)) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSx hSy
    have hScl : H.IsClique S := (mem_filter.1 (mem_filter.1 hSx).1).2
    have hadj := hScl x (mem_filter.1 hSx).2 y (mem_filter.1 hSy).2 hxy
    rw [hC x hx y hy] at hadj
    exact Bool.false_ne_true hadj
  conv_lhs => rw [cliqueCount, hpart, card_union_of_disjoint hdisj1, card_biUnion hpw]
  rfl

/-- `zykovCloneClass` does not decrease `cliqueCount` whenever `c(u) ≤ c(v)`. -/
theorem cliqueCount_le_zykovCloneClass {n : ℕ} {G : Graph2 n} {u v : Fin n}
    (huv : G.adj u v = false) (hnot : ¬ G.twin u v)
    (hle : G.cliqueCountThrough u ≤ G.cliqueCountThrough v) :
    G.cliqueCount ≤ (G.zykovCloneClass u v).cliqueCount := by
  have hvNotC : v ∉ G.twinClass u := fun hv => hnot ((mem_twinClass G u v).1 hv)
  have hG_decomp := cliqueCount_eq_disjoint_add_sum G (G.twinClass u)
    (fun x hx y hy => adj_false_of_mem_twinClass hx hy)
  have hG'_decomp := cliqueCount_eq_disjoint_add_sum (G.zykovCloneClass u v) (G.twinClass u)
    (fun x hx y hy => zykovCloneClass_adj_mm hx hy)
  have hdisj_eq : ((G.zykovCloneClass u v).cliques.filter (fun S => Disjoint S (G.twinClass u))) =
      (G.cliques.filter (fun S => Disjoint S (G.twinClass u))) := by
    ext S
    simp only [mem_filter, cliques, mem_univ, true_and]
    constructor <;> rintro ⟨hScl, hdisj⟩ <;> refine ⟨?_, hdisj⟩ <;> intro a ha b hb hab
    · have haC : a ∉ G.twinClass u := disjoint_left.1 hdisj ha
      have hbC : b ∉ G.twinClass u := disjoint_left.1 hdisj hb
      rw [← zykovCloneClass_adj_nn haC hbC]; exact hScl a ha b hb hab
    · have haC : a ∉ G.twinClass u := disjoint_left.1 hdisj ha
      have hbC : b ∉ G.twinClass u := disjoint_left.1 hdisj hb
      rw [zykovCloneClass_adj_nn haC hbC]; exact hScl a ha b hb hab
  have hG_sum : ∑ x ∈ G.twinClass u, G.cliqueCountThrough x =
      (G.twinClass u).card * G.cliqueCountThrough u := by
    calc ∑ x ∈ G.twinClass u, G.cliqueCountThrough x
        = ∑ _x ∈ G.twinClass u, G.cliqueCountThrough u :=
          Finset.sum_congr rfl fun x hx => cliqueCountThrough_eq_of_twin ((mem_twinClass G u x).1 hx)
      _ = (G.twinClass u).card * G.cliqueCountThrough u := by simp
  have hG'_each : ∀ x ∈ G.twinClass u, (G.zykovCloneClass u v).cliqueCountThrough x =
      G.cliqueCountThrough v := by
    intro x hxC
    apply Finset.card_bij (fun S _ => insert v (S.erase x))
    · intro S hS
      rcases mem_filter.1 hS with ⟨hScl, hxS⟩
      have hScl' := (mem_filter.1 hScl).2
      have huniq : ∀ y ∈ S, y ∈ G.twinClass u → y = x := fun y hyS hyC => by
        by_contra hyx
        have hadj := hScl' y hyS x hxS hyx
        rw [zykovCloneClass_adj_mm hyC hxC] at hadj
        exact Bool.false_ne_true hadj
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_insert_self v _⟩
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · rcases mem_erase.1 hb' with ⟨hbx, hbS⟩
        have hbC : b ∉ G.twinClass u := fun h => hbx (huniq b hbS h)
        rw [← zykovCloneClass_adj_mn hxC hbC]; exact hScl' x hxS b hbS (Ne.symm hbx)
      · rcases mem_erase.1 ha' with ⟨hax, haS⟩
        have haC : a ∉ G.twinClass u := fun h => hax (huniq a haS h)
        rw [← zykovCloneClass_adj_nm haC hxC]; exact hScl' a haS x hxS hax
      · rcases mem_erase.1 ha' with ⟨hax, haS⟩
        rcases mem_erase.1 hb' with ⟨hbx, hbS⟩
        have haC : a ∉ G.twinClass u := fun h => hax (huniq a haS h)
        have hbC : b ∉ G.twinClass u := fun h => hbx (huniq b hbS h)
        rw [← zykovCloneClass_adj_nn haC hbC]; exact hScl' a haS b hbS hab
    · intro S₁ hS₁ S₂ hS₂ hEqIns
      have hx₁ : x ∈ S₁ := (mem_filter.1 hS₁).2
      have hx₂ : x ∈ S₂ := (mem_filter.1 hS₂).2
      have hvNot₁ : v ∉ S₁ := fun hv => by
        have hxv : x ≠ v := fun h => hvNotC (h ▸ hxC)
        have h := (mem_filter.1 (mem_filter.1 hS₁).1).2 x hx₁ v hv hxv
        rw [zykovCloneClass_adj_mn hxC hvNotC, G.loopless] at h
        exact Bool.false_ne_true h
      have hvNot₂ : v ∉ S₂ := fun hv => by
        have hxv : x ≠ v := fun h => hvNotC (h ▸ hxC)
        have h := (mem_filter.1 (mem_filter.1 hS₂).1).2 x hx₂ v hv hxv
        rw [zykovCloneClass_adj_mn hxC hvNotC, G.loopless] at h
        exact Bool.false_ne_true h
      have her : S₁.erase x = S₂.erase x := by
        have h1 : (insert v (S₁.erase x)).erase v = S₁.erase x :=
          erase_insert (fun h => hvNot₁ (mem_erase.1 h).2)
        have h2 : (insert v (S₂.erase x)).erase v = S₂.erase x :=
          erase_insert (fun h => hvNot₂ (mem_erase.1 h).2)
        rw [← h1, hEqIns, h2]
      calc S₁ = insert x (S₁.erase x) := (insert_erase hx₁).symm
        _ = insert x (S₂.erase x) := by rw [her]
        _ = S₂ := insert_erase hx₂
    · intro T hT
      rcases mem_filter.1 hT with ⟨hTcl, hvT⟩
      have hTcl' := (mem_filter.1 hTcl).2
      have hTdisj : ∀ y ∈ T, y ∉ G.twinClass u := by
        intro y hyT hyC
        have hyv : y ≠ v := fun h => hvNotC (h ▸ hyC)
        have hadj := hTcl' y hyT v hvT hyv
        have hfv : G.adj y v = false := by
          have huy := (mem_twinClass G u y).1 hyC
          rw [← huy.2 v, huv]
        rw [hfv] at hadj
        exact Bool.false_ne_true hadj
      have hxNotT : x ∉ T := fun hxT => hTdisj x hxT hxC
      refine ⟨insert x (T.erase v), mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩,
        mem_insert_self x _⟩, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · rcases mem_erase.1 hb' with ⟨hbv, hbT⟩
          have hbC : b ∉ G.twinClass u := hTdisj b hbT
          rw [zykovCloneClass_adj_mn hxC hbC]; exact hTcl' v hvT b hbT (Ne.symm hbv)
        · rcases mem_erase.1 ha' with ⟨hav, haT⟩
          have haC : a ∉ G.twinClass u := hTdisj a haT
          rw [zykovCloneClass_adj_nm haC hxC]; exact hTcl' a haT v hvT hav
        · rcases mem_erase.1 ha' with ⟨hav, haT⟩
          rcases mem_erase.1 hb' with ⟨hbv, hbT⟩
          have haC : a ∉ G.twinClass u := hTdisj a haT
          have hbC : b ∉ G.twinClass u := hTdisj b hbT
          rw [zykovCloneClass_adj_nn haC hbC]; exact hTcl' a haT b hbT hab
      · rw [erase_insert (fun h => hxNotT (mem_erase.1 h).2), insert_erase hvT]
  have hG'_sum : ∑ x ∈ G.twinClass u, (G.zykovCloneClass u v).cliqueCountThrough x =
      (G.twinClass u).card * G.cliqueCountThrough v := by
    calc ∑ x ∈ G.twinClass u, (G.zykovCloneClass u v).cliqueCountThrough x
        = ∑ _x ∈ G.twinClass u, G.cliqueCountThrough v := Finset.sum_congr rfl hG'_each
      _ = (G.twinClass u).card * G.cliqueCountThrough v := by simp
  rw [hG_decomp, hG'_decomp, hdisj_eq, hG_sum, hG'_sum]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (G.twinClass u).card hle) _

/-- `zykovCloneClass` strictly decreases `nonTwinPairs` when `G.adj u v = false` and
`¬G.twin u v`. -/
theorem nonTwinPairs_zykovCloneClass_lt {n : ℕ} {G : Graph2 n} {u v : Fin n}
    (_huv : G.adj u v = false) (hnot : ¬ G.twin u v) :
    (G.zykovCloneClass u v).nonTwinPairs < G.nonTwinPairs := by
  have hvNotC : v ∉ G.twinClass u := fun hv => hnot ((mem_twinClass G u v).1 hv)
  have htwin_mono : ∀ a b : Fin n, G.twin a b → (G.zykovCloneClass u v).twin a b := by
    intro a b hab
    by_cases ha : a ∈ G.twinClass u
    · have hb : b ∈ G.twinClass u :=
        (mem_twinClass G u b).2 (twin_trans ((mem_twinClass G u a).1 ha) hab)
      refine ⟨zykovCloneClass_adj_mm ha hb, fun w => ?_⟩
      by_cases hw : w ∈ G.twinClass u
      · rw [zykovCloneClass_adj_mm ha hw, zykovCloneClass_adj_mm hb hw]
      · rw [zykovCloneClass_adj_mn ha hw, zykovCloneClass_adj_mn hb hw]
    · have hb : b ∉ G.twinClass u := fun hbC =>
        ha ((mem_twinClass G u a).2 (twin_trans ((mem_twinClass G u b).1 hbC) (twin_symm hab)))
      refine ⟨by rw [zykovCloneClass_adj_nn ha hb]; exact hab.1, fun w => ?_⟩
      by_cases hw : w ∈ G.twinClass u
      · rw [zykovCloneClass_adj_nm ha hw, zykovCloneClass_adj_nm hb hw]; exact hab.2 v
      · rw [zykovCloneClass_adj_nn ha hw, zykovCloneClass_adj_nn hb hw]; exact hab.2 w
  have huv' : (G.zykovCloneClass u v).twin u v := by
    have huC : u ∈ G.twinClass u := self_mem_twinClass G u
    refine ⟨by rw [zykovCloneClass_adj_mn huC hvNotC, G.loopless], fun w => ?_⟩
    by_cases hw : w ∈ G.twinClass u
    · rw [zykovCloneClass_adj_mm huC hw, zykovCloneClass_adj_nm hvNotC hw, G.loopless]
    · rw [zykovCloneClass_adj_mn huC hw, zykovCloneClass_adj_nn hvNotC hw]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun p hp => mem_filter.2 ⟨mem_univ p, fun h => (mem_filter.1 hp).2 (htwin_mono p.1 p.2 h)⟩,
    ?_⟩
  intro hEq
  have hmem : (u, v) ∈ Finset.univ.filter fun p : Fin n × Fin n => ¬ G.twin p.1 p.2 :=
    mem_filter.2 ⟨mem_univ _, hnot⟩
  rw [← hEq] at hmem
  exact (mem_filter.1 hmem).2 huv'

/-- Every `K_{r+1}`-free graph `G` transforms via Zykov symmetrization into a `K_{r+1}`-free
complete multipartite graph (where non-adjacency coincides with `twin`) with at least as many
cliques. -/
theorem exists_complete_multipartite_cliqueCount_ge {n r : ℕ} (G : Graph2 n)
    (hfree : G.CliqueFree r) :
    ∃ G' : Graph2 n, G'.CliqueFree r ∧ G.cliqueCount ≤ G'.cliqueCount ∧
      ∀ a b : Fin n, G'.adj a b = false → G'.twin a b := by
  suffices ∀ k : ℕ, ∀ H : Graph2 n, H.nonTwinPairs ≤ k → H.CliqueFree r →
      ∃ G' : Graph2 n, G'.CliqueFree r ∧ H.cliqueCount ≤ G'.cliqueCount ∧
        ∀ a b : Fin n, G'.adj a b = false → G'.twin a b from
    this G.nonTwinPairs G le_rfl hfree
  intro k
  induction k with
  | zero =>
    intro H hk Hfree
    refine ⟨H, Hfree, le_rfl, fun a b _ => ?_⟩
    by_contra hnot
    have hpos : 0 < H.nonTwinPairs :=
      card_pos.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hnot⟩⟩
    omega
  | succ k ih =>
    intro H hk Hfree
    by_cases hall : ∀ a b : Fin n, H.adj a b = false → H.twin a b
    · exact ⟨H, Hfree, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨a, b, hab, hnot⟩ := hall
      by_cases hle : H.cliqueCountThrough a ≤ H.cliqueCountThrough b
      · have hlt := nonTwinPairs_zykovCloneClass_lt hab hnot
        have hfree' := cliqueFree_zykovCloneClass Hfree hab
        have hcnt := cliqueCount_le_zykovCloneClass hab hnot hle
        obtain ⟨G', hG'free, hG'cnt, hG'mp⟩ := ih (H.zykovCloneClass a b) (by omega) hfree'
        exact ⟨G', hG'free, hcnt.trans hG'cnt, hG'mp⟩
      · have hle' : H.cliqueCountThrough b ≤ H.cliqueCountThrough a := by omega
        have hba : H.adj b a = false := by rw [H.symm]; exact hab
        have hnot' : ¬ H.twin b a := fun h => hnot (twin_symm h)
        have hlt := nonTwinPairs_zykovCloneClass_lt hba hnot'
        have hfree' := cliqueFree_zykovCloneClass Hfree hba
        have hcnt := cliqueCount_le_zykovCloneClass hba hnot' hle'
        obtain ⟨G', hG'free, hG'cnt, hG'mp⟩ := ih (H.zykovCloneClass b a) (by omega) hfree'
        exact ⟨G', hG'free, hcnt.trans hG'cnt, hG'mp⟩

/-- Exact clique count of a complete multipartite `K_{r+1}`-free graph equals `∏ (s j + 1)` for
some partition sizes `s : Fin r → ℕ` summing to `n`. -/
theorem complete_multipartite_cliqueCount_eq_prod {n r : ℕ} (G : Graph2 n)
    (hfree : G.CliqueFree r) (hmp : ∀ a b : Fin n, G.adj a b = false → G.twin a b) :
    ∃ s : Fin r → ℕ, (∑ j : Fin r, s j = n) ∧ G.cliqueCount = ∏ j : Fin r, (s j + 1) := by
  let parts : Finset (Finset (Fin n)) := Finset.univ.image G.twinClass
  have hmem_part : ∀ P ∈ parts, P.Nonempty := by
    intro P hP
    rcases mem_image.1 hP with ⟨u, _, rfl⟩
    exact ⟨u, self_mem_twinClass G u⟩
  have hdisj_parts : (parts : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    rcases mem_image.1 hP with ⟨u, _, rfl⟩
    rcases mem_image.1 hQ with ⟨v, _, rfl⟩
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hxu hxv
    have huv : G.twin u v :=
      twin_trans ((mem_twinClass G u x).1 hxu) (twin_symm ((mem_twinClass G v x).1 hxv))
    apply hPQ
    ext y
    simp only [mem_twinClass]
    exact ⟨fun hy => twin_trans (twin_symm huv) hy, fun hy => twin_trans huv hy⟩
  have hcover : parts.biUnion id = Finset.univ := by
    ext x
    simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    exact ⟨G.twinClass x, mem_image.2 ⟨x, mem_univ x, rfl⟩, self_mem_twinClass G x⟩
  have hsum_parts : ∑ P ∈ parts, P.card = n := by
    have := card_biUnion hdisj_parts
    rw [hcover, card_univ, Fintype.card_fin] at this
    exact this.symm
  -- Distinct parts have all cross-edges present, so `parts.card ≤ r`.
  have hparts_le : parts.card ≤ r := by
    let rep : {P // P ∈ parts} → Fin n := fun P => (hmem_part P.1 P.2).choose
    have hrep_mem : ∀ P : {P // P ∈ parts}, rep P ∈ P.1 := fun P =>
      (hmem_part P.1 P.2).choose_spec
    have hrep_inj : Function.Injective rep := by
      intro P Q hPQ
      by_contra hne
      have hd := hdisj_parts P.2 Q.2 (fun h => hne (Subtype.ext h))
      exact disjoint_left.1 hd (hrep_mem P) (hPQ ▸ hrep_mem Q)
    let K : Finset (Fin n) := Finset.univ.image rep
    have hKcl : G.IsClique K := by
      intro a ha b hb hab
      rcases mem_image.1 ha with ⟨P, _, rfl⟩
      rcases mem_image.1 hb with ⟨Q, _, rfl⟩
      have hPQ : P.1 ≠ Q.1 := fun h => hab (congrArg rep (Subtype.ext h))
      by_contra hadj
      have hfalse : G.adj (rep P) (rep Q) = false := Bool.eq_false_iff.2 hadj
      have htw := hmp _ _ hfalse
      rcases mem_image.1 P.2 with ⟨u, _, huP⟩
      rcases mem_image.1 Q.2 with ⟨v, _, hvQ⟩
      have h1 : G.twin u (rep P) := (mem_twinClass G u _).1 (huP ▸ hrep_mem P)
      have h2 : G.twin v (rep Q) := (mem_twinClass G v _).1 (hvQ ▸ hrep_mem Q)
      have huv : G.twin u v := twin_trans (twin_trans h1 htw) (twin_symm h2)
      apply hPQ
      rw [← huP, ← hvQ]
      ext y
      simp only [mem_twinClass]
      exact ⟨fun hy => twin_trans (twin_symm huv) hy, fun hy => twin_trans huv hy⟩
    have hKcard : K.card = parts.card := by
      rw [card_image_of_injective _ hrep_inj, card_univ, Fintype.card_coe]
    rw [← hKcard]
    exact hfree K hKcl
  -- Exact clique count of complete multipartite graph: `∏ P ∈ parts, (P.card + 1)`.
  have hcl_iff : ∀ S : Finset (Fin n), G.IsClique S ↔ ∀ P ∈ parts, (S ∩ P).card ≤ 1 := by
    intro S
    constructor
    · intro hS P hP
      rcases mem_image.1 hP with ⟨u, _, rfl⟩
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have hadj := hS a (mem_inter.1 ha).1 b (mem_inter.1 hb).1 hab
      rw [adj_false_of_mem_twinClass (mem_inter.1 ha).2 (mem_inter.1 hb).2] at hadj
      exact Bool.false_ne_true hadj
    · intro hS a ha b hb hab
      by_contra hnot
      have hfalse : G.adj a b = false := Bool.eq_false_iff.2 hnot
      have htw := hmp a b hfalse
      have haP : a ∈ G.twinClass a := self_mem_twinClass G a
      have hbP : b ∈ G.twinClass a := (mem_twinClass G a b).2 htw
      have hle := hS (G.twinClass a) (mem_image.2 ⟨a, mem_univ a, rfl⟩)
      exact hab (Finset.card_le_one_iff.1 hle (mem_inter.2 ⟨ha, haP⟩) (mem_inter.2 ⟨hb, hbP⟩))
  -- Build bijection `G.cliques ≃ Π P : {P // P ∈ parts}, Option {x // x ∈ P.1}`.
  have hcl_card : G.cliqueCount = ∏ P ∈ parts, (P.card + 1) := by
    have hcard_pi : Fintype.card (∀ P : {P // P ∈ parts}, Option {x // x ∈ P.1}) =
        ∏ P ∈ parts, (P.card + 1) := by
      rw [Fintype.card_pi]
      calc ∏ P : {P // P ∈ parts}, Fintype.card (Option {x // x ∈ P.1})
          = ∏ P : {P // P ∈ parts}, (P.1.card + 1) := by
            refine Finset.prod_congr rfl fun P _ => ?_
            rw [Fintype.card_option, Fintype.card_coe]
        _ = ∏ P ∈ parts, (P.card + 1) := Finset.prod_coe_sort parts (fun P => P.card + 1)
    rw [cliqueCount, ← hcard_pi]
    let toF : (∀ P : {P // P ∈ parts}, Option {x // x ∈ P.1}) → Finset (Fin n) :=
      fun f => Finset.univ.biUnion fun P => match f P with
        | none => ∅
        | some x => {x.1}
    have htoF_mem : ∀ f, toF f ∈ G.cliques := by
      intro f
      rw [cliques, mem_filter, hcl_iff]
      refine ⟨mem_univ _, fun P hP => ?_⟩
      rw [Finset.card_le_one]
      intro a ha b hb
      rcases mem_inter.1 ha with ⟨haF, haP⟩
      rcases mem_inter.1 hb with ⟨hbF, hbP⟩
      rcases mem_biUnion.1 haF with ⟨Pa, _, haPa⟩
      rcases mem_biUnion.1 hbF with ⟨Pb, _, hbPb⟩
      cases hfa : f Pa with
      | none => simp [hfa] at haPa
      | some xa =>
        cases hfb : f Pb with
        | none => simp [hfb] at hbPb
        | some xb =>
          simp only [hfa, mem_singleton] at haPa
          simp only [hfb, mem_singleton] at hbPb
          have hPaEq : Pa.1 = P := by
            by_contra hne
            exact disjoint_left.1 (hdisj_parts Pa.2 hP hne) (haPa ▸ xa.2) haP
          have hPbEq : Pb.1 = P := by
            by_contra hne
            exact disjoint_left.1 (hdisj_parts Pb.2 hP hne) (hbPb ▸ xb.2) hbP
          have hEqSub : Pa = Pb := Subtype.ext (hPaEq.trans hPbEq.symm)
          subst hEqSub
          rw [hfa] at hfb
          cases hfb
          exact haPa.trans hbPb.symm
    have htoF_inj : Function.Injective toF := by
      intro f g hfg
      funext P
      cases hf : f P with
      | none =>
        cases hg : g P with
        | none => rfl
        | some y =>
          have hy : y.1 ∈ toF g := mem_biUnion.2 ⟨P, mem_univ P, by simp [hg]⟩
          rw [← hfg] at hy
          rcases mem_biUnion.1 hy with ⟨Q, _, hyQ⟩
          cases hfq : f Q with
          | none => simp [hfq] at hyQ
          | some x =>
            simp only [hfq, mem_singleton] at hyQ
            have hQP : Q = P := by
              by_contra hne
              exact disjoint_left.1 (hdisj_parts Q.2 P.2 (fun h => hne (Subtype.ext h)))
                (hyQ ▸ x.2) y.2
            subst hQP
            rw [hf] at hfq; cases hfq
      | some x =>
        have hx : x.1 ∈ toF f := mem_biUnion.2 ⟨P, mem_univ P, by simp [hf]⟩
        rw [hfg] at hx
        rcases mem_biUnion.1 hx with ⟨Q, _, hxQ⟩
        cases hgq : g Q with
        | none => simp [hgq] at hxQ
        | some y =>
          simp only [hgq, mem_singleton] at hxQ
          have hQP : Q = P := by
            by_contra hne
            exact disjoint_left.1 (hdisj_parts Q.2 P.2 (fun h => hne (Subtype.ext h)))
              (hxQ ▸ y.2) x.2
          subst hQP
          rw [hgq]
          exact congrArg some (Subtype.ext hxQ)
    have htoF_surj : ∀ S ∈ G.cliques, ∃ f, toF f = S := by
      intro S hS
      have hScard := (hcl_iff S).1 (mem_filter.1 hS).2
      let f : ∀ P : {P // P ∈ parts}, Option {x // x ∈ P.1} := fun P =>
        if h : (S ∩ P.1).Nonempty then some ⟨h.choose, (mem_inter.1 h.choose_spec).2⟩ else none
      refine ⟨f, ?_⟩
      ext x
      constructor
      · intro hx
        rcases mem_biUnion.1 hx with ⟨P, _, hxP⟩
        dsimp only [f] at hxP
        split_ifs at hxP with hne
        · simp only [mem_singleton] at hxP
          exact hxP ▸ (mem_inter.1 hne.choose_spec).1
        · exact (notMem_empty x hxP).elim
      · intro hxS
        let P : {P // P ∈ parts} := ⟨G.twinClass x, mem_image.2 ⟨x, mem_univ x, rfl⟩⟩
        have hxP : x ∈ S ∩ P.1 := mem_inter.2 ⟨hxS, self_mem_twinClass G x⟩
        have hne : (S ∩ P.1).Nonempty := ⟨x, hxP⟩
        have heq : hne.choose = x :=
          Finset.card_le_one_iff.1 (hScard P.1 P.2) hne.choose_spec hxP
        exact mem_biUnion.2 ⟨P, mem_univ P, by simp [f, hne, heq]⟩
    symm
    calc Fintype.card (∀ P : {P // P ∈ parts}, Option {x // x ∈ P.1})
        = (Finset.univ.image toF).card := by
          rw [card_image_of_injective _ htoF_inj, card_univ]
      _ = G.cliques.card := by
          congr 1
          ext S
          simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨f, hf⟩ => hf ▸ htoF_mem f, htoF_surj S⟩
  -- Embed `parts` into `Fin r` padded with zeros.
  let e : Fin parts.card ≃ {P // P ∈ parts} := (Fintype.equivFinOfCardEq (Fintype.card_coe parts)).symm
  let s : Fin r → ℕ := fun j => if h : j.val < parts.card then (e ⟨j.val, h⟩).1.card else 0
  refine ⟨s, ?_, ?_⟩
  · have hsum_s : ∑ j : Fin r, s j = ∑ j : Fin parts.card, (e j).1.card := by
      let emb : Fin parts.card ↪ Fin r := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hparts_le⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hzero : ∀ j : Fin r, j ∉ Finset.univ.map emb → s j = 0 := by
        intro j hj
        have hge : ¬ j.val < parts.card := by
          intro hlt
          exact hj (mem_map.2 ⟨⟨j.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        simp [s, hge]
      rw [← Finset.sum_subset (subset_univ (Finset.univ.map emb)) (fun j _ hj => hzero j hj),
        Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      change s ⟨j.val, lt_of_lt_of_le j.isLt hparts_le⟩ = (e j).1.card
      simp [s, j.isLt]
    rw [hsum_s, Fintype.sum_equiv e _ (fun P => P.1.card) (fun _ => rfl),
      Finset.sum_coe_sort parts Finset.card, hsum_parts]
  · rw [hcl_card]
    have hprod_s : ∏ j : Fin r, (s j + 1) = ∏ j : Fin parts.card, ((e j).1.card + 1) := by
      let emb : Fin parts.card ↪ Fin r := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hparts_le⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hone : ∀ j : Fin r, j ∉ Finset.univ.map emb → s j + 1 = 1 := by
        intro j hj
        have hge : ¬ j.val < parts.card := fun hlt =>
          hj (mem_map.2 ⟨⟨j.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        simp [s, hge]
      rw [← Finset.prod_subset (subset_univ (Finset.univ.map emb)) (fun j _ hj => hone j hj),
        Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      change s ⟨j.val, lt_of_lt_of_le j.isLt hparts_le⟩ + 1 = (e j).1.card + 1
      simp [s, j.isLt]
    rw [hprod_s, Fintype.prod_equiv e _ (fun P => P.1.card + 1) (fun _ => rfl),
      Finset.prod_coe_sort parts (fun P => P.card + 1)]

end Graph2

/-- Exact clique count `k(T_{n, r}) = (⌊n/r⌋ + 2)^{n mod r} · (⌊n/r⌋ + 1)^{r - (n mod r)}` of
the `n`-vertex `r`-partite Turán graph `T_{n, r}` (for `r ≥ 1`, and `1` if `r = 0`). -/
def turanCliqueCount (n r : ℕ) : ℕ :=
  if r = 0 then 1 else (n / r + 2) ^ (n % r) * (n / r + 1) ^ (r - n % r)

/-- Balancing lemma: for any `s : Fin r → ℕ` summing to `n` (`r ≥ 1`),
`∏ j, (s j + 1) ≤ turanCliqueCount n r`. -/
theorem prod_succ_le_turanCliqueCount {n r : ℕ} (hr : 1 ≤ r) (s : Fin r → ℕ)
    (hsum : ∑ j : Fin r, s j = n) :
    ∏ j : Fin r, (s j + 1) ≤ turanCliqueCount n r := by
  -- Maximize `∏ (t j + 1)` over all `t : Fin r → ℕ` with `∑ t = n` (finitely many since `t j ≤ n`).
  let dom : Finset (Fin r → Fin (n + 1)) :=
    Finset.univ.filter fun t => ∑ j : Fin r, (t j).val = n
  have hs_le : ∀ j : Fin r, s j < n + 1 := fun j =>
    Nat.lt_succ_of_le (hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j))
  let s0 : Fin r → Fin (n + 1) := fun j => ⟨s j, hs_le j⟩
  have hs0_mem : s0 ∈ dom := mem_filter.2 ⟨mem_univ _, hsum⟩
  obtain ⟨t, ht_mem, ht_max⟩ :=
    dom.exists_max_image (fun f => ∏ j : Fin r, ((f j).val + 1)) ⟨s0, hs0_mem⟩
  have htsum : ∑ j : Fin r, (t j).val = n := (mem_filter.1 ht_mem).2
  -- Show `t` is balanced: `∀ a b, (t a).val ≤ (t b).val + 1`.
  have hbal : ∀ a b : Fin r, (t a).val ≤ (t b).val + 1 := by
    intro a b
    by_contra hgt
    have hab : a ≠ b := by rintro rfl; omega
    have ha_ge : (t b).val + 2 ≤ (t a).val := by omega
    have htb_lt : (t b).val + 1 < n + 1 := by omega
    let t' : Fin r → Fin (n + 1) := fun j =>
      if j = a then ⟨(t a).val - 1, by omega⟩
      else if j = b then ⟨(t b).val + 1, htb_lt⟩
      else t j
    have ht'_sum : ∑ j : Fin r, (t' j).val = n := by
      have ha_mem : a ∈ (Finset.univ : Finset (Fin r)) := mem_univ a
      have hb_mem : b ∈ (Finset.univ : Finset (Fin r)).erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
      rw [← add_sum_erase _ _ ha_mem, ← add_sum_erase _ _ hb_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, (t' j).val =
          ∑ j ∈ (Finset.univ.erase a).erase b, (t j).val := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := (mem_erase.1 (mem_erase.1 hj).2).1
        have hjb : j ≠ b := (mem_erase.1 hj).1
        simp [t', hja, hjb]
      rw [hrest]
      have ht_split : ∑ j : Fin r, (t j).val =
          (t a).val + ((t b).val + ∑ j ∈ (Finset.univ.erase a).erase b, (t j).val) := by
        rw [← add_sum_erase _ _ ha_mem, ← add_sum_erase _ _ hb_mem]
      simp only [t', ↓reduceIte, hab.symm]
      omega
    have ht'_mem : t' ∈ dom := mem_filter.2 ⟨mem_univ _, ht'_sum⟩
    have hprod_lt : ∏ j : Fin r, ((t j).val + 1) < ∏ j : Fin r, ((t' j).val + 1) := by
      have ha_mem : a ∈ (Finset.univ : Finset (Fin r)) := mem_univ a
      have hb_mem : b ∈ (Finset.univ : Finset (Fin r)).erase a := mem_erase.2 ⟨hab.symm, mem_univ b⟩
      rw [← mul_prod_erase _ _ ha_mem, ← mul_prod_erase _ _ hb_mem]
      conv_rhs => rw [← mul_prod_erase _ _ ha_mem, ← mul_prod_erase _ _ hb_mem]
      have hrest : ∏ j ∈ (Finset.univ.erase a).erase b, ((t' j).val + 1) =
          ∏ j ∈ (Finset.univ.erase a).erase b, ((t j).val + 1) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hja : j ≠ a := (mem_erase.1 (mem_erase.1 hj).2).1
        have hjb : j ≠ b := (mem_erase.1 hj).1
        simp [t', hja, hjb]
      rw [hrest, ← mul_assoc, ← mul_assoc]
      have hpos : 0 < ∏ j ∈ (Finset.univ.erase a).erase b, ((t j).val + 1) :=
        Finset.prod_pos fun j _ => Nat.succ_pos _
      apply Nat.mul_lt_mul_of_pos_right _ hpos
      simp only [t', ↓reduceIte, hab.symm]
      have hta_pos : 1 ≤ (t a).val := by omega
      have hsub : (t a).val - 1 + 1 = (t a).val := by omega
      rw [hsub]
      nlinarith
    exact not_lt.2 (ht_max t' ht'_mem) hprod_lt
  -- A balanced function `t : Fin r → ℕ` with `∑ t = n` takes only values `n / r` and `n / r + 1`.
  have hvals : ∀ j : Fin r, (t j).val = n / r ∨ (t j).val = n / r + 1 := by
    intro j
    by_cases hle : (t j).val ≤ n / r
    · left
      by_contra hlt
      have hj_le : (t j).val + 1 ≤ n / r := by omega
      have hall : ∀ k : Fin r, (t k).val ≤ n / r := fun k => (hbal k j).trans hj_le
      have hsum_lt : ∑ k : Fin r, (t k).val < r * (n / r) := by
        calc ∑ k : Fin r, (t k).val < ∑ _k : Fin r, (n / r) :=
              Finset.sum_lt_sum (fun k _ => hall k) ⟨j, mem_univ j, by omega⟩
          _ = r * (n / r) := by simp
      have hdiv : r * (n / r) ≤ n := Nat.mul_div_le n r
      omega
    · right
      by_contra hgt
      have hj_ge : n / r + 2 ≤ (t j).val := by omega
      have hall : ∀ k : Fin r, n / r + 1 ≤ (t k).val := fun k => by have := hbal j k; omega
      have hsum_gt : r * (n / r + 1) ≤ ∑ k : Fin r, (t k).val := by
        calc r * (n / r + 1) = ∑ _k : Fin r, (n / r + 1) := by simp
          _ ≤ ∑ k : Fin r, (t k).val := Finset.sum_le_sum fun k _ => hall k
      have hdiv : n < r * (n / r + 1) := by
        have h1 := Nat.div_add_mod n r
        have h2 := Nat.mod_lt n (by omega : 0 < r)
        nlinarith
      omega
  let big : Finset (Fin r) := Finset.univ.filter fun j => (t j).val = n / r + 1
  have hbig_card : big.card = n % r := by
    have hsplit : ∑ j : Fin r, (t j).val =
        ∑ j ∈ big, (n / r + 1) + ∑ j ∈ Finset.univ \ big, (n / r) := by
      rw [← Finset.sum_sdiff (subset_univ big), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => (mem_filter.1 hj).2
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hnot : (t j).val ≠ n / r + 1 := fun h => (mem_sdiff.1 hj).2 (mem_filter.2 ⟨mem_univ j, h⟩)
        rcases hvals j with h0 | h1
        · exact h0
        · exact absurd h1 hnot
    rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      card_sdiff_of_subset (subset_univ big), card_univ, Fintype.card_fin] at hsplit
    have hble : big.card ≤ r := (card_le_univ big).trans (by simp)
    have hdm := Nat.div_add_mod n r
    have hmod_lt : n % r < r := Nat.mod_lt n (by omega)
    rw [htsum] at hsplit
    have hlin : big.card * (n / r + 1) + (r - big.card) * (n / r) = r * (n / r) + big.card := by
      set bc := big.card
      have hsumr : bc + (r - bc) = r := Nat.add_sub_of_le hble
      nlinarith
    rw [hlin] at hsplit
    omega
  have hprod_t : ∏ j : Fin r, ((t j).val + 1) = turanCliqueCount n r := by
    have hr0 : r ≠ 0 := by omega
    simp only [turanCliqueCount, hr0, ↓reduceIte]
    rw [← Finset.prod_sdiff (subset_univ big), mul_comm]
    have h1 : ∏ j ∈ big, ((t j).val + 1) = (n / r + 2) ^ big.card := by
      calc ∏ j ∈ big, ((t j).val + 1) = ∏ _j ∈ big, (n / r + 2) :=
            Finset.prod_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]
        _ = (n / r + 2) ^ big.card := by simp
    have h2 : ∏ j ∈ Finset.univ \ big, ((t j).val + 1) = (n / r + 1) ^ (r - big.card) := by
      calc ∏ j ∈ Finset.univ \ big, ((t j).val + 1) = ∏ _j ∈ Finset.univ \ big, (n / r + 1) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hnot : (t j).val ≠ n / r + 1 := fun h =>
              (mem_sdiff.1 hj).2 (mem_filter.2 ⟨mem_univ j, h⟩)
            rcases hvals j with h0 | h1'
            · rw [h0]
            · exact absurd h1' hnot
        _ = (n / r + 1) ^ (Finset.univ \ big).card := by simp
        _ = (n / r + 1) ^ (r - big.card) := by
            rw [card_sdiff_of_subset (subset_univ big), card_univ, Fintype.card_fin]
    rw [h1, h2, hbig_card]
  calc ∏ j : Fin r, (s j + 1) = ∏ j : Fin r, ((s0 j).val + 1) := rfl
    _ ≤ ∏ j : Fin r, ((t j).val + 1) := ht_max s0 hs0_mem
    _ = turanCliqueCount n r := hprod_t

/-- AM-GM upper bound on `turanCliqueCount n r` in `ℝ`: `k(T_{n, r}) ≤ (n / r + 1) ^ r`. -/
theorem turanCliqueCount_le_real_pow {n r : ℕ} (hr : 1 ≤ r) :
    (turanCliqueCount n r : ℝ) ≤ ((n : ℝ) / (r : ℝ) + 1) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hr0 : r ≠ 0 := by omega
  let f : Fin r → ℝ := fun j => if j.val < n % r then (n / r + 2 : ℕ) else (n / r + 1 : ℕ)
  have hprod : ∏ j : Fin r, f j = (turanCliqueCount n r : ℝ) := by
    let A : Finset (Fin r) := Finset.univ.filter fun j => j.val < n % r
    have hAcard : A.card = n % r := by
      have hlt : n % r ≤ r := le_of_lt (Nat.mod_lt n (by omega))
      let emb : Fin (n % r) ↪ Fin r := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hlt⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hEq : A = Finset.univ.map emb := by
        ext j
        simp only [A, mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
        · rintro ⟨k, rfl⟩; exact k.isLt
      rw [hEq, card_map, card_univ, Fintype.card_fin]
    rw [← Finset.prod_sdiff (subset_univ A), mul_comm]
    have h1 : ∏ j ∈ A, f j = ((n / r + 2 : ℕ) : ℝ) ^ (n % r) := by
      calc ∏ j ∈ A, f j = ∏ _j ∈ A, ((n / r + 2 : ℕ) : ℝ) :=
            Finset.prod_congr rfl fun j hj => by simp [f, (mem_filter.1 hj).2]
        _ = ((n / r + 2 : ℕ) : ℝ) ^ A.card := by simp
        _ = ((n / r + 2 : ℕ) : ℝ) ^ (n % r) := by rw [hAcard]
    have h2 : ∏ j ∈ Finset.univ \ A, f j = ((n / r + 1 : ℕ) : ℝ) ^ (r - n % r) := by
      calc ∏ j ∈ Finset.univ \ A, f j = ∏ _j ∈ Finset.univ \ A, ((n / r + 1 : ℕ) : ℝ) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hnot : ¬ j.val < n % r := fun h => (mem_sdiff.1 hj).2 (mem_filter.2 ⟨mem_univ j, h⟩)
            simp [f, hnot]
        _ = ((n / r + 1 : ℕ) : ℝ) ^ (Finset.univ \ A).card := by simp
        _ = ((n / r + 1 : ℕ) : ℝ) ^ (r - n % r) := by
            rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hAcard]
    rw [h1, h2]
    simp [turanCliqueCount, hr0]
  have hsum : ∑ j : Fin r, ((r : ℝ)⁻¹ * f j) = (n : ℝ) / (r : ℝ) + 1 := by
    let A : Finset (Fin r) := Finset.univ.filter fun j => j.val < n % r
    have hAcard : A.card = n % r := by
      have hlt : n % r ≤ r := le_of_lt (Nat.mod_lt n (by omega))
      let emb : Fin (n % r) ↪ Fin r := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hlt⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hEq : A = Finset.univ.map emb := by
        ext j; simp only [A, mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
      rw [hEq, card_map, card_univ, Fintype.card_fin]
    have hfsum : ∑ j : Fin r, f j = (n : ℝ) + (r : ℝ) := by
      rw [← Finset.sum_sdiff (subset_univ A), add_comm]
      have h1 : ∑ j ∈ A, f j = (n % r : ℕ) * ((n / r + 2 : ℕ) : ℝ) := by
        calc ∑ j ∈ A, f j = ∑ _j ∈ A, ((n / r + 2 : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun j hj => by simp [f, (mem_filter.1 hj).2]
          _ = (A.card : ℝ) * ((n / r + 2 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (n % r : ℕ) * ((n / r + 2 : ℕ) : ℝ) := by rw [hAcard]
      have h2 : ∑ j ∈ Finset.univ \ A, f j = ((r - n % r : ℕ) : ℝ) * ((n / r + 1 : ℕ) : ℝ) := by
        calc ∑ j ∈ Finset.univ \ A, f j = ∑ _j ∈ Finset.univ \ A, ((n / r + 1 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hnot : ¬ j.val < n % r := fun h =>
                (mem_sdiff.1 hj).2 (mem_filter.2 ⟨mem_univ j, h⟩)
              simp [f, hnot]
          _ = ((Finset.univ \ A).card : ℝ) * ((n / r + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((r - n % r : ℕ) : ℝ) * ((n / r + 1 : ℕ) : ℝ) := by
              rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hAcard]
      rw [h1, h2]
      have hdm : r * (n / r) + n % r = n := Nat.div_add_mod n r
      have hmod_le : n % r ≤ r := le_of_lt (Nat.mod_lt n (by omega))
      have hnat : (n % r) * (n / r + 2) + (r - n % r) * (n / r + 1) = n + r := by
        have hsplit : r = n % r + (r - n % r) := (Nat.add_sub_of_le hmod_le).symm
        nlinarith
      exact_mod_cast hnat
    rw [← Finset.mul_sum, hfsum]
    field_simp
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin r => (r : ℝ)⁻¹) f
    (fun _ _ => by positivity)
    (by simp [hr_pos.ne'])
    (fun j _ => by dsimp only [f]; split_ifs <;> positivity)
  rw [hsum] at hamgm
  have hlhs : ∏ j : Fin r, f j ^ (r : ℝ)⁻¹ = (turanCliqueCount n r : ℝ) ^ (r : ℝ)⁻¹ := by
    rw [← hprod, Real.finsetProd_rpow Finset.univ f (fun j _ => by dsimp only [f]; split_ifs <;> positivity)]
  rw [hlhs] at hamgm
  have hpow := Real.rpow_le_rpow (by positivity) hamgm (Nat.cast_nonneg r)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hr_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact hpow

/-- Pure-`ℕ` cleared-denominator form of the AM-GM Turán clique bound:
`r ^ r * k(T_{n, r}) ≤ (n + r) ^ r`. -/
theorem mul_turanCliqueCount_le_pow {n r : ℕ} (hr : 1 ≤ r) :
    r ^ r * turanCliqueCount n r ≤ (n + r) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hreal := turanCliqueCount_le_real_pow (n := n) hr
  have hmul : ((r : ℝ) ^ r) * (turanCliqueCount n r : ℝ) ≤ ((n : ℝ) + (r : ℝ)) ^ r := by
    calc ((r : ℝ) ^ r) * (turanCliqueCount n r : ℝ)
        ≤ ((r : ℝ) ^ r) * ((n : ℝ) / (r : ℝ) + 1) ^ r :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = ((r : ℝ) * ((n : ℝ) / (r : ℝ) + 1)) ^ r := (mul_pow _ _ _).symm
      _ = ((n : ℝ) + (r : ℝ)) ^ r := by
          congr 1
          field_simp
  exact_mod_cast hmul

/-- **Theorem 6 (Zykov 1949 / Sauer 1971 / Alekseev 2007):** Every `K_{r+1}`-free graph `G` on
`n` vertices (`1 ≤ r`) satisfies `k(G) ≤ k(T_{n, r})` and `k(G) ≤ (n / r + 1) ^ r`. -/
theorem fgt22_theorem6_zykov_clique_bound {n r : ℕ} (hr : 1 ≤ r) (G : Graph2 n)
    (hfree : G.CliqueFree r) :
    G.cliqueCount ≤ turanCliqueCount n r ∧
    (G.cliqueCount : ℝ) ≤ ((n : ℝ) / (r : ℝ) + 1) ^ r := by
  obtain ⟨G', hG'free, hG'cnt, hG'mp⟩ :=
    Graph2.exists_complete_multipartite_cliqueCount_ge G hfree
  obtain ⟨s, hsum, hprod⟩ :=
    Graph2.complete_multipartite_cliqueCount_eq_prod G' hG'free hG'mp
  have hle : G.cliqueCount ≤ turanCliqueCount n r := by
    calc G.cliqueCount ≤ G'.cliqueCount := hG'cnt
      _ = ∏ j : Fin r, (s j + 1) := hprod
      _ ≤ turanCliqueCount n r := prod_succ_le_turanCliqueCount hr s hsum
  exact ⟨hle, (Nat.cast_le.2 hle).trans (turanCliqueCount_le_real_pow hr)⟩

/-- Convert a `2`-uniform hypergraph `H` into a `Graph2 n` with identical cliques. -/
def hypergraph2ToGraph2 {n : ℕ} (H : UniformHypergraph n 2) : Graph2 n where
  adj u v := decide (u ≠ v ∧ {u, v} ∈ H.edges)
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp [huv, hvu, Finset.pair_comm]
  loopless u := by simp

/-- Cliques of `H : UniformHypergraph n 2` coincide with cliques of `hypergraph2ToGraph2 H`. -/
theorem cliquesOn_eq_graph2_cliques {n : ℕ} (H : UniformHypergraph n 2) :
    cliquesOn H = (hypergraph2ToGraph2 H).cliques := by
  ext S
  rw [cliquesOn, Graph2.cliques, mem_filter, mem_filter, mem_powerset]
  simp only [mem_univ, subset_univ, true_and, IsCliqueOn, Graph2.IsClique, hypergraph2ToGraph2,
    decide_eq_true_eq]
  constructor
  · intro hS u hu v hv huv
    refine ⟨huv, hS {u, v} ?_ (card_pair huv)⟩
    intro x hx
    rcases mem_insert.1 hx with rfl | hx'
    · exact hu
    · exact (mem_singleton.1 hx') ▸ hv
  · intro hS e heS he2
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 he2
    exact (hS u (heS (mem_insert_self u _)) v (heS (mem_insert_of_mem (mem_singleton_self v))) huv).2

/-- Explicit `r`-partite Turán `2`-uniform hypergraph `T_{n, r}` achieving `turanCliqueCount n r`
cliques with no `(r + 1)`-clique (for `1 ≤ r`). -/
def turanHypergraph (n r : ℕ) (_hr : 1 ≤ r) : UniformHypergraph n 2 where
  edges := (Finset.univ.powersetCard 2).filter fun e =>
    ∃ u ∈ e, ∃ v ∈ e, u.val % r ≠ v.val % r
  uniform e he := ⟨subset_univ e, (mem_powersetCard.1 (mem_filter.1 he).1).2⟩

/-- `turanHypergraph n r hr` is `K_{r+1}^2`-free. -/
theorem turanHypergraph_cliqueFree (n r : ℕ) (hr : 1 ≤ r) :
    KCliqueFree (turanHypergraph n r hr) (r + 1) := by
  intro S hScard hScl
  let f : Fin n → Fin r := fun x => ⟨x.val % r, Nat.mod_lt x.val (by omega)⟩
  have hlt : (Finset.univ : Finset (Fin r)).card < S.card := by
    rw [card_univ, Fintype.card_fin, hScard]; omega
  obtain ⟨u, hu, v, hv, huv, hfEq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ => mem_univ (f x))
  have hedge : {u, v} ∈ (turanHypergraph n r hr).edges := by
    apply hScl.2 {u, v}
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx'
      · exact hu
      · exact (mem_singleton.1 hx') ▸ hv
    · exact card_pair huv
  rcases (mem_filter.1 hedge).2 with ⟨a, ha, b, hb, hab⟩
  have hmod : u.val % r = v.val % r := congrArg Fin.val hfEq
  have ha_mod : a.val % r = u.val % r := by
    rcases mem_insert.1 ha with rfl | ha'
    · rfl
    · rw [mem_singleton.1 ha', hmod]
  have hb_mod : b.val % r = u.val % r := by
    rcases mem_insert.1 hb with rfl | hb'
    · rfl
    · rw [mem_singleton.1 hb', hmod]
  exact hab (ha_mod.trans hb_mod.symm)

/-- The clique count of `turanHypergraph n r hr` equals `turanCliqueCount n r`. -/
theorem card_cliques_turanHypergraph (n r : ℕ) (hr : 1 ≤ r) :
    (cliquesOn (turanHypergraph n r hr)).card = turanCliqueCount n r := by
  let part : Fin r → Finset (Fin n) := fun j => Finset.univ.filter fun x => x.val % r = j.val
  have hpart_card : ∀ j : Fin r, (part j).card = if j.val < n % r then n / r + 1 else n / r := by
    intro j
    have hdm := Nat.div_add_mod n r
    let m := if j.val < n % r then n / r + 1 else n / r
    have hm_lt : ∀ q : Fin m, q.val * r + j.val < n := by
      intro q
      have hqlt : q.val < m := q.isLt
      have hjlt : j.val < r := j.isLt
      dsimp only [m] at hqlt
      split_ifs at hqlt with hlt
      · have hq : q.val ≤ n / r := by omega
        by_cases hqeq : q.val = n / r
        · rw [hqeq, mul_comm]; omega
        · have hq1 : q.val + 1 ≤ n / r := by omega
          have hmul : (q.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hq1
          have hdm' : (n / r) * r + n % r = n := by linarith
          nlinarith
      · have hq1 : q.val + 1 ≤ n / r := by omega
        have hmul : (q.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hq1
        have hdm' : (n / r) * r + n % r = n := by linarith
        have hexp : (q.val + 1) * r = q.val * r + r := by ring
        omega
    let emb : Fin m ↪ Fin n :=
      ⟨fun q => ⟨q.val * r + j.val, hm_lt q⟩, fun a b h => Fin.ext (by
        have hval : a.val * r + j.val = b.val * r + j.val := congrArg Fin.val h
        have hmul : a.val * r = b.val * r := Nat.add_right_cancel hval
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hmul)⟩
    have hEq : part j = Finset.univ.map emb := by
      ext x
      simp only [part, mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hmod
        have hq_lt : x.val / r < m := by
          dsimp only [m]
          have hxm := Nat.div_add_mod x.val r
          have hxlt := x.isLt
          split_ifs with hlt
          · by_contra hge
            have h1 : n / r + 1 ≤ x.val / r := by omega
            have h2 : r * (n / r + 1) ≤ r * (x.val / r) := Nat.mul_le_mul_left r h1
            have h3 : n % r < r := Nat.mod_lt n (by omega)
            have h4 : r * (n / r + 1) = r * (n / r) + r := by ring
            omega
          · by_contra hge
            have h1 : n / r ≤ x.val / r := by omega
            have h2 : r * (n / r) ≤ r * (x.val / r) := Nat.mul_le_mul_left r h1
            omega
        refine ⟨⟨x.val / r, hq_lt⟩, Fin.ext ?_⟩
        change (x.val / r) * r + j.val = x.val
        have hxm := Nat.div_add_mod x.val r
        rw [hmod] at hxm
        linarith
      · rintro ⟨q, rfl⟩
        change (q.val * r + j.val) % r = j.val
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    rw [hEq, card_map, card_univ, Fintype.card_fin]
  -- Bijection between `cliquesOn (turanHypergraph n r hr)` and `Π j : Fin r, Option {x // x ∈ part j}`.
  have hcl_iff : ∀ S : Finset (Fin n),
      S ∈ cliquesOn (turanHypergraph n r hr) ↔ ∀ j : Fin r, (S ∩ part j).card ≤ 1 := by
    intro S
    rw [cliquesOn_eq_graph2_cliques]
    simp only [Graph2.cliques, mem_filter, mem_univ, true_and, Graph2.IsClique, hypergraph2ToGraph2,
      turanHypergraph, decide_eq_true_eq, mem_powersetCard]
    constructor
    · intro hS j
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have h := (hS a (mem_inter.1 ha).1 b (mem_inter.1 hb).1 hab).2
      rcases h.2 with ⟨x, hx, y, hy, hxy⟩
      have ham : a.val % r = j.val := (mem_filter.1 (mem_inter.1 ha).2).2
      have hbm : b.val % r = j.val := (mem_filter.1 (mem_inter.1 hb).2).2
      have hxm : x.val % r = j.val := by
        rcases mem_insert.1 hx with rfl | hx'
        · exact ham
        · rw [mem_singleton.1 hx', hbm]
      have hym : y.val % r = j.val := by
        rcases mem_insert.1 hy with rfl | hy'
        · exact ham
        · rw [mem_singleton.1 hy', hbm]
      exact hxy (hxm.trans hym.symm)
    · intro hS a ha b hb hab
      refine ⟨hab, ⟨⟨subset_univ _, card_pair hab⟩, a, mem_insert_self a _, b,
        mem_insert_of_mem (mem_singleton_self b), fun hmod => ?_⟩⟩
      let j : Fin r := ⟨a.val % r, Nat.mod_lt a.val (by omega)⟩
      have haP : a ∈ S ∩ part j := mem_inter.2 ⟨ha, mem_filter.2 ⟨mem_univ a, rfl⟩⟩
      have hbP : b ∈ S ∩ part j := mem_inter.2 ⟨hb, mem_filter.2 ⟨mem_univ b, hmod.symm⟩⟩
      exact hab (Finset.card_le_one_iff.1 (hS j) haP hbP)
  have hprod : ∏ j : Fin r, ((part j).card + 1) = turanCliqueCount n r := by
    have hr0 : r ≠ 0 := by omega
    simp only [turanCliqueCount, hr0, ↓reduceIte]
    let A : Finset (Fin r) := Finset.univ.filter fun j => j.val < n % r
    have hAcard : A.card = n % r := by
      have hlt : n % r ≤ r := le_of_lt (Nat.mod_lt n (by omega))
      let emb : Fin (n % r) ↪ Fin r := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hlt⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hEq : A = Finset.univ.map emb := by
        ext j; simp only [A, mem_filter, mem_univ, true_and, mem_map]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
      rw [hEq, card_map, card_univ, Fintype.card_fin]
    rw [← Finset.prod_sdiff (subset_univ A), mul_comm]
    have h1 : ∏ j ∈ A, ((part j).card + 1) = (n / r + 2) ^ (n % r) := by
      calc ∏ j ∈ A, ((part j).card + 1) = ∏ _j ∈ A, (n / r + 2) :=
            Finset.prod_congr rfl fun j hj => by simp [hpart_card j, (mem_filter.1 hj).2]
        _ = (n / r + 2) ^ A.card := by simp
        _ = (n / r + 2) ^ (n % r) := by rw [hAcard]
    have h2 : ∏ j ∈ Finset.univ \ A, ((part j).card + 1) = (n / r + 1) ^ (r - n % r) := by
      calc ∏ j ∈ Finset.univ \ A, ((part j).card + 1) = ∏ _j ∈ Finset.univ \ A, (n / r + 1) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hnot : ¬ j.val < n % r := fun h =>
              (mem_sdiff.1 hj).2 (mem_filter.2 ⟨mem_univ j, h⟩)
            simp [hpart_card j, hnot]
        _ = (n / r + 1) ^ (Finset.univ \ A).card := by simp
        _ = (n / r + 1) ^ (r - n % r) := by
            rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hAcard]
    rw [h1, h2]
  rw [← hprod]
  have hpi : ∏ j : Fin r, ((part j).card + 1) =
      Fintype.card (∀ j : Fin r, Option {x // x ∈ part j}) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_option, Fintype.card_coe]
  rw [hpi]
  let toF : (∀ j : Fin r, Option {x // x ∈ part j}) → Finset (Fin n) :=
    fun f => Finset.univ.biUnion fun j => match f j with | none => ∅ | some x => {x.1}
  have hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (part j₁) (part j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne (Fin.ext (((mem_filter.1 hx₁).2).symm.trans (mem_filter.1 hx₂).2))
  have htoF_mem : ∀ f, toF f ∈ cliquesOn (turanHypergraph n r hr) := by
    intro f
    rw [hcl_iff]
    intro j
    rw [Finset.card_le_one]
    intro a ha b hb
    rcases mem_biUnion.1 (mem_inter.1 ha).1 with ⟨ja, _, haJa⟩
    rcases mem_biUnion.1 (mem_inter.1 hb).1 with ⟨jb, _, hbJb⟩
    cases hfa : f ja with
    | none => simp [hfa] at haJa
    | some xa =>
      cases hfb : f jb with
      | none => simp [hfb] at hbJb
      | some xb =>
        simp only [hfa, mem_singleton] at haJa
        simp only [hfb, mem_singleton] at hbJb
        have hja : ja = j := by
          by_contra hne
          exact disjoint_left.1 (hdisj ja j hne) (haJa ▸ xa.2) (mem_inter.1 ha).2
        have hjb : jb = j := by
          by_contra hne
          exact disjoint_left.1 (hdisj jb j hne) (hbJb ▸ xb.2) (mem_inter.1 hb).2
        subst hja; subst hjb
        rw [hfa] at hfb; cases hfb
        exact haJa.trans hbJb.symm
  have htoF_inj : Function.Injective toF := by
    intro f g hfg
    funext j
    cases hf : f j with
    | none =>
      cases hg : g j with
      | none => rfl
      | some y =>
        have hy : y.1 ∈ toF g := mem_biUnion.2 ⟨j, mem_univ j, by simp [hg]⟩
        rw [← hfg] at hy
        rcases mem_biUnion.1 hy with ⟨k, _, hyk⟩
        cases hfk : f k with
        | none => simp [hfk] at hyk
        | some x =>
          simp only [hfk, mem_singleton] at hyk
          have hkj : k = j := by
            by_contra hne
            exact disjoint_left.1 (hdisj k j hne) (hyk ▸ x.2) y.2
          subst hkj; rw [hf] at hfk; cases hfk
    | some x =>
      have hx : x.1 ∈ toF f := mem_biUnion.2 ⟨j, mem_univ j, by simp [hf]⟩
      rw [hfg] at hx
      rcases mem_biUnion.1 hx with ⟨k, _, hxk⟩
      cases hgk : g k with
      | none => simp [hgk] at hxk
      | some y =>
        simp only [hgk, mem_singleton] at hxk
        have hkj : k = j := by
          by_contra hne
          exact disjoint_left.1 (hdisj k j hne) (hxk ▸ y.2) x.2
        subst hkj; rw [hgk]
        exact congrArg some (Subtype.ext hxk)
  have htoF_surj : ∀ S ∈ cliquesOn (turanHypergraph n r hr), ∃ f, toF f = S := by
    intro S hS
    have hScard := (hcl_iff S).1 hS
    let f : ∀ j : Fin r, Option {x // x ∈ part j} := fun j =>
      if h : (S ∩ part j).Nonempty then some ⟨h.choose, (mem_inter.1 h.choose_spec).2⟩ else none
    refine ⟨f, ?_⟩
    ext x
    constructor
    · intro hx
      rcases mem_biUnion.1 hx with ⟨j, _, hxj⟩
      dsimp only [f] at hxj
      split_ifs at hxj with hne
      · simp only [mem_singleton] at hxj
        exact hxj ▸ (mem_inter.1 hne.choose_spec).1
      · exact (notMem_empty x hxj).elim
    · intro hxS
      let j : Fin r := ⟨x.val % r, Nat.mod_lt x.val (by omega)⟩
      have hxP : x ∈ S ∩ part j := mem_inter.2 ⟨hxS, mem_filter.2 ⟨mem_univ x, rfl⟩⟩
      have hne : (S ∩ part j).Nonempty := ⟨x, hxP⟩
      have heq : hne.choose = x := Finset.card_le_one_iff.1 (hScard j) hne.choose_spec hxP
      exact mem_biUnion.2 ⟨j, mem_univ j, by simp [f, hne, heq]⟩
  calc (cliquesOn (turanHypergraph n r hr)).card
      = (Finset.univ.image toF).card := by
        congr 1; ext S; simp only [mem_image, mem_univ, true_and]
        exact ⟨htoF_surj S, fun ⟨f, hf⟩ => hf ▸ htoF_mem f⟩
    _ = Fintype.card (∀ j : Fin r, Option {x // x ∈ part j}) := by
        rw [card_image_of_injective _ htoF_inj, card_univ]

/-- **Theorem 7:** For every `1 ≤ r`, `u(n, r, 2) = k(T_{n, r}) ≤ (n / r + 1) ^ r`. Consequently,
every set system `F ⊆ 2^{[n]}` with `uDim F 2 ≤ r` (`1 ≤ r`) satisfies
`F.card ≤ k(T_{n, r})`, `r ^ r * F.card ≤ (n + r) ^ r`, and `(F.card : ℝ) ≤ (n / r + 1) ^ r`. -/
theorem fgt22_theorem7_u2_exact {n r : ℕ} (hr : 1 ≤ r) :
    uExtremal n r 2 = turanCliqueCount n r ∧
    (uExtremal n r 2 : ℝ) ≤ ((n : ℝ) / (r : ℝ) + 1) ^ r := by
  have heq : uExtremal n r 2 = turanCliqueCount n r := by
    rw [fgt22_lemma5_u_eq_k (by omega) (by omega)]
    apply le_antisymm
    · apply csSup_le
      · exact ⟨turanCliqueCount n r, turanHypergraph n r hr,
          turanHypergraph_cliqueFree n r hr, card_cliques_turanHypergraph n r hr⟩
      · rintro c ⟨H, hHfree, rfl⟩
        rw [cliquesOn_eq_graph2_cliques]
        have hGfree : (hypergraph2ToGraph2 H).CliqueFree r := by
          intro S hScl
          by_contra hgt
          have hle : r + 1 ≤ S.card := by omega
          obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
          apply hHfree T hTcard
          have hTmem : T ∈ cliquesOn H := by
            rw [cliquesOn_eq_graph2_cliques]
            exact mem_filter.2 ⟨mem_univ T, fun u hu v hv huv => hScl u (hTS hu) v (hTS hv) huv⟩
          exact (mem_filter.1 hTmem).2
        exact (fgt22_theorem6_zykov_clique_bound hr (hypergraph2ToGraph2 H) hGfree).1
    · rw [← card_cliques_turanHypergraph n r hr]
      exact card_cliques_le_kExtremal (turanHypergraph n r hr) (turanHypergraph_cliqueFree n r hr)
  exact ⟨heq, heq ▸ turanCliqueCount_le_real_pow hr⟩

/-- Direct corollary of Theorem 7 for any family `F` with `uDim F 2 ≤ r` (`1 ≤ r`). -/
theorem fgt22_theorem7_family_bound {n r : ℕ} (hr : 1 ≤ r) {F : SetFamily n}
    (hu : uDim F 2 ≤ r) :
    F.card ≤ turanCliqueCount n r ∧
    r ^ r * F.card ≤ (n + r) ^ r ∧
    (F.card : ℝ) ≤ ((n : ℝ) / (r : ℝ) + 1) ^ r := by
  have hnoU : ¬ HasPropU F (r + 1) 2 := by
    rintro ⟨I, hIcard, hI⟩
    have := hI.card_le_uDim
    omega
  have h1 : F.card ≤ turanCliqueCount n r := by
    calc F.card ≤ uExtremal n r 2 := card_le_uExtremal hnoU
      _ = turanCliqueCount n r := (fgt22_theorem7_u2_exact hr).1
  have h2 : r ^ r * F.card ≤ (n + r) ^ r :=
    (Nat.mul_le_mul_left (r ^ r) h1).trans (mul_turanCliqueCount_le_pow hr)
  have h3 : (F.card : ℝ) ≤ ((n : ℝ) / (r : ℝ) + 1) ^ r :=
    (Nat.cast_le.2 h1).trans (turanCliqueCount_le_real_pow hr)
  exact ⟨h1, h2, h3⟩

/-- Half-weight Hamming ball `{S ⊆ Fin (2 * m) | |S| ≤ m}` illustrating the `r > n / 2` barrier
of Sauer–Shelah vs `U_m` and `U_2`. -/
def halfHammingBall (m : ℕ) : SetFamily (2 * m) :=
  Finset.univ.filter fun S : Finset (Fin (2 * m)) => S.card ≤ m

/-- The half-weight Hamming ball on `2 * m` coordinates (`m ≥ 2`) has `2 * |B| ≥ 2 ^ (2 * m)`,
`VC(B) = m`, yet `U_m(B) = 2 * m` and `U_2(B) = 2 * m` (beating the Sauer–Shelah `n / 2` barrier). -/
theorem fgt22_sauer_shelah_half_ball_separation {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (2 * m) ≤ 2 * (halfHammingBall m).card ∧
    vcDim (halfHammingBall m) = m ∧
    uDim (halfHammingBall m) m = 2 * m ∧
    uDim (halfHammingBall m) 2 = 2 * m := by
  have hne : (halfHammingBall m).Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ ∅, by simp⟩⟩
  -- Every subset `J` of size `≤ m` is shattered by `halfHammingBall m`.
  have hsh_le : ∀ J : Finset (Fin (2 * m)), J.card ≤ m → Shattered (halfHammingBall m) J := by
    intro J hJm
    rw [shattered_iff_exists_inter]
    intro S hSJ
    refine ⟨S, mem_filter.2 ⟨mem_univ S, (card_le_card hSJ).trans hJm⟩, inter_eq_left.2 hSJ⟩
  -- No subset of size `> m` is shattered (its full set has size `> m`, absent from `B`).
  have hvc : vcDim (halfHammingBall m) = m := by
    apply le_antisymm
    · obtain ⟨I, hI, hIcard⟩ := exists_shattered_eq_vcDim hne
      rw [← hIcard]
      obtain ⟨A, hA, hAI⟩ := (shattered_iff_exists_inter.1 hI) I (Subset.refl I)
      have hIA : I ⊆ A := fun x hx => (mem_inter.1 (hAI.symm ▸ hx)).1
      exact (card_le_card hIA).trans (mem_filter.1 hA).2
    · obtain ⟨J, _, hJcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (2 * m))))
        (by simp; omega : m ≤ (Finset.univ : Finset (Fin (2 * m))).card)
      calc m = J.card := hJcard.symm
        _ ≤ vcDim (halfHammingBall m) := (hsh_le J (le_of_eq hJcard)).card_le_vcDim
  -- Complementation shows `2 * |B| ≥ 2 ^ (2 * m)`.
  have hcard : 2 ^ (2 * m) ≤ 2 * (halfHammingBall m).card := by
    let complB : SetFamily (2 * m) := (halfHammingBall m).image (Finset.univ \ ·)
    have hcov : (Finset.univ : SetFamily (2 * m)) ⊆ halfHammingBall m ∪ complB := by
      intro S _
      by_cases hS : S.card ≤ m
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ S, hS⟩)
      · refine mem_union_right _
          (mem_image.2 ⟨Finset.univ \ S, ?_, Finset.sdiff_sdiff_eq_self (subset_univ S)⟩)
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
        omega
    have h2m : 2 ^ (2 * m) = (Finset.univ : SetFamily (2 * m)).card := by
      rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    rw [h2m]
    calc (Finset.univ : SetFamily (2 * m)).card
        ≤ (halfHammingBall m ∪ complB).card := card_le_card hcov
      _ ≤ (halfHammingBall m).card + complB.card := card_union_le _ _
      _ ≤ (halfHammingBall m).card + (halfHammingBall m).card :=
          Nat.add_le_add_left card_image_le _
      _ = 2 * (halfHammingBall m).card := by ring
  have hum : uDim (halfHammingBall m) m = 2 * m := by
    apply le_antisymm (maxCardSatisfying_le _)
    have huniv : IsDUniversal (halfHammingBall m) m Finset.univ :=
      ⟨hne, fun J _ hJm => hsh_le J hJm⟩
    have hle : (Finset.univ : Finset (Fin (2 * m))).card ≤ uDim (halfHammingBall m) m :=
      huniv.card_le_uDim
    rw [card_univ, Fintype.card_fin] at hle
    exact hle
  have hu2 : uDim (halfHammingBall m) 2 = 2 * m := by
    apply le_antisymm (maxCardSatisfying_le _)
    have huniv : IsDUniversal (halfHammingBall m) 2 Finset.univ :=
      ⟨hne, fun J _ hJ2 => hsh_le J (hJ2.trans hm)⟩
    have hle : (Finset.univ : Finset (Fin (2 * m))).card ≤ uDim (halfHammingBall m) 2 :=
      huniv.card_le_uDim
    rw [card_univ, Fintype.card_fin] at hle
    exact hle
  exact ⟨hcard, hvc, hum, hu2⟩

/-! ## Section 4: Repaired `Lemma 11`, `Lemma 9`, `Lemma 12`, `Theorem 8`, and `Theorem 13` -/

/-- **Repaired Lemma 11 (Chebyshev Prefix Inequality):** For any **non-increasing** sequence
`a : Fin n → ℚ` (`i ≤ j → a j ≤ a i`) and non-negative weights `b : Fin n → ℚ`, every prefix
`m : ℕ` satisfies
`(∑ i, b i) * (∑ i < m, a i * b i) ≥ (∑ i < m, b i) * (∑ i, a i * b i)`.
(Repairs the published "non-decreasing" wording typo via the exact Chebyshev double sum.) -/
theorem fgt22_lemma11_chebyshev_prefix {n : ℕ} (a b : Fin n → ℚ)
    (ha : ∀ i j : Fin n, i ≤ j → a j ≤ a i) (hb : ∀ i : Fin n, 0 ≤ b i) (m : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), b i) * (∑ i : Fin n, a i * b i) ≤
    (∑ i : Fin n, b i) * (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), a i * b i) := by
  let P : Finset (Fin n) := Finset.univ.filter fun i => i.val < m
  let Q : Finset (Fin n) := Finset.univ \ P
  have hPsub : P ⊆ Finset.univ := subset_univ P
  have hB : ∑ i : Fin n, b i = (∑ i ∈ P, b i) + (∑ j ∈ Q, b j) := by
    rw [← Finset.sum_sdiff hPsub, add_comm]
  have hAB : ∑ i : Fin n, a i * b i = (∑ i ∈ P, a i * b i) + (∑ j ∈ Q, a j * b j) := by
    rw [← Finset.sum_sdiff hPsub, add_comm]
  change (∑ i ∈ P, b i) * (∑ i : Fin n, a i * b i) ≤
    (∑ i : Fin n, b i) * (∑ i ∈ P, a i * b i)
  rw [hB, hAB]
  have hdiff : (∑ j ∈ Q, b j) * (∑ i ∈ P, a i * b i) - (∑ i ∈ P, b i) * (∑ j ∈ Q, a j * b j) =
      ∑ i ∈ P, ∑ j ∈ Q, (a i - a j) * (b i * b j) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Q)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnn : 0 ≤ ∑ i ∈ P, ∑ j ∈ Q, (a i - a j) * (b i * b j) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hi_lt : i.val < m := (mem_filter.1 hi).2
    have hj_ge : m ≤ j.val := by
      have hnot : ¬ j.val < m := fun h => (mem_sdiff.1 hj).2 (mem_filter.2 ⟨mem_univ j, h⟩)
      omega
    have hij : i ≤ j := Fin.le_iff_val_le_val.2 (by omega)
    have ha_diff : 0 ≤ a i - a j := sub_nonneg.2 (ha i j hij)
    exact mul_nonneg ha_diff (mul_nonneg (hb i) (hb j))
  linarith

/-- Equality characterization for repaired Lemma 11 when weights are strictly positive:
if equality holds for every prefix `m`, then `a` is constant. -/
theorem fgt22_lemma11_eq_implies_const {n : ℕ} (a b : Fin n → ℚ)
    (ha : ∀ i j : Fin n, i ≤ j → a j ≤ a i) (hb : ∀ i : Fin n, 0 < b i)
    (heq : ∀ m : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), b i) * (∑ i : Fin n, a i * b i) =
      (∑ i : Fin n, b i) * (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), a i * b i)) :
    ∀ i j : Fin n, a i = a j := by
  suffices ∀ i j : Fin n, i.val < j.val → a i = a j by
    intro i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact this i j h
    · exact congrArg a (Fin.ext h)
    · exact (this j i h).symm
  intro i j hij
  let P : Finset (Fin n) := Finset.univ.filter fun k => k.val < j.val
  let Q : Finset (Fin n) := Finset.univ \ P
  have hB : ∑ k : Fin n, b k = (∑ k ∈ P, b k) + (∑ l ∈ Q, b l) := by
    rw [← Finset.sum_sdiff (subset_univ P), add_comm]
  have hAB : ∑ k : Fin n, a k * b k = (∑ k ∈ P, a k * b k) + (∑ l ∈ Q, a l * b l) := by
    rw [← Finset.sum_sdiff (subset_univ P), add_comm]
  have hEqJ := heq j.val
  change (∑ k ∈ P, b k) * (∑ k : Fin n, a k * b k) =
    (∑ k : Fin n, b k) * (∑ k ∈ P, a k * b k) at hEqJ
  rw [hB, hAB] at hEqJ
  have hsum0 : ∑ k ∈ P, ∑ l ∈ Q, (a k - a l) * (b k * b l) = 0 := by
    have hdiff : (∑ l ∈ Q, b l) * (∑ k ∈ P, a k * b k) - (∑ k ∈ P, b k) * (∑ l ∈ Q, a l * b l) =
        ∑ k ∈ P, ∑ l ∈ Q, (a k - a l) * (b k * b l) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Q),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    linarith
  have hterm_nn : ∀ k ∈ P, ∀ l ∈ Q, 0 ≤ (a k - a l) * (b k * b l) := by
    intro k hk l hl
    have hk_lt : k.val < j.val := (mem_filter.1 hk).2
    have hl_ge : j.val ≤ l.val := by
      have hnot : ¬ l.val < j.val := fun h => (mem_sdiff.1 hl).2 (mem_filter.2 ⟨mem_univ l, h⟩)
      omega
    exact mul_nonneg (sub_nonneg.2 (ha k l (Fin.le_iff_val_le_val.2 (by omega))))
      (mul_nonneg (le_of_lt (hb k)) (le_of_lt (hb l)))
  have hiP : i ∈ P := mem_filter.2 ⟨mem_univ i, hij⟩
  have hjQ : j ∈ Q := mem_sdiff.2 ⟨mem_univ j, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
  have hrow0 : ∑ l ∈ Q, (a i - a l) * (b i * b l) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k hk =>
      Finset.sum_nonneg fun l hl => hterm_nn k hk l hl).1 hsum0 i hiP
  have hij0 : (a i - a j) * (b i * b j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun l hl => hterm_nn i hiP l hl).1 hrow0 j hjQ
  have hbij_pos : 0 < b i * b j := mul_pos (hb i) (hb j)
  rcases mul_eq_zero.1 hij0 with hsub | hmul
  · linarith
  · linarith

/-- Explicit `[FGT22-E2]` negative control: a non-decreasing sequence `[1, 2, 4, 5]` with unit
weights strictly violates the Lemma 11 prefix inequality at `m = 2`. -/
theorem fgt22_e2_nondecreasing_counterexample :
    let a : Fin 4 → ℚ := ![1, 2, 4, 5]
    let b : Fin 4 → ℚ := fun _ => 1
    (∑ i : Fin 4, b i) * (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < 2), a i * b i) <
    (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < 2), b i) * (∑ i : Fin 4, a i * b i) := by
  simp only [Finset.sum_filter, Fin.sum_univ_four]
  norm_num

/-- Double-counting incidence identity for `Claim 10` on `X : Finset (Fin n)` of size `d`:
`(d - i) * ∑_{F ∈ [X]^i} μ(F) ≥ (i + 1) * ∑_{F' ∈ [X]^{i+1}} μ(F')` for any downward-monotone
weight `μ`, with equality iff `μ(F) = μ(F')` for all `F ⊆ F' ⊆ X` of sizes `i, i + 1`. -/
theorem fgt22_claim10_level_avg_antitone {n d i : ℕ} {X : Finset (Fin n)} (hXd : X.card = d)
    (_hi : i + 1 ≤ d) (μ : Finset (Fin n) → ℚ)
    (hmono : ∀ F F', F ⊆ F' → F' ⊆ X → μ F' ≤ μ F) :
    ((i + 1 : ℕ) : ℚ) * (∑ F' ∈ X.powersetCard (i + 1), μ F') ≤
    ((d - i : ℕ) : ℚ) * (∑ F ∈ X.powersetCard i, μ F) ∧
    (((i + 1 : ℕ) : ℚ) * (∑ F' ∈ X.powersetCard (i + 1), μ F') =
      ((d - i : ℕ) : ℚ) * (∑ F ∈ X.powersetCard i, μ F) →
      ∀ F ∈ X.powersetCard i, ∀ F' ∈ X.powersetCard (i + 1), F ⊆ F' → μ F = μ F') := by
  -- Express both sides as sums over pairs `(F, x)` with `F ∈ [X]^i` and `x ∈ X \ F`.
  have hLHS : ((d - i : ℕ) : ℚ) * (∑ F ∈ X.powersetCard i, μ F) =
      ∑ F ∈ X.powersetCard i, ∑ _x ∈ X \ F, μ F := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hF => ?_
    rcases mem_powersetCard.1 hF with ⟨hFX, hFi⟩
    rw [Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset hFX, hXd, hFi]
  have hRHS : ((i + 1 : ℕ) : ℚ) * (∑ F' ∈ X.powersetCard (i + 1), μ F') =
      ∑ F ∈ X.powersetCard i, ∑ x ∈ X \ F, μ (insert x F) := by
    -- Biject `(F ∈ [X]^i, x ∈ X \ F)` with `(F' ∈ [X]^{i+1}, x ∈ F')` via `(F, x) ↦ (insert x F, x)`.
    let S₁ := (X.powersetCard i).sigma fun F => X \ F
    let S₂ := (X.powersetCard (i + 1)).sigma fun F' => F'
    have hbij : ∑ p ∈ S₁, μ (insert p.2 p.1) = ∑ p ∈ S₂, μ p.1 := by
      apply Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩)
      · intro p hp
        rcases mem_sigma.1 hp with ⟨hF, hx⟩
        rcases mem_powersetCard.1 hF with ⟨hFX, hFi⟩
        rcases mem_sdiff.1 hx with ⟨hxX, hxF⟩
        refine mem_sigma.2 ⟨mem_powersetCard.2 ⟨insert_subset hxX hFX, ?_⟩, mem_insert_self p.2 p.1⟩
        rw [card_insert_of_notMem hxF, hFi]
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hx : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd hEq
        have hF : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := by simpa using congrArg Sigma.fst hEq
        have hx1 : p₁.2 ∉ p₁.1 := (mem_sdiff.1 (mem_sigma.1 hp₁).2).2
        have hx2 : p₂.2 ∉ p₂.1 := (mem_sdiff.1 (mem_sigma.1 hp₂).2).2
        have hF' : p₁.1 = p₂.1 := by
          calc p₁.1 = (insert p₁.2 p₁.1).erase p₁.2 := (erase_insert hx1).symm
            _ = (insert p₂.2 p₂.1).erase p₂.2 := by rw [hF, hx]
            _ = p₂.1 := erase_insert hx2
        exact Sigma.ext hF' (heq_of_eq hx)
      · intro q hq
        rcases mem_sigma.1 hq with ⟨hF', hxq⟩
        rcases mem_powersetCard.1 hF' with ⟨hF'X, hF'card⟩
        refine ⟨⟨q.1.erase q.2, q.2⟩, mem_sigma.2 ⟨mem_powersetCard.2 ⟨(erase_subset _ _).trans hF'X,
          ?_⟩, mem_sdiff.2 ⟨hF'X hxq, notMem_erase _ _⟩⟩, Sigma.ext (insert_erase hxq) HEq.rfl⟩
        rw [card_erase_of_mem hxq, hF'card]; simp
      · intro _ _; rfl
    have hS₁ : ∑ p ∈ S₁, μ (insert p.2 p.1) =
        ∑ F ∈ X.powersetCard i, ∑ x ∈ X \ F, μ (insert x F) := Finset.sum_sigma _ _ _
    have hS₂ : ∑ p ∈ S₂, μ p.1 = ((i + 1 : ℕ) : ℚ) * (∑ F' ∈ X.powersetCard (i + 1), μ F') := by
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun F' hF' => ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, (mem_powersetCard.1 hF').2]
    rw [← hS₂, ← hbij, hS₁]
  have hterm_le : ∀ F ∈ X.powersetCard i, ∀ x ∈ X \ F, μ (insert x F) ≤ μ F := by
    intro F hF x hx
    exact hmono F (insert x F) (subset_insert x F)
      (insert_subset (mem_sdiff.1 hx).1 (mem_powersetCard.1 hF).1)
  refine ⟨?_, ?_⟩
  · rw [hLHS, hRHS]
    exact Finset.sum_le_sum fun F hF => Finset.sum_le_sum fun x hx => hterm_le F hF x hx
  · intro hEq F hF F' hF' hFF'
    rw [hLHS, hRHS] at hEq
    have hdiff0 : ∑ G ∈ X.powersetCard i, ∑ x ∈ X \ G, (μ G - μ (insert x G)) = 0 := by
      have : (∑ G ∈ X.powersetCard i, ∑ x ∈ X \ G, μ G) -
          (∑ G ∈ X.powersetCard i, ∑ x ∈ X \ G, μ (insert x G)) =
          ∑ G ∈ X.powersetCard i, ∑ x ∈ X \ G, (μ G - μ (insert x G)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun G _ => (Finset.sum_sub_distrib _ _).symm
      linarith
    have hrow0 : ∑ x ∈ X \ F, (μ F - μ (insert x F)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun G hG => Finset.sum_nonneg fun x hx =>
        sub_nonneg.2 (hterm_le G hG x hx)).1 hdiff0 F hF
    have hcard_sdiff : (F' \ F).card = 1 := by
      rw [card_sdiff_of_subset hFF', (mem_powersetCard.1 hF').2, (mem_powersetCard.1 hF).2]; omega
    obtain ⟨x, hxEq⟩ := card_eq_one.1 hcard_sdiff
    have hxF'F : x ∈ F' \ F := hxEq.symm ▸ mem_singleton_self x
    rcases mem_sdiff.1 hxF'F with ⟨hxF', hxNotF⟩
    have hxXF : x ∈ X \ F := mem_sdiff.2 ⟨(mem_powersetCard.1 hF').1 hxF', hxNotF⟩
    have hins : insert x F = F' := by
      have := union_sdiff_of_subset hFF'
      rw [hxEq, union_comm, singleton_union] at this
      exact this
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
      sub_nonneg.2 (hterm_le F hF y hy)).1 hrow0 x hxXF
    rw [hins] at h0
    linarith

/-- Binomial identity: for `1 ≤ d` and `i < d`, `(d - i) * d.choose i = d * (d - 1).choose i`. -/
private theorem sub_mul_choose_eq {d i : ℕ} (hd : 1 ≤ d) (hi : i < d) :
    (d - i) * d.choose i = d * (d - 1).choose i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h1 : (k + 1).choose i * (k + 1 - i) = k.choose i * (k + 1) := by
    have hsym' := Nat.choose_symm (by omega : i ≤ k)
    have hk : k + 1 - i = (k - i) + 1 := by omega
    rw [hk]
    have h2 := Nat.add_one_mul_choose_eq k (k - i)
    have hsym2 : (k + 1).choose (k - i + 1) = (k + 1).choose i := by
      rw [← Nat.choose_symm (by omega : k - i + 1 ≤ k + 1)]
      congr 1; omega
    rw [hsym', hsym2] at h2
    linarith
  simpa [mul_comm] using h1

/-- **Lemma 9 (Downward-Monotone Subset Expectation, unnormalized over `ℚ`):**
For `X : Finset (Fin n)` with `|X| = d ≥ 1` and a non-negative downward-monotone weight
`μ : Finset (Fin n) → ℚ` with `μ X = 0`,
`(2 ^ d - 1) * ∑_{F ⊆ X} (d - |F|) μ(F) ≥ d * 2 ^ (d - 1) * ∑_{F ⊆ X} μ(F)`,
with equality iff `μ(F) = μ(∅)` for every proper subset `F ⊂ X`. -/
theorem fgt22_lemma9_downward_monotone_expectation {n d : ℕ} (hd : 1 ≤ d) {X : Finset (Fin n)}
    (hXd : X.card = d) (μ : Finset (Fin n) → ℚ)
    (hX0 : μ X = 0)
    (hnn : ∀ F ⊆ X, 0 ≤ μ F)
    (hmono : ∀ F F', F ⊆ F' → F' ⊆ X → μ F' ≤ μ F) :
    ((d * 2 ^ (d - 1) : ℕ) : ℚ) * (∑ F ∈ X.powerset, μ F) ≤
      ((2 ^ d - 1 : ℕ) : ℚ) * (∑ F ∈ X.powerset, ((d - F.card : ℕ) : ℚ) * μ F) ∧
    (((d * 2 ^ (d - 1) : ℕ) : ℚ) * (∑ F ∈ X.powerset, μ F) =
      ((2 ^ d - 1 : ℕ) : ℚ) * (∑ F ∈ X.powerset, ((d - F.card : ℕ) : ℚ) * μ F) →
      ∀ F ⊆ X, F ≠ X → μ F = μ ∅) := by
  let b : Fin d → ℚ := fun i => (d.choose i.val : ℚ)
  let ν : Fin d → ℚ := fun i => (∑ F ∈ X.powersetCard i.val, μ F) / b i
  have hb_pos : ∀ i : Fin d, 0 < b i := fun i =>
    Nat.cast_pos.2 (Nat.choose_pos (le_of_lt i.isLt))
  have hb_sum : ∑ i : Fin d, b i = ((2 ^ d - 1 : ℕ) : ℚ) := by
    have hnat : ∑ i : Fin d, d.choose i.val = 2 ^ d - 1 := by
      have hfull := Nat.sum_range_choose d
      rw [Finset.sum_range_succ, Nat.choose_self] at hfull
      have hfin : ∑ i : Fin d, d.choose i.val = ∑ i ∈ Finset.range d, d.choose i :=
        Fin.sum_univ_eq_sum_range (fun i => d.choose i) d
      rw [hfin]; omega
    dsimp only [b]
    exact_mod_cast hnat
  -- Express `∑_{F ⊆ X} μ F` and `∑_{F ⊆ X} (d - |F|) μ F` via `ν` and `b`.
  have hpow_part : ∀ f : Finset (Fin n) → ℚ, f X = 0 →
      ∑ F ∈ X.powerset, f F = ∑ i : Fin d, ∑ F ∈ X.powersetCard i.val, f F := by
    intro f hfX
    have hunion : X.powerset = (Finset.range (d + 1)).biUnion (fun i => X.powersetCard i) := by
      ext F
      simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · intro hFX
        exact ⟨F.card, Nat.lt_succ_of_le ((card_le_card hFX).trans (le_of_eq hXd)), hFX, rfl⟩
      · rintro ⟨_, _, hFX, _⟩; exact hFX
    have hpw : (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint (fun i => X.powersetCard i) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro F hFi hFj
      exact hij ((mem_powersetCard.1 hFi).2.symm.trans (mem_powersetCard.1 hFj).2)
    rw [hunion, Finset.sum_biUnion hpw, Finset.sum_range_succ]
    have hd_single : X.powersetCard d = {X} := by
      ext F
      simp only [mem_powersetCard, mem_singleton]
      exact ⟨fun ⟨hFX, hFd⟩ => eq_of_subset_of_card_le hFX (by rw [hXd, hFd]),
        by rintro rfl; exact ⟨Subset.refl F, hXd⟩⟩
    rw [hd_single, Finset.sum_singleton, hfX, add_zero, ← Fin.sum_univ_eq_sum_range]
  have hW : ∑ F ∈ X.powerset, μ F = ∑ i : Fin d, ν i * b i := by
    rw [hpow_part μ hX0]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [ν]
    rw [div_mul_cancel₀ _ (hb_pos i).ne']
  have hExp : ∑ F ∈ X.powerset, ((d - F.card : ℕ) : ℚ) * μ F =
      ∑ j : Fin d, ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), ν i * b i := by
    have hf0 : ((d - X.card : ℕ) : ℚ) * μ X = 0 := by rw [hX0, mul_zero]
    rw [hpow_part (fun F => ((d - F.card : ℕ) : ℚ) * μ F) hf0]
    have h1 : ∀ i : Fin d, ∑ F ∈ X.powersetCard i.val, ((d - F.card : ℕ) : ℚ) * μ F =
        ((d - i.val : ℕ) : ℚ) * (ν i * b i) := by
      intro i
      rw [div_mul_cancel₀ _ (hb_pos i).ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun F hF => by rw [(mem_powersetCard.1 hF).2]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    -- Swap double sum `∑ j, ∑_{i ≤ j} = ∑ i, (d - i) * ...`.
    have hswap : ∑ j : Fin d,
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), ν i * b i =
        ∑ i : Fin d, ((Finset.univ.filter (fun j : Fin d => i.val < j.val + 1)).card : ℚ) *
          (ν i * b i) := by
      calc ∑ j : Fin d, ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), ν i * b i
          = ∑ j : Fin d, ∑ i : Fin d, if i.val < j.val + 1 then ν i * b i else 0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ i : Fin d, ∑ j : Fin d, if i.val < j.val + 1 then ν i * b i else 0 :=
            Finset.sum_comm
        _ = ∑ i : Fin d, ∑ _j ∈ Finset.univ.filter (fun j : Fin d => i.val < j.val + 1),
              ν i * b i := by
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
        _ = ∑ i : Fin d, ((Finset.univ.filter (fun j : Fin d => i.val < j.val + 1)).card : ℚ) *
              (ν i * b i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hcard : (Finset.univ.filter (fun j : Fin d => i.val < j.val + 1)).card = d - i.val := by
      let emb : Fin (d - i.val) ↪ Fin d :=
        ⟨fun k => ⟨i.val + k.val, by omega⟩, fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hEq : Finset.univ.filter (fun j : Fin d => i.val < j.val + 1) = Finset.univ.map emb := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro hj; exact ⟨⟨j.val - i.val, by omega⟩, Fin.ext (by
            change i.val + (j.val - i.val) = j.val; omega)⟩
        · rintro ⟨k, rfl⟩; change i.val < i.val + k.val + 1; omega
      rw [hEq, card_map, card_univ, Fintype.card_fin]
    rw [hcard]
  -- Check `ν` is non-increasing using Claim 10.
  have hν_step : ∀ i : ℕ, (hi : i + 1 < d) → ν ⟨i + 1, hi⟩ ≤ ν ⟨i, by omega⟩ := by
    intro i hi
    have h10 := (fgt22_claim10_level_avg_antitone hXd (le_of_lt hi) μ hmono).1
    have hbi : 0 < b ⟨i, by omega⟩ := hb_pos ⟨i, by omega⟩
    have hbi1 : 0 < b ⟨i + 1, hi⟩ := hb_pos ⟨i + 1, hi⟩
    dsimp only [ν]
    rw [div_le_div_iff₀ hbi1 hbi]
    have hch : (d - i) * d.choose i = (i + 1) * d.choose (i + 1) := by
      have h := Nat.choose_succ_right_eq d i
      linarith
    have hchQ : ((d - i : ℕ) : ℚ) * b ⟨i, by omega⟩ = ((i + 1 : ℕ) : ℚ) * b ⟨i + 1, hi⟩ := by
      dsimp only [b]; exact_mod_cast hch
    have hpos1 : (0 : ℚ) < ((i + 1 : ℕ) : ℚ) := Nat.cast_pos.2 (Nat.succ_pos i)
    have hmul : ((i + 1 : ℕ) : ℚ) * ((∑ F' ∈ X.powersetCard (i + 1), μ F') * b ⟨i, by omega⟩) ≤
        ((i + 1 : ℕ) : ℚ) * ((∑ F ∈ X.powersetCard i, μ F) * b ⟨i + 1, hi⟩) := by
      calc ((i + 1 : ℕ) : ℚ) * ((∑ F' ∈ X.powersetCard (i + 1), μ F') * b ⟨i, by omega⟩)
          = (((i + 1 : ℕ) : ℚ) * ∑ F' ∈ X.powersetCard (i + 1), μ F') * b ⟨i, by omega⟩ := by ring
        _ ≤ (((d - i : ℕ) : ℚ) * ∑ F ∈ X.powersetCard i, μ F) * b ⟨i, by omega⟩ :=
            mul_le_mul_of_nonneg_right h10 (le_of_lt hbi)
        _ = (∑ F ∈ X.powersetCard i, μ F) * (((d - i : ℕ) : ℚ) * b ⟨i, by omega⟩) := by ring
        _ = (∑ F ∈ X.powersetCard i, μ F) * (((i + 1 : ℕ) : ℚ) * b ⟨i + 1, hi⟩) := by rw [hchQ]
        _ = ((i + 1 : ℕ) : ℚ) * ((∑ F ∈ X.powersetCard i, μ F) * b ⟨i + 1, hi⟩) := by ring
    exact le_of_mul_le_mul_left hmul hpos1
  have hν_anti : ∀ i j : Fin d, i ≤ j → ν j ≤ ν i := by
    intro i j hij
    have hval : i.val ≤ j.val := hij
    suffices ∀ k : ℕ, (hk : i.val + k < d) → ν ⟨i.val + k, hk⟩ ≤ ν i by
      have h := this (j.val - i.val) (by omega)
      have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      rwa [heq] at h
    intro k
    induction k with
    | zero => intro hk; exact le_of_eq (congrArg ν (Fin.ext (by simp)))
    | succ k ih =>
      intro hk
      exact (hν_step (i.val + k) (by omega)).trans (ih (by omega))
  -- Sum of prefix binomial weights equals `d * 2 ^ (d - 1)`.
  have hbinom_double : ∑ j : Fin d,
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), b i =
      ((d * 2 ^ (d - 1) : ℕ) : ℚ) := by
    have hswap : ∑ j : Fin d, ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), b i =
        ∑ i : Fin d, ((d - i.val : ℕ) : ℚ) * b i := by
      calc ∑ j : Fin d, ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), b i
          = ∑ j : Fin d, ∑ i : Fin d, if i.val < j.val + 1 then b i else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
        _ = ∑ i : Fin d, ∑ j : Fin d, if i.val < j.val + 1 then b i else 0 := Finset.sum_comm
        _ = ∑ i : Fin d, ∑ _j ∈ Finset.univ.filter (fun j : Fin d => i.val < j.val + 1), b i :=
            Finset.sum_congr rfl fun i _ => (Finset.sum_filter _ _).symm
        _ = ∑ i : Fin d, ((d - i.val : ℕ) : ℚ) * b i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hcard : (Finset.univ.filter (fun j : Fin d => i.val < j.val + 1)).card =
                d - i.val := by
              let emb : Fin (d - i.val) ↪ Fin d :=
                ⟨fun k => ⟨i.val + k.val, by omega⟩, fun a b h => Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this; omega)⟩
              have hEq : Finset.univ.filter (fun j : Fin d => i.val < j.val + 1) =
                  Finset.univ.map emb := by
                ext j; simp only [mem_filter, mem_univ, true_and, mem_map]
                constructor
                · intro hj; exact ⟨⟨j.val - i.val, by omega⟩, Fin.ext (by
                    change i.val + (j.val - i.val) = j.val; omega)⟩
                · rintro ⟨k, rfl⟩; change i.val < i.val + k.val + 1; omega
              rw [hEq, card_map, card_univ, Fintype.card_fin]
            rw [hcard]
    rw [hswap]
    have hnat : ∑ i : Fin d, (d - i.val) * d.choose i.val = d * 2 ^ (d - 1) := by
      calc ∑ i : Fin d, (d - i.val) * d.choose i.val
          = ∑ i : Fin d, d * (d - 1).choose i.val :=
            Finset.sum_congr rfl fun i _ => sub_mul_choose_eq hd i.isLt
        _ = d * ∑ i : Fin d, (d - 1).choose i.val := (Finset.mul_sum _ _ _).symm
        _ = d * ∑ i ∈ Finset.range ((d - 1) + 1), (d - 1).choose i := by
            rw [Nat.sub_add_cancel hd, Fin.sum_univ_eq_sum_range]
        _ = d * 2 ^ (d - 1) := by rw [Nat.sum_range_choose]
    dsimp only [b]
    exact_mod_cast hnat
  -- Apply Lemma 11 to each `j : Fin d`.
  have h11_each : ∀ j : Fin d,
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), b i) *
        (∑ i : Fin d, ν i * b i) ≤
      (∑ i : Fin d, b i) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), ν i * b i) :=
    fun j => fgt22_lemma11_chebyshev_prefix ν b hν_anti (fun i => le_of_lt (hb_pos i)) (j.val + 1)
  refine ⟨?_, ?_⟩
  · rw [hW, hExp, ← hb_sum, ← hbinom_double, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h11_each j
  · intro hEq
    rw [hW, hExp, ← hb_sum, ← hbinom_double, Finset.sum_mul, Finset.mul_sum] at hEq
    have hdiff0 : ∑ j : Fin d,
        ((∑ i : Fin d, b i) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), ν i * b i) -
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), b i) *
          (∑ i : Fin d, ν i * b i)) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hall_eq : ∀ j : Fin d,
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), b i) *
          (∑ i : Fin d, ν i * b i) =
        (∑ i : Fin d, b i) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val + 1), ν i * b i) := by
      intro j
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (h11_each k)).1
        hdiff0 j (mem_univ j)
      linarith
    have hall_m : ∀ m : ℕ,
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m), b i) *
          (∑ i : Fin d, ν i * b i) =
        (∑ i : Fin d, b i) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m), ν i * b i) := by
      intro m
      rcases m with _ | m
      · simp
      · by_cases hm : m < d
        · exact hall_eq ⟨m, hm⟩
        · have hfilt : Finset.univ.filter (fun i : Fin d => i.val < m + 1) = Finset.univ := by
            ext i; simp; omega
          rw [hfilt, mul_comm]
    have hν_const : ∀ i j : Fin d, ν i = ν j :=
      fgt22_lemma11_eq_implies_const ν b hν_anti hb_pos hall_m
    -- From constant `ν`, deduce `μ F = μ F'` along every single-element step below `X`.
    have hstep_eq : ∀ (k : ℕ) (hk : k + 1 < d), ∀ F ∈ X.powersetCard k,
        ∀ F' ∈ X.powersetCard (k + 1), F ⊆ F' → μ F = μ F' := by
      intro k hk
      apply (fgt22_claim10_level_avg_antitone hXd (le_of_lt hk) μ hmono).2
      have hνeq := hν_const ⟨k, by omega⟩ ⟨k + 1, hk⟩
      have hbi : 0 < b ⟨k, by omega⟩ := hb_pos ⟨k, by omega⟩
      have hbi1 : 0 < b ⟨k + 1, hk⟩ := hb_pos ⟨k + 1, hk⟩
      dsimp only [ν] at hνeq
      rw [div_eq_div_iff hbi.ne' hbi1.ne'] at hνeq
      have hch : (d - k) * d.choose k = (k + 1) * d.choose (k + 1) := by
        have := Nat.choose_succ_right_eq d k; linarith
      have hchQ : ((d - k : ℕ) : ℚ) * b ⟨k, by omega⟩ = ((k + 1 : ℕ) : ℚ) * b ⟨k + 1, hk⟩ := by
        dsimp only [b]; exact_mod_cast hch
      have hpos : b ⟨k, by omega⟩ ≠ 0 := hbi.ne'
      have h1 : b ⟨k, by omega⟩ * (((k + 1 : ℕ) : ℚ) * ∑ F' ∈ X.powersetCard (k + 1), μ F') =
          b ⟨k, by omega⟩ * (((d - k : ℕ) : ℚ) * ∑ F ∈ X.powersetCard k, μ F) := by
        calc b ⟨k, by omega⟩ * (((k + 1 : ℕ) : ℚ) * ∑ F' ∈ X.powersetCard (k + 1), μ F')
            = ((k + 1 : ℕ) : ℚ) * (b ⟨k, by omega⟩ * ∑ F' ∈ X.powersetCard (k + 1), μ F') := by ring
          _ = ((k + 1 : ℕ) : ℚ) * ((∑ F ∈ X.powersetCard k, μ F) * b ⟨k + 1, hk⟩) := by
              rw [mul_comm (b _), ← hνeq]
          _ = (((k + 1 : ℕ) : ℚ) * b ⟨k + 1, hk⟩) * ∑ F ∈ X.powersetCard k, μ F := by ring
          _ = (((d - k : ℕ) : ℚ) * b ⟨k, by omega⟩) * ∑ F ∈ X.powersetCard k, μ F := by rw [← hchQ]
          _ = b ⟨k, by omega⟩ * (((d - k : ℕ) : ℚ) * ∑ F ∈ X.powersetCard k, μ F) := by ring
      exact mul_left_cancel₀ hpos h1
    -- Induct on `F.card` to show `μ F = μ ∅` for every proper subset `F ⊂ X`.
    suffices ∀ m : ℕ, m < d → ∀ F ⊆ X, F.card = m → μ F = μ ∅ by
      intro F hFX hFne
      have hlt : F.card < d := by
        have hle : F.card ≤ d := (card_le_card hFX).trans (le_of_eq hXd)
        rcases lt_or_eq_of_le hle with hlt | hEq
        · exact hlt
        · exact absurd (eq_of_subset_of_card_le hFX (by rw [hXd, hEq])) hFne
      exact this F.card hlt F hFX rfl
    intro m
    induction m with
    | zero =>
      intro _ F _ hF0
      rw [card_eq_zero.1 hF0]
    | succ m ih =>
      intro hmd F hFX hFm
      obtain ⟨x, hxF⟩ := card_pos.1 (by omega : 0 < F.card)
      have hF' : F.erase x ∈ X.powersetCard m :=
        mem_powersetCard.2 ⟨(erase_subset x F).trans hFX, by rw [card_erase_of_mem hxF, hFm]; simp⟩
      have hFm' : F ∈ X.powersetCard (m + 1) := mem_powersetCard.2 ⟨hFX, hFm⟩
      have heq1 : μ (F.erase x) = μ F := hstep_eq m hmd (F.erase x) hF' F hFm' (erase_subset x F)
      rw [← heq1]
      exact ih (by omega) (F.erase x) ((erase_subset x F).trans hFX)
        (by rw [card_erase_of_mem hxF, hFm]; simp)

/-- Deleting a vertex `u` from `H : UniformHypergraphOn V d`: vertex set `V.erase u`, edges
those of `H` not containing `u`. -/
def deleteVertex {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (u : Fin n) : UniformHypergraphOn (V.erase u) d where
  edges := H.edges.filter (u ∉ ·)
  uniform e he := by
    rcases mem_filter.1 he with ⟨heH, huNot⟩
    exact ⟨subset_erase.2 ⟨(H.uniform e heH).1, huNot⟩, (H.uniform e heH).2⟩

/-- Independent sets of `deleteVertex H u` are precisely the independent sets of `H` not
containing `u`. -/
theorem indepSetsOn_deleteVertex {n : ℕ} {V : Finset (Fin n)} {d : ℕ}
    (H : UniformHypergraphOn V d) (u : Fin n) :
    indepSetsOn (deleteVertex H u) = (indepSetsOn H).filter (u ∉ ·) := by
  ext I
  rw [indepSetsOn, indepSetsOn, mem_filter, mem_filter, mem_filter, mem_powerset, mem_powerset]
  dsimp only [IsIndepSetOn, deleteVertex]
  simp only [mem_filter, subset_erase]
  constructor
  · rintro ⟨⟨hIV, huI⟩, _, hind⟩
    refine ⟨⟨hIV, hIV, fun e heH heI => hind e ⟨heH, fun hu => huI (heI hu)⟩ heI⟩, huI⟩
  · rintro ⟨⟨hIV, _, hind⟩, huI⟩
    exact ⟨⟨hIV, huI⟩, ⟨hIV, huI⟩, fun e ⟨heH, _⟩ heI => hind e heH heI⟩

/-- **Lemma 12:** For any edge `e` of a `d`-uniform hypergraph `H` (`d ≥ 1`):
1. `d * 2 ^ (d - 1) * i(H) ≤ (2 ^ d - 1) * ∑_{u ∈ e} i(H \ u)`, hence there exists `u ∈ e` with
   `2 ^ (d - 1) * i(H) ≤ (2 ^ d - 1) * i(H \ u)`.
2. Equality in the sum bound implies no other edge `e' ∈ H.edges \ {e}` intersects `e`. -/
theorem fgt22_lemma12_edge_vertex_deletion {n d : ℕ} (hd : 1 ≤ d) {V : Finset (Fin n)}
    (H : UniformHypergraphOn V d) {e : Finset (Fin n)} (he : e ∈ H.edges) :
    (d * 2 ^ (d - 1) * (indepSetsOn H).card ≤
      (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card) ∧
    (∃ u ∈ e, 2 ^ (d - 1) * (indepSetsOn H).card ≤
      (2 ^ d - 1) * (indepSetsOn (deleteVertex H u)).card) ∧
    (d * 2 ^ (d - 1) * (indepSetsOn H).card =
      (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card →
      ∀ e' ∈ H.edges, e' ≠ e → Disjoint e e') := by
  have hed : e.card = d := (H.uniform e he).2
  let footprint : Finset (Fin n) → SetFamily n := fun F =>
    (indepSetsOn H).filter fun I => I ∩ e = F
  let μ : Finset (Fin n) → ℚ := fun F => ((footprint F).card : ℚ)
  have hμe0 : μ e = 0 := by
    have hempty : footprint e = ∅ := by
      rw [filter_eq_empty_iff]
      intro I hI heq
      have hIind := (mem_filter.1 hI).2
      have heI : e ⊆ I := fun x hx => (mem_inter.1 (heq.symm ▸ hx)).1
      exact hIind.2 e he heI
    simp [μ, hempty]
  have hμ_mono : ∀ F F', F ⊆ F' → F' ⊆ e → μ F' ≤ μ F := by
    intro F F' hFF' hF'e
    have hle : (footprint F').card ≤ (footprint F).card := by
      apply Finset.card_le_card_of_injOn (fun I => I \ (F' \ F))
      · intro I hI
        rcases mem_filter.1 hI with ⟨hIind, hIe⟩
        rcases mem_filter.1 hIind with ⟨hIV, _, hIno⟩
        have hsub : I \ (F' \ F) ⊆ I := sdiff_subset
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (hsub.trans (mem_powerset.1 hIV)),
          hsub.trans (mem_powerset.1 hIV), fun e' he' hsub' => hIno e' he' (hsub'.trans hsub)⟩, ?_⟩
        ext x
        simp only [mem_inter, mem_sdiff]
        constructor
        · rintro ⟨⟨hxI, hxnot⟩, hxe⟩
          have hxF' : x ∈ F' := hIe ▸ mem_inter.2 ⟨hxI, hxe⟩
          by_contra hxF
          exact hxnot ⟨hxF', hxF⟩
        · intro hxF
          have hxF' : x ∈ F' := hFF' hxF
          have hxIe : x ∈ I ∩ e := hIe.symm ▸ hxF'
          exact ⟨⟨(mem_inter.1 hxIe).1, fun h => h.2 hxF⟩, (mem_inter.1 hxIe).2⟩
      · intro I₁ hI₁ I₂ hI₂ hEq
        dsimp only at hEq
        have h1 : F' \ F ⊆ I₁ := fun x hx =>
          (mem_inter.1 ((mem_filter.1 hI₁).2.symm ▸ (mem_sdiff.1 hx).1)).1
        have h2 : F' \ F ⊆ I₂ := fun x hx =>
          (mem_inter.1 ((mem_filter.1 hI₂).2.symm ▸ (mem_sdiff.1 hx).1)).1
        calc I₁ = I₁ \ (F' \ F) ∪ (F' \ F) := (sdiff_union_of_subset h1).symm
          _ = I₂ \ (F' \ F) ∪ (F' \ F) := by rw [hEq]
          _ = I₂ := sdiff_union_of_subset h2
    dsimp only [μ]; exact_mod_cast hle
  -- Partition `indepSetsOn H` by footprints on `e`.
  have hsum_foot : ∑ F ∈ e.powerset, (footprint F).card = (indepSetsOn H).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext I
      simp only [mem_biUnion, mem_powerset, footprint, mem_filter]
      exact ⟨fun ⟨_, _, hI, _⟩ => hI, fun hI => ⟨I ∩ e, inter_subset_right, hI, rfl⟩⟩
    · intro F _ G _ hFG
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro I hIF hIG
      exact hFG ((mem_filter.1 hIF).2.symm.trans (mem_filter.1 hIG).2)
  -- Express `∑_{u ∈ e} i(H \ u) = ∑_{F ⊆ e} (d - |F|) * |footprint F|`.
  have hsum_del : ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card =
      ∑ F ∈ e.powerset, (d - F.card) * (footprint F).card := by
    have hdel_eq : ∀ u ∈ e, (indepSetsOn (deleteVertex H u)).card =
        ∑ F ∈ e.powerset.filter (u ∉ ·), (footprint F).card := by
      intro u _
      rw [indepSetsOn_deleteVertex, ← Finset.card_biUnion]
      · congr 1
        ext I
        simp only [mem_filter, mem_biUnion, mem_powerset, footprint]
        constructor
        · rintro ⟨hI, huI⟩
          exact ⟨I ∩ e, ⟨inter_subset_right, fun hu => huI (mem_inter.1 hu).1⟩, hI, rfl⟩
        · rintro ⟨F, ⟨_, huF⟩, hI, hIe⟩
          exact ⟨hI, fun huI => huF (hIe ▸ mem_inter.2 ⟨huI, by assumption⟩)⟩
      · intro F _ G _ hFG
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro I hIF hIG
        exact hFG ((mem_filter.1 hIF).2.symm.trans (mem_filter.1 hIG).2)
    calc ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card
        = ∑ u ∈ e, ∑ F ∈ e.powerset.filter (u ∉ ·), (footprint F).card :=
          Finset.sum_congr rfl hdel_eq
      _ = ∑ u ∈ e, ∑ F ∈ e.powerset, if u ∉ F then (footprint F).card else 0 :=
          Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
      _ = ∑ F ∈ e.powerset, ∑ u ∈ e, if u ∉ F then (footprint F).card else 0 := Finset.sum_comm
      _ = ∑ F ∈ e.powerset, ∑ _u ∈ e \ F, (footprint F).card := by
          refine Finset.sum_congr rfl fun F _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext u; simp [mem_sdiff]
      _ = ∑ F ∈ e.powerset, (d - F.card) * (footprint F).card := by
          refine Finset.sum_congr rfl fun F hF => ?_
          rw [Finset.sum_const, smul_eq_mul, card_sdiff_of_subset (mem_powerset.1 hF), hed]
  have h9 := fgt22_lemma9_downward_monotone_expectation hd hed μ hμe0
    (fun _ _ => Nat.cast_nonneg _) hμ_mono
  have hsum_bound : d * 2 ^ (d - 1) * (indepSetsOn H).card ≤
      (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card := by
    have h9q := h9.1
    have hW : ∑ F ∈ e.powerset, μ F = ((indepSetsOn H).card : ℚ) := by
      dsimp only [μ]; exact_mod_cast hsum_foot
    have hE : ∑ F ∈ e.powerset, ((d - F.card : ℕ) : ℚ) * μ F =
        ((∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card : ℕ) : ℚ) := by
      dsimp only [μ]; rw [hsum_del]; push_cast; rfl
    rw [hW, hE] at h9q
    exact_mod_cast h9q
  refine ⟨hsum_bound, ?_, ?_⟩
  · -- Pigeonhole over `u ∈ e` (`e.card = d ≥ 1`).
    have hene : e.Nonempty := card_pos.1 (by omega)
    obtain ⟨u, hu, humax⟩ := e.exists_max_image (fun v => (indepSetsOn (deleteVertex H v)).card) hene
    refine ⟨u, hu, ?_⟩
    have hsum_le : ∑ v ∈ e, (indepSetsOn (deleteVertex H v)).card ≤
        d * (indepSetsOn (deleteVertex H u)).card := by
      calc ∑ v ∈ e, (indepSetsOn (deleteVertex H v)).card
          ≤ ∑ _v ∈ e, (indepSetsOn (deleteVertex H u)).card := Finset.sum_le_sum humax
        _ = d * (indepSetsOn (deleteVertex H u)).card := by rw [Finset.sum_const, smul_eq_mul, hed]
    have hmul : d * (2 ^ (d - 1) * (indepSetsOn H).card) ≤
        d * ((2 ^ d - 1) * (indepSetsOn (deleteVertex H u)).card) := by
      calc d * (2 ^ (d - 1) * (indepSetsOn H).card)
          = d * 2 ^ (d - 1) * (indepSetsOn H).card := by ring
        _ ≤ (2 ^ d - 1) * ∑ v ∈ e, (indepSetsOn (deleteVertex H v)).card := hsum_bound
        _ ≤ (2 ^ d - 1) * (d * (indepSetsOn (deleteVertex H u)).card) :=
            Nat.mul_le_mul_left _ hsum_le
        _ = d * ((2 ^ d - 1) * (indepSetsOn (deleteVertex H u)).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · -- Equality implies no other edge intersects `e`.
    intro hEq e' he' hne
    have h9q : ((d * 2 ^ (d - 1) : ℕ) : ℚ) * (∑ F ∈ e.powerset, μ F) =
        ((2 ^ d - 1 : ℕ) : ℚ) * (∑ F ∈ e.powerset, ((d - F.card : ℕ) : ℚ) * μ F) := by
      have hW : ∑ F ∈ e.powerset, μ F = ((indepSetsOn H).card : ℚ) := by
        dsimp only [μ]; exact_mod_cast hsum_foot
      have hE : ∑ F ∈ e.powerset, ((d - F.card : ℕ) : ℚ) * μ F =
          ((∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card : ℕ) : ℚ) := by
        dsimp only [μ]; rw [hsum_del]; push_cast; rfl
      rw [hW, hE]
      exact_mod_cast hEq
    have hconst := h9.2 h9q
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hFne
    let F := e ∩ e'
    have hFe : F ⊆ e := inter_subset_left
    have hFne_e : F ≠ e := fun h => by
      have hesub : e ⊆ e' := h ▸ inter_subset_right
      exact hne (eq_of_subset_of_card_le hesub (by rw [(H.uniform e' he').2, hed])).symm
    have hcard_eq : (footprint F).card = (footprint ∅).card := by
      have := hconst F hFe hFne_e
      dsimp only [μ] at this
      exact_mod_cast this
    -- Map `bF : footprint F → footprint ∅` via `I ↦ I \ F` is injective, hence surjective!
    have hmaps : Set.MapsTo (fun I => I \ F) (footprint F : Set (Finset (Fin n)))
        (footprint ∅ : Set (Finset (Fin n))) := by
      intro I hI
      rcases mem_filter.1 hI with ⟨hIind, hIe⟩
      rcases mem_filter.1 hIind with ⟨hIV, _, hIno⟩
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans (mem_powerset.1 hIV)),
        sdiff_subset.trans (mem_powerset.1 hIV),
        fun e'' he'' hsub => hIno e'' he'' (hsub.trans sdiff_subset)⟩, ?_⟩
      ext x
      simp only [mem_inter, mem_sdiff, notMem_empty, iff_false]
      rintro ⟨⟨hxI, hxF⟩, hxe⟩
      exact hxF (hIe ▸ mem_inter.2 ⟨hxI, hxe⟩)
    have hinj : Set.InjOn (fun I => I \ F) (footprint F : Set (Finset (Fin n))) := by
      intro I₁ hI₁ I₂ hI₂ hEqDiff
      dsimp only at hEqDiff
      have h1 : F ⊆ I₁ := fun x hx => (mem_inter.1 ((mem_filter.1 hI₁).2.symm ▸ hx)).1
      have h2 : F ⊆ I₂ := fun x hx => (mem_inter.1 ((mem_filter.1 hI₂).2.symm ▸ hx)).1
      calc I₁ = I₁ \ F ∪ F := (sdiff_union_of_subset h1).symm
        _ = I₂ \ F ∪ F := by rw [hEqDiff]
        _ = I₂ := sdiff_union_of_subset h2
    have himg : (footprint F).image (fun I => I \ F) = footprint ∅ :=
      eq_of_subset_of_card_le
        (fun J hJ => by rcases mem_image.1 hJ with ⟨I, hI, rfl⟩; exact hmaps hI)
        (by rw [card_image_of_injOn hinj, hcard_eq])
    -- `I := e' \ F` has size `< d`, so `I ∈ footprint ∅`, hence `I ∪ F = e'` is independent!
    let I0 := e' \ F
    have hI0_card : I0.card < d := by
      have hFpos : 0 < (e ∩ e').card := card_pos.2 (nonempty_iff_ne_empty.2 hFne)
      have hFle : (e ∩ e').card ≤ e'.card := card_le_card inter_subset_right
      dsimp only [I0, F]
      rw [card_sdiff_of_subset inter_subset_right, (H.uniform e' he').2] at *
      omega
    have hI0_mem : I0 ∈ footprint ∅ := by
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans (H.uniform e' he').1),
        sdiff_subset.trans (H.uniform e' he').1, fun e'' he'' hsub => ?_⟩, ?_⟩
      · have := card_le_card hsub
        rw [(H.uniform e'' he'').2] at this
        omega
      · ext x
        simp only [I0, F, mem_inter, mem_sdiff, notMem_empty, iff_false]
        rintro ⟨⟨hxe', hnot⟩, hxe⟩
        exact hnot ⟨hxe, hxe'⟩
    rw [← himg] at hI0_mem
    rcases mem_image.1 hI0_mem with ⟨I, hIF, hIEq⟩
    have hFI : F ⊆ I := fun x hx => (mem_inter.1 ((mem_filter.1 hIF).2.symm ▸ hx)).1
    have hI_eq_e' : I = e' := by
      calc I = I \ F ∪ F := (sdiff_union_of_subset hFI).symm
        _ = (e' \ F) ∪ F := by rw [hIEq]
        _ = e' := sdiff_union_of_subset inter_subset_right
    have hIind := (mem_filter.1 (mem_filter.1 hIF).1).2
    exact hIind.2 e' he' (hI_eq_e' ▸ Subset.refl e')

/-- Number of independent sets in `r` pairwise disjoint `d`-edges on `V` (`r * d ≤ |V|`) is
exactly `2 ^ (|V| - r * d) * (2 ^ d - 1) ^ r`. -/
theorem card_indepSetsOn_disjoint_edges {n d : ℕ} {V : Finset (Fin n)}
    (H : UniformHypergraphOn V d)
    (hpw : (H.edges : Set (Finset (Fin n))).PairwiseDisjoint id) :
    (indepSetsOn H).card = 2 ^ (V.card - H.edges.card * d) * (2 ^ d - 1) ^ H.edges.card := by
  -- Induct on `H.edges.card` by peeling one edge `e ∈ H.edges`.
  suffices ∀ k : ℕ, ∀ (V' : Finset (Fin n)) (H' : UniformHypergraphOn V' d),
      H'.edges.card = k →
      (H'.edges : Set (Finset (Fin n))).PairwiseDisjoint id →
      (indepSetsOn H').card = 2 ^ (V'.card - k * d) * (2 ^ d - 1) ^ k from
    this H.edges.card V H rfl hpw
  intro k
  induction k with
  | zero =>
    intro V' H' hk _
    have hempty : H'.edges = ∅ := card_eq_zero.1 hk
    have heq : indepSetsOn H' = V'.powerset := by
      ext S
      simp [indepSetsOn, IsIndepSetOn, hempty]
    rw [heq, card_powerset]
    simp
  | succ k ih =>
    intro V' H' hk hpw'
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < H'.edges.card)
    have heV : e ⊆ V' := (H'.uniform e he).1
    have hed : e.card = d := (H'.uniform e he).2
    let H'' : UniformHypergraphOn (V' \ e) d :=
      { edges := H'.edges.erase e
        uniform := fun e' he' => by
          rcases mem_erase.1 he' with ⟨hne, he'H⟩
          have hd' : Disjoint e' e := hpw' he'H he hne
          exact ⟨subset_sdiff.2 ⟨(H'.uniform e' he'H).1, hd'⟩, (H'.uniform e' he'H).2⟩ }
    have hH''_card : H''.edges.card = k := by
      simp [H'', card_erase_of_mem he, hk]
    have hH''_pw : (H''.edges : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hpw'.subset (erase_subset e H'.edges)
    -- Bijection `indepSetsOn H' ≃ indepSetsOn H'' × (e.powerset.erase e)`.
    have hbij : (indepSetsOn H').card = (indepSetsOn H'').card * (e.powerset.erase e).card := by
      rw [← card_product]
      apply Finset.card_bij (fun S _ => (S \ e, S ∩ e))
      · intro S hS
        rcases mem_filter.1 hS with ⟨hSV, _, hSno⟩
        have hSV' := mem_powerset.1 hSV
        refine mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2 (sdiff_subset_sdiff hSV' (Subset.refl e)),
          sdiff_subset_sdiff hSV' (Subset.refl e), fun e' he' hsub =>
            hSno e' (mem_erase.1 he').2 (hsub.trans sdiff_subset)⟩,
          mem_erase.2 ⟨fun hEq => hSno e he (fun x hx => (mem_inter.1 (hEq.symm ▸ hx)).1),
            mem_powerset.2 inter_subset_right⟩⟩
      · intro S₁ _ S₂ _ hEq
        have h1 : S₁ \ e = S₂ \ e := congrArg Prod.fst hEq
        have h2 : S₁ ∩ e = S₂ ∩ e := congrArg Prod.snd hEq
        calc S₁ = (S₁ \ e) ∪ (S₁ ∩ e) := (sdiff_union_inter S₁ e).symm
          _ = (S₂ \ e) ∪ (S₂ ∩ e) := by rw [h1, h2]
          _ = S₂ := sdiff_union_inter S₂ e
      · rintro ⟨A, B⟩ hAB
        rcases mem_product.1 hAB with ⟨hA, hB⟩
        rcases mem_filter.1 hA with ⟨hAV, _, hAno⟩
        rcases mem_erase.1 hB with ⟨hBne, hBpow⟩
        have hAV' : A ⊆ V' \ e := mem_powerset.1 hAV
        have hBe : B ⊆ e := mem_powerset.1 hBpow
        have hdisjAB : Disjoint A e := (subset_sdiff.1 hAV').2
        refine ⟨A ∪ B, mem_filter.2 ⟨mem_powerset.2 (union_subset (hAV'.trans sdiff_subset) (hBe.trans heV)),
          union_subset (hAV'.trans sdiff_subset) (hBe.trans heV), fun e' he' hsub => ?_⟩, ?_⟩
        · by_cases he'e : e' = e
          · subst e'
            have heB : e ⊆ B := by
              intro x hxe
              rcases mem_union.1 (hsub hxe) with hxA | hxB
              · exact absurd hxA (disjoint_right.1 hdisjAB hxe)
              · exact hxB
            exact hBne (Subset.antisymm hBe heB)
          · have hde' : Disjoint e' e := hpw' he' he he'e
            have he'A : e' ⊆ A := by
              intro x hxe'
              rcases mem_union.1 (hsub hxe') with hxA | hxB
              · exact hxA
              · exact absurd (hBe hxB) (disjoint_left.1 hde' hxe')
            exact hAno e' (mem_erase.2 ⟨he'e, he'⟩) he'A
        · refine Prod.ext ?_ ?_
          · ext x
            simp only [mem_sdiff, mem_union]
            exact ⟨fun ⟨h, hx⟩ => h.resolve_right (fun hxB => hx (hBe hxB)),
              fun hxA => ⟨Or.inl hxA, disjoint_left.1 hdisjAB hxA⟩⟩
          · ext x
            simp only [mem_inter, mem_union]
            exact ⟨fun ⟨h, hxe⟩ => h.resolve_left (fun hxA => disjoint_left.1 hdisjAB hxA hxe),
              fun hxB => ⟨Or.inr hxB, hBe hxB⟩⟩
    have hV'' : (V' \ e).card = V'.card - d := by
      rw [card_sdiff_of_subset heV, hed]
    have hpow_erase : (e.powerset.erase e).card = 2 ^ d - 1 := by
      rw [card_erase_of_mem (mem_powerset.2 (Subset.refl e)), card_powerset, hed]
    rw [hbij, ih (V' \ e) H'' hH''_card hH''_pw, hV'', hpow_erase]
    have hsub : V'.card - d - k * d = V'.card - (k + 1) * d := by
      rw [Nat.sub_sub, add_mul, one_mul, add_comm]
    rw [hsub, pow_succ]
    ring

/-- **Theorem 8 (Exact Hypergraph Independent-Set Theorem with Extremal Uniqueness):**
For `d ≥ 1`, `r ≥ 1`, `r * d ≤ |V|`, and any `d`-uniform hypergraph `H` on `V` with no
transversal of size `< r`:
1. `i(H) ≤ 2 ^ (|V| - r * d) * (2 ^ d - 1) ^ r`.
2. Equality holds iff `H` consists of `r` pairwise disjoint hyperedges (and `|V| - r * d`
   isolated vertices). -/
theorem fgt22_theorem8_exact_indep_sets {n d : ℕ} (hd : 1 ≤ d) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (V : Finset (Fin n)) (H : UniformHypergraphOn V d),
      r * d ≤ V.card → NoSmallTransversal H r →
      (indepSetsOn H).card ≤ 2 ^ (V.card - r * d) * (2 ^ d - 1) ^ r ∧
      ((indepSetsOn H).card = 2 ^ (V.card - r * d) * (2 ^ d - 1) ^ r →
        H.edges.card = r ∧ (H.edges : Set (Finset (Fin n))).PairwiseDisjoint id) := by
  intro r
  induction r with
  | zero => intro h0; omega
  | succ r ih =>
    intro _ V H hrd hno
    -- Since `r + 1 ≥ 1`, `∅` is not a transversal, so `H.edges` is nonempty.
    have hne : H.edges.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      exact hno ∅ (by simp) ⟨empty_subset V, fun e he => (notMem_empty e (hempty ▸ he)).elim⟩
    rcases r with _ | r
    · -- Base case `r + 1 = 1`: pick any edge `e ∈ H.edges`.
      obtain ⟨e, he⟩ := hne
      let H1 : UniformHypergraphOn V d :=
        { edges := {e}, uniform := fun e' he' => (mem_singleton.1 he') ▸ H.uniform e he }
      have hsub : indepSetsOn H ⊆ indepSetsOn H1 := by
        intro S hS
        rcases mem_filter.1 hS with ⟨hSV, _, hSno⟩
        exact mem_filter.2 ⟨hSV, mem_powerset.1 hSV, fun e' he' =>
          (mem_singleton.1 he') ▸ hSno e he⟩
      have hcard1 : (indepSetsOn H1).card = 2 ^ (V.card - 1 * d) * (2 ^ d - 1) ^ 1 := by
        have h := card_indepSetsOn_disjoint_edges H1 (by simp [H1])
        simpa [H1] using h
      refine ⟨(card_le_card hsub).trans (le_of_eq hcard1), ?_⟩
      intro hEq
      have hSetEq : indepSetsOn H = indepSetsOn H1 :=
        eq_of_subset_of_card_le hsub (by rw [hcard1, hEq])
      have hEdgesEq : H.edges = {e} := by
        ext e'
        simp only [mem_singleton]
        refine ⟨fun he' => ?_, fun h => h ▸ he⟩
        by_contra hne'
        have he'mem : e' ∈ indepSetsOn H1 := by
          refine mem_filter.2 ⟨mem_powerset.2 (H.uniform e' he').1, (H.uniform e' he').1,
            fun e'' he'' hsub' => ?_⟩
          rw [mem_singleton.1 he''] at hsub'
          exact hne' (eq_of_subset_of_card_le hsub'
            (by rw [(H.uniform e' he').2, (H.uniform e he).2])).symm
        rw [← hSetEq] at he'mem
        exact (mem_filter.1 he'mem).2.2 e' he' (Subset.refl e')
      rw [hEdgesEq]
      exact ⟨by simp, by simp⟩
    · -- Inductive step `r + 2 ≥ 2`.
      let r' := r + 1
      have hr'_pos : 1 ≤ r' := by omega
      obtain ⟨e, he⟩ := hne
      have hed : e.card = d := (H.uniform e he).2
      have h12 := fgt22_lemma12_edge_vertex_deletion hd H he
      -- For EVERY `u ∈ e`, `deleteVertex H u` has no transversal of size `< r'`.
      have hdel_no : ∀ u ∈ e, NoSmallTransversal (deleteVertex H u) r' := by
        intro u hu T hTcard hTtr
        have huV : u ∈ V := (H.uniform e he).1 hu
        refine hno (insert u T) (by
          calc (insert u T).card ≤ T.card + 1 := card_insert_le u T
            _ < r' + 1 := by omega) ⟨insert_subset huV (hTtr.1.trans (erase_subset u V)), ?_⟩
        intro e' he'
        by_cases hue' : u ∈ e'
        · exact ⟨u, mem_inter.2 ⟨hue', mem_insert_self u T⟩⟩
        · obtain ⟨x, hx⟩ := hTtr.2 e' (mem_filter.2 ⟨he', hue'⟩)
          exact ⟨x, mem_inter.2 ⟨(mem_inter.1 hx).1, mem_insert_of_mem (mem_inter.1 hx).2⟩⟩
      have hrd_sum : r' * d + d ≤ V.card := by
        have : (r' + 1) * d = r' * d + d := by ring
        have hle : (r' + 1) * d ≤ V.card := hrd
        omega
      -- Every `u ∈ e` satisfies the IH bound `i(H \ u) ≤ M`.
      let M := 2 ^ (V.card - 1 - r' * d) * (2 ^ d - 1) ^ r'
      have hdel_ub : ∀ u ∈ e, (indepSetsOn (deleteVertex H u)).card ≤ M := by
        intro u hu
        have huV : u ∈ V := (H.uniform e he).1 hu
        have hVu : (V.erase u).card = V.card - 1 := card_erase_of_mem huV
        have hrd' : r' * d ≤ (V.erase u).card := by rw [hVu]; omega
        have := (ih hr'_pos (V.erase u) (deleteVertex H u) hrd' (hdel_no u hu)).1
        rwa [hVu] at this
      have hexp : 2 ^ (d - 1) * 2 ^ (V.card - (r' + 1) * d) = 2 ^ (V.card - 1 - r' * d) := by
        rw [← pow_add]
        congr 1
        have : (r' + 1) * d = r' * d + d := by ring
        omega
      have htarget : 2 ^ (d - 1) * (2 ^ (V.card - (r' + 1) * d) * (2 ^ d - 1) ^ (r' + 1)) =
          (2 ^ d - 1) * M := by
        dsimp only [M]
        rw [pow_succ]
        calc 2 ^ (d - 1) * (2 ^ (V.card - (r' + 1) * d) * ((2 ^ d - 1) ^ r' * (2 ^ d - 1)))
            = (2 ^ d - 1) * ((2 ^ (d - 1) * 2 ^ (V.card - (r' + 1) * d)) * (2 ^ d - 1) ^ r') := by
              ring
          _ = (2 ^ d - 1) * (2 ^ (V.card - 1 - r' * d) * (2 ^ d - 1) ^ r') := by rw [hexp]
      have hsum_le : ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card ≤ d * M := by
        calc ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card
            ≤ ∑ _u ∈ e, M := Finset.sum_le_sum hdel_ub
          _ = d * M := by rw [Finset.sum_const, smul_eq_mul, hed]
      have hmul_ub : (d * 2 ^ (d - 1)) * (indepSetsOn H).card ≤
          (d * 2 ^ (d - 1)) * (2 ^ (V.card - (r' + 1) * d) * (2 ^ d - 1) ^ (r' + 1)) := by
        calc (d * 2 ^ (d - 1)) * (indepSetsOn H).card
            ≤ (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card := h12.1
          _ ≤ (2 ^ d - 1) * (d * M) := Nat.mul_le_mul_left _ hsum_le
          _ = d * ((2 ^ d - 1) * M) := by ring
          _ = (d * 2 ^ (d - 1)) * (2 ^ (V.card - (r' + 1) * d) * (2 ^ d - 1) ^ (r' + 1)) := by
              rw [← htarget]; ring
      have hpos : 0 < d * 2 ^ (d - 1) := Nat.mul_pos (by omega) (by positivity)
      have hub : (indepSetsOn H).card ≤ 2 ^ (V.card - (r' + 1) * d) * (2 ^ d - 1) ^ (r' + 1) :=
        Nat.le_of_mul_le_mul_left hmul_ub hpos
      refine ⟨hub, ?_⟩
      intro hEq
      -- Equality forces BOTH equality in Lemma 12 AND `i(H \ u) = M` for every `u ∈ e`!
      have h2d_pos : 0 < 2 ^ d - 1 := by
        have : 2 ≤ 2 ^ d := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
        omega
      have hchain_eq : d * 2 ^ (d - 1) * (indepSetsOn H).card =
          (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card ∧
          ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card = d * M := by
        have hLHS_eq : d * 2 ^ (d - 1) * (indepSetsOn H).card = (2 ^ d - 1) * (d * M) := by
          rw [hEq]
          calc d * 2 ^ (d - 1) * (2 ^ (V.card - (r' + 1) * d) * (2 ^ d - 1) ^ (r' + 1))
              = d * (2 ^ (d - 1) * (2 ^ (V.card - (r' + 1) * d) * (2 ^ d - 1) ^ (r' + 1))) := by
                ring
            _ = d * ((2 ^ d - 1) * M) := by rw [htarget]
            _ = (2 ^ d - 1) * (d * M) := by ring
        have hstep1 := h12.1
        have hstep2 : (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card ≤
            (2 ^ d - 1) * (d * M) := Nat.mul_le_mul_left _ hsum_le
        have hEq1 : d * 2 ^ (d - 1) * (indepSetsOn H).card =
            (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card := by omega
        have hEq2 : (2 ^ d - 1) * ∑ u ∈ e, (indepSetsOn (deleteVertex H u)).card =
            (2 ^ d - 1) * (d * M) := by omega
        exact ⟨hEq1, Nat.eq_of_mul_eq_mul_left h2d_pos hEq2⟩
      have hdisj_e : ∀ e' ∈ H.edges, e' ≠ e → Disjoint e e' := h12.2.2 hchain_eq.1
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < e.card)
      have huM : (indepSetsOn (deleteVertex H u)).card = M := by
        by_contra hneM
        have hlt : (indepSetsOn (deleteVertex H u)).card < M :=
          lt_of_le_of_ne (hdel_ub u hu) hneM
        have hsum_lt : ∑ v ∈ e, (indepSetsOn (deleteVertex H v)).card < d * M := by
          calc ∑ v ∈ e, (indepSetsOn (deleteVertex H v)).card
              < ∑ _v ∈ e, M := Finset.sum_lt_sum hdel_ub ⟨u, hu, hlt⟩
            _ = d * M := by rw [Finset.sum_const, smul_eq_mul, hed]
        omega
      have huV : u ∈ V := (H.uniform e he).1 hu
      have hVu : (V.erase u).card = V.card - 1 := card_erase_of_mem huV
      have hrd' : r' * d ≤ (V.erase u).card := by rw [hVu]; omega
      have hih_eq := (ih hr'_pos (V.erase u) (deleteVertex H u) hrd' (hdel_no u hu)).2
        (by rw [hVu]; exact huM)
      -- Since no edge `e' ≠ e` meets `e`, `H.edges = insert e (deleteVertex H u).edges`!
      have hedges_eq : H.edges = insert e (deleteVertex H u).edges := by
        ext e'
        simp only [mem_insert, deleteVertex, mem_filter]
        constructor
        · intro he'
          by_cases he'e : e' = e
          · exact Or.inl he'e
          · right
            refine ⟨he', fun hu' => disjoint_left.1 (hdisj_e e' he' he'e) hu hu'⟩
        · rintro (rfl | ⟨he', _⟩)
          · exact he
          · exact he'
      have heNotIn : e ∉ (deleteVertex H u).edges := fun h => (mem_filter.1 h).2 hu
      refine ⟨?_, ?_⟩
      · rw [hedges_eq, card_insert_of_notMem heNotIn, hih_eq.1]
      · intro e₁ he₁ e₂ he₂ h12ne
        rw [hedges_eq] at he₁ he₂
        rcases mem_insert.1 he₁ with rfl | he₁' <;> rcases mem_insert.1 he₂ with rfl | he₂'
        · exact absurd rfl h12ne
        · exact hdisj_e e₂ (mem_filter.1 he₂').1 (Ne.symm h12ne)
        · exact (hdisj_e e₁ (mem_filter.1 he₁').1 h12ne).symm
        · exact hih_eq.2 he₁' he₂' h12ne

/-- Explicit construction of `r` pairwise disjoint `d`-hyperedges on `Fin n` (`r * d ≤ n`). -/
def disjointEdgesHypergraph (n r d : ℕ) (hrd : r * d ≤ n) : UniformHypergraph n d where
  edges := (Finset.univ : Finset (Fin r)).image fun k =>
    Finset.univ.filter fun x : Fin n => k.val * d ≤ x.val ∧ x.val < (k.val + 1) * d
  uniform e he := by
    rcases mem_image.1 he with ⟨k, _, rfl⟩
    refine ⟨subset_univ _, ?_⟩
    have hlt : ∀ j : Fin d, k.val * d + j.val < n := fun j => by
      have hk : (k.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d k.isLt
      have : k.val * d + j.val < (k.val + 1) * d := by nlinarith [j.isLt]
      omega
    let emb : Fin d ↪ Fin n := ⟨fun j => ⟨k.val * d + j.val, hlt j⟩,
      fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hEq : (Finset.univ.filter fun x : Fin n => k.val * d ≤ x.val ∧ x.val < (k.val + 1) * d) =
        Finset.univ.map emb := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        have hmul : (k.val + 1) * d = k.val * d + d := by ring
        refine ⟨⟨x.val - k.val * d, by omega⟩, Fin.ext (by
          change k.val * d + (x.val - k.val * d) = x.val; omega)⟩
      · rintro ⟨j, rfl⟩
        change k.val * d ≤ k.val * d + j.val ∧ k.val * d + j.val < (k.val + 1) * d
        constructor <;> nlinarith [j.isLt]
    rw [hEq, card_map, card_univ, Fintype.card_fin]

/-- `disjointEdgesHypergraph n r d hrd` has `r` pairwise disjoint edges, no transversal of size
`< r`, and exactly `2 ^ (n - r * d) * (2 ^ d - 1) ^ r` independent sets (for `d ≥ 1`). -/
theorem disjointEdgesHypergraph_spec {n r d : ℕ} (hd : 1 ≤ d) (hrd : r * d ≤ n) :
    NoSmallTransversal (disjointEdgesHypergraph n r d hrd) r ∧
    (indepSetsOn (disjointEdgesHypergraph n r d hrd)).card =
      2 ^ (n - r * d) * (2 ^ d - 1) ^ r := by
  let block : Fin r → Finset (Fin n) := fun k =>
    Finset.univ.filter fun x : Fin n => k.val * d ≤ x.val ∧ x.val < (k.val + 1) * d
  have hblock_ne : ∀ k : Fin r, (block k).Nonempty := fun k => by
    have hlt : k.val * d < n := by
      have hk : (k.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d k.isLt
      nlinarith
    exact ⟨⟨k.val * d, hlt⟩, mem_filter.2 ⟨mem_univ _, le_rfl, by nlinarith⟩⟩
  have hblock_disj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (block k₁) (block k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (mem_filter.1 hx₁).2
    have h2 := (mem_filter.1 hx₂).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (k₁.val + 1) * d ≤ k₂.val * d := Nat.mul_le_mul_right d hlt
      omega
    · have : (k₂.val + 1) * d ≤ k₁.val * d := Nat.mul_le_mul_right d hgt
      omega
  have hblock_inj : Function.Injective block := by
    intro k₁ k₂ hEq
    by_contra hne
    obtain ⟨x, hx⟩ := hblock_ne k₁
    exact disjoint_left.1 (hblock_disj k₁ k₂ hne) hx (hEq ▸ hx)
  have hpw : ((disjointEdgesHypergraph n r d hrd).edges : Set (Finset (Fin n))).PairwiseDisjoint
      id := by
    intro e₁ he₁ e₂ he₂ hne
    rcases mem_image.1 he₁ with ⟨k₁, _, rfl⟩
    rcases mem_image.1 he₂ with ⟨k₂, _, rfl⟩
    have hk : k₁ ≠ k₂ := fun h => hne (congrArg block h)
    exact hblock_disj k₁ k₂ hk
  have hedge_card : (disjointEdgesHypergraph n r d hrd).edges.card = r := by
    change (Finset.univ.image block).card = r
    rw [card_image_of_injective _ hblock_inj, card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · intro T hTcard hTtr
    -- Each `k : Fin r` picks an element `t k ∈ block k ∩ T`, yielding an injection `Fin r → T`.
    have hhit : ∀ k : Fin r, (block k ∩ T).Nonempty := fun k =>
      hTtr.2 (block k) (mem_image.2 ⟨k, mem_univ k, rfl⟩)
    let pick : Fin r → Fin n := fun k => (hhit k).choose
    have hpick_mem : ∀ k, pick k ∈ block k ∩ T := fun k => (hhit k).choose_spec
    have hpick_inj : Function.Injective pick := by
      intro k₁ k₂ hEq
      by_contra hne
      exact disjoint_left.1 (hblock_disj k₁ k₂ hne) (mem_inter.1 (hpick_mem k₁)).1
        (hEq ▸ (mem_inter.1 (hpick_mem k₂)).1)
    have hle : r ≤ T.card := by
      calc r = (Finset.univ.image pick).card := by
            rw [card_image_of_injective _ hpick_inj, card_univ, Fintype.card_fin]
        _ ≤ T.card := card_le_card (fun x hx => by
            rcases mem_image.1 hx with ⟨k, _, rfl⟩
            exact (mem_inter.1 (hpick_mem k)).2)
    omega
  · have h := card_indepSetsOn_disjoint_edges (disjointEdgesHypergraph n r d hrd) hpw
    simpa [hedge_card] using h

/-- Corollary of Theorem 8: exact formula `i(n, r, d) = 2 ^ (n - r * d) * (2 ^ d - 1) ^ r` for
`1 ≤ d`, `1 ≤ r`, and `r * d ≤ n`. -/
theorem fgt22_theorem8_iExtremal_eq {n r d : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrd : r * d ≤ n) :
    iExtremal n r d = 2 ^ (n - r * d) * (2 ^ d - 1) ^ r := by
  have hspec := disjointEdgesHypergraph_spec hd hrd
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, disjointEdgesHypergraph n r d hrd, hspec.1, hspec.2⟩
    · rintro c ⟨H, hno, rfl⟩
      have h := (fgt22_theorem8_exact_indep_sets hd r hr Finset.univ H
        (by simpa using hrd) hno).1
      simpa using h
  · rw [← hspec.2]
    exact card_indepSets_le_iExtremal (disjointEdgesHypergraph n r d hrd) hspec.1

/-- **Theorem 13:** For `1 ≤ d`, `r ≤ n`, and `(n - r) * d ≤ n` (equivalently `r ≥ (1 - 1/d) n`),
`u(n, r, d) = 2 ^ (n - (n - r) * d) * (2 ^ d - 1) ^ (n - r)`. -/
theorem fgt22_theorem13_u_exact_large_r {n r d : ℕ} (hd : 1 ≤ d) (hrn : r ≤ n)
    (hcond : (n - r) * d ≤ n) :
    uExtremal n r d = 2 ^ (n - (n - r) * d) * (2 ^ d - 1) ^ (n - r) := by
  by_cases heq : r = n
  · subst r
    simp only [Nat.sub_self, zero_mul, Nat.sub_zero, pow_zero, mul_one]
    apply le_antisymm
    · obtain ⟨F, _, hFcard⟩ := exists_uExtremal_witness n n d
      rw [← hFcard]
      calc F.card ≤ (Finset.univ : SetFamily n).card := card_le_univ F
        _ = 2 ^ n := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    · have hno : ¬ HasPropU (Finset.univ : SetFamily n) (n + 1) d := by
        rintro ⟨I, hIcard, _⟩
        have hle : I.card ≤ n := (card_le_univ I).trans (by simp)
        omega
      calc 2 ^ n = (Finset.univ : SetFamily n).card := by
            rw [card_univ, Fintype.card_finset, Fintype.card_fin]
        _ ≤ uExtremal n n d := card_le_uExtremal hno
  · have ht1 : 1 ≤ n - r := by omega
    have htn : n - r ≤ n := Nat.sub_le n r
    have hrd : d - 1 ≤ r := by
      have : (n - r) * (d - 1) ≤ r := by
        have h1 : (n - r) * d = (n - r) * (d - 1) + (n - r) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd]
          ring
        omega
      have h2 : 1 * (d - 1) ≤ (n - r) * (d - 1) := Nat.mul_le_mul_right (d - 1) ht1
      omega
    have hsub : n - (n - r) = r := Nat.sub_sub_self hrn
    calc uExtremal n r d = kExtremal n r d := fgt22_lemma5_u_eq_k hd hrd
      _ = kExtremal n (n - (n - r)) d := by rw [hsub]
      _ = iExtremal n (n - r) d := (fgt22_eq1_i_eq_k ht1 htn).symm
      _ = 2 ^ (n - (n - r) * d) * (2 ^ d - 1) ^ (n - r) :=
          fgt22_theorem8_iExtremal_eq hd ht1 hcond

/-- Direct family upper bound from Theorem 13: if `¬HasPropU F (r + 1) d` with
`(n - r) * d ≤ n`, then `F.card ≤ 2 ^ (n - (n - r) * d) * (2 ^ d - 1) ^ (n - r)`. -/
theorem fgt22_theorem13_family_bound {n r d : ℕ} (hd : 1 ≤ d) (hrn : r ≤ n)
    (hcond : (n - r) * d ≤ n) {F : SetFamily n} (hF : ¬ HasPropU F (r + 1) d) :
    F.card ≤ 2 ^ (n - (n - r) * d) * (2 ^ d - 1) ^ (n - r) :=
  (card_le_uExtremal hF).trans (le_of_eq (fgt22_theorem13_u_exact_large_r hd hrn hcond))

/-- Real-valued Hamming ball volume `V(x, k) = ∑_{i=0}^k (x choose i)` for `x : ℝ` and `k : ℕ`,
used to state Conjecture 14 and Theorem 15. -/
noncomputable def realHammingBallVol (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (∏ j ∈ Finset.range i, (x - (j : ℝ))) / (Nat.factorial i : ℝ)

/-- **Conjecture 14 (Hypergraph Clique Generalization of Zykov's Theorem):**
Statement (as an explicit hypothesis, never an axiom) that every `K_{r+1}^d`-free `d`-graph `H`
on `n` vertices (`2 ≤ d`, `1 ≤ r`) satisfies `k(H) ≤ V((d - 1) * n / r, d - 1) ^ (r / (d - 1))`. -/
def HypergraphCliqueConjecture : Prop :=
  ∀ (n r d : ℕ), 2 ≤ d → 1 ≤ r → d - 1 ≤ r →
    ∀ H : UniformHypergraph n d, KCliqueFree H (r + 1) →
      ((cliquesOn H).card : ℝ) ≤
        (realHammingBallVol (((d - 1 : ℕ) : ℝ) * (n : ℝ) / (r : ℝ)) (d - 1)) ^
          ((r : ℝ) / ((d - 1 : ℕ) : ℝ))

/-- **Theorem 15 (Conditional `U_d` Bound under Conjecture 14):**
Assuming `HypergraphCliqueConjecture`, for all `2 ≤ d` and `d - 1 ≤ r`,
`u(n, r, d) ≤ V((d - 1) n / r, d - 1) ^ (r / (d - 1))`. -/
theorem fgt22_theorem15_conditional_u_bound (hConj : HypergraphCliqueConjecture)
    {n r d : ℕ} (hd : 2 ≤ d) (hr : d - 1 ≤ r) :
    (uExtremal n r d : ℝ) ≤
      (realHammingBallVol (((d - 1 : ℕ) : ℝ) * (n : ℝ) / (r : ℝ)) (d - 1)) ^
        ((r : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
  obtain ⟨F, hFnoU, hFcard⟩ := exists_uExtremal_witness n r d
  obtain ⟨H, hHfree, hFH⟩ := exists_kCliqueFree_card_ge (by omega : 1 ≤ d) hr F hFnoU
  have hr1 : 1 ≤ r := by omega
  calc (uExtremal n r d : ℝ) = (F.card : ℝ) := by rw [hFcard]
    _ ≤ ((cliquesOn H).card : ℝ) := Nat.cast_le.2 hFH
    _ ≤ _ := hConj n r d hd hr1 hr H hHfree

end PNP.FGT22UniversalityZykovCore
