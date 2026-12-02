/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Powerset
import PNP.ABSRWGeneratorTautologyCore

/-!
# Razborov's Closure Operator for Nisan–Wigderson Generator Graphs

This module develops the closure operator on bipartite generator graphs that drives the lower-bound
arguments of Alexander A. Razborov, *Pseudorandom generators hard for `k`-DNF resolution and
polynomial calculus resolution* (Annals of Mathematics 181(2):415–472, 2015), in the form introduced
by Alekhnovich and Razborov for Polynomial Calculus. Throughout, `G : BipartiteGenGraph m n d` maps
`n` seed bits to `m` output bits, and output `i` reads the `d` seed bits `N(i)`.

## Main Components

1. **Neighborhoods and boundaries as finite sets (Section 1).** `rowNbr`, `nbrSet`, the
   unique-neighbor boundary `bdry`, the per-row boundary `rowBdry`, and boundary expansion
   `IsExpander G r c` (every set `I` of at most `r` rows has at least `c * |I|` unique neighbors).
   `isExpander_of_hasBoundaryExpansion` converts the library's list-based `HasBoundaryExpansion`,
   so the explicit degree-`8` graph `explicitNWGenGraph n` (`m = 2 * n`) is an
   `(n / 604, 2)`-expander (`explicitNWGenGraph_isExpander`).
2. **The closure operator (Section 2).** A row block `I` is *stuck* with excess `e`, relative to a
   seed set `J` and already derived rows `S`, when every row of `I` has at most `e` unique neighbors
   outside `J ∪ N(S)`. A row set is closed when it absorbs every stuck block of at most `s` rows, and
   `closure G s e J` is the intersection of all closed row sets. The column closure
   `colClosure G s e J = J ∪ N(cl(J))` is extensive, monotone, and idempotent
   (`subset_colClosure`, `colClosure_mono`, `colClosure_idem`). A row whose whole neighborhood lies
   in `J` is absorbed (`mem_closure_of_rowNbr_subset`), and every nonempty block of at most `s` rows
   outside the closure has a row with more than `e` unique neighbors outside the column closure
   (`exists_robust_row`).
3. **The size bound (Section 3).** The closure is derivable by adding stuck blocks one at a time
   (`reach_closure`), and every derivable set `S` has at most `e * |S|` unique neighbors outside `J`
   (`Reach.card_bdry_sdiff_le`). Hence on an `(r, c)`-expander with `e + γ ≤ c`, `0 < γ`, `s ≤ r`,
   and `|J| ≤ γ * (r - s)`, the closure satisfies `γ * |cl(J)| ≤ |J|` (`closure_card_le`); the bound
   is subadditive in `J` (`closure_union_card_le`), and `cl(∅) = ∅` (`closure_empty_eq`).
4. **Peeling and local satisfiability (Section 4).** For `q`-immune predicates and excess
   `e = d - q`, a seed satisfying every row of `cl(J)` can be changed outside the column closure so
   that it also satisfies any further block of at most `s` rows (`closure_extend`, proved by the
   peeling lemma `peel_sat` and the single-row repair `kImmune_repair_on`). In particular every set
   of at most `s` output constraints is simultaneously satisfiable (`small_subsystem_sat`).

## Scope

The excess parameter generalizes the zero-excess rule `∂I ⊆ J ∪ N(S)` so that one operator serves
both parity predicates (`e = 0`) and `q`-immune non-linear predicates such as `xorAndPred 8`
(`e = 1`). The paper works with its own encodings and parameters, including generators of very large
stretch; this module formalizes the combinatorial closure machinery for the library's bipartite
generator graphs and does not reproduce the paper's exact definitions or constants.

## References

- Alexander A. Razborov (2015), *Pseudorandom generators hard for `k`-DNF resolution and polynomial
  calculus resolution*, Annals of Mathematics 181(2):415–472, `doi:10.4007/annals.2015.181.2.1`.
- Michael Alekhnovich and Alexander A. Razborov (2001), *Lower bounds for polynomial calculus:
  non-binomial case*, *FOCS* 2001, pp. 290–299.
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *Pseudorandom generators in propositional proof complexity*, SIAM J. Comput. 34(1):67–88.
-/

set_option linter.unusedSectionVars false

namespace PNP.RazborovPRGClosureOperatorCore

open scoped Classical
open PNP.FiniteSearch
open PNP.ABSRWGenerator hiding Word
open PNP.ABSRWGeneratorTautologyCore

variable {m n d : Nat}

/-! ## Section 1: Neighborhoods and Unique-Neighbor Boundaries as Finite Sets -/

/-- The neighborhood `N(i)` of output row `i`: the `d` seed variables feeding output `i`. -/
def rowNbr (G : BipartiteGenGraph m n d) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.image (G.nbr i)

/-- Membership in `rowNbr G i` means being one of the `d` seed inputs of row `i`. -/
theorem mem_rowNbr (G : BipartiteGenGraph m n d) (i : Fin m) (v : Fin n) :
    v ∈ rowNbr G i ↔ ∃ p : Fin d, G.nbr i p = v := by
  simp [rowNbr]

/-- Every row has exactly `d` neighbors, since its seed inputs are pairwise distinct. -/
theorem card_rowNbr (G : BipartiteGenGraph m n d) (i : Fin m) : (rowNbr G i).card = d := by
  rw [rowNbr, Finset.card_image_of_injective _ (G.nbr_inj i), Finset.card_univ, Fintype.card_fin]

/-- The neighborhood `N(I)` of a set of rows: every seed variable feeding some row of `I`. -/
def nbrSet (G : BipartiteGenGraph m n d) (I : Finset (Fin m)) : Finset (Fin n) :=
  I.biUnion (rowNbr G)

/-- Membership in `nbrSet G I`. -/
theorem mem_nbrSet (G : BipartiteGenGraph m n d) (I : Finset (Fin m)) (v : Fin n) :
    v ∈ nbrSet G I ↔ ∃ i ∈ I, v ∈ rowNbr G i := by
  simp [nbrSet]

/-- `nbrSet` is monotone in the row set. -/
theorem nbrSet_mono (G : BipartiteGenGraph m n d) {I₁ I₂ : Finset (Fin m)} (h : I₁ ⊆ I₂) :
    nbrSet G I₁ ⊆ nbrSet G I₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- A row's own neighborhood lies inside the neighborhood of any row set containing it. -/
theorem rowNbr_subset_nbrSet (G : BipartiteGenGraph m n d) {I : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ I) : rowNbr G i ⊆ nbrSet G I :=
  Finset.subset_biUnion_of_mem _ hi

/-- The unique-neighbor boundary `∂I`: seed variables lying in the neighborhood of exactly one row
of `I`. -/
def bdry (G : BipartiteGenGraph m n d) (I : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ i ∈ I, v ∈ rowNbr G i ∧ ∀ i' ∈ I, v ∈ rowNbr G i' → i' = i

/-- Membership in the unique-neighbor boundary. -/
theorem mem_bdry (G : BipartiteGenGraph m n d) (I : Finset (Fin m)) (v : Fin n) :
    v ∈ bdry G I ↔ ∃ i ∈ I, v ∈ rowNbr G i ∧ ∀ i' ∈ I, v ∈ rowNbr G i' → i' = i := by
  simp [bdry]

/-- The unique neighbors of row `i` relative to the row set `I`: neighbors of `i` that feed no
other row of `I`. -/
def rowBdry (G : BipartiteGenGraph m n d) (I : Finset (Fin m)) (i : Fin m) : Finset (Fin n) :=
  (rowNbr G i).filter fun v => ∀ i' ∈ I, i' ≠ i → v ∉ rowNbr G i'

/-- Membership in `rowBdry G I i`. -/
theorem mem_rowBdry (G : BipartiteGenGraph m n d) (I : Finset (Fin m)) (i : Fin m) (v : Fin n) :
    v ∈ rowBdry G I i ↔ v ∈ rowNbr G i ∧ ∀ i' ∈ I, i' ≠ i → v ∉ rowNbr G i' := by
  simp [rowBdry]

/-- A unique neighbor of row `i ∈ I` relative to `I` lies in the boundary `∂I`. -/
theorem rowBdry_subset_bdry (G : BipartiteGenGraph m n d) {I : Finset (Fin m)} {i : Fin m}
    (hi : i ∈ I) : rowBdry G I i ⊆ bdry G I := by
  intro v hv
  rw [mem_rowBdry] at hv
  rw [mem_bdry]
  refine ⟨i, hi, hv.1, fun i' hi' hvi' => ?_⟩
  by_contra hne
  exact hv.2 i' hi' hne hvi'

/-- **Boundary expansion (`IsExpander G r c`).** Every set `I` of at most `r` output rows has at
least `c * |I|` unique neighbors. -/
def IsExpander (G : BipartiteGenGraph m n d) (r c : Nat) : Prop :=
  ∀ I : Finset (Fin m), I.card ≤ r → c * I.card ≤ (bdry G I).card

/-- A row set has no unique neighbors when empty: `∂∅ = ∅`. -/
@[simp] theorem bdry_empty (G : BipartiteGenGraph m n d) : bdry G ∅ = ∅ := by
  ext v
  simp [mem_bdry]

/-- **Bridge from the library's list-based expansion (`HasBoundaryExpansion`).** Any
`(r, c)`-boundary expander in the sense of `PNP.ABSRWGeneratorTautologyCore` is an
`(r, c)`-boundary expander in the finite-set sense used here. -/
theorem isExpander_of_hasBoundaryExpansion {G : BipartiteGenGraph m n d} {r c : Nat}
    (h : HasBoundaryExpansion G r c) : IsExpander G r c := by
  intro I hI
  have h1 := h I.toList (Finset.nodup_toList I) (by rw [Finset.length_toList]; exact hI)
  rw [Finset.length_toList] at h1
  refine le_trans h1 ?_
  have hnd : (uniqueNeighbors G.toF2Matrix I.toList).Nodup := (List.nodup_finRange n).filter _
  change (uniqueNeighbors G.toF2Matrix I.toList).length ≤ _
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro v hv
  rw [List.mem_toFinset] at hv
  simp only [uniqueNeighbors, List.mem_filter, decide_eq_true_eq, List.mem_finRange,
    true_and] at hv
  unfold colDegIn at hv
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hv
  have hmem : i ∈ I.toList.filter (fun i => G.toF2Matrix i v) := by rw [hi]; simp
  obtain ⟨hiI, hiv⟩ := List.mem_filter.mp hmem
  rw [mem_bdry]
  refine ⟨i, Finset.mem_toList.mp hiI, ?_, fun i' hi' hvi' => ?_⟩
  · obtain ⟨p, hp⟩ := (G.toF2Matrix_eq_true_iff i v).mp hiv
    exact (mem_rowNbr G i v).mpr ⟨p, hp⟩
  · have hm' : i' ∈ I.toList.filter (fun i => G.toF2Matrix i v) := by
      refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hi', ?_⟩
      obtain ⟨p, hp⟩ := (mem_rowNbr G i' v).mp hvi'
      exact (G.toF2Matrix_eq_true_iff i' v).mpr ⟨p, hp⟩
    rw [hi] at hm'
    exact List.mem_singleton.mp hm'

/-- The explicit degree-`8` generator graph `explicitNWGenGraph n hn` (`m = 2 * n` outputs,
`n` seed bits) is an `(n / 604, 2)`-boundary expander in the finite-set sense. -/
theorem explicitNWGenGraph_isExpander (n : Nat) (hn : 8 ≤ n) :
    IsExpander (explicitNWGenGraph n hn) (n / 604) 2 :=
  isExpander_of_hasBoundaryExpansion (explicitNWGenGraph_boundary_expansion n hn)

/-! ## Section 2: Stuck Row Sets, Closed Sets, and the Closure Operator -/

/-- **Stuck row sets.** Relative to a set `J` of seed variables and a set `S` of rows, a row set
`I` is *stuck* with excess `e` when every row `i ∈ I` has at most `e` unique neighbors (relative to
`I`) outside `J ∪ N(S)`. With `e = 0` this says `∂I ⊆ J ∪ N(S)`, the inference rule of
Alekhnovich–Razborov closures; a positive excess `e = d - k` is what `k`-immune predicates
tolerate. -/
def Stuck (G : BipartiteGenGraph m n d) (e : Nat) (J : Finset (Fin n))
    (S I : Finset (Fin m)) : Prop :=
  ∀ i ∈ I, (rowBdry G I i \ (J ∪ nbrSet G S)).card ≤ e

/-- Being stuck is preserved when `J` and `S` grow (fewer neighbors remain outside). -/
theorem Stuck.anti {G : BipartiteGenGraph m n d} {e : Nat} {J₁ J₂ : Finset (Fin n)}
    {S₁ S₂ I : Finset (Fin m)} (h : Stuck G e J₁ S₁ I) (hJ : J₁ ⊆ J₂) (hS : S₁ ⊆ S₂) :
    Stuck G e J₂ S₂ I := by
  intro i hi
  refine le_trans (Finset.card_le_card ?_) (h i hi)
  intro v hv
  rw [Finset.mem_sdiff] at hv ⊢
  refine ⟨hv.1, fun hv' => hv.2 ?_⟩
  rcases Finset.mem_union.mp hv' with h1 | h1
  · exact Finset.mem_union_left _ (hJ h1)
  · exact Finset.mem_union_right _ (nbrSet_mono G hS h1)

/-- **Closed row sets.** `S` is closed (for block size `s`, excess `e`, and seed set `J`) when it
absorbs every stuck block of at most `s` rows. -/
def IsClosed (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n))
    (S : Finset (Fin m)) : Prop :=
  ∀ I : Finset (Fin m), I.card ≤ s → Stuck G e J S I → I ⊆ S

/-- The set of all rows is closed. -/
theorem isClosed_univ (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    IsClosed G s e J Finset.univ :=
  fun _ _ _ => Finset.subset_univ _

/-- **Razborov closure of a seed set (`closure G s e J`).** The intersection of all closed row
sets: the least row set absorbing every stuck block of at most `s` rows. -/
noncomputable def closure (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => ∀ S : Finset (Fin m), IsClosed G s e J S → i ∈ S

/-- Membership in the closure: belonging to every closed row set. -/
theorem mem_closure (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) (i : Fin m) :
    i ∈ closure G s e J ↔ ∀ S : Finset (Fin m), IsClosed G s e J S → i ∈ S := by
  simp [closure]

/-- The closure lies inside every closed row set. -/
theorem closure_subset_of_isClosed {G : BipartiteGenGraph m n d} {s e : Nat}
    {J : Finset (Fin n)} {S : Finset (Fin m)} (hS : IsClosed G s e J S) :
    closure G s e J ⊆ S :=
  fun i hi => (mem_closure G s e J i).mp hi S hS

/-- The closure is itself closed. -/
theorem closure_isClosed (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    IsClosed G s e J (closure G s e J) := by
  intro I hI hst i hi
  rw [mem_closure]
  intro S hS
  exact hS I hI (hst.anti subset_rfl (closure_subset_of_isClosed hS)) hi

/-- **Monotonicity of the closure in the seed set.** -/
theorem closure_mono (G : BipartiteGenGraph m n d) (s e : Nat) {J₁ J₂ : Finset (Fin n)}
    (h : J₁ ⊆ J₂) : closure G s e J₁ ⊆ closure G s e J₂ := by
  apply closure_subset_of_isClosed
  intro I hI hst
  exact closure_isClosed G s e J₂ I hI (hst.anti h subset_rfl)

/-- **Column closure (`colClosure G s e J = J ∪ N(cl(J))`).** The seed variables that are either in
`J` or feed a row of the closure of `J`. -/
noncomputable def colClosure (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    Finset (Fin n) :=
  J ∪ nbrSet G (closure G s e J)

/-- **Extensivity:** `J ⊆ colClosure G s e J`. -/
theorem subset_colClosure (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    J ⊆ colClosure G s e J :=
  Finset.subset_union_left

/-- **Monotonicity** of the column closure. -/
theorem colClosure_mono (G : BipartiteGenGraph m n d) (s e : Nat) {J₁ J₂ : Finset (Fin n)}
    (h : J₁ ⊆ J₂) : colClosure G s e J₁ ⊆ colClosure G s e J₂ :=
  Finset.union_subset_union h (nbrSet_mono G (closure_mono G s e h))

/-- Closing the column closure adds no rows: `cl(J ∪ N(cl(J))) = cl(J)`. -/
theorem closure_colClosure (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    closure G s e (colClosure G s e J) = closure G s e J := by
  apply Finset.Subset.antisymm
  · apply closure_subset_of_isClosed
    intro I hI hst
    apply closure_isClosed G s e J I hI
    intro i hi
    have h := hst i hi
    have heq : colClosure G s e J ∪ nbrSet G (closure G s e J) =
        J ∪ nbrSet G (closure G s e J) := by
      rw [colClosure, Finset.union_assoc, Finset.union_self]
    rwa [heq] at h
  · exact closure_mono G s e (subset_colClosure G s e J)

/-- **Idempotence** of the column closure. -/
theorem colClosure_idem (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    colClosure G s e (colClosure G s e J) = colClosure G s e J := by
  rw [colClosure, closure_colClosure, colClosure, Finset.union_assoc, Finset.union_self]

/-- **Single-row absorption.** If every neighbor of row `i` lies in `J` (and blocks of size `1`
are allowed), then `i` belongs to the closure of `J`. -/
theorem mem_closure_of_rowNbr_subset (G : BipartiteGenGraph m n d) {s : Nat} (e : Nat)
    (hs : 1 ≤ s) {J : Finset (Fin n)} {i : Fin m} (hi : rowNbr G i ⊆ J) :
    i ∈ closure G s e J := by
  have hst : Stuck G e J (closure G s e J) {i} := by
    intro i' hi'
    rw [Finset.mem_singleton] at hi'
    subst hi'
    have h0 : rowBdry G {i'} i' \ (J ∪ nbrSet G (closure G s e J)) = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro v hv
      exact Finset.mem_union_left _ (hi ((mem_rowBdry G _ _ v).mp hv).1)
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  exact closure_isClosed G s e J {i} (by simpa using hs) hst (Finset.mem_singleton_self i)

/-- **Robustness outside the closure.** Every nonempty block `I` of at most `s` rows disjoint from
`cl(J)` contains a row with more than `e` unique neighbors (relative to `I`) outside the column
closure `J ∪ N(cl(J))`. -/
theorem exists_robust_row (G : BipartiteGenGraph m n d) {s e : Nat} {J : Finset (Fin n)}
    {I : Finset (Fin m)} (hI : I.card ≤ s) (hne : I.Nonempty)
    (hdisj : Disjoint I (closure G s e J)) :
    ∃ i ∈ I, e < (rowBdry G I i \ colClosure G s e J).card := by
  by_contra hall
  push Not at hall
  have hst : Stuck G e J (closure G s e J) I := fun i hi => hall i hi
  have hsub := closure_isClosed G s e J I hI hst
  obtain ⟨i, hi⟩ := hne
  exact Finset.disjoint_left.mp hdisj hi (hsub hi)

/-! ## Section 3: Derivations, the Boundary Invariant, and the Closure Size Bound -/

/-- **Derivable row sets.** `Reach G s e J S` holds when `S` is obtained from `∅` by repeatedly
adding a block of at most `s` rows that is stuck relative to the rows already derived. -/
inductive Reach (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    Finset (Fin m) → Prop
  -- The empty row set is derivable.
  | empty : Reach G s e J ∅
  -- A stuck block of at most `s` rows may be added to a derivable set.
  | step {S I : Finset (Fin m)} : Reach G s e J S → I.card ≤ s → Stuck G e J S I →
      Reach G s e J (S ∪ I)

/-- Every derivable row set lies inside every closed row set. -/
theorem Reach.subset_of_isClosed {G : BipartiteGenGraph m n d} {s e : Nat}
    {J : Finset (Fin n)} {S T : Finset (Fin m)} (h : Reach G s e J S)
    (hT : IsClosed G s e J T) : S ⊆ T := by
  induction h with
  | empty => exact Finset.empty_subset _
  | step _ hI hst ih => exact Finset.union_subset ih (hT _ hI (hst.anti subset_rfl ih))

/-- Some derivable row set is closed (a derivable set of maximum size). -/
theorem exists_reach_isClosed (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin m), Reach G s e J S ∧ IsClosed G s e J S := by
  have hne : (Finset.univ.filter (Reach G s e J)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reach.empty⟩⟩
  obtain ⟨S, hS, hmax⟩ := (Finset.univ.filter (Reach G s e J)).exists_max_image Finset.card hne
  have hSR : Reach G s e J S := (Finset.mem_filter.mp hS).2
  refine ⟨S, hSR, fun I hI hst => ?_⟩
  by_contra hsub
  have hreach : Reach G s e J (S ∪ I) := Reach.step hSR hI hst
  have hle := hmax (S ∪ I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
  have hlt : S.card < (S ∪ I).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h => hsub ?_⟩
    rw [h]
    exact Finset.subset_union_right
  omega

/-- **The closure is derivable.** -/
theorem reach_closure (G : BipartiteGenGraph m n d) (s e : Nat) (J : Finset (Fin n)) :
    Reach G s e J (closure G s e J) := by
  obtain ⟨S, hR, hC⟩ := exists_reach_isClosed G s e J
  have heq : closure G s e J = S :=
    Finset.Subset.antisymm (closure_subset_of_isClosed hC)
      (hR.subset_of_isClosed (closure_isClosed G s e J))
  rw [heq]
  exact hR

/-- **Boundary invariant.** A derivable row set `S` has at most `e * |S|` unique neighbors outside
`J`: each unique neighbor outside `J` is a unique neighbor, outside `J ∪ N(S_prev)`, of the block
that first introduced its row. -/
theorem Reach.card_bdry_sdiff_le {G : BipartiteGenGraph m n d} {s e : Nat}
    {J : Finset (Fin n)} {S : Finset (Fin m)} (h : Reach G s e J S) :
    (bdry G S \ J).card ≤ e * S.card := by
  induction h with
  | empty => simp
  | @step S I _ _ hst ih =>
    have hsub : bdry G (S ∪ I) \ J ⊆
        (bdry G S \ J) ∪ (I \ S).biUnion (fun i => rowBdry G I i \ (J ∪ nbrSet G S)) := by
      intro v hv
      obtain ⟨hvb, hvJ⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨i₀, hi₀, hvi₀, huniq⟩ := (mem_bdry G _ v).mp hvb
      by_cases hi₀S : i₀ ∈ S
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, hvJ⟩)
        exact (mem_bdry G S v).mpr
          ⟨i₀, hi₀S, hvi₀, fun i' hi' hv' => huniq i' (Finset.mem_union_left _ hi') hv'⟩
      · have hi₀I : i₀ ∈ I := (Finset.mem_union.mp hi₀).resolve_left hi₀S
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i₀, Finset.mem_sdiff.mpr ⟨hi₀I, hi₀S⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩)
        · exact (mem_rowBdry G I i₀ v).mpr ⟨hvi₀, fun i' hi' hne hv' =>
            hne (huniq i' (Finset.mem_union_right _ hi') hv')⟩
        · intro hvJN
          rcases Finset.mem_union.mp hvJN with h1 | h1
          · exact hvJ h1
          · obtain ⟨i', hi', hvi'⟩ := (mem_nbrSet G S v).mp h1
            have heq := huniq i' (Finset.mem_union_left _ hi') hvi'
            exact hi₀S (heq ▸ hi')
    have hbu : ((I \ S).biUnion (fun i => rowBdry G I i \ (J ∪ nbrSet G S))).card ≤
        (I \ S).card * e :=
      Finset.card_biUnion_le_card_mul _ _ _ fun i hi => hst i (Finset.mem_sdiff.mp hi).1
    have hcu : (I \ S).card + S.card = (S ∪ I).card := by
      rw [Finset.card_sdiff_add_card, Finset.union_comm]
    calc (bdry G (S ∪ I) \ J).card
        ≤ ((bdry G S \ J) ∪ (I \ S).biUnion
            (fun i => rowBdry G I i \ (J ∪ nbrSet G S))).card := Finset.card_le_card hsub
      _ ≤ (bdry G S \ J).card + ((I \ S).biUnion
            (fun i => rowBdry G I i \ (J ∪ nbrSet G S))).card := Finset.card_union_le _ _
      _ ≤ e * S.card + (I \ S).card * e := Nat.add_le_add ih hbu
      _ = e * (S ∪ I).card := by rw [← hcu]; ring

/-- `|∂S| ≤ |∂S \ J| + |J|`. -/
theorem card_bdry_le_sdiff_add (G : BipartiteGenGraph m n d) (S : Finset (Fin m))
    (J : Finset (Fin n)) : (bdry G S).card ≤ (bdry G S \ J).card + J.card := by
  calc (bdry G S).card ≤ ((bdry G S \ J) ∪ J).card := by
        apply Finset.card_le_card
        intro v hv
        by_cases hvJ : v ∈ J
        · exact Finset.mem_union_right _ hvJ
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvJ⟩)
    _ ≤ (bdry G S \ J).card + J.card := Finset.card_union_le _ _

/-- **Closure size bound for derivable sets.** On an `(r, c)`-boundary expander with block size
`s ≤ r`, excess `e`, and slack `γ > 0` with `e + γ ≤ c`, every derivable row set `S` for a seed set
of size `|J| ≤ γ * (r - s)` satisfies `γ * |S| ≤ |J|`. -/
theorem Reach.card_le {G : BipartiteGenGraph m n d} {r c s e γ : Nat} (hexp : IsExpander G r c)
    (hsr : s ≤ r) (hγ : 0 < γ) (hec : e + γ ≤ c) {J : Finset (Fin n)}
    (hJ : J.card ≤ γ * (r - s)) {S : Finset (Fin m)} (h : Reach G s e J S) :
    γ * S.card ≤ J.card := by
  induction h with
  | empty => simp
  | @step S I hS hI hst ih =>
    have hS_le : S.card ≤ r - s := by
      by_contra hlt
      push Not at hlt
      have := Nat.mul_lt_mul_of_pos_left hlt hγ
      omega
    have hU : (S ∪ I).card ≤ r := le_trans (Finset.card_union_le _ _) (by omega)
    have hexp' := hexp _ hU
    have hb := (Reach.step hS hI hst).card_bdry_sdiff_le
    have hsplit := card_bdry_le_sdiff_add G (S ∪ I) J
    have hmul : (e + γ) * (S ∪ I).card ≤ c * (S ∪ I).card := Nat.mul_le_mul_right _ hec
    rw [add_mul] at hmul
    omega

/-- **Closure size bound (`closure_card_le`).** Under the hypotheses of `Reach.card_le`,
`γ * |cl(J)| ≤ |J|`. -/
theorem closure_card_le {G : BipartiteGenGraph m n d} {r c s e γ : Nat} (hexp : IsExpander G r c)
    (hsr : s ≤ r) (hγ : 0 < γ) (hec : e + γ ≤ c) {J : Finset (Fin n)}
    (hJ : J.card ≤ γ * (r - s)) : γ * (closure G s e J).card ≤ J.card :=
  (reach_closure G s e J).card_le hexp hsr hγ hec hJ

/-- **Subadditivity of the closure.** `cl(J₁) ∪ cl(J₂) ⊆ cl(J₁ ∪ J₂)` and
`γ * |cl(J₁ ∪ J₂)| ≤ |J₁| + |J₂|` whenever `|J₁| + |J₂| ≤ γ * (r - s)`. -/
theorem closure_union_card_le {G : BipartiteGenGraph m n d} {r c s e γ : Nat}
    (hexp : IsExpander G r c) (hsr : s ≤ r) (hγ : 0 < γ) (hec : e + γ ≤ c)
    {J₁ J₂ : Finset (Fin n)} (hJ : J₁.card + J₂.card ≤ γ * (r - s)) :
    closure G s e J₁ ∪ closure G s e J₂ ⊆ closure G s e (J₁ ∪ J₂) ∧
      γ * (closure G s e (J₁ ∪ J₂)).card ≤ J₁.card + J₂.card := by
  have hcu := Finset.card_union_le J₁ J₂
  refine ⟨Finset.union_subset (closure_mono G s e Finset.subset_union_left)
    (closure_mono G s e Finset.subset_union_right), ?_⟩
  exact le_trans (closure_card_le hexp hsr hγ hec (le_trans hcu hJ)) hcu

/-- The closure of the empty seed set is empty on an expander. -/
theorem closure_empty_eq {G : BipartiteGenGraph m n d} {r c s e γ : Nat}
    (hexp : IsExpander G r c) (hsr : s ≤ r) (hγ : 0 < γ) (hec : e + γ ≤ c) :
    closure G s e ∅ = ∅ := by
  have h := closure_card_le (J := ∅) hexp hsr hγ hec (by simp)
  rw [Finset.card_empty] at h
  have h0 : (closure G s e ∅).card = 0 := by
    rcases Nat.eq_zero_or_pos (closure G s e ∅).card with h0 | hpos
    · exact h0
    · have := Nat.mul_pos hγ hpos
      omega
  exact Finset.card_eq_zero.mp h0

/-! ## Section 4: Peeling and Local Satisfiability Outside the Closure -/

/-- Output row `i` of the generator `(G, f)` agrees with target bit `b i` on seed `x`. -/
def RowSat (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (x : Assignment n) (i : Fin m) : Prop :=
  nwRowEval G f x i = b i

/-- Whether row `i` is satisfied depends only on the values of its neighbors. -/
theorem rowSat_congr (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool)
    (b : Fin m → Bool) {x y : Assignment n} {i : Fin m} (h : ∀ v ∈ rowNbr G i, x v = y v) :
    RowSat G f b x i ↔ RowSat G f b y i := by
  have hfun : (fun p => x (G.nbr i p)) = (fun p => y (G.nbr i p)) :=
    funext fun p => h _ ((mem_rowNbr G i _).mpr ⟨p, rfl⟩)
  simp only [RowSat, nwRowEval, hfun]

/-- **Single-row repair by immunity.** If `f i` is `k`-immune and `U ⊆ N(i)` covers all but fewer
than `k` of the neighbors of row `i` (`d < |U| + k`), then any seed `x` can be changed on `U` alone
to satisfy row `i`. -/
theorem kImmune_repair_on (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool)
    (b : Fin m → Bool) {i : Fin m} {k : Nat} (himm : IsKImmunePred (f i) k)
    {U : Finset (Fin n)} (hU : U ⊆ rowNbr G i) (hcard : d < U.card + k) (x : Assignment n) :
    ∃ x' : Assignment n, (∀ v, v ∉ U → x' v = x v) ∧ RowSat G f b x' i := by
  let P : Finset (Fin d) := Finset.univ.filter fun p => G.nbr i p ∉ U
  let Q : Finset (Fin d) := Finset.univ.filter fun p => G.nbr i p ∈ U
  have hPQ : Q.card + P.card = d := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p : Fin d => G.nbr i p ∈ U)
    simpa [P, Q] using h
  have hUQ : U.card ≤ Q.card := by
    have hsub : U ⊆ Q.image (G.nbr i) := by
      intro v hv
      obtain ⟨p, hp⟩ := (mem_rowNbr G i v).mp (hU hv)
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp ▸ hv⟩, hp⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hPc : P.card < k := by omega
  obtain ⟨w, hwP, hfw⟩ := himm P hPc (fun p => x (G.nbr i p)) (b i)
  let x' : Assignment n := fun v =>
    if h : v ∈ U ∧ ∃ p, G.nbr i p = v then w (Classical.choose h.2) else x v
  have hx'U : ∀ v, v ∉ U → x' v = x v := by
    intro v hv
    simp only [x', hv, false_and, dite_false]
  have hx'nbr : ∀ p : Fin d, x' (G.nbr i p) = w p := by
    intro p
    by_cases hpU : G.nbr i p ∈ U
    · have hex : G.nbr i p ∈ U ∧ ∃ p', G.nbr i p' = G.nbr i p := ⟨hpU, p, rfl⟩
      simp only [x', hex, and_self, dite_true]
      have hch : Classical.choose hex.2 = p := G.nbr_inj i (Classical.choose_spec hex.2)
      rw [hch]
    · rw [hx'U _ hpU]
      exact (hwP p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpU⟩)).symm
  refine ⟨x', hx'U, ?_⟩
  have hfun : (fun p => x' (G.nbr i p)) = w := funext hx'nbr
  simp only [RowSat, nwRowEval, hfun]
  exact hfw

/-- **Peeling lemma.** Let every `f i` be `k`-immune, and suppose every nonempty subset `I` of the
row set `I'` contains a row with more than `d - k` unique neighbors (relative to `I`) outside the
frozen variable set `V`. Then any seed `x` can be modified only on `N(I') \ V` so as to satisfy
every row of `I'`. -/
theorem peel_sat (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool)
    (b : Fin m → Bool) {k : Nat} (himm : ∀ i, IsKImmunePred (f i) k) (V : Finset (Fin n))
    (I' : Finset (Fin m))
    (hrob : ∀ I ⊆ I', I.Nonempty → ∃ i ∈ I, d < (rowBdry G I i \ V).card + k)
    (x : Assignment n) :
    ∃ x' : Assignment n, (∀ v, x' v ≠ x v → v ∈ nbrSet G I' ∧ v ∉ V) ∧
      ∀ i ∈ I', RowSat G f b x' i := by
  induction I' using Finset.strongInduction generalizing x with
  | H I' ih =>
    rcases I'.eq_empty_or_nonempty with h0 | hne
    · exact ⟨x, fun v hv => absurd rfl hv, by simp [h0]⟩
    obtain ⟨i, hi, hcard⟩ := hrob I' subset_rfl hne
    obtain ⟨x₁, hx₁d, hx₁s⟩ := ih (I'.erase i) (Finset.erase_ssubset hi)
      (fun I hI hIne => hrob I (hI.trans (Finset.erase_subset _ _)) hIne) x
    have hUsub : rowBdry G I' i \ V ⊆ rowNbr G i :=
      fun v hv => ((mem_rowBdry G I' i v).mp (Finset.mem_sdiff.mp hv).1).1
    obtain ⟨x₂, hx₂d, hx₂s⟩ := kImmune_repair_on G f b (himm i) hUsub hcard x₁
    refine ⟨x₂, ?_, ?_⟩
    · intro v hv
      by_cases hvU : v ∈ rowBdry G I' i \ V
      · obtain ⟨hvr, hvV⟩ := Finset.mem_sdiff.mp hvU
        exact ⟨(mem_nbrSet G I' v).mpr ⟨i, hi, ((mem_rowBdry G I' i v).mp hvr).1⟩, hvV⟩
      · rw [hx₂d v hvU] at hv
        obtain ⟨h1, h2⟩ := hx₁d v hv
        exact ⟨nbrSet_mono G (Finset.erase_subset _ _) h1, h2⟩
    · intro i' hi'
      by_cases hii : i' = i
      · subst hii
        exact hx₂s
      · have hs1 := hx₁s i' (Finset.mem_erase.mpr ⟨hii, hi'⟩)
        refine (rowSat_congr G f b ?_).mpr hs1
        intro v hv
        apply hx₂d
        intro hvU
        exact ((mem_rowBdry G I' i v).mp (Finset.mem_sdiff.mp hvU).1).2 i' hi' hii hv

/-- **Closure extension (local satisfiability outside the closure).** Let every `f i` be
`k`-immune with `k ≤ d`, and use excess `e = d - k`. If a seed `x` satisfies every row of the
closure `cl(J)`, then for every block `I'` of at most `s` rows there is a seed `x'` agreeing with
`x` on the whole column closure `J ∪ N(cl(J))` that satisfies every row of `cl(J) ∪ I'`. -/
theorem closure_extend (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool)
    (b : Fin m → Bool) {k s : Nat} (hkd : k ≤ d) (himm : ∀ i, IsKImmunePred (f i) k)
    (J : Finset (Fin n)) (x : Assignment n)
    (hx : ∀ i ∈ closure G s (d - k) J, RowSat G f b x i)
    (I' : Finset (Fin m)) (hI' : I'.card ≤ s) :
    ∃ x' : Assignment n, (∀ v ∈ colClosure G s (d - k) J, x' v = x v) ∧
      ∀ i ∈ closure G s (d - k) J ∪ I', RowSat G f b x' i := by
  have hrob : ∀ I ⊆ I' \ closure G s (d - k) J, I.Nonempty →
      ∃ i ∈ I, d < (rowBdry G I i \ colClosure G s (d - k) J).card + k := by
    intro I hI hne
    obtain ⟨i, hi, hlt⟩ := exists_robust_row G (J := J) (I := I)
      (le_trans (Finset.card_le_card (hI.trans Finset.sdiff_subset)) hI') hne
      (Finset.disjoint_of_subset_left hI Finset.sdiff_disjoint)
    exact ⟨i, hi, by omega⟩
  obtain ⟨x', hx'd, hx's⟩ := peel_sat G f b himm _ (I' \ closure G s (d - k) J) hrob x
  have hagree : ∀ v ∈ colClosure G s (d - k) J, x' v = x v := fun v hv =>
    by_contra fun hne => (hx'd v hne).2 hv
  refine ⟨x', hagree, fun i hi => ?_⟩
  by_cases hiC : i ∈ closure G s (d - k) J
  · refine (rowSat_congr G f b fun v hv => hagree v ?_).mpr (hx i hiC)
    exact Finset.mem_union_right _ (rowNbr_subset_nbrSet G hiC hv)
  · exact hx's i (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hi).resolve_left hiC, hiC⟩)

/-- **Local satisfiability of small subsystems.** On an `(r, c)`-boundary expander with `k`-immune
predicates, `k ≤ d`, and `d < c + k`, every set of at most `s ≤ r` output constraints is
simultaneously satisfiable. -/
theorem small_subsystem_sat {G : BipartiteGenGraph m n d} {r c s k : Nat}
    (hexp : IsExpander G r c) (hsr : s ≤ r) (hkd : k ≤ d) (hdck : d < c + k)
    (f : Fin m → (Fin d → Bool) → Bool) (himm : ∀ i, IsKImmunePred (f i) k)
    (b : Fin m → Bool) (I' : Finset (Fin m)) (hI' : I'.card ≤ s) :
    ∃ x : Assignment n, ∀ i ∈ I', RowSat G f b x i := by
  have hcl : closure G s (d - k) ∅ = ∅ :=
    closure_empty_eq (γ := c + k - d) hexp hsr (by omega) (by omega)
  obtain ⟨x', _, hx'⟩ := closure_extend G f b hkd himm ∅ (fun _ => false)
    (by rw [hcl]; simp) I' hI'
  exact ⟨x', fun i hi => hx' i (Finset.mem_union_right _ hi)⟩

end PNP.RazborovPRGClosureOperatorCore
