/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofSimulations
import PNP.ModularFregeRefutations

/-!
# Modular Counting Principles (`Count_m^N`), Exact Unsatisfiability, and Degree-`1` Refutations

This module establishes the combinatorial, propositional, and algebraic foundations of the modular
counting principles `Count_m^N` studied by Ajtai (1994), Beame–Impagliazzo–Krajíček–Pitassi–Pudlák
(*STOC* 1994 / *Proc. London Math. Soc.* 73(1):1–26, 1996), Riis (*APAL* 86(1):1–45, 1997), and
Buss–Grigoriev–Impagliazzo–Pitassi (*JCSS* 62(2):267–289, 2001):

1. **Uniform `m`-Hypergraph Counting Specifications (`UniformCountSpec`, `completeCountSpec`,
   `cycleCountSpec`):**
   - Abstracts any `m`-uniform hypergraph `(V, E, inc)` in which every hyperedge is incident to
     exactly `m` vertices (`uniform : List.Perm`), bridging directly to
     `PNP.ModularFregeRefutations.ModPPartitionSpec`.
   - Constructs both the complete `m`-uniform hypergraph `K_N^{(m)}` (`completeCountSpec m N`,
     indexed computably by strictly increasing `m`-tuples `combLists m N` of exact cardinality
     `Nat.choose N m`) and the bounded-degree cyclic `m`-uniform hypergraph `C_N^{(m)}`
     (`cycleCountSpec m N`, vertex degree `m`).

2. **Propositional CNF (`countCNF`, `countCompleteCNF`, `countCycleCNF`) & Unsatisfiability:**
   - Encodes vertex coverage `⋁_{e ∋ v} x_e` and pairwise disjointness `¬x_e ∨ ¬x_{e'}` for
     overlapping hyperedges, proves exact partition semantics (`countCNF_eval_iff`), and establishes
     unconditional unsatisfiability (`countCNF_unsat`, `countCompleteCNF_unsat`,
     `countCycleCNF_unsat`) whenever `¬ (m ∣ N)`.

3. **Algebraic Polynomial Encoding (`countPolySystem`) & Degree-`1` Refutations in Char `p ∣ m`:**
   - Encodes `Count_m^N` over any `[CommRing R]` as the vertex equations `∑_{e ∋ v} X_e - 1 = 0`
     together with pairwise overlap equations `X_e · X_{e'} = 0` (paired with Boolean axioms
     `X_e² - X_e = 0`), proving exact `{0, 1}` semantic correspondence and field unsatisfiability
     (`countPolySystem_unsat`).
   - Constructs explicit **degree-`1`** Nullstellensatz (`count_m_ns_degree_one_over_char_div_m`)
     and Polynomial Calculus (`count_m_pc_degree_one_over_char_div_m`) refutations over every
     `[Field F]` with `(m : F) = 0` and `(N : F) ≠ 0` (e.g., `ZMod p` for prime `p ∣ m`, `p ∤ N`).
   - Proves the exact clause-to-linear polynomial identity `one_sub_sum_eq_clausePoly_add_pairs`
     yielding explicit linear-size `AlgNS`, `PC`, and `PCR` CNF refutations of `countCycleCNF m N`
     in characteristic dividing `m` (`countCycleCNF_algNS_poly_over_char_div_m`).

4. **`Count_2^{2k+1}` ↔ Odd-Clique Tseitin (`K_{2k+1}`) & `fOntoPhpCNF` Embedding into `Count_m`:**
   - Establishes the exact edge bijection and `𝔽₂` parity-equation equivalence between
     `Count_2^{2k+1}` and odd-charge Tseitin on `K_{2k+1}` (`count2_complete_odd_clique_equiv`).
   - Embeds bijective functional-onto `PHP` (`fOntoPhpCNF n`) into `countCompleteCNF m (m * n + 1)`
     for every `m ≥ 2` by setting non-bipartite `m`-hyperedges to `false`
     (`countCompleteCNF_restrict_to_fOntoPhp`), specializing at `m = 2` to `Count_2^{2n+1}`.

## Prior Art & Attribution

- Paul Beame, Russell Impagliazzo, Jan Krajíček, Toniann Pitassi, and Pavel Pudlák (1996),
  *"Lower bounds on Hilbert's Nullstellensatz and propositional proofs"*,
  Proc. London Math. Soc. 73(1):1–26 (*STOC* 1994).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001),
  *"Linear gaps between degrees for the polynomial calculus modulo distinct primes"*,
  J. Comput. Syst. Sci. 62(2):267–289.
- Søren Riis (1997), *"Count(q) does not imply Count(p)"*, Ann. Pure Appl. Logic 86(1):1–45.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/Nullstellensatz/{Proof,Combination,Tseitin}.lean` and
  `Logics/Propositional/Algebraic/PolynomialCalculus/`), `open-goat/pequalnp-proofs`
  (`ProofComplexity/Helpers/*`), and the published modules `PNP.AlgebraicProofCore`,
  `PNP.ExpanderCNFProofComplexityAtlas`, `PNP.ModularFregeRefutations`,
  `PNP.AC0FregeMultiSwitchingCore`, `PNP.AlgebraicProofVerifiers`, and
  `PNP.ModularBoundedArithSeparations`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ModularCountingPrinciplesCore

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_algNS)
open PNP.ModularFregeRefutations (ModPPartitionSpec modPExactlyOneClauses modPPartitionCNF)
open PNP.AC0FregeTseitinCore (ontoHoleClause ontoHoleCNF pigeonFuncClause pigeonFuncCNF fOntoPhpCNF)

/-! ## Section 1: Uniform `m`-Hypergraph Counting Specifications & Concrete Families -/

/-- General `m`-uniform hypergraph counting specification on `numV` vertices and `numE` hyperedges:
each vertex `v` carries a duplicate-free list `inc v` of incident hyperedges, and across all
vertices every hyperedge appears with exact multiplicity `m`. -/
structure UniformCountSpec (m : Nat) where
  -- Number of vertices in the universe.
  numV : Nat
  -- Number of hyperedge variables.
  numE : Nat
  -- Duplicate-free list of hyperedges incident to vertex `v`.
  inc : Fin numV → List (Fin numE)
  -- Each vertex incidence list has no duplicate hyperedges.
  inc_nodup : ∀ v : Fin numV, (inc v).Nodup
  -- Every hyperedge appears in exactly `m` vertex incidence lists.
  uniform :
    ((List.finRange numV).flatMap inc).Perm ((List.finRange numE).flatMap (List.replicate m))

/-- Forgetful conversion from a `UniformCountSpec m` to `ModPPartitionSpec`. -/
def UniformCountSpec.toModPPartitionSpec {m : Nat} (S : UniformCountSpec m) : ModPPartitionSpec where
  numV := S.numV
  numE := S.numE
  inc := S.inc

private theorem list_count_flatMap_core {α β : Type} [DecidableEq β]
    (l : List α) (f : α → List β) (x : β) :
    (l.flatMap f).count x = (l.map fun a => (f a).count x).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]

private theorem list_sum_finRange_ite_core {n : Nat} (e : Fin n) (c : Nat) :
    ((List.finRange n).map fun x => if x = e then c else 0).sum = c := by
  have h1 : ∀ (xs : List (Fin n)), xs.Nodup →
      (xs.map fun x => if x = e then c else 0).sum = if e ∈ xs then c else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
        by_cases hx : x = e
        · subst hx; simp [hnd.1]
        · have hne : ¬ (e = x) := fun h => hx h.symm
          by_cases he : e ∈ rest <;> simp [hx, hne, he]
  simpa [List.mem_finRange] using h1 (List.finRange n) (List.nodup_finRange n)

private theorem list_sum_map_finRange_eq_finset {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h1 : ∀ (xs : List (Fin n)), xs.Nodup → (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
  rw [h1 (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext i
  simp [List.mem_finRange]

/-- In any `UniformCountSpec m`, every hyperedge `e` is incident to exactly `m` vertices. -/
theorem UniformCountSpec.card_vertices_containing_edge {m : Nat} (S : UniformCountSpec m)
    (e : Fin S.numE) :
    (Finset.univ.filter fun v : Fin S.numV => e ∈ S.inc v).card = m := by
  have hcnt := List.Perm.count_eq (a := e) S.uniform
  rw [list_count_flatMap_core, list_count_flatMap_core] at hcnt
  have hrhs : ((List.finRange S.numE).map fun x => (List.replicate m x).count e).sum = m := by
    have hmap : ((List.finRange S.numE).map fun x => (List.replicate m x).count e) =
        ((List.finRange S.numE).map fun x => if x = e then m else 0) := by
      refine List.map_congr_left fun x _ => ?_
      rw [List.count_replicate]
      by_cases h : x = e <;> simp [h]
    rw [hmap]
    exact list_sum_finRange_ite_core e m
  rw [hrhs] at hcnt
  have hlhs : ((List.finRange S.numV).map fun v => (S.inc v).count e).sum =
      (Finset.univ.filter fun v : Fin S.numV => e ∈ S.inc v).card := by
    have hmap : ((List.finRange S.numV).map fun v => (S.inc v).count e) =
        ((List.finRange S.numV).map fun v => if e ∈ S.inc v then 1 else 0) := by
      refine List.map_congr_left fun v _ => ?_
      by_cases h : e ∈ S.inc v
      · simp [h, List.Nodup.count (S.inc_nodup v)]
      · simp [h, List.count_eq_zero.mpr h]
    rw [hmap, list_sum_map_finRange_eq_finset, Finset.card_filter]
  rw [← hlhs]
  exact hcnt

/-- Double-counting edge-indicator sum: `∑ v, ∑ e ∈ (S.inc v).toFinset, f e = m * ∑ e, f e`
in any additive commutative monoid `M`. -/
theorem UniformCountSpec.sum_inc_eq_nsmul {m : Nat} (S : UniformCountSpec m)
    {M : Type*} [AddCommMonoid M] (f : Fin S.numE → M) :
    (∑ v : Fin S.numV, ∑ e ∈ (S.inc v).toFinset, f e) =
      m • (∑ e : Fin S.numE, f e) := by
  have hrew : (∑ v : Fin S.numV, ∑ e ∈ (S.inc v).toFinset, f e) =
      ∑ v : Fin S.numV, ∑ e : Fin S.numE, if e ∈ S.inc v then f e else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp
  rw [hrew, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, S.card_vertices_containing_edge e]

/-- Computable strictly increasing `m`-element lists of elements of `Fin N`. -/
def combLists : (m N : Nat) → List (List (Fin N))
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | m + 1, N + 1 =>
      (combLists m N).map (fun s => (0 : Fin (N + 1)) :: s.map Fin.succ) ++
      (combLists (m + 1) N).map (fun s => s.map Fin.succ)

/-- Exact cardinality: `(combLists m N).length = Nat.choose N m`. -/
theorem combLists_length : ∀ (m N : Nat), (combLists m N).length = Nat.choose N m
  | 0, N => by simp [combLists]
  | m + 1, 0 => by simp [combLists]
  | m + 1, N + 1 => by
      simp only [combLists, List.length_append, List.length_map,
        combLists_length m N, combLists_length (m + 1) N, Nat.choose_succ_succ]

/-- Every list in `combLists m N` has exact length `m`. -/
theorem combLists_elem_length : ∀ {m N : Nat} {s : List (Fin N)},
    s ∈ combLists m N → s.length = m
  | 0, _, _, hs => by
      rw [combLists, List.mem_singleton] at hs
      subst hs; rfl
  | _ + 1, 0, _, hs => by cases hs
  | m + 1, N + 1, s, hs => by
      dsimp only [combLists] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
        simp [combLists_elem_length ht]
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        simp [combLists_elem_length ht]

/-- Every list in `combLists m N` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem combLists_elem_sorted : ∀ {m N : Nat} {s : List (Fin N)},
    s ∈ combLists m N → s.Pairwise (· < ·)
  | 0, _, _, hs => by
      rw [combLists, List.mem_singleton] at hs
      subst hs; exact List.Pairwise.nil
  | _ + 1, 0, _, hs => by cases hs
  | m + 1, N + 1, s, hs => by
      dsimp only [combLists] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ?_⟩
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
          exact Fin.succ_pos y
        · exact (combLists_elem_sorted ht).map Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        exact (combLists_elem_sorted ht).map Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)

/-- Every list in `combLists m N` has no duplicate vertices. -/
theorem combLists_elem_nodup {m N : Nat} {s : List (Fin N)} (hs : s ∈ combLists m N) :
    s.Nodup :=
  (combLists_elem_sorted hs).imp (fun h => ne_of_lt h)

/-- `combLists m N` itself contains no duplicate lists. -/
theorem combLists_nodup : ∀ (m N : Nat), (combLists m N).Nodup
  | 0, _ => by simp [combLists]
  | _ + 1, 0 => by simp [combLists]
  | m + 1, N + 1 => by
      dsimp only [combLists]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · refine (combLists_nodup m N).map ?_
        intro a b hab
        have htl := (List.cons.inj hab).2
        exact List.map_injective_iff.mpr (Fin.succ_injective N) htl
      · refine (combLists_nodup (m + 1) N).map ?_
        intro a b hab
        exact List.map_injective_iff.mpr (Fin.succ_injective N) hab
      · intro s₁ hs1 s₂ hs2 hEq
        subst hEq
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hs1
        obtain ⟨t₂, _, h2⟩ := List.mem_map.mp hs2
        cases t₂ with
        | nil => simp at h2
        | cons x xs =>
            simp only [List.map_cons, List.cons.injEq] at h2
            exact Fin.succ_ne_zero x h2.1

private theorem sorted_list_eq_of_toFinset_eq {N : Nat} :
    ∀ {s₁ s₂ : List (Fin N)},
      s₁.Pairwise (· < ·) → s₂.Pairwise (· < ·) → s₁.toFinset = s₂.toFinset → s₁ = s₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
      have hb : b ∈ ([] : List (Fin N)).toFinset := by rw [h]; simp
      simp at hb
  | a :: _, [], _, _, h => by
      have ha : a ∈ ([] : List (Fin N)).toFinset := by rw [← h]; simp
      simp at ha
  | a :: as, b :: bs, h1, h2, h => by
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha : a ∈ (b :: bs).toFinset := by rw [← h]; simp
        have hb : b ∈ (a :: as).toFinset := by rw [h]; simp
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at ha hb
        rcases ha with rfl | has
        · rfl
        · rcases hb with rfl | hbs
          · rfl
          · exact absurd (lt_trans (h1.1 b hbs) (h2.1 a has)) (lt_irrefl a)
      subst hab
      congr 1
      refine sorted_list_eq_of_toFinset_eq h1.2 h2.2 ?_
      ext x
      have hx := Finset.ext_iff.mp h x
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx ⊢
      constructor
      · intro hxa
        have hne : x ≠ a := ne_of_gt (h1.1 x hxa)
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := ne_of_gt (h2.1 x hxb)
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

/-- The `m`-element vertex `Finset` represented by hyperedge index `e` of `K_N^{(m)}`. -/
def combEdgeSet (m N : Nat) (e : Fin (combLists m N).length) : Finset (Fin N) :=
  ((combLists m N).get e).toFinset

/-- Every hyperedge `combEdgeSet m N e` has exact cardinality `m`. -/
theorem combEdgeSet_card (m N : Nat) (e : Fin (combLists m N).length) :
    (combEdgeSet m N e).card = m := by
  dsimp only [combEdgeSet]
  have hmem : (combLists m N).get e ∈ combLists m N := List.get_mem _ e
  rw [List.toFinset_card_of_nodup (combLists_elem_nodup hmem), combLists_elem_length hmem]

/-- `combEdgeSet m N` is injective: distinct hyperedge indices represent distinct `m`-subsets. -/
theorem combEdgeSet_injective (m N : Nat) : Function.Injective (combEdgeSet m N) := by
  intro e₁ e₂ h
  have hm1 : (combLists m N).get e₁ ∈ combLists m N := List.get_mem _ e₁
  have hm2 : (combLists m N).get e₂ ∈ combLists m N := List.get_mem _ e₂
  have hlist := sorted_list_eq_of_toFinset_eq (combLists_elem_sorted hm1)
    (combLists_elem_sorted hm2) h
  exact (List.Nodup.get_inj_iff (combLists_nodup m N)).mp hlist

/-- Surjectivity onto `Finset.powersetCard`: every `m`-element subset `A ⊆ Fin N` equals
`combEdgeSet m N e` for a unique hyperedge index `e`. -/
theorem existsUnique_combEdgeSet (m N : Nat) (A : Finset (Fin N)) (hA : A.card = m) :
    ∃! e : Fin (combLists m N).length, combEdgeSet m N e = A := by
  let img : Finset (Finset (Fin N)) := Finset.univ.image (combEdgeSet m N)
  have hsub : img ⊆ Finset.powersetCard m (Finset.univ : Finset (Fin N)) := by
    intro B hB
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, combEdgeSet_card m N e⟩
  have hcard : (Finset.powersetCard m (Finset.univ : Finset (Fin N))).card ≤ img.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (combEdgeSet_injective m N), Finset.card_univ,
      Fintype.card_fin, combLists_length]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : A ∈ img := by
    rw [heq]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp hmem
  exact ⟨e, he, fun e' he' => combEdgeSet_injective m N (he'.trans he.symm)⟩

/-- Incident hyperedge list at vertex `v : Fin N` in the complete `m`-uniform hypergraph `K_N^{(m)}`. -/
def completeInc (m N : Nat) (v : Fin N) : List (Fin (combLists m N).length) :=
  (List.finRange (combLists m N).length).filter fun e => decide (v ∈ combEdgeSet m N e)

/-- Membership in `completeInc m N v` characterizes `v ∈ combEdgeSet m N e`. -/
theorem mem_completeInc_iff (m N : Nat) (v : Fin N) (e : Fin (combLists m N).length) :
    e ∈ completeInc m N v ↔ v ∈ combEdgeSet m N e := by
  simp [completeInc, List.mem_filter, List.mem_finRange]

/-- Complete `m`-uniform hypergraph `K_N^{(m)}` packaged as a `UniformCountSpec m`. -/
def completeCountSpec (m N : Nat) : UniformCountSpec m where
  numV := N
  numE := (combLists m N).length
  inc := completeInc m N
  inc_nodup := fun v => (List.nodup_finRange _).filter _
  uniform := by
    rw [List.perm_iff_count]
    intro e
    rw [list_count_flatMap_core, list_count_flatMap_core]
    have hrhs : ((List.finRange (combLists m N).length).map fun x =>
        (List.replicate m x).count e).sum = m := by
      have hmap : ((List.finRange (combLists m N).length).map fun x =>
          (List.replicate m x).count e) =
          ((List.finRange (combLists m N).length).map fun x => if x = e then m else 0) := by
        refine List.map_congr_left fun x _ => ?_
        rw [List.count_replicate]
        by_cases h : x = e <;> simp [h]
      rw [hmap]
      exact list_sum_finRange_ite_core e m
    rw [hrhs]
    have hmap : ((List.finRange N).map fun v => (completeInc m N v).count e) =
        ((List.finRange N).map fun v => if v ∈ combEdgeSet m N e then 1 else 0) := by
      refine List.map_congr_left fun v _ => ?_
      have hnd : (completeInc m N v).Nodup := (List.nodup_finRange _).filter _
      by_cases h : v ∈ combEdgeSet m N e
      · have hm : e ∈ completeInc m N v := (mem_completeInc_iff m N v e).mpr h
        simp [h, hm, List.Nodup.count hnd]
      · have hm : e ∉ completeInc m N v := fun h' => h ((mem_completeInc_iff m N v e).mp h')
        simp [h, List.count_eq_zero.mpr hm]
    rw [hmap, list_sum_map_finRange_eq_finset, Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.univ.filter fun v : Fin N => v ∈ combEdgeSet m N e) =
        combEdgeSet m N e := by
      ext v; simp
    rw [hfilt, combEdgeSet_card]

private theorem cycle_shift_inj {m N : Nat} (hN : m ≤ N) (v : Fin N)
    {k₁ k₂ : Nat} (hk₁ : k₁ < m) (hk₂ : k₂ < m)
    (heq : (v.val + k₁) % N = (v.val + k₂) % N) : k₁ = k₂ := by
  have hv := v.isLt
  have hsub : ∀ {a b : Nat}, a < m → b < m → a ≤ b → (v.val + a) % N = (v.val + b) % N → a = b := by
    intro a b ha hb hab hmod
    have hba_lt : b - a < N := by omega
    have hadd : v.val + b = (v.val + a) + (b - a) := by omega
    by_cases h1 : v.val + a < N
    · have h1m : (v.val + a) % N = v.val + a := Nat.mod_eq_of_lt h1
      by_cases h2 : v.val + b < N
      · rw [h1m, Nat.mod_eq_of_lt h2] at hmod; omega
      · have h2m : (v.val + b) % N = v.val + b - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1m, h2m] at hmod; omega
    · have h1m : (v.val + a) % N = v.val + a - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2m : (v.val + b) % N = v.val + b - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1m, h2m] at hmod; omega
  rcases le_total k₁ k₂ with hle | hle
  · exact hsub hk₁ hk₂ hle heq
  · exact (hsub hk₂ hk₁ hle heq.symm).symm

/-- Bounded-degree cyclic `m`-uniform hypergraph `C_N^{(m)}` (`1 ≤ m ≤ N`): `N` vertices,
`N` hyperedges, every vertex has exact degree `m`, and every hyperedge has size `m`. -/
def cycleCountSpec (m N : Nat) (hm : 1 ≤ m) (hN : m ≤ N) : UniformCountSpec m where
  numV := N
  numE := N
  inc := fun v => (List.range m).map fun k => ⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩
  inc_nodup := fun v => by
    rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro k₁ hk₁ k₂ hk₂ heq
    exact cycle_shift_inj hN v (List.mem_range.mp hk₁) (List.mem_range.mp hk₂)
      (congrArg Fin.val heq)
  uniform := by
    rw [List.perm_iff_count]
    intro e
    rw [list_count_flatMap_core, list_count_flatMap_core]
    have hrhs : ((List.finRange N).map fun x => (List.replicate m x).count e).sum = m := by
      have hmap : ((List.finRange N).map fun x => (List.replicate m x).count e) =
          ((List.finRange N).map fun x => if x = e then m else 0) := by
        refine List.map_congr_left fun x _ => ?_
        rw [List.count_replicate]
        by_cases h : x = e <;> simp [h]
      rw [hmap]
      exact list_sum_finRange_ite_core e m
    rw [hrhs]
    have hmap : ((List.finRange N).map fun v =>
        ((List.range m).map fun k => (⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)).count e) =
        ((List.finRange N).map fun v =>
          ((List.range m).map fun k =>
            if (⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = e then 1 else 0).sum) := by
      refine List.map_congr_left fun v _ => ?_
      have hcnt : ∀ (ks : List Nat),
          (ks.map fun k => (⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)).count e =
          (ks.map fun k =>
            if (⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = e then 1 else 0).sum := by
        intro ks
        induction ks with
        | nil => rfl
        | cons k rest ih =>
            simp only [List.map_cons, List.count_cons, List.sum_cons, ih]
            by_cases h : (⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = e
            · simp [h, Nat.add_comm]
            · simp [h]
      exact hcnt (List.range m)
    rw [hmap, list_sum_map_finRange_eq_finset]
    have hinner : ∀ v : Fin N,
        ((List.range m).map fun k =>
          if (⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = e then 1 else 0).sum =
        ∑ k : Fin m, if (⟨(v.val + k.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = e then 1 else 0 := by
      intro v
      have hrange : List.range m = (List.finRange m).map Fin.val := by
        apply List.ext_getElem (by simp)
        intro i hi1 _; simp
      rw [hrange, List.map_map]
      exact list_sum_map_finRange_eq_finset _
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have huniq : ∀ k : Fin m,
        (∑ v : Fin N, if (⟨(v.val + k.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = e then 1 else 0) = 1 := by
      intro k
      let v₀ : Fin N := ⟨(e.val + N - k.val % N) % N, Nat.mod_lt _ (by omega)⟩
      have hiff : ∀ v : Fin N,
          (⟨(v.val + k.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = e ↔ v = v₀ := by
        intro v
        have hk : k.val % N < N := Nat.mod_lt k.val (by omega)
        have hv := v.isLt; have he := e.isLt
        constructor
        · intro h
          apply Fin.ext
          have hval : (v.val + k.val) % N = e.val := congrArg Fin.val h
          rw [Nat.add_mod, Nat.mod_eq_of_lt hv] at hval
          dsimp only [v₀]
          by_cases hs : v.val + k.val % N < N
          · rw [Nat.mod_eq_of_lt hs] at hval
            have hsub : e.val + N - k.val % N = N + v.val := by omega
            rw [hsub, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv]
          · have h1 : (v.val + k.val % N) % N = v.val + k.val % N - N := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h1] at hval
            have hsub : e.val + N - k.val % N = v.val := by omega
            rw [hsub, Nat.mod_eq_of_lt hv]
        · intro h
          subst h
          apply Fin.ext
          dsimp only [v₀]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hmk : ∀ a : Nat, (a + k.val) % N = (a + k.val % N) % N := fun a => by
            rw [Nat.add_mod a k.val N, Nat.add_mod a (k.val % N) N, Nat.mod_mod]
          rw [hmk]
          by_cases hke : k.val % N ≤ e.val
          · have h1 : e.val + N - k.val % N = (e.val - k.val % N) + N := by omega
            rw [h1, Nat.add_comm (e.val - k.val % N) N, Nat.add_assoc, Nat.add_mod_left]
            have h2 : e.val - k.val % N + k.val % N = e.val := by omega
            rw [h2, Nat.mod_eq_of_lt he]
          · have h2 : e.val + N - k.val % N + k.val % N = e.val + N := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt he]
      simp_rw [hiff]
      simp
    simp_rw [huniq]
    simp

/-! ## Section 2: Propositional CNF (`countCNF`) & Unconditional Unsatisfiability -/

/-- Propositional CNF encoding of the modular counting principle over `S : UniformCountSpec m`:
vertex coverage `⋁_{e ∋ v} x_e` and pairwise disjointness `¬x_e ∨ ¬x_{e'}` for overlapping edges. -/
def countCNF {m : Nat} (S : UniformCountSpec m) : CNF S.numE :=
  modPPartitionCNF S.toModPPartitionSpec

/-- Complete-hypergraph modular counting CNF `Count_m^N` on `K_N^{(m)}`. -/
abbrev countCompleteCNF (m N : Nat) : CNF (combLists m N).length :=
  countCNF (completeCountSpec m N)

/-- Bounded-degree cyclic modular counting CNF `Count_m^N` on `C_N^{(m)}`. -/
abbrev countCycleCNF (m N : Nat) (hm : 1 ≤ m) (hN : m ≤ N) : CNF N :=
  countCNF (cycleCountSpec m N hm hN)

private theorem exactlyOne_eval_iff {n : Nat} (es : List (Fin n)) (α : Fin n → Bool) :
    (modPExactlyOneClauses es).eval α = true ↔ es.countP α = 1 := by
  dsimp only [modPExactlyOneClauses, CNF.eval]
  rw [List.all_cons, Bool.and_eq_true]
  have hcov : Clause.eval (es.map fun e => (⟨e, true⟩ : Lit n)) α = true ↔ ∃ e ∈ es, α e = true := by
    simp [Clause.eval, Lit.eval]
  have hpairs :
      (((List.finRange es.length).flatMap fun i =>
        (List.finRange es.length).filterMap fun j =>
          if i.val < j.val then some ([⟨es.get i, false⟩, ⟨es.get j, false⟩] : Clause n)
          else none).all fun c => Clause.eval c α) = true ↔
      ∀ (i j : Fin es.length), i.val < j.val → ¬ (α (es.get i) = true ∧ α (es.get j) = true) := by
    rw [List.all_eq_true]
    constructor
    · intro hall i j hij ⟨hi, hj⟩
      have hmem : ([⟨es.get i, false⟩, ⟨es.get j, false⟩] : Clause n) ∈
          ((List.finRange es.length).flatMap fun i' =>
            (List.finRange es.length).filterMap fun j' =>
              if i'.val < j'.val then some ([⟨es.get i', false⟩, ⟨es.get j', false⟩] : Clause n)
              else none) := by
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
        simp [hij]
      have hev := hall _ hmem
      simp [Clause.eval, Lit.eval, List.get_eq_getElem] at hev
      rw [List.get_eq_getElem] at hi hj
      rcases hev with h1 | h2 <;> simp_all
    · intro hno c hc
      rw [List.mem_flatMap] at hc
      obtain ⟨i, _, hi⟩ := hc
      rw [List.mem_filterMap] at hi
      obtain ⟨j, _, hj⟩ := hi
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        have hnot := hno i j hij
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
          Bool.false_eq_true, ↓reduceIte]
        cases ha : α (es.get i) <;> cases hb : α (es.get j) <;> simp_all
      · simp [hij] at hj
  rw [hcov, hpairs]
  have hcount_fin : es.countP α = (Finset.univ.filter fun i : Fin es.length => α (es.get i) = true).card := by
    have hmap : es = (List.finRange es.length).map es.get := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    conv_lhs => rw [hmap]
    rw [List.countP_map, List.countP_eq_length_filter]
    have hnd : ((List.finRange es.length).filter (α ∘ es.get)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i; simp [List.mem_filter, List.mem_finRange, Function.comp]
  rw [hcount_fin]
  constructor
  · rintro ⟨⟨e, he, hαe⟩, hno⟩
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp he
    have hmem0 : (⟨i₀, hi₀⟩ : Fin es.length) ∈ Finset.univ.filter (fun i => α (es.get i) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαe⟩
    have hsub : Finset.univ.filter (fun i : Fin es.length => α (es.get i) = true) = {⟨i₀, hi₀⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        rcases lt_trichotomy j.val i₀ with hlt | heq | hgt
        · exact False.elim (hno j ⟨i₀, hi₀⟩ hlt ⟨hj, hαe⟩)
        · exact Fin.ext heq
        · exact False.elim (hno ⟨i₀, hi₀⟩ j hgt ⟨hαe, hj⟩)
      · rintro rfl; exact hαe
    rw [hsub, Finset.card_singleton]
  · intro hcard
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
    have hmem0 : i₀ ∈ Finset.univ.filter (fun i : Fin es.length => α (es.get i) = true) := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    refine ⟨⟨es.get i₀, List.get_mem es i₀, (Finset.mem_filter.mp hmem0).2⟩, ?_⟩
    intro i j hij ⟨hi, hj⟩
    have him : i ∈ ({i₀} : Finset _) := by rw [← hi₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hjm : j ∈ ({i₀} : Finset _) := by rw [← hi₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hi_eq : i = i₀ := Finset.mem_singleton.mp him
    have hj_eq : j = i₀ := Finset.mem_singleton.mp hjm
    omega

/-- Exact partition semantics of `countCNF S`: a Boolean assignment `α` satisfies `countCNF S`
if and only if every vertex `v` is covered by exactly one chosen hyperedge. -/
theorem countCNF_eval_iff {m : Nat} (S : UniformCountSpec m) (α : Fin S.numE → Bool) :
    (countCNF S).eval α = true ↔ ∀ v : Fin S.numV, (S.inc v).countP α = 1 := by
  dsimp only [countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec, CNF.eval]
  rw [List.all_eq_true]
  constructor
  · intro hall v
    refine (exactlyOne_eval_iff (S.inc v) α).mp ?_
    dsimp only [CNF.eval]
    rw [List.all_eq_true]
    intro c hc
    exact hall c (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩)
  · intro h1 c hc
    obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
    have hv := (exactlyOne_eval_iff (S.inc v) α).mpr (h1 v)
    dsimp only [CNF.eval] at hv
    exact (List.all_eq_true.mp hv) c hcv

/-- **Unconditional Unsatisfiability of `countCNF S` (`countCNF_unsat`):**
for every `m`-uniform hypergraph `S` with `¬ (m ∣ S.numV)`, `countCNF S` is unsatisfiable. -/
theorem countCNF_unsat {m : Nat} (S : UniformCountSpec m) (hndiv : ¬ (m ∣ S.numV)) :
    (countCNF S).Unsatisfiable := by
  intro α
  by_contra hne
  have hsat := (countCNF_eval_iff S α).mp (Bool.eq_true_of_not_eq_false hne)
  have hsum_v : (∑ v : Fin S.numV, ∑ e ∈ (S.inc v).toFinset, if α e then (1 : Nat) else 0) = S.numV := by
    have hterm : ∀ v : Fin S.numV,
        (∑ e ∈ (S.inc v).toFinset, if α e then (1 : Nat) else 0) = 1 := by
      intro v
      have hcnt : (∑ e ∈ (S.inc v).toFinset, if α e then (1 : Nat) else 0) = (S.inc v).countP α := by
        rw [Finset.sum_boole, Nat.cast_id, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((S.inc_nodup v).filter _)]
        congr 1; ext e; simp [List.mem_filter]
      rw [hcnt, hsat v]
    simp [hterm]
  have hdc := S.sum_inc_eq_nsmul (fun e => if α e then (1 : Nat) else 0)
  rw [hsum_v, smul_eq_mul] at hdc
  exact hndiv ⟨∑ e : Fin S.numE, if α e then 1 else 0, hdc⟩

/-- Unconditional unsatisfiability of complete-hypergraph `countCompleteCNF m N` when `¬ (m ∣ N)`. -/
theorem countCompleteCNF_unsat {m N : Nat} (hndiv : ¬ (m ∣ N)) :
    (countCompleteCNF m N).Unsatisfiable :=
  countCNF_unsat (completeCountSpec m N) hndiv

/-- Unconditional unsatisfiability of cyclic `countCycleCNF m N` when `¬ (m ∣ N)`. -/
theorem countCycleCNF_unsat {m N : Nat} (hm : 1 ≤ m) (hN : m ≤ N) (hndiv : ¬ (m ∣ N)) :
    (countCycleCNF m N hm hN).Unsatisfiable :=
  countCNF_unsat (cycleCountSpec m N hm hN) hndiv

/-! ## Section 3: Algebraic Polynomial System (`countPolySystem`) & Degree-`1` Refutations -/

/-- Vertex degree-`1` counting equation `(∑_{e ∈ inc v} X_e) - 1` over commutative ring `R`. -/
noncomputable def vertexCountPoly (R : Type) [CommRing R] {m : Nat} (S : UniformCountSpec m)
    (v : Fin S.numV) : MvPolynomial (Fin S.numE) R :=
  (∑ e ∈ (S.inc v).toFinset, MvPolynomial.X e) - 1

/-- Pairwise overlap equations `X_{e_i} * X_{e_j}` (`i < j`) for an incidence list `es`. -/
noncomputable def overlapPairPolys (R : Type) [CommRing R] {n : Nat} (es : List (Fin n)) :
    List (MvPolynomial (Fin n) R) :=
  (List.finRange es.length).flatMap fun i =>
    (List.finRange es.length).filterMap fun j =>
      if i.val < j.val then some (MvPolynomial.X (es.get i) * MvPolynomial.X (es.get j))
      else none

/-- Exact algebraic polynomial encoding `countPolySystem R S` of `Count_m^N` over `[CommRing R]`:
vertex equations `∑_{e ∋ v} X_e - 1 = 0` followed by pairwise overlap equations `X_e · X_{e'} = 0`. -/
noncomputable def countPolySystem (R : Type) [CommRing R] {m : Nat} (S : UniformCountSpec m) :
    List (MvPolynomial (Fin S.numE) R) :=
  (List.finRange S.numV).map (vertexCountPoly R S) ++
  (List.finRange S.numV).flatMap fun v => overlapPairPolys R (S.inc v)

/-- Complete-hypergraph polynomial system `Count_m^N` over `[CommRing R]`. -/
noncomputable abbrev countCompletePolySystem (R : Type) [CommRing R] (m N : Nat) :
    List (MvPolynomial (Fin (combLists m N).length) R) :=
  countPolySystem R (completeCountSpec m N)

/-- Cyclic-hypergraph polynomial system `Count_m^N` over `[CommRing R]`. -/
noncomputable abbrev countCyclePolySystem (R : Type) [CommRing R] (m N : Nat)
    (hm : 1 ≤ m) (hN : m ≤ N) :
    List (MvPolynomial (Fin N) R) :=
  countPolySystem R (cycleCountSpec m N hm hN)

/-- Total degree of every vertex counting equation `vertexCountPoly R S v` is at most `1`. -/
theorem polyDeg_vertexCountPoly_le {R : Type} [CommRing R] {m : Nat} (S : UniformCountSpec m)
    (v : Fin S.numV) :
    polyDeg (vertexCountPoly R S v) ≤ 1 := by
  dsimp only [vertexCountPoly, polyDeg]
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · have hsum : polyDeg (∑ e ∈ (S.inc v).toFinset, (MvPolynomial.X e : MvPolynomial (Fin S.numE) R)) ≤
        (S.inc v).toFinset.sup (fun e => polyDeg (MvPolynomial.X e : MvPolynomial (Fin S.numE) R)) :=
      polyDeg_sum_le (S.inc v).toFinset _
    exact le_trans hsum (Finset.sup_le fun e _ => polyDeg_X_le e)
  · change polyDeg (-1 : MvPolynomial (Fin S.numE) R) ≤ 1
    rw [polyDeg_neg]
    change (1 : MvPolynomial (Fin S.numE) R).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_one]
    exact Nat.zero_le 1

/-- Monomial size of `vertexCountPoly R S v` is at most `(S.inc v).length + 1`. -/
theorem polySize_vertexCountPoly_le {R : Type} [CommRing R] {m : Nat} (S : UniformCountSpec m)
    (v : Fin S.numV) :
    polySize (vertexCountPoly R S v) ≤ (S.inc v).length + 1 := by
  dsimp only [vertexCountPoly]
  rw [sub_eq_add_neg]
  refine le_trans (polySize_add_le _ _) ?_
  rw [polySize_neg]
  have h1 : polySize (∑ e ∈ (S.inc v).toFinset, (MvPolynomial.X e : MvPolynomial (Fin S.numE) R)) ≤
      (S.inc v).toFinset.card := by
    calc polySize (∑ e ∈ (S.inc v).toFinset, (MvPolynomial.X e : MvPolynomial (Fin S.numE) R))
        ≤ ∑ e ∈ (S.inc v).toFinset, polySize (MvPolynomial.X e : MvPolynomial (Fin S.numE) R) :=
          polySize_sum_le _ _
      _ ≤ ∑ _e ∈ (S.inc v).toFinset, 1 := Finset.sum_le_sum fun e _ => polySize_X_le e
      _ = (S.inc v).toFinset.card := by simp
  have h2 : polySize (1 : MvPolynomial (Fin S.numE) R) ≤ 1 := by
    simpa only [map_one] using polySize_C_le (R := R) (n := S.numE) (1 : R)
  have hcard : (S.inc v).toFinset.card ≤ (S.inc v).length := List.toFinset_card_le _
  omega

/-- Exact `{0, 1}` semantic equivalence between `countPolySystem R S` and `countCNF S` over
every nontrivial commutative ring `R`. -/
theorem countPolySystem_eval_boolAssign_iff {R : Type} [CommRing R] [Nontrivial R]
    {m : Nat} (S : UniformCountSpec m) (α : Fin S.numE → Bool) :
    (∀ f ∈ countPolySystem R S, MvPolynomial.eval (boolAssign R α) f = 0) ↔
      (countCNF S).eval α = true := by
  rw [countCNF_eval_iff]
  constructor
  · intro hall v
    have hv_eq : MvPolynomial.eval (boolAssign R α) (vertexCountPoly R S v) = 0 :=
      hall _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v)))
    have hno_pair : ∀ (i j : Fin (S.inc v).length), i.val < j.val →
        ¬ (α ((S.inc v).get i) = true ∧ α ((S.inc v).get j) = true) := by
      intro i j hij ⟨hi, hj⟩
      have hmem : MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j) ∈
          countPolySystem R S := by
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
        dsimp only [overlapPairPolys]
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_filterMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩
        simp [hij]
      have hev := hall _ hmem
      simp only [map_mul, MvPolynomial.eval_X, boolAssign, hi, hj, ↓reduceIte, mul_one] at hev
      exact one_ne_zero hev
    have hle1 : (S.inc v).countP α ≤ 1 := by
      have hcard : (S.inc v).countP α =
          (Finset.univ.filter fun i : Fin (S.inc v).length => α ((S.inc v).get i) = true).card := by
        have hmap : S.inc v = (List.finRange (S.inc v).length).map (S.inc v).get := by
          apply List.ext_getElem (by simp); intro i _ _; simp
        conv_lhs => rw [hmap]
        rw [List.countP_map, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext i; simp [List.mem_filter, List.mem_finRange]
      rw [hcard]
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact False.elim (hno_pair i j hlt ⟨hi', hj'⟩)
      · exact Fin.ext heq
      · exact False.elim (hno_pair j i hgt ⟨hj', hi'⟩)
    have hne0 : (S.inc v).countP α ≠ 0 := by
      intro h0
      have hallf : ∀ e ∈ S.inc v, α e = false := fun e he => by
        by_contra ht
        have hpos : 0 < (S.inc v).countP α :=
          List.countP_pos_iff.mpr ⟨e, he, Bool.eq_true_of_not_eq_false ht⟩
        omega
      simp only [vertexCountPoly, map_sub, map_sum, MvPolynomial.eval_X, map_one, boolAssign] at hv_eq
      have hsum0 : (∑ e ∈ (S.inc v).toFinset, if α e = true then (1 : R) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rw [hallf e (List.mem_toFinset.mp he)]
        simp
      rw [hsum0, zero_sub, neg_eq_zero] at hv_eq
      exact one_ne_zero hv_eq
    omega
  · intro h1 f hf
    dsimp only [countPolySystem] at hf
    rcases List.mem_append.mp hf with hv | hov
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
      simp only [vertexCountPoly, map_sub, map_sum, MvPolynomial.eval_X, map_one, boolAssign]
      have hcnt : ((S.inc v).toFinset.filter fun e => α e = true).card = 1 := by
        rw [← h1 v, List.countP_eq_length_filter,
          ← List.toFinset_card_of_nodup ((S.inc_nodup v).filter _)]
        congr 1; ext e; simp [List.mem_filter]
      rw [Finset.sum_boole, hcnt, Nat.cast_one, sub_self]
    · obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hov
      dsimp only [overlapPairPolys] at hfv
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfv
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        have hpair : ¬ (α ((S.inc v).get i) = true ∧ α ((S.inc v).get j) = true) := by
          intro ⟨hαi, hαj⟩
          have hne_ij : (S.inc v).get i ≠ (S.inc v).get j := by
            intro heq
            have hij_eq := (List.Nodup.get_inj_iff (S.inc_nodup v)).mp heq
            omega
          have hsub : ({(S.inc v).get i, (S.inc v).get j} : Finset _) ⊆
              (S.inc v).toFinset.filter (fun e => α e = true) := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _), hαi⟩
            · rw [Finset.mem_singleton.mp he']
              exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem _ _), hαj⟩
          have h2 : 2 ≤ ((S.inc v).toFinset.filter (fun e => α e = true)).card := by
            calc 2 = ({(S.inc v).get i, (S.inc v).get j} : Finset _).card :=
                  (Finset.card_pair hne_ij).symm
              _ ≤ _ := Finset.card_le_card hsub
          have hcnt : ((S.inc v).toFinset.filter fun e => α e = true).card = 1 := by
            rw [← h1 v, List.countP_eq_length_filter,
              ← List.toFinset_card_of_nodup ((S.inc_nodup v).filter _)]
            congr 1; ext e; simp [List.mem_filter]
          omega
        simp only [map_mul, MvPolynomial.eval_X, boolAssign]
        cases ha : α ((S.inc v).get i) <;> cases hb : α ((S.inc v).get j) <;> simp_all
      · simp [hij] at hj

/-- **Unconditional Unsatisfiability of `countPolySystem F S` over Every Field (`countPolySystem_unsat`):**
over any `[Field F]`, whenever `¬ (m ∣ S.numV)`, no assignment `x : Fin S.numE → F` satisfies
`countPolySystem F S` together with the Boolean equations `x e ^ 2 - x e = 0`. -/
theorem countPolySystem_unsat {F : Type} [Field F] {m : Nat} (S : UniformCountSpec m)
    (hndiv : ¬ (m ∣ S.numV)) (x : Fin S.numE → F)
    (hax : ∀ f ∈ countPolySystem F S, MvPolynomial.eval x f = 0)
    (hbool : ∀ e : Fin S.numE, x e ^ 2 - x e = 0) : False := by
  let α : Fin S.numE → Bool := fun e => decide (x e = 1)
  have hx_eq : x = boolAssign F α := by
    funext e
    have hb : x e * (x e - 1) = 0 := by
      have := hbool e; linear_combination this
    rcases mul_eq_zero.mp hb with h0 | h1
    · have hne : x e ≠ 1 := by rw [h0]; exact zero_ne_one
      simp [α, boolAssign, h0, hne]
    · have heq : x e = 1 := sub_eq_zero.mp h1
      simp [α, boolAssign, heq]
  rw [hx_eq] at hax
  have hsat := (countPolySystem_eval_boolAssign_iff S α).mp hax
  have hunsat := countCNF_unsat S hndiv α
  rw [hsat] at hunsat
  cases hunsat

/-- Algebraic identity: summing all vertex equations `vertexCountPoly R S v` yields
`(m : R) * (∑ e, X_e) - (S.numV : R)`. -/
theorem sum_vertexCountPoly_eq {R : Type} [CommRing R] {m : Nat} (S : UniformCountSpec m) :
    (∑ v : Fin S.numV, vertexCountPoly R S v) =
      MvPolynomial.C (m : R) * (∑ e : Fin S.numE, MvPolynomial.X e) - MvPolynomial.C (S.numV : R) := by
  dsimp only [vertexCountPoly]
  rw [Finset.sum_sub_distrib, S.sum_inc_eq_nsmul (fun e => (MvPolynomial.X e : MvPolynomial (Fin S.numE) R))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, map_natCast]

private theorem countPolySystem_getElem_lt {R : Type} [CommRing R] {m : Nat}
    (S : UniformCountSpec m) {k : Nat} (hk : k < S.numV)
    (hlt : k < (countPolySystem R S).length) :
    (countPolySystem R S).get ⟨k, hlt⟩ = vertexCountPoly R S ⟨k, hk⟩ := by
  let lhs := (List.finRange S.numV).map (vertexCountPoly R S)
  let rhs := (List.finRange S.numV).flatMap fun v => overlapPairPolys R (S.inc v)
  let full := lhs ++ rhs
  have h1 : full[k]'(by simpa [full, lhs, rhs, countPolySystem] using hlt) =
      vertexCountPoly R S ⟨k, hk⟩ := by
    dsimp only [full]
    rw [List.getElem_append_left (by simp [lhs, hk])]
    simp [lhs]
  simpa [List.get_eq_getElem, full, lhs, rhs, countPolySystem] using h1

/-- **Degree-`1` Nullstellensatz Refutation in Characteristic Dividing `m`
(`count_m_ns_degree_one_over_char_div_m`):**
over any `[Field F]` with `(m : F) = 0` and `(S.numV : F) ≠ 0` (for example `F = ZMod p` for any
prime `p ∣ m` with `p ∤ S.numV`), `countPolySystem F S` admits an explicit **degree-`≤ 1`**,
zero-Boolean-axiom, linear-size `AlgNSRefutation F`. -/
noncomputable def count_m_ns_degree_one_over_char_div_m {F : Type} [Field F] {m : Nat}
    (S : UniformCountSpec m) (hmF : (m : F) = 0) (hNF : (S.numV : F) ≠ 0) :
    { π : AlgNSRefutation F (countPolySystem F S) //
      π.deg ≤ 1 ∧
      (∀ e : Fin S.numE, π.boolPolys e = 0) ∧
      π.size ≤ (∑ v : Fin S.numV, ((S.inc v).length + 1)) + 1 } := by
  let c : F := -(S.numV : F)⁻¹
  let sys := countPolySystem F S
  let overlapList := (List.finRange S.numV).flatMap fun v => overlapPairPolys F (S.inc v)
  let axP : List (MvPolynomial (Fin S.numE) F) :=
    List.replicate S.numV (MvPolynomial.C c) ++ List.replicate overlapList.length 0
  have haxLen : axP.length = sys.length := by
    simp [axP, sys, countPolySystem, overlapList]
  have hsum_eq :
      (∑ j : Fin sys.length,
        (axP[j.val]'(by rw [haxLen]; exact j.isLt)) * sys[j.val]) +
      (∑ i : Fin S.numE, (0 : MvPolynomial (Fin S.numE) F) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    have hsplit :
        (∑ j : Fin sys.length,
          (axP[j.val]'(by rw [haxLen]; exact j.isLt)) * sys[j.val]) =
        ∑ v : Fin S.numV, MvPolynomial.C c * vertexCountPoly F S v := by
      have hlen_sys : sys.length = S.numV + overlapList.length := by
        simp [sys, countPolySystem, overlapList]
      let eFin : Fin sys.length ≃ Fin (S.numV + overlapList.length) :=
        Fin.castOrderIso hlen_sys |>.toEquiv
      rw [Fintype.sum_equiv eFin _ (fun k : Fin (S.numV + overlapList.length) =>
        if hk : k.val < S.numV then MvPolynomial.C c * vertexCountPoly F S ⟨k.val, hk⟩ else 0)]
      · rw [Fin.sum_univ_add]
        have hright : (∑ k : Fin overlapList.length,
            if hk : (Fin.natAdd S.numV k).val < S.numV then
              MvPolynomial.C c * vertexCountPoly F S ⟨(Fin.natAdd S.numV k).val, hk⟩
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ (S.numV + k.val < S.numV) := by omega
          simp [hnot]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp
      · intro j
        have hval : (eFin j).val = j.val := rfl
        by_cases hj : j.val < S.numV
        · simp only [hval, hj, ↓reduceDIte]
          have h1 : axP[j.val]'(by rw [haxLen]; exact j.isLt) = MvPolynomial.C c := by
            dsimp only [axP]
            rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
          have h2 : sys[j.val] = vertexCountPoly F S ⟨j.val, hj⟩ :=
            by simpa [List.get_eq_getElem, sys] using countPolySystem_getElem_lt (R := F) S hj j.isLt
          rw [h1, h2]
        · simp only [hval, hj, ↓reduceDIte]
          have h1 : axP[j.val]'(by rw [haxLen]; exact j.isLt) = 0 := by
            dsimp only [axP]
            rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          rw [h1, zero_mul]
    rw [hsplit, ← Finset.mul_sum, sum_vertexCountPoly_eq, hmF, map_zero, zero_mul, zero_sub,
      mul_neg, ← map_mul]
    dsimp only [c]
    rw [neg_mul, inv_mul_cancel₀ hNF, map_neg, map_one, neg_neg]
  let π : AlgNSRefutation F sys := ⟨axP, haxLen, fun _ => 0, hsum_eq⟩
  refine ⟨π, ?_, fun _ => rfl, ?_⟩
  · dsimp only [AlgNSRefutation.deg, π]
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun _ _ => by simp)
    by_cases hj : j.val < S.numV
    · have h1 : axP[j.val]'(by rw [haxLen]; exact j.isLt) = MvPolynomial.C c := by
        dsimp only [axP]
        rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
      have h2 : sys[j.val] = vertexCountPoly F S ⟨j.val, hj⟩ :=
        by simpa [List.get_eq_getElem, sys] using countPolySystem_getElem_lt (R := F) S hj j.isLt
      change (let p := axP[j.val]'(by rw [haxLen]; exact j.isLt)
        if p = 0 ∨ sys[j.val] = 0 then 0 else polyDeg p + polyDeg sys[j.val]) ≤ 1
      rw [h1, h2]
      dsimp only
      split_ifs
      · exact Nat.zero_le 1
      · have hdC : polyDeg (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) = 0 :=
          MvPolynomial.totalDegree_C c
        have hdV := polyDeg_vertexCountPoly_le (R := F) S ⟨j.val, hj⟩
        omega
    · have h1 : axP[j.val]'(by rw [haxLen]; exact j.isLt) = 0 := by
        dsimp only [axP]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      simp [h1]
  · dsimp only [AlgNSRefutation.size, π]
    have hbool0 : (∑ i : Fin S.numE, polySize (0 : MvPolynomial (Fin S.numE) F) * 2) = 0 := by
      simp [polySize]
    rw [hbool0, add_zero]
    have hlen_sys : sys.length = S.numV + overlapList.length := by
      simp [sys, countPolySystem, overlapList]
    let eFin : Fin sys.length ≃ Fin (S.numV + overlapList.length) :=
      Fin.castOrderIso hlen_sys |>.toEquiv
    have hsum_sz :
        (∑ j : Fin sys.length,
          polySize (axP[j.val]'(by rw [haxLen]; exact j.isLt)) * polySize sys[j.val]) ≤
        ∑ v : Fin S.numV, ((S.inc v).length + 1) := by
      rw [Fintype.sum_equiv eFin _ (fun k : Fin (S.numV + overlapList.length) =>
        if hk : k.val < S.numV then
          polySize (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) *
            polySize (vertexCountPoly F S ⟨k.val, hk⟩)
        else 0)]
      · rw [Fin.sum_univ_add]
        have hr0 : (∑ k : Fin overlapList.length,
            if hk : (Fin.natAdd S.numV k).val < S.numV then
              polySize (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) *
                polySize (vertexCountPoly F S ⟨(Fin.natAdd S.numV k).val, hk⟩)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hnot : ¬ (S.numV + k.val < S.numV) := by omega
          simp [hnot]
        rw [hr0, add_zero]
        refine Finset.sum_le_sum fun v _ => ?_
        simp only [Fin.val_castAdd, v.isLt, ↓reduceDIte]
        calc polySize (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) *
                polySize (vertexCountPoly F S v)
            ≤ 1 * ((S.inc v).length + 1) :=
              Nat.mul_le_mul (polySize_C_le c) (polySize_vertexCountPoly_le S v)
          _ = (S.inc v).length + 1 := Nat.one_mul _
      · intro j
        have hval : (eFin j).val = j.val := rfl
        by_cases hj : j.val < S.numV
        · simp only [hval, hj, ↓reduceDIte]
          have h1 : axP[j.val]'(by rw [haxLen]; exact j.isLt) = MvPolynomial.C c := by
            dsimp only [axP]
            rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
          have h2 : sys[j.val] = vertexCountPoly F S ⟨j.val, hj⟩ :=
            by simpa [List.get_eq_getElem, sys] using countPolySystem_getElem_lt (R := F) S hj j.isLt
          rw [h1, h2]
        · simp only [hval, hj, ↓reduceDIte]
          have h1 : axP[j.val]'(by rw [haxLen]; exact j.isLt) = 0 := by
            dsimp only [axP]
            rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          rw [h1]; simp [polySize]
    exact Nat.add_le_add_right hsum_sz 1

private theorem pcLinesAux_append_core {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (s₁ s₂ : List (PCStep R n)) :
    pcLinesAux axioms acc (s₁ ++ s₂) = pcLinesAux axioms (pcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s rest ih => simp [pcLinesAux, ih]

private theorem pcLinesAux_length_core {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (steps : List (PCStep R n)) :
    (pcLinesAux axioms acc steps).length = acc.length + steps.length := by
  induction steps generalizing acc with
  | nil => simp [pcLinesAux]
  | cons s rest ih =>
      simp only [pcLinesAux, ih, List.length_append, List.length_singleton, List.length_cons,
        List.length_nil]
      omega

private theorem pcLinesAux_prefix_getD_core {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (acc : List (MvPolynomial (Fin n) R))
    (steps : List (PCStep R n)) {i : Nat} (hi : i < acc.length) :
    (pcLinesAux axioms acc steps).getD i 0 = acc.getD i 0 := by
  induction steps generalizing acc with
  | nil => rfl
  | cons s rest ih =>
      have hi' : i < (acc ++ [pcEvalStep axioms acc s]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [pcLinesAux, ih _ hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private def sumAxiomsPCSteps (F : Type) [CommRing F] (n : Nat) : Nat → List (PCStep F n)
  | 0 => [.lincomb 0 0 0 0]
  | k + 1 => sumAxiomsPCSteps F n k ++ [.axiomStep k, .lincomb 1 (2 * k) 1 (2 * k + 1)]

private theorem sumAxiomsPCSteps_length (F : Type) [CommRing F] (n : Nat) :
    ∀ k : Nat, (sumAxiomsPCSteps F n k).length = 2 * k + 1
  | 0 => rfl
  | k + 1 => by
      simp only [sumAxiomsPCSteps, List.length_append, sumAxiomsPCSteps_length F n k,
        List.length_cons, List.length_nil]
      omega

private theorem sumAxiomsPCSteps_spec {F : Type} [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F))
    (hdeg : ∀ f ∈ axioms, polyDeg f ≤ 1) :
    ∀ (k : Nat) (hk : k ≤ axioms.length),
      let ls := pcLines axioms (sumAxiomsPCSteps F n k)
      ls.length = 2 * k + 1 ∧
      ls.getD (2 * k) 0 = ∑ j : Fin k, axioms[j.val]'(Nat.lt_of_lt_of_le j.isLt hk) ∧
      ∀ p ∈ ls, polyDeg p ≤ 1
  | 0, _ => by
      dsimp only [sumAxiomsPCSteps, pcLines, pcLinesAux, pcEvalStep]
      simp [polyDeg]
  | k + 1, hk => by
      have hk' : k ≤ axioms.length := Nat.le_of_succ_le hk
      have ih := sumAxiomsPCSteps_spec axioms hdeg k hk'
      dsimp only at ih ⊢
      let prev := pcLines axioms (sumAxiomsPCSteps F n k)
      have hlen_p : prev.length = 2 * k + 1 := ih.1
      have hlast_p : prev.getD (2 * k) 0 =
          ∑ j : Fin k, axioms[j.val]'(Nat.lt_of_lt_of_le j.isLt hk') := ih.2.1
      have hdeg_p : ∀ p ∈ prev, polyDeg p ≤ 1 := ih.2.2
      have hrun : pcLines axioms (sumAxiomsPCSteps F n (k + 1)) =
          prev ++ [axioms[k], (∑ j : Fin k, axioms[j.val]'(Nat.lt_of_lt_of_le j.isLt hk')) + axioms[k]] := by
        dsimp only [pcLines, sumAxiomsPCSteps]
        rw [pcLinesAux_append_core]
        change pcLinesAux axioms prev [.axiomStep k, .lincomb 1 (2 * k) 1 (2 * k + 1)] = _
        dsimp only [pcLinesAux, pcEvalStep]
        have hax_k : axioms.getD k 0 = axioms[k] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        rw [hax_k]
        have hg1 : (prev ++ [axioms[k]]).getD (2 * k) 0 = prev.getD (2 * k) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * k < prev.length)]
        have hg2 : (prev ++ [axioms[k]]).getD (2 * k + 1) 0 = axioms[k] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : prev.length ≤ 2 * k + 1)]
          simp [hlen_p]
        rw [hg1, hg2, hlast_p, one_smul, one_smul, List.append_assoc]
        rfl
      rw [hrun]
      refine ⟨by simp [hlen_p]; omega, ?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : prev.length ≤ 2 * (k + 1))]
        have hidx : 2 * (k + 1) - prev.length = 1 := by omega
        rw [hidx]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        rw [Fin.sum_univ_castSucc]
        rfl
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hdeg_p p hp1
        · rcases List.mem_cons.mp hp2 with rfl | hp3
          · exact hdeg _ (List.getElem_mem hk)
          · rw [List.mem_singleton.mp hp3]
            have hd1 : polyDeg (∑ j : Fin k, axioms[j.val]'(Nat.lt_of_lt_of_le j.isLt hk')) ≤ 1 := by
              rw [← hlast_p]
              have hmem : prev.getD (2 * k) 0 ∈ prev := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : 2 * k < prev.length), Option.getD_some]
                exact List.getElem_mem _
              exact hdeg_p _ hmem
            have hd2 : polyDeg axioms[k] ≤ 1 := hdeg _ (List.getElem_mem hk)
            exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hd1 hd2)

/-- **Degree-`1` Polynomial Calculus Refutation in Characteristic Dividing `m`
(`count_m_pc_degree_one_over_char_div_m`):**
over any `[Field F]` with `(m : F) = 0` and `(S.numV : F) ≠ 0`, `countPolySystem F S` admits an
explicit **degree-`≤ 1`** `PCProof F` of length `2 * S.numV + 2`. -/
noncomputable def count_m_pc_degree_one_over_char_div_m {F : Type} [Field F] {m : Nat}
    (S : UniformCountSpec m) (hmF : (m : F) = 0) (hNF : (S.numV : F) ≠ 0) :
    { π : PCProof F (countPolySystem F S) //
      π.deg ≤ 1 ∧ π.steps.length = 2 * S.numV + 2 } := by
  let c : F := -(S.numV : F)⁻¹
  let sys := countPolySystem F S
  let vax := (List.finRange S.numV).map (vertexCountPoly F S)
  have hsys_len : S.numV ≤ sys.length := by simp [sys, countPolySystem]
  have hrun_eq : pcLines sys (sumAxiomsPCSteps F S.numE S.numV) =
      pcLines vax (sumAxiomsPCSteps F S.numE S.numV) := by
    have hgen : ∀ k ≤ S.numV, ∀ acc,
        pcLinesAux sys acc (sumAxiomsPCSteps F S.numE k) =
        pcLinesAux vax acc (sumAxiomsPCSteps F S.numE k) := by
      intro k
      induction k with
      | zero => intro _ acc; rfl
      | succ k ih =>
          intro hk acc
          dsimp only [sumAxiomsPCSteps]
          rw [pcLinesAux_append_core, pcLinesAux_append_core, ih (by omega) acc]
          dsimp only [pcLinesAux, pcEvalStep]
          have hax : sys.getD k 0 = vax.getD k 0 := by
            have hk_v : k < vax.length := by simp [vax]; omega
            have hk_s : k < sys.length := Nat.lt_of_lt_of_le (by omega : k < S.numV) hsys_len
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hk_s, List.getElem?_eq_getElem hk_v,
              Option.getD_some, Option.getD_some]
            have hget := countPolySystem_getElem_lt (R := F) S (by omega : k < S.numV) hk_s
            change sys.get ⟨k, hk_s⟩ = vertexCountPoly F S ⟨k, by omega⟩ at hget
            rw [List.get_eq_getElem] at hget
            rw [hget]
            simp [vax]
          rw [hax]
    exact hgen S.numV (le_refl _) []
  have hv_all_deg : ∀ f ∈ vax, polyDeg f ≤ 1 := by
    intro f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    exact polyDeg_vertexCountPoly_le S v
  have hspec := sumAxiomsPCSteps_spec vax hv_all_deg S.numV (by simp [vax])
  dsimp only at hspec
  rw [← hrun_eq] at hspec
  let steps := sumAxiomsPCSteps F S.numE S.numV ++ [.lincomb c (2 * S.numV) 0 0]
  have hfull : pcLines sys steps =
      pcLines sys (sumAxiomsPCSteps F S.numE S.numV) ++ [1] := by
    dsimp only [pcLines, steps]
    rw [pcLinesAux_append_core]
    dsimp only [pcLinesAux, pcEvalStep]
    rw [zero_smul, add_zero]
    change pcLines sys (sumAxiomsPCSteps F S.numE S.numV) ++
      [c • (pcLines sys (sumAxiomsPCSteps F S.numE S.numV)).getD (2 * S.numV) 0] =
      pcLines sys (sumAxiomsPCSteps F S.numE S.numV) ++ [1]
    rw [hspec.2.1]
    have hsum_v : (∑ j : Fin S.numV, vax[j.val]'(by simp [vax])) =
        ∑ v : Fin S.numV, vertexCountPoly F S v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [vax]
    rw [hsum_v, sum_vertexCountPoly_eq, hmF, map_zero, zero_mul, zero_sub,
      MvPolynomial.smul_eq_C_mul, mul_neg, ← map_mul]
    dsimp only [c]
    rw [neg_mul, inv_mul_cancel₀ hNF, map_neg, map_one, neg_neg]
  let π : PCProof F sys :=
    { steps := steps
      last_one := by rw [hfull, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl }
  refine ⟨π, ?_, by simp [π, steps, sumAxiomsPCSteps_length]⟩
  dsimp only [PCProof.deg, π]
  rw [hfull]
  have hfold : ∀ (xs : List Nat) (a : Nat), a ≤ 1 → (∀ x ∈ xs, x ≤ 1) → xs.foldl max a ≤ 1 := by
    intro xs
    induction xs with
    | nil => intro a ha _; exact ha
    | cons x rest ih =>
        intro a ha hall
        exact ih (max a x) (max_le ha (hall x List.mem_cons_self))
          (fun y hy => hall y (List.mem_cons_of_mem _ hy))
  refine hfold _ 0 (Nat.zero_le 1) fun d hd => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact hspec.2.2 p hp1
  · rw [List.mem_singleton.mp hp2]
    change (1 : MvPolynomial (Fin S.numE) F).totalDegree ≤ 1
    rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1

/-- Exact polynomial bridge from coverage + pairwise disjointness clauses to the linear equation:
`1 - ∑_{e ∈ es} X_e` equals `clausePoly R (es.map (⟨·, true⟩))` plus an explicit combination of the
pairwise overlap polynomials `X_{e_i} * X_{e_j}` (`i < j`). -/
theorem one_sub_sum_eq_clausePoly_add_pairs {R : Type} [CommRing R] {n : Nat} :
    ∀ (es : List (Fin n)),
      ∃ (Q : Fin es.length → Fin es.length → MvPolynomial (Fin n) R),
        (∀ i j, polyDeg (Q i j) + 2 ≤ max 2 es.length ∧ polySize (Q i j) ≤ 2 ^ es.length) ∧
        1 - (es.map fun e => (MvPolynomial.X e : MvPolynomial (Fin n) R)).sum =
          clausePoly R (es.map fun e => (⟨e, true⟩ : Lit n)) +
            ∑ i : Fin es.length, ∑ j : Fin es.length,
              if i.val < j.val then Q i j * (MvPolynomial.X (es.get i) * MvPolynomial.X (es.get j))
              else 0
  | [] => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [clausePoly]⟩
  | e :: rest => by
      obtain ⟨Q0, hQ0_bd, hQ0_eq⟩ := one_sub_sum_eq_clausePoly_add_pairs (R := R) rest
      let P_rest : MvPolynomial (Fin n) R :=
        clausePoly R (rest.map fun e' => (⟨e', true⟩ : Lit n))
      let Q : Fin (e :: rest).length → Fin (e :: rest).length → MvPolynomial (Fin n) R :=
        fun i j =>
          if hlt : i.val < j.val then
            if hi : i.val = 0 then -1
            else
              let i' : Fin rest.length := ⟨i.val - 1, by
                have hilt := i.isLt; simp only [List.length_cons] at hilt; omega⟩
              let j' : Fin rest.length := ⟨j.val - 1, by
                have hjlt := j.isLt; simp only [List.length_cons] at hjlt; omega⟩
              (1 - MvPolynomial.X e) * Q0 i' j'
          else 0
      refine ⟨Q, ?_, ?_⟩
      · intro i j
        dsimp only [Q]
        split_ifs with hlt hi
        · refine ⟨?_, ?_⟩
          · rw [polyDeg_neg]
            change (1 : MvPolynomial (Fin n) R).totalDegree + 2 ≤ max 2 (e :: rest).length
            rw [MvPolynomial.totalDegree_one]; omega
          · rw [polySize_neg]
            have h1 : polySize (1 : MvPolynomial (Fin n) R) ≤ 1 := by
              simpa only [map_one] using polySize_C_le (R := R) (n := n) (1 : R)
            exact le_trans h1 Nat.one_le_two_pow
        · let i' : Fin rest.length := ⟨i.val - 1, by
            have hilt := i.isLt; simp only [List.length_cons] at hilt; omega⟩
          let j' : Fin rest.length := ⟨j.val - 1, by
            have hjlt := j.isLt; simp only [List.length_cons] at hjlt; omega⟩
          have hb1 := (hQ0_bd i' j').1
          have hb2 := (hQ0_bd i' j').2
          have hd1 : polyDeg (1 - MvPolynomial.X e : MvPolynomial (Fin n) R) ≤ 1 := by
            simpa [litPoly] using polyDeg_litPoly_le R (⟨e, true⟩ : Lit n)
          have hs1 : polySize (1 - MvPolynomial.X e : MvPolynomial (Fin n) R) ≤ 2 := by
            simpa [litPoly] using polySize_litPoly_le R (⟨e, true⟩ : Lit n)
          have hj_lt := j.isLt
          simp only [List.length_cons] at hj_lt
          have hr2 : 2 ≤ rest.length := by omega
          refine ⟨?_, ?_⟩
          · have hmul := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X e) (Q0 i' j')
            dsimp only [polyDeg, i', j'] at hd1 hb1 hmul ⊢
            simp only [List.length_cons]
            omega
          · calc polySize ((1 - MvPolynomial.X e) * Q0 i' j')
                ≤ polySize (1 - MvPolynomial.X e : MvPolynomial (Fin n) R) * polySize (Q0 i' j') :=
                  polySize_mul_le _ _
              _ ≤ 2 * 2 ^ rest.length := Nat.mul_le_mul hs1 hb2
              _ = 2 ^ (e :: rest).length := by simp [Nat.pow_succ, Nat.mul_comm]
        · refine ⟨by simp [polyDeg], by simp [polySize]⟩
      · -- Algebraic identity via `Fin.sum_univ_succ` over `Fin (rest.length + 1)`:
        have hlist_sum : ∀ (xs : List (Fin n)),
            (xs.map fun x => (MvPolynomial.X x : MvPolynomial (Fin n) R)).sum =
              ∑ j : Fin xs.length, MvPolynomial.X (xs.get j) := by
          intro xs
          induction xs with
          | nil => simp
          | cons a as ihas =>
              rw [List.map_cons, List.sum_cons, ihas]
              change MvPolynomial.X a + ∑ j : Fin as.length, MvPolynomial.X (as.get j) =
                ∑ j : Fin (as.length + 1), MvPolynomial.X ((a :: as).get j)
              rw [Fin.sum_univ_succ]
              rfl
        have hsum_split :
            (∑ i : Fin (e :: rest).length, ∑ j : Fin (e :: rest).length,
              if i.val < j.val then Q i j * (MvPolynomial.X ((e :: rest).get i) *
                MvPolynomial.X ((e :: rest).get j))
              else 0) =
            -(MvPolynomial.X e * (rest.map fun e' => (MvPolynomial.X e' : MvPolynomial (Fin n) R)).sum) +
            (1 - MvPolynomial.X e) *
              (∑ i' : Fin rest.length, ∑ j' : Fin rest.length,
                if i'.val < j'.val then Q0 i' j' * (MvPolynomial.X (rest.get i') *
                  MvPolynomial.X (rest.get j'))
                else 0) := by
          change (∑ i : Fin (rest.length + 1), ∑ j : Fin (rest.length + 1),
            if i.val < j.val then Q i j * (MvPolynomial.X ((e :: rest).get i) *
              MvPolynomial.X ((e :: rest).get j))
            else 0) = _
          rw [Fin.sum_univ_succ]
          congr 1
          · rw [Fin.sum_univ_succ]
            have h00 : (if (0 : Fin (rest.length + 1)).val < (0 : Fin (rest.length + 1)).val then
                Q 0 0 * (MvPolynomial.X ((e :: rest).get 0) * MvPolynomial.X ((e :: rest).get 0))
                else 0) = 0 := by simp
            rw [h00, zero_add, hlist_sum rest, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hj0 : (0 : Nat) < (Fin.succ j').val := Nat.succ_pos _
            have hne0 : (Fin.succ j').val ≠ 0 := Nat.succ_ne_zero _
            simp only [Fin.val_zero, hj0, ↓reduceIte, Q, hne0, ↓reduceDIte]
            have hget0 : (e :: rest).get 0 = e := rfl
            have hgetj : (e :: rest).get j'.succ = rest.get j' := rfl
            rw [hget0, hgetj]; ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Fin.sum_univ_succ]
            have hi0 : ¬ ((Fin.succ i').val < (0 : Fin (rest.length + 1)).val) := by simp
            simp only [hi0, ↓reduceIte, zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => ?_
            by_cases hij : i'.val < j'.val
            · have hij' : (Fin.succ i').val < (Fin.succ j').val := Nat.succ_lt_succ hij
              have hni : (Fin.succ i').val ≠ 0 := Nat.succ_ne_zero _
              have hnj : (Fin.succ j').val ≠ 0 := Nat.succ_ne_zero _
              simp only [hij, hij', ↓reduceIte, Q, hni, hnj, ↓reduceDIte]
              have hfi : (⟨(Fin.succ i').val - 1, by
                  have hilt := i'.isLt; simp only [Fin.val_succ]; omega⟩ :
                  Fin rest.length) = i' := Fin.ext (Nat.succ_sub_one _)
              have hfj : (⟨(Fin.succ j').val - 1, by
                  have hjlt := j'.isLt; simp only [Fin.val_succ]; omega⟩ :
                  Fin rest.length) = j' := Fin.ext (Nat.succ_sub_one _)
              rw [hfi, hfj]
              have hgi : (e :: rest).get i'.succ = rest.get i' := rfl
              have hgj : (e :: rest).get j'.succ = rest.get j' := rfl
              rw [hgi, hgj, mul_assoc]
            · have hij' : ¬ ((Fin.succ i').val < (Fin.succ j').val) :=
                fun h => hij (Nat.lt_of_succ_lt_succ h)
              simp [hij, hij']
        rw [hsum_split]
        have hcl_cons : clausePoly R ((e :: rest).map fun e' => (⟨e', true⟩ : Lit n)) =
            (1 - MvPolynomial.X e) * P_rest := by
          simp [clausePoly, litPoly, P_rest]
        have hQ0_rew :
            (∑ i' : Fin rest.length, ∑ j' : Fin rest.length,
              if i'.val < j'.val then Q0 i' j' * (MvPolynomial.X (rest.get i') *
                MvPolynomial.X (rest.get j'))
              else 0) =
            (1 - (rest.map fun e' => (MvPolynomial.X e' : MvPolynomial (Fin n) R)).sum) - P_rest := by
          dsimp only [P_rest]; linear_combination -hQ0_eq
        rw [hcl_cons, hQ0_rew, List.map_cons, List.sum_cons]
        ring

private theorem sum_map_eq_toFinset_sum {R : Type} [CommRing R] {n : Nat}
    {es : List (Fin n)} (hnd : es.Nodup) :
    (es.map fun e => (MvPolynomial.X e : MvPolynomial (Fin n) R)).sum =
      ∑ e ∈ es.toFinset, MvPolynomial.X e := by
  induction es with
  | nil => simp
  | cons a rest ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

/-- **Polynomial-Size Bounded-Degree CNF `AlgNS` Refutation in Characteristic Dividing `m`
(`countCNF_algNS_poly_over_char_div_m`):**
for any `UniformCountSpec m` with maximum vertex degree `≤ Δ`, over any `[Field F]` with
`(m : F) = 0` and `(S.numV : F) ≠ 0`, `(countCNF S).map (clausePoly F)` admits an explicit
`AlgNSRefutation F` of degree `≤ max 2 Δ` and monomial size `≤ S.numV * (Δ ^ 2 + 2) * 2 ^ Δ + 1`. -/
theorem countCNF_algNS_poly_over_char_div_m {F : Type} [Field F] {m Δ : Nat}
    (S : UniformCountSpec m) (hΔ : ∀ v : Fin S.numV, (S.inc v).length ≤ Δ)
    (hmF : (m : F) = 0) (hNF : (S.numV : F) ≠ 0) :
    ∃ π : AlgNSRefutation F ((countCNF S).map (clausePoly F)),
      π.deg ≤ max 2 Δ ∧
      π.size ≤ S.numV * (Δ ^ 2 + 2) * 2 ^ Δ + 1 := by
  let c : F := (S.numV : F)⁻¹
  -- For each vertex `v`, pick multipliers `Qv` for `modPExactlyOneClauses (S.inc v)`:
  have hex : ∀ v : Fin S.numV,
      ∃ (Q : Fin (S.inc v).length → Fin (S.inc v).length → MvPolynomial (Fin S.numE) F),
        (∀ i j, polyDeg (Q i j) + 2 ≤ max 2 (S.inc v).length ∧
          polySize (Q i j) ≤ 2 ^ (S.inc v).length) ∧
        - vertexCountPoly F S v =
          clausePoly F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE)) +
            ∑ i : Fin (S.inc v).length, ∑ j : Fin (S.inc v).length,
              if i.val < j.val then
                Q i j * (MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j))
              else 0 := by
    intro v
    obtain ⟨Q, hbd, heq⟩ := one_sub_sum_eq_clausePoly_add_pairs (R := F) (S.inc v)
    refine ⟨Q, hbd, ?_⟩
    rw [← heq, sum_map_eq_toFinset_sum (S.inc_nodup v)]
    dsimp only [vertexCountPoly]; ring
  choose Qof hQbd hQeq using hex
  -- Define multipliers aligned with `modPPartitionCNF S.toModPPartitionSpec`:
  let blockPolys (v : Fin S.numV) : List (MvPolynomial (Fin S.numE) F) :=
    MvPolynomial.C c ::
      ((List.finRange (S.inc v).length).flatMap fun i =>
        (List.finRange (S.inc v).length).filterMap fun j =>
          if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none)
  let axP : List (MvPolynomial (Fin S.numE) F) := (List.finRange S.numV).flatMap blockPolys
  have hblk_len : ∀ v : Fin S.numV,
      (blockPolys v).length = (modPExactlyOneClauses (S.inc v)).length := by
    intro v
    dsimp only [blockPolys, modPExactlyOneClauses]
    simp only [List.length_cons, List.length_flatMap]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    have hfm : ∀ (js : List (Fin (S.inc v).length)),
        (js.filterMap fun j => if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).length =
        (js.filterMap fun j => if i.val < j.val then
          some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE) else none).length := by
      intro js
      induction js with
      | nil => rfl
      | cons j rest ih =>
          simp only [List.filterMap_cons]
          by_cases h : i.val < j.val
          · simp only [h, ↓reduceIte, List.length_cons, ih]
          · simp only [h, ↓reduceIte, ih]
    exact hfm (List.finRange (S.inc v).length)
  have haxLen : axP.length = ((countCNF S).map (clausePoly F)).length := by
    rw [List.length_map]
    dsimp only [axP, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec]
    rw [List.length_flatMap, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun v _ => hblk_len v)
  -- Helper zip-sum identity across flatMap blocks:
  have hzip_sum : ∀ {α : Type} [AddCommMonoid α] (f : MvPolynomial (Fin S.numE) F → Clause S.numE → α)
      (vs : List (Fin S.numV)),
      (((vs.flatMap blockPolys).zip (vs.flatMap fun v => modPExactlyOneClauses (S.inc v))).map
        (fun p => f p.1 p.2)).sum =
      (vs.map fun v => (((blockPolys v).zip (modPExactlyOneClauses (S.inc v))).map
        (fun p => f p.1 p.2)).sum).sum := by
    intro α _ f vs
    induction vs with
    | nil => rfl
    | cons v rest ih =>
        simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
        rw [List.zip_append (hblk_len v), List.map_append, List.sum_append, ih]
  have hfin_eq_zip : ∀ {α : Type} [AddCommMonoid α]
      (f : MvPolynomial (Fin S.numE) F → MvPolynomial (Fin S.numE) F → α)
      (l₁ l₂ : List (MvPolynomial (Fin S.numE) F)) (hl : l₁.length = l₂.length),
      (∑ j : Fin l₂.length, f (l₁[j.val]'(by rw [hl]; exact j.isLt)) l₂[j.val]) =
      ((l₁.zip l₂).map fun p => f p.1 p.2).sum := by
    intro α _ f l₁ l₂ hl
    induction l₁ generalizing l₂ with
    | nil =>
        cases l₂ with
        | nil => simp
        | cons _ _ => simp at hl
    | cons a as ih =>
        cases l₂ with
        | nil => simp at hl
        | cons b bs =>
            simp only [List.length_cons] at hl ⊢
            rw [Fin.sum_univ_succ, List.zip_cons_cons, List.map_cons, List.sum_cons]
            congr 1
            exact ih bs (by omega)
  have hblock_zip_pair : ∀ (v : Fin S.numV) {α : Type} [AddCommMonoid α]
      (g : MvPolynomial (Fin S.numE) F → MvPolynomial (Fin S.numE) F → α)
      (hg0 : ∀ x, g 0 x = 0),
      (((blockPolys v).zip ((modPExactlyOneClauses (S.inc v)).map (clausePoly F))).map
        fun p => g p.1 p.2).sum =
      g (MvPolynomial.C c) (clausePoly F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE))) +
      ∑ i : Fin (S.inc v).length, ∑ j : Fin (S.inc v).length,
        if i.val < j.val then
          g (MvPolynomial.C c * Qof v i j)
            (MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j))
        else 0 := by
    intro v α _ g _
    dsimp only [blockPolys, modPExactlyOneClauses]
    rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    congr 1
    rw [List.map_flatMap]
    have hinner : ∀ (is : List (Fin (S.inc v).length)),
        (((is.flatMap fun i =>
            (List.finRange (S.inc v).length).filterMap fun j =>
              if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).zip
          (is.flatMap fun i =>
            ((List.finRange (S.inc v).length).filterMap fun j =>
              if i.val < j.val then
                some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE)
              else none).map (clausePoly F))).map (fun p => g p.1 p.2)).sum =
        (is.map fun i => ∑ j : Fin (S.inc v).length,
          if i.val < j.val then
            g (MvPolynomial.C c * Qof v i j)
              (MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j))
          else 0).sum := by
      intro is
      induction is with
      | nil => rfl
      | cons i rest ih =>
          have hlen_i :
              ((List.finRange (S.inc v).length).filterMap fun j =>
                if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).length =
              (((List.finRange (S.inc v).length).filterMap fun j =>
                if i.val < j.val then
                  some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE)
                else none).map (clausePoly F)).length := by
            rw [List.length_map]
            have hfm : ∀ (js : List (Fin (S.inc v).length)),
                (js.filterMap fun j => if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).length =
                (js.filterMap fun j => if i.val < j.val then
                  some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE) else none).length := by
              intro js; induction js with
              | nil => rfl
              | cons j r ihr =>
                  simp only [List.filterMap_cons]
                  by_cases h : i.val < j.val <;> simp only [h, ↓reduceIte, List.length_cons, ihr]
            exact hfm (List.finRange _)
          simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
          rw [List.zip_append hlen_i, List.map_append, List.sum_append, ih]
          congr 1
          have hjs : ∀ (js : List (Fin (S.inc v).length)),
              (((js.filterMap fun j => if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).zip
                ((js.filterMap fun j => if i.val < j.val then
                  some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE) else none).map
                  (clausePoly F))).map (fun p => g p.1 p.2)).sum =
              (js.map fun j => if i.val < j.val then
                g (MvPolynomial.C c * Qof v i j)
                  (MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j))
                else 0).sum := by
            intro js
            induction js with
            | nil => rfl
            | cons j r ihr =>
                simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
                by_cases h : i.val < j.val
                · simp only [h, ↓reduceIte, List.map_cons, List.zip_cons_cons, List.sum_cons, ihr]
                  congr 1
                  simp [clausePoly, litPoly]
                · simp only [h, ↓reduceIte, zero_add, ihr]
          rw [hjs (List.finRange (S.inc v).length)]
          have hfin_sum : ∀ (xs : List (Fin (S.inc v).length)) (f : Fin (S.inc v).length → α),
              xs.Nodup → (xs.map f).sum = ∑ j ∈ xs.toFinset, f j := by
            intro xs f hnd
            induction xs with
            | nil => simp
            | cons x r ihr =>
                rw [List.nodup_cons] at hnd
                rw [List.map_cons, List.sum_cons, List.toFinset_cons,
                  Finset.sum_insert (by simp [hnd.1]), ihr hnd.2]
          rw [hfin_sum _ _ (List.nodup_finRange _)]
          congr 1; ext j; simp [List.mem_finRange]
    rw [hinner (List.finRange (S.inc v).length)]
    have hfin_sum : ∀ (xs : List (Fin (S.inc v).length)) (f : Fin (S.inc v).length → α),
        xs.Nodup → (xs.map f).sum = ∑ i ∈ xs.toFinset, f i := by
      intro xs f hnd
      induction xs with
      | nil => simp
      | cons x r ihr =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simp [hnd.1]), ihr hnd.2]
    rw [hfin_sum _ _ (List.nodup_finRange _)]
    congr 1; ext i; simp [List.mem_finRange]
  let cnfPolys := (countCNF S).map (clausePoly F)
  have hsum_eq :
      (∑ j : Fin cnfPolys.length,
        (axP[j.val]'(by rw [haxLen]; exact j.isLt)) * cnfPolys[j.val]) +
      (∑ i : Fin S.numE, (0 : MvPolynomial (Fin S.numE) F) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = 1 := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rw [hfin_eq_zip (· * ·) axP cnfPolys haxLen]
    have hzip_map :
        ((axP.zip ((countCNF S).map (clausePoly F))).map fun p => p.1 * p.2).sum =
        ((axP.zip (countCNF S)).map fun p => p.1 * clausePoly F p.2).sum := by
      have hgen : ∀ (l₁ : List (MvPolynomial (Fin S.numE) F)) (l₂ : List (Clause S.numE)),
          ((l₁.zip (l₂.map (clausePoly F))).map fun p => p.1 * p.2) =
          ((l₁.zip l₂).map fun p => p.1 * clausePoly F p.2) := by
        intro l₁ l₂
        induction l₁ generalizing l₂ with
        | nil => simp
        | cons a as ih =>
            cases l₂ with
            | nil => simp
            | cons b bs => simp [ih]
      rw [hgen]
    rw [hzip_map]
    dsimp only [axP, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec]
    rw [hzip_sum (fun p cl => p * clausePoly F cl) (List.finRange S.numV)]
    have hblk_val : ∀ v : Fin S.numV,
        (((blockPolys v).zip (modPExactlyOneClauses (S.inc v))).map fun p => p.1 * clausePoly F p.2).sum =
        MvPolynomial.C c * (- vertexCountPoly F S v) := by
      intro v
      have hgen : ∀ (l₁ : List (MvPolynomial (Fin S.numE) F)) (l₂ : List (Clause S.numE)),
          ((l₁.zip l₂).map fun p => p.1 * clausePoly F p.2) =
          ((l₁.zip (l₂.map (clausePoly F))).map fun p => p.1 * p.2) := by
        intro l₁ l₂; induction l₁ generalizing l₂ with
        | nil => simp
        | cons a as ih => cases l₂ <;> simp [ih]
      rw [hgen, hblock_zip_pair v (· * ·) (fun _ => zero_mul _), hQeq v, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.val < j.val
      · simp [hij, mul_assoc]
      · simp [hij]
    have hmap_eq : ((List.finRange S.numV).map fun v =>
        (((blockPolys v).zip (modPExactlyOneClauses (S.inc v))).map fun p => p.1 * clausePoly F p.2).sum) =
        ((List.finRange S.numV).map fun v => MvPolynomial.C c * (- vertexCountPoly F S v)) :=
      List.map_congr_left fun v _ => hblk_val v
    rw [hmap_eq]
    have hfin_sum : ∀ (xs : List (Fin S.numV)) (f : Fin S.numV → MvPolynomial (Fin S.numE) F),
        xs.Nodup → (xs.map f).sum = ∑ v ∈ xs.toFinset, f v := by
      intro xs f hnd; induction xs with
      | nil => simp
      | cons x r ihr =>
          rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (by simp [hnd.1]), ihr hnd.2]
    rw [hfin_sum _ _ (List.nodup_finRange _)]
    have huniv : (List.finRange S.numV).toFinset = Finset.univ := by ext v; simp [List.mem_finRange]
    rw [huniv, ← Finset.mul_sum, Finset.sum_neg_distrib, sum_vertexCountPoly_eq, hmF, map_zero,
      zero_mul, zero_sub, neg_neg, ← map_mul]
    dsimp only [c]
    rw [inv_mul_cancel₀ hNF, map_one]
  let π : AlgNSRefutation F cnfPolys :=
    ⟨axP, haxLen, fun _ => 0, hsum_eq⟩
  refine ⟨π, ?_, ?_⟩
  · -- Degree bound `≤ max 2 Δ`
    dsimp only [AlgNSRefutation.deg, π]
    refine max_le (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun _ _ => by simp)
    have hmem_zip : (axP[j.val]'(by rw [haxLen]; exact j.isLt),
        cnfPolys[j.val]) ∈ axP.zip cnfPolys := by
      have h1 := List.getElem_mem (l := axP.zip cnfPolys) (n := j.val)
        (by rw [List.length_zip, haxLen, min_self]; exact j.isLt)
      rwa [List.getElem_zip] at h1
    have hzip_mem_blk : ∀ (vs : List (Fin S.numV)) (pair : _ × _),
        pair ∈ (vs.flatMap blockPolys).zip ((vs.flatMap fun v => modPExactlyOneClauses (S.inc v)).map (clausePoly F)) →
        ∃ v ∈ vs, pair ∈ (blockPolys v).zip ((modPExactlyOneClauses (S.inc v)).map (clausePoly F)) := by
      intro vs pair hp
      induction vs with
      | nil => simp at hp
      | cons v rest ih =>
          simp only [List.flatMap_cons, List.map_append] at hp
          rw [List.zip_append (by rw [List.length_map]; exact hblk_len v)] at hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact ⟨v, List.mem_cons_self, h1⟩
          · obtain ⟨w, hw, hpw⟩ := ih h2
            exact ⟨w, List.mem_cons_of_mem _ hw, hpw⟩
    obtain ⟨v, _, hpair_v⟩ := hzip_mem_blk (List.finRange S.numV) _ hmem_zip
    dsimp only [blockPolys, modPExactlyOneClauses] at hpair_v
    rw [List.map_cons, List.zip_cons_cons] at hpair_v
    rcases List.mem_cons.mp hpair_v with hhead | htail
    · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hhead
      rw [hp1, hp2]
      split_ifs
      · exact Nat.zero_le _
      · have hd1 : polyDeg (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) = 0 :=
          MvPolynomial.totalDegree_C c
        have hd2 := polyDeg_clausePoly_le F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE))
        rw [List.length_map] at hd2
        have hvΔ := hΔ v
        omega
    · -- Pair term `(C c * Qof v i j, X_{e_i} * X_{e_j})`
      have hmem_pair : ∀ (is : List (Fin (S.inc v).length)) (pair : _ × _),
          pair ∈ (is.flatMap fun i =>
              (List.finRange (S.inc v).length).filterMap fun j =>
                if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).zip
            ((is.flatMap fun i =>
              (List.finRange (S.inc v).length).filterMap fun j =>
                if i.val < j.val then
                  some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE)
                else none).map (clausePoly F)) →
          ∃ i j : Fin (S.inc v).length,
            pair = (MvPolynomial.C c * Qof v i j,
              MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j)) := by
        intro is pair hp
        induction is with
        | nil => simp at hp
        | cons i rest ih =>
            have hlen_i :
                ((List.finRange (S.inc v).length).filterMap fun j =>
                  if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).length =
                (((List.finRange (S.inc v).length).filterMap fun j =>
                  if i.val < j.val then
                    some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE)
                  else none).map (clausePoly F)).length := by
              rw [List.length_map]
              have hfm : ∀ (js : List (Fin (S.inc v).length)),
                  (js.filterMap fun j => if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).length =
                  (js.filterMap fun j => if i.val < j.val then
                    some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE) else none).length := by
                intro js; induction js with
                | nil => rfl
                | cons j r ihr =>
                    simp only [List.filterMap_cons]
                    by_cases h : i.val < j.val <;> simp only [h, ↓reduceIte, List.length_cons, ihr]
              exact hfm _
            simp only [List.flatMap_cons, List.map_append] at hp
            rw [List.zip_append hlen_i] at hp
            rcases List.mem_append.mp hp with h1 | h2
            · have hjs : ∀ (js : List (Fin (S.inc v).length)),
                  pair ∈ (js.filterMap fun j =>
                      if i.val < j.val then some (MvPolynomial.C c * Qof v i j) else none).zip
                    ((js.filterMap fun j =>
                      if i.val < j.val then
                        some ([⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] : Clause S.numE)
                      else none).map (clausePoly F)) →
                  ∃ j : Fin (S.inc v).length,
                    pair = (MvPolynomial.C c * Qof v i j,
                      MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j)) := by
                intro js hjp
                induction js with
                | nil => simp at hjp
                | cons j r ihr =>
                    simp only [List.filterMap_cons] at hjp
                    by_cases h : i.val < j.val
                    · simp only [h, ↓reduceIte, List.map_cons, List.zip_cons_cons] at hjp
                      rcases List.mem_cons.mp hjp with rfl | hrest
                      · exact ⟨j, by simp [clausePoly, litPoly]⟩
                      · exact ihr hrest
                    · simp only [h, ↓reduceIte] at hjp
                      exact ihr hjp
              obtain ⟨j, hj⟩ := hjs _ h1
              exact ⟨i, j, hj⟩
            · exact ih h2
      obtain ⟨i, j, hpij⟩ := hmem_pair (List.finRange (S.inc v).length) _ htail
      obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpij
      rw [hp1, hp2]
      split_ifs
      · exact Nat.zero_le _
      · have hd1 : polyDeg (MvPolynomial.C c * Qof v i j) ≤ polyDeg (Qof v i j) := by
          have := MvPolynomial.totalDegree_mul (MvPolynomial.C c) (Qof v i j)
          rw [MvPolynomial.totalDegree_C, zero_add] at this
          exact this
        have hd2 : polyDeg (MvPolynomial.X ((S.inc v).get i) *
            MvPolynomial.X ((S.inc v).get j) : MvPolynomial (Fin S.numE) F) ≤ 2 := by
          have h1 := MvPolynomial.totalDegree_mul
            (MvPolynomial.X ((S.inc v).get i) : MvPolynomial (Fin S.numE) F)
            (MvPolynomial.X ((S.inc v).get j))
          have hx1 := polyDeg_X_le (R := F) ((S.inc v).get i)
          have hx2 := polyDeg_X_le (R := F) ((S.inc v).get j)
          dsimp only [polyDeg] at hx1 hx2 ⊢
          omega
        have hbd := (hQbd v i j).1
        have hvΔ := hΔ v
        omega
  · -- Size bound `≤ S.numV * (Δ ^ 2 + 2) * 2 ^ Δ + 1`
    dsimp only [AlgNSRefutation.size, π]
    have hbool0 : (∑ i : Fin S.numE, polySize (0 : MvPolynomial (Fin S.numE) F) * 2) = 0 := by
      simp [polySize]
    rw [hbool0, add_zero]
    rw [hfin_eq_zip (fun p q => polySize p * polySize q) axP ((countCNF S).map (clausePoly F)) haxLen]
    have hzip_map :
        ((axP.zip ((countCNF S).map (clausePoly F))).map fun p => polySize p.1 * polySize p.2).sum =
        ((axP.zip (countCNF S)).map fun p => polySize p.1 * polySize (clausePoly F p.2)).sum := by
      have hgen : ∀ (l₁ : List (MvPolynomial (Fin S.numE) F)) (l₂ : List (Clause S.numE)),
          ((l₁.zip (l₂.map (clausePoly F))).map fun p => polySize p.1 * polySize p.2) =
          ((l₁.zip l₂).map fun p => polySize p.1 * polySize (clausePoly F p.2)) := by
        intro l₁ l₂; induction l₁ generalizing l₂ with
        | nil => simp
        | cons a as ih => cases l₂ <;> simp [ih]
      rw [hgen]
    rw [hzip_map]
    dsimp only [axP, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec]
    rw [hzip_sum (fun p cl => polySize p * polySize (clausePoly F cl)) (List.finRange S.numV),
      list_sum_map_finRange_eq_finset]
    have hblk_sz : ∀ v : Fin S.numV,
        (((blockPolys v).zip (modPExactlyOneClauses (S.inc v))).map
          fun p => polySize p.1 * polySize (clausePoly F p.2)).sum ≤ (Δ ^ 2 + 2) * 2 ^ Δ := by
      intro v
      have hgen : ∀ (l₁ : List (MvPolynomial (Fin S.numE) F)) (l₂ : List (Clause S.numE)),
          ((l₁.zip l₂).map fun p => polySize p.1 * polySize (clausePoly F p.2)) =
          ((l₁.zip (l₂.map (clausePoly F))).map fun p => polySize p.1 * polySize p.2) := by
        intro l₁ l₂; induction l₁ generalizing l₂ with
        | nil => simp
        | cons a as ih => cases l₂ <;> simp [ih]
      rw [hgen, hblock_zip_pair v (fun p q => polySize p * polySize q) (fun _ => by simp [polySize])]
      have hvΔ := hΔ v
      have hpow : 2 ^ (S.inc v).length ≤ 2 ^ Δ := Nat.pow_le_pow_right (by decide) hvΔ
      have h1 : polySize (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) *
          polySize (clausePoly F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE))) ≤ 2 * 2 ^ Δ := by
        have hcl := polySize_clausePoly_le F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE))
        rw [List.length_map] at hcl
        calc polySize (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) *
                polySize (clausePoly F ((S.inc v).map fun e => (⟨e, true⟩ : Lit S.numE)))
            ≤ 1 * 2 ^ (S.inc v).length := Nat.mul_le_mul (polySize_C_le c) hcl
          _ ≤ 2 * 2 ^ Δ := by omega
      have h2 : (∑ i : Fin (S.inc v).length, ∑ j : Fin (S.inc v).length,
          if i.val < j.val then
            polySize (MvPolynomial.C c * Qof v i j) *
              polySize (MvPolynomial.X ((S.inc v).get i) *
                MvPolynomial.X ((S.inc v).get j) : MvPolynomial (Fin S.numE) F)
          else 0) ≤ Δ ^ 2 * 2 ^ Δ := by
        have hterm : ∀ i j : Fin (S.inc v).length,
            (if i.val < j.val then
              polySize (MvPolynomial.C c * Qof v i j) *
                polySize (MvPolynomial.X ((S.inc v).get i) *
                  MvPolynomial.X ((S.inc v).get j) : MvPolynomial (Fin S.numE) F)
            else 0) ≤ 2 ^ Δ := by
          intro i j
          split_ifs
          · have hsz1 : polySize (MvPolynomial.C c * Qof v i j) ≤ 2 ^ Δ := by
              calc polySize (MvPolynomial.C c * Qof v i j)
                  ≤ polySize (MvPolynomial.C c : MvPolynomial (Fin S.numE) F) * polySize (Qof v i j) :=
                    polySize_mul_le _ _
                _ ≤ 1 * 2 ^ (S.inc v).length := Nat.mul_le_mul (polySize_C_le c) (hQbd v i j).2
                _ ≤ 2 ^ Δ := by omega
            have hsz2 : polySize (MvPolynomial.X ((S.inc v).get i) *
                MvPolynomial.X ((S.inc v).get j) : MvPolynomial (Fin S.numE) F) ≤ 1 := by
              calc polySize (MvPolynomial.X ((S.inc v).get i) *
                    MvPolynomial.X ((S.inc v).get j) : MvPolynomial (Fin S.numE) F)
                  ≤ polySize (MvPolynomial.X ((S.inc v).get i) : MvPolynomial (Fin S.numE) F) *
                      polySize (MvPolynomial.X ((S.inc v).get j) : MvPolynomial (Fin S.numE) F) :=
                    polySize_mul_le _ _
                _ ≤ 1 * 1 := Nat.mul_le_mul (polySize_X_le _) (polySize_X_le _)
                _ = 1 := Nat.one_mul 1
            calc polySize (MvPolynomial.C c * Qof v i j) * _ ≤ 2 ^ Δ * 1 := Nat.mul_le_mul hsz1 hsz2
              _ = 2 ^ Δ := Nat.mul_one _
          · exact Nat.zero_le _
        calc (∑ i : Fin (S.inc v).length, ∑ j : Fin (S.inc v).length,
                if i.val < j.val then
                  polySize (MvPolynomial.C c * Qof v i j) *
                    polySize (MvPolynomial.X ((S.inc v).get i) * MvPolynomial.X ((S.inc v).get j))
                else 0)
            ≤ ∑ _i : Fin (S.inc v).length, ∑ _j : Fin (S.inc v).length, 2 ^ Δ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
          _ = ((S.inc v).length * (S.inc v).length) * 2 ^ Δ := by
              simp [Nat.mul_assoc]
          _ ≤ (Δ * Δ) * 2 ^ Δ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hvΔ hvΔ)
          _ = Δ ^ 2 * 2 ^ Δ := by rw [Nat.pow_two]
      have hadd := Nat.add_le_add h1 h2
      have hrw : 2 * 2 ^ Δ + Δ ^ 2 * 2 ^ Δ = (Δ ^ 2 + 2) * 2 ^ Δ := by ring
      omega
    have htot : (∑ v : Fin S.numV,
        (((blockPolys v).zip (modPExactlyOneClauses (S.inc v))).map
          fun p => polySize p.1 * polySize (clausePoly F p.2)).sum) ≤
        S.numV * ((Δ ^ 2 + 2) * 2 ^ Δ) := by
      calc _ ≤ ∑ _v : Fin S.numV, (Δ ^ 2 + 2) * 2 ^ Δ := Finset.sum_le_sum fun v _ => hblk_sz v
        _ = S.numV * ((Δ ^ 2 + 2) * 2 ^ Δ) := by simp
    have hassoc : S.numV * ((Δ ^ 2 + 2) * 2 ^ Δ) = S.numV * (Δ ^ 2 + 2) * 2 ^ Δ := by ring
    omega

/-- Specialization to bounded-degree cyclic `countCycleCNF m N` in characteristic dividing `m`:
yields explicit linear-size `AlgNS` refutation of degree `≤ max 2 m`. -/
theorem countCycleCNF_algNS_poly_over_char_div_m {F : Type} [Field F] {m N : Nat}
    (hm : 1 ≤ m) (hN : m ≤ N) (hmF : (m : F) = 0) (hNF : (N : F) ≠ 0) :
    ∃ π : AlgNSRefutation F ((countCycleCNF m N hm hN).map (clausePoly F)),
      π.deg ≤ max 2 m ∧
      π.size ≤ N * (m ^ 2 + 2) * 2 ^ m + 1 :=
  countCNF_algNS_poly_over_char_div_m (cycleCountSpec m N hm hN)
    (fun _ => by simp [cycleCountSpec]) hmF hNF

/-! ## Section 4: `Count_2^{2k+1}` ↔ Odd-Clique Tseitin (`K_{2k+1}`) & `fOntoPhpCNF` Embedding -/

/-- Ordered edge pair `(u, v)` (`u < v`) of the complete graph `K_N` represented by an edge
index of `completeCountSpec 2 N`. -/
noncomputable def edgeOfPair {N : Nat} (u v : Fin N) (huv : u.val < v.val) :
    Fin (combLists 2 N).length :=
  (existsUnique_combEdgeSet 2 N {u, v} (Finset.card_pair (fun h => by
    have := congrArg Fin.val h; omega))).choose

/-- `combEdgeSet 2 N (edgeOfPair u v huv) = {u, v}`. -/
theorem combEdgeSet_edgeOfPair {N : Nat} (u v : Fin N) (huv : u.val < v.val) :
    combEdgeSet 2 N (edgeOfPair u v huv) = {u, v} :=
  (existsUnique_combEdgeSet 2 N {u, v} (Finset.card_pair (fun h => by
    have := congrArg Fin.val h; omega))).choose_spec.1

/-- **Exact `Count_2^{2k+1}` ↔ Odd-Clique Tseitin (`K_{2k+1}`) Equivalence
(`count2_complete_odd_clique_equiv`):**
1. The variables of `Count_2^{2k+1}` are in exact bijection with the `Nat.choose (2k + 1) 2`
   unordered edges `{u, v}` (`u < v`) of the complete graph `K_{2k+1}`.
2. Over `ZMod 2`, every vertex equation `vertexCountPoly (ZMod 2) (completeCountSpec 2 (2k + 1)) v`
   equals the odd-charge Tseitin parity equation `(∑_{e ∋ v} X_e) + 1`.
3. Every Boolean assignment satisfying `countCompleteCNF 2 (2k + 1)` satisfies every odd-degree
   Tseitin parity constraint on `K_{2k+1}`. -/
theorem count2_complete_odd_clique_equiv (k : Nat) :
    (combLists 2 (2 * k + 1)).length = Nat.choose (2 * k + 1) 2 ∧
    (∀ e : Fin (combLists 2 (2 * k + 1)).length,
      ∃! p : { q : Fin (2 * k + 1) × Fin (2 * k + 1) // q.1.val < q.2.val },
        combEdgeSet 2 (2 * k + 1) e = {p.val.1, p.val.2}) ∧
    (∀ v : Fin (2 * k + 1),
      vertexCountPoly (ZMod 2) (completeCountSpec 2 (2 * k + 1)) v =
        (∑ e ∈ (completeInc 2 (2 * k + 1) v).toFinset, MvPolynomial.X e) + 1) ∧
    (∀ α : Fin (combLists 2 (2 * k + 1)).length → Bool,
      (countCompleteCNF 2 (2 * k + 1)).eval α = true →
      ∀ v : Fin (2 * k + 1), (completeInc 2 (2 * k + 1) v).countP α % 2 = 1) := by
  refine ⟨combLists_length 2 (2 * k + 1), ?_, ?_, ?_⟩
  · intro e
    have hm : (combLists 2 (2 * k + 1)).get e ∈ combLists 2 (2 * k + 1) := List.get_mem _ e
    have hlen : ((combLists 2 (2 * k + 1)).get e).length = 2 := combLists_elem_length hm
    have hsort := combLists_elem_sorted hm
    cases hlst : (combLists 2 (2 * k + 1)).get e with
    | nil => rw [hlst] at hlen; simp at hlen
    | cons u rest =>
        cases rest with
        | nil => rw [hlst] at hlen; simp at hlen
        | cons v rest' =>
            cases rest' with
            | cons _ _ => rw [hlst] at hlen; simp at hlen
            | nil =>
                rw [hlst, List.pairwise_cons] at hsort
                have huv : u.val < v.val := hsort.1 v List.mem_cons_self
                refine ⟨⟨(u, v), huv⟩, ?_, ?_⟩
                · dsimp only [combEdgeSet]
                  rw [hlst]; simp
                · rintro ⟨⟨u', v'⟩, hu'v'⟩ heq
                  have hset : ({u', v'} : Finset _) = {u, v} := by
                    rw [← heq]; dsimp only [combEdgeSet]; rw [hlst]; simp
                  have hu'm : u' ∈ ({u, v} : Finset _) := by rw [← hset]; simp
                  have hv'm : v' ∈ ({u, v} : Finset _) := by rw [← hset]; simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'm hv'm
                  rcases hu'm with rfl | rfl <;> rcases hv'm with rfl | rfl
                  · exact absurd hu'v' (lt_irrefl _)
                  · rfl
                  · exact absurd (lt_trans huv hu'v') (lt_irrefl _)
                  · exact absurd hu'v' (lt_irrefl _)
  · intro v
    dsimp only [vertexCountPoly, completeCountSpec]
    have hneg1 : (-1 : MvPolynomial (Fin (combLists 2 (2 * k + 1)).length) (ZMod 2)) = 1 := by
      have h1 : (-1 : ZMod 2) = 1 := by decide
      rw [← map_one MvPolynomial.C, ← map_neg, h1]
    rw [sub_eq_add_neg, hneg1]
  · intro α hsat v
    have h1 := (countCNF_eval_iff (completeCountSpec 2 (2 * k + 1)) α).mp hsat v
    dsimp only [completeCountSpec] at h1
    rw [h1]

private theorem php_hole_idx_lt {m n : Nat} (hm : 2 ≤ m) (r : Fin (m - 1)) (j : Fin n) :
    n + 1 + r.val * n + j.val < m * n + 1 := by
  have hr : r.val + 1 ≤ m - 1 := r.isLt
  have h1 : (r.val + 1) * n ≤ (m - 1) * n := Nat.mul_le_mul_right n hr
  have h2 : (r.val + 1) * n = r.val * n + n := by ring
  have h3 : (m - 1) * n + n = m * n := by
    rw [Nat.sub_mul, Nat.one_mul]
    have hnm : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hj := j.isLt
  omega

/-- Canonical `m`-element hyperedge `{p_i, h_{1, j}, ..., h_{m-1, j}}` inside `Fin (m * n + 1)`
embedding the `PHP` variable `(i, j)` (`i : Fin (n + 1)`, `j : Fin n`) into `Count_m^{m·n + 1}`. -/
def phpCountEdgeSet (m n : Nat) (hm : 2 ≤ m) (i : Fin (n + 1)) (j : Fin n) :
    Finset (Fin (m * n + 1)) :=
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
  let p_v : Fin (m * n + 1) := ⟨i.val, by nlinarith [i.isLt]⟩
  let holeSet : Finset (Fin (m * n + 1)) :=
    (Finset.univ : Finset (Fin (m - 1))).image fun r =>
      ⟨n + 1 + r.val * n + j.val, php_hole_idx_lt hm r j⟩
  insert p_v holeSet

/-- Every embedded `PHP` hyperedge `phpCountEdgeSet m n hm i j` has exact cardinality `m`. -/
theorem phpCountEdgeSet_card (m n : Nat) (hm : 2 ≤ m) (i : Fin (n + 1)) (j : Fin n) :
    (phpCountEdgeSet m n hm i j).card = m := by
  dsimp only [phpCountEdgeSet]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := j.isLt; omega)
  have hnot_mem : (⟨i.val, by nlinarith [i.isLt]⟩ : Fin (m * n + 1)) ∉
      (Finset.univ : Finset (Fin (m - 1))).image (fun r =>
        (⟨n + 1 + r.val * n + j.val, php_hole_idx_lt hm r j⟩ : Fin (m * n + 1))) := by
    intro hmem
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hmem
    have hv := congrArg Fin.val hr
    dsimp only at hv
    have hi := i.isLt
    omega
  have hinj : Function.Injective (fun r : Fin (m - 1) =>
      (⟨n + 1 + r.val * n + j.val, php_hole_idx_lt hm r j⟩ : Fin (m * n + 1))) := by
    intro r₁ r₂ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have hmul : r₁.val * n = r₂.val * n := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn_pos hmul)
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Hyperedge index in `completeCountSpec m (m * n + 1)` corresponding to `(i, j)`. -/
noncomputable def phpCountEdgeIdx (m n : Nat) (hm : 2 ≤ m) (i : Fin (n + 1)) (j : Fin n) :
    Fin (combLists m (m * n + 1)).length :=
  (existsUnique_combEdgeSet m (m * n + 1) (phpCountEdgeSet m n hm i j)
    (phpCountEdgeSet_card m n hm i j)).choose

/-- `combEdgeSet` of `phpCountEdgeIdx m n hm i j` equals `phpCountEdgeSet m n hm i j`. -/
theorem combEdgeSet_phpCountEdgeIdx (m n : Nat) (hm : 2 ≤ m) (i : Fin (n + 1)) (j : Fin n) :
    combEdgeSet m (m * n + 1) (phpCountEdgeIdx m n hm i j) = phpCountEdgeSet m n hm i j :=
  (existsUnique_combEdgeSet m (m * n + 1) (phpCountEdgeSet m n hm i j)
    (phpCountEdgeSet_card m n hm i j)).choose_spec.1

/-- Distinct `(i, j)` pairs produce distinct `phpCountEdgeSet`s. -/
theorem phpCountEdgeSet_inj (m n : Nat) (hm : 2 ≤ m)
    {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : phpCountEdgeSet m n hm i₁ j₁ = phpCountEdgeSet m n hm i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by have := j₁.isLt; omega)
  have hi_mem : (⟨i₁.val, by nlinarith [i₁.isLt]⟩ : Fin (m * n + 1)) ∈
      phpCountEdgeSet m n hm i₂ j₂ := by
    rw [← h]; exact Finset.mem_insert_self _ _
  have hi_eq : i₁ = i₂ := by
    dsimp only [phpCountEdgeSet] at hi_mem
    rcases Finset.mem_insert.mp hi_mem with heq | himg
    · have hv := congrArg Fin.val heq; exact Fin.ext hv
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp himg
      have hv := congrArg Fin.val hr
      dsimp only at hv
      have := i₁.isLt; omega
  have hj_mem : (⟨n + 1 + 0 * n + j₁.val, by
      have hj := j₁.isLt; nlinarith⟩ : Fin (m * n + 1)) ∈
      phpCountEdgeSet m n hm i₂ j₂ := by
    rw [← h]
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
  have hj_eq : j₁ = j₂ := by
    dsimp only [phpCountEdgeSet] at hj_mem
    rcases Finset.mem_insert.mp hj_mem with heq | himg
    · have hv := congrArg Fin.val heq
      dsimp only at hv
      have := i₂.isLt; omega
    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp himg
      have hv := congrArg Fin.val hr
      dsimp only at hv
      have h1 : j₁.val = r.val * n + j₂.val := by omega
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hr0 : r.val = 0 := by
        by_contra hrne
        have : n ≤ r.val * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hrne)
        omega
      exact Fin.ext (by rw [hr0, Nat.zero_mul, Nat.zero_add] at h1; exact h1)
  exact ⟨hi_eq, hj_eq⟩

/-- `phpCountEdgeIdx m n hm` is injective on `Fin (n + 1) × Fin n`. -/
theorem phpCountEdgeIdx_inj (m n : Nat) (hm : 2 ≤ m)
    {i₁ i₂ : Fin (n + 1)} {j₁ j₂ : Fin n}
    (h : phpCountEdgeIdx m n hm i₁ j₁ = phpCountEdgeIdx m n hm i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hs := congrArg (combEdgeSet m (m * n + 1)) h
  rw [combEdgeSet_phpCountEdgeIdx, combEdgeSet_phpCountEdgeIdx] at hs
  exact phpCountEdgeSet_inj m n hm hs

/-- Partial inverse variable restriction map from `countCompleteCNF m (m * n + 1)` to
`fOntoPhpCNF n`: maps `phpCountEdgeIdx m n hm i j ↦ some (phpVar n i j)` and every other
`m`-hyperedge to `none` (fixed to `false`). -/
noncomputable def countToPhpVarMap (m n : Nat) (hm : 2 ≤ m)
    (e : Fin (combLists m (m * n + 1)).length) : Option (Fin ((n + 1) * n)) :=
  if h : ∃ p : Fin (n + 1) × Fin n, phpCountEdgeIdx m n hm p.1 p.2 = e then
    some (phpVar n h.choose.1 h.choose.2)
  else none

/-- `countToPhpVarMap` sends `phpCountEdgeIdx m n hm i j` to `some (phpVar n i j)`. -/
theorem countToPhpVarMap_phpCountEdgeIdx (m n : Nat) (hm : 2 ≤ m)
    (i : Fin (n + 1)) (j : Fin n) :
    countToPhpVarMap m n hm (phpCountEdgeIdx m n hm i j) = some (phpVar n i j) := by
  dsimp only [countToPhpVarMap]
  have hex : ∃ p : Fin (n + 1) × Fin n, phpCountEdgeIdx m n hm p.1 p.2 = phpCountEdgeIdx m n hm i j :=
    ⟨(i, j), rfl⟩
  simp only [hex, ↓reduceDIte]
  obtain ⟨hi, hj⟩ := phpCountEdgeIdx_inj m n hm hex.choose_spec
  rw [hi, hj]

/-- Lift a Boolean assignment `β` of `fOntoPhpCNF n` to `countCompleteCNF m (m * n + 1)` by setting
all non-`PHP` hyperedges to `false`. -/
noncomputable def liftPhpToCount (m n : Nat) (hm : 2 ≤ m) (β : Fin ((n + 1) * n) → Bool)
    (e : Fin (combLists m (m * n + 1)).length) : Bool :=
  match countToPhpVarMap m n hm e with
  | some v => β v
  | none => false

/-- Exact `PHP`-to-`Count_m^{m·n + 1}` clause restriction theorem
(`countCompleteCNF_restrict_to_fOntoPhp`):
for every `m ≥ 2` and `n ≥ 1`, under the restriction `countToPhpVarMap m n hm` (setting non-`PHP`
edges to `false`), EVERY clause `c ∈ countCompleteCNF m (m * n + 1)` satisfies one of:
1. `c` is a vertex coverage clause at pigeon `i` whose surviving literals are a permutation of
   `pigeonClause n i` (`∈ phpCNF n ⊆ fOntoPhpCNF n`),
2. `c` is a vertex coverage clause at hole-copy `(r, j)` whose surviving literals are a permutation
   of `ontoHoleClause n j` (`∈ fOntoPhpCNF n`),
3. `c` is a disjointness 2-clause `[¬e₁, ¬e₂]` with at least one `e_k` fixed to `false`
   (`countToPhpVarMap = none`, hence tautologically satisfied), or
4. `c` is a disjointness 2-clause between two distinct `PHP` edges sharing a vertex, hence equal
   (up to literal swap) to a `phpInjectivityClause` or `pigeonFuncClause` in `fOntoPhpCNF n`. -/
theorem countCompleteCNF_restrict_to_fOntoPhp (m n : Nat) (hm : 2 ≤ m) (hn : 1 ≤ n)
    {c : Clause (combLists m (m * n + 1)).length} (hc : c ∈ countCompleteCNF m (m * n + 1)) :
    (∃ l ∈ c, l.sign = false ∧ countToPhpVarMap m n hm l.var = none) ∨
    (∃ c' ∈ fOntoPhpCNF n,
      (∀ l' ∈ c', ∃ l ∈ c, countToPhpVarMap m n hm l.var = some l'.var ∧ l.sign = l'.sign) ∧
      (∀ l ∈ c, ∀ v, countToPhpVarMap m n hm l.var = some v → (⟨v, l.sign⟩ : Lit ((n + 1) * n)) ∈ c')) := by
  dsimp only [countCompleteCNF, countCNF, modPPartitionCNF, UniformCountSpec.toModPPartitionSpec,
    completeCountSpec] at hc
  obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
  dsimp only [modPExactlyOneClauses] at hcv
  rcases List.mem_cons.mp hcv with rfl | hpairs
  · -- Vertex coverage clause at vertex `v : Fin (m * n + 1)`:
    right
    by_cases hv : v.val < n + 1
    · -- Pigeon vertex `i = ⟨v.val, hv⟩`:
      let i : Fin (n + 1) := ⟨v.val, hv⟩
      refine ⟨phpTotalityClause n i, ?_, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (phpTotalityClause_mem_phpCNF n i))
      · intro l' hl'
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl'
        refine ⟨⟨phpCountEdgeIdx m n hm i j, true⟩, ?_, countToPhpVarMap_phpCountEdgeIdx m n hm i j, rfl⟩
        refine List.mem_map.mpr ⟨phpCountEdgeIdx m n hm i j, ?_, rfl⟩
        rw [mem_completeInc_iff, combEdgeSet_phpCountEdgeIdx]
        exact Finset.mem_insert_self _ _
      · intro l hl u hu
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
        dsimp only [countToPhpVarMap] at hu
        split_ifs at hu with hex
        have hp_eq := Option.some.inj hu
        have hv_mem : v ∈ phpCountEdgeSet m n hm hex.choose.1 hex.choose.2 := by
          rw [← combEdgeSet_phpCountEdgeIdx, hex.choose_spec]
          exact (mem_completeInc_iff m (m * n + 1) v e).mp he
        have hi_eq : hex.choose.1 = i := by
          dsimp only [phpCountEdgeSet] at hv_mem
          rcases Finset.mem_insert.mp hv_mem with h1 | h2
          · have h1v := congrArg Fin.val h1; exact Fin.ext h1v.symm
          · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h2
            have := congrArg Fin.val hr; dsimp only at this; omega
        rw [← hp_eq, hi_eq]
        exact List.mem_map.mpr ⟨hex.choose.2, List.mem_finRange _, rfl⟩
    · -- Hole vertex `v.val = n + 1 + r * n + j`:
      let off := v.val - (n + 1)
      let r_val := off / n
      let j_val := off % n
      have hj_lt : j_val < n := Nat.mod_lt off (by omega)
      have hr_lt : r_val < m - 1 := by
        have hv_lt := v.isLt
        have hm1 : (m - 1) * n = m * n - n := by rw [Nat.sub_mul, Nat.one_mul]
        have hnm : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
        have h1 : off < (m - 1) * n := by omega
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
      let j : Fin n := ⟨j_val, hj_lt⟩
      let r : Fin (m - 1) := ⟨r_val, hr_lt⟩
      have hv_decomp : v.val = n + 1 + r.val * n + j.val := by
        have hdm := Nat.div_add_mod off n
        have : r.val * n + j.val = off := by
          dsimp only [r, j, r_val, j_val]; rw [Nat.mul_comm]; exact hdm
        dsimp only [off] at this; omega
      refine ⟨ontoHoleClause n j, ?_, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
      · intro l' hl'
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl'
        refine ⟨⟨phpCountEdgeIdx m n hm i j, true⟩, ?_, countToPhpVarMap_phpCountEdgeIdx m n hm i j, rfl⟩
        refine List.mem_map.mpr ⟨phpCountEdgeIdx m n hm i j, ?_, rfl⟩
        rw [mem_completeInc_iff, combEdgeSet_phpCountEdgeIdx]
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Fin.ext hv_decomp.symm⟩)
      · intro l hl u hu
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
        dsimp only [countToPhpVarMap] at hu
        split_ifs at hu with hex
        have hp_eq := Option.some.inj hu
        have hv_mem : v ∈ phpCountEdgeSet m n hm hex.choose.1 hex.choose.2 := by
          rw [← combEdgeSet_phpCountEdgeIdx, hex.choose_spec]
          exact (mem_completeInc_iff m (m * n + 1) v e).mp he
        have hj_eq : hex.choose.2 = j := by
          dsimp only [phpCountEdgeSet] at hv_mem
          rcases Finset.mem_insert.mp hv_mem with h1 | h2
          · have := congrArg Fin.val h1; dsimp only at this; have := hex.choose.1.isLt; omega
          · obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp h2
            have hval := congrArg Fin.val hr'; dsimp only at hval
            have hmod : (r'.val * n + hex.choose.2.val) % n = (r.val * n + j.val) % n := by
              congr 1; omega
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt hex.choose.2.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
            exact Fin.ext hmod
        rw [← hp_eq, hj_eq]
        exact List.mem_map.mpr ⟨hex.choose.1, List.mem_finRange _, rfl⟩
  · -- Pairwise disjointness 2-clause `[⟨e₁, false⟩, ⟨e₂, false⟩]` at vertex `v`:
    obtain ⟨idx₁, _, hi₁⟩ := List.mem_flatMap.mp hpairs
    obtain ⟨idx₂, _, hi₂⟩ := List.mem_filterMap.mp hi₁
    by_cases hij : idx₁.val < idx₂.val
    · simp only [hij, ↓reduceIte, Option.some.injEq] at hi₂
      subst hi₂
      let e₁ := (completeInc m (m * n + 1) v).get idx₁
      let e₂ := (completeInc m (m * n + 1) v).get idx₂
      have he₁_ne_e₂ : e₁ ≠ e₂ := by
        intro heq
        have hnd : (completeInc m (m * n + 1) v).Nodup := (List.nodup_finRange _).filter _
        have := (List.Nodup.get_inj_iff hnd).mp heq
        omega
      cases hm1 : countToPhpVarMap m n hm e₁ with
      | none => exact Or.inl ⟨⟨e₁, false⟩, List.mem_cons_self, rfl, hm1⟩
      | some u₁ =>
          cases hm2 : countToPhpVarMap m n hm e₂ with
          | none => exact Or.inl ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl, hm2⟩
          | some u₂ =>
              right
              have hdecode : ∀ (e : Fin (combLists m (m * n + 1)).length) (u : Fin ((n + 1) * n)),
                  countToPhpVarMap m n hm e = some u →
                  ∃ (i : Fin (n + 1)) (j : Fin n),
                    phpCountEdgeIdx m n hm i j = e ∧ phpVar n i j = u := by
                intro e u hmu
                dsimp only [countToPhpVarMap] at hmu
                split_ifs at hmu with hex
                exact ⟨hex.choose.1, hex.choose.2, hex.choose_spec, Option.some.inj hmu⟩
              obtain ⟨i₁, j₁, he1_eq, hu1_eq⟩ := hdecode e₁ u₁ hm1
              obtain ⟨i₂, j₂, he2_eq, hu2_eq⟩ := hdecode e₂ u₂ hm2
              have hv1 : v ∈ phpCountEdgeSet m n hm i₁ j₁ := by
                rw [← combEdgeSet_phpCountEdgeIdx, he1_eq]
                exact (mem_completeInc_iff m (m * n + 1) v e₁).mp (List.get_mem _ idx₁)
              have hv2 : v ∈ phpCountEdgeSet m n hm i₂ j₂ := by
                rw [← combEdgeSet_phpCountEdgeIdx, he2_eq]
                exact (mem_completeInc_iff m (m * n + 1) v e₂).mp (List.get_mem _ idx₂)
              have hpair_ne : ¬ (i₁ = i₂ ∧ j₁ = j₂) := by
                rintro ⟨rfl, rfl⟩
                exact he₁_ne_e₂ (he1_eq.symm.trans he2_eq)
              by_cases hvp : v.val < n + 1
              · -- Shared pigeon vertex `i₁ = i₂`, distinct holes `j₁ ≠ j₂` → `pigeonFuncClause`
                have hi_eq : i₁ = i₂ := by
                  have hget : ∀ (i : Fin (n + 1)) (j : Fin n), v ∈ phpCountEdgeSet m n hm i j → i.val = v.val := by
                    intro i j hvmem
                    dsimp only [phpCountEdgeSet] at hvmem
                    rcases Finset.mem_insert.mp hvmem with h1 | h2
                    · exact (congrArg Fin.val h1).symm
                    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h2
                      have := congrArg Fin.val hr; dsimp only at this; omega
                  exact Fin.ext ((hget i₁ j₁ hv1).trans (hget i₂ j₂ hv2).symm)
                subst hi_eq
                have hj_ne : j₁ ≠ j₂ := fun hj => hpair_ne ⟨rfl, hj⟩
                rcases lt_or_gt_of_ne (fun h => hj_ne (Fin.ext h)) with hlt | hgt
                · refine ⟨pigeonFuncClause n i₁ j₁ j₂, ?_, ?_, ?_⟩
                  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i₁, List.mem_finRange _,
                      List.mem_flatMap.mpr ⟨j₁, List.mem_finRange _,
                        List.mem_map.mpr ⟨j₂, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt⟩, rfl⟩⟩⟩)
                  · intro l' hl'
                    rcases List.mem_cons.mp hl' with rfl | hl'2
                    · exact ⟨⟨e₁, false⟩, List.mem_cons_self, by rw [hm1, hu1_eq], rfl⟩
                    · rw [List.mem_singleton.mp hl'2]
                      exact ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hm2, hu2_eq], rfl⟩
                  · intro l hl u hu
                    rcases List.mem_cons.mp hl with rfl | hl2
                    · rw [hm1] at hu; rw [← Option.some.inj hu, ← hu1_eq]; exact List.mem_cons_self
                    · rw [List.mem_singleton.mp hl2] at hu ⊢
                      rw [hm2] at hu; rw [← Option.some.inj hu, ← hu2_eq]
                      exact List.mem_cons_of_mem _ List.mem_cons_self
                · refine ⟨pigeonFuncClause n i₁ j₂ j₁, ?_, ?_, ?_⟩
                  · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i₁, List.mem_finRange _,
                      List.mem_flatMap.mpr ⟨j₂, List.mem_finRange _,
                        List.mem_map.mpr ⟨j₁, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hgt⟩, rfl⟩⟩⟩)
                  · intro l' hl'
                    rcases List.mem_cons.mp hl' with rfl | hl'2
                    · exact ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hm2, hu2_eq], rfl⟩
                    · rw [List.mem_singleton.mp hl'2]
                      exact ⟨⟨e₁, false⟩, List.mem_cons_self, by rw [hm1, hu1_eq], rfl⟩
                  · intro l hl u hu
                    rcases List.mem_cons.mp hl with rfl | hl2
                    · rw [hm1] at hu; rw [← Option.some.inj hu, ← hu1_eq]
                      exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rw [List.mem_singleton.mp hl2] at hu ⊢
                      rw [hm2] at hu; rw [← Option.some.inj hu, ← hu2_eq]; exact List.mem_cons_self
              · -- Shared hole-copy vertex `j₁ = j₂`, distinct pigeons `i₁ ≠ i₂` → `phpInjectivityClause`
                have hj_eq : j₁ = j₂ := by
                  have hget : ∀ (i : Fin (n + 1)) (j : Fin n), v ∈ phpCountEdgeSet m n hm i j →
                      j.val = (v.val - (n + 1)) % n := by
                    intro i j hvmem
                    dsimp only [phpCountEdgeSet] at hvmem
                    rcases Finset.mem_insert.mp hvmem with h1 | h2
                    · have := congrArg Fin.val h1; dsimp only at this; have := i.isLt; omega
                    · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h2
                      have hval := congrArg Fin.val hr; dsimp only at hval
                      have hsub : v.val - (n + 1) = r.val * n + j.val := by omega
                      rw [hsub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
                  exact Fin.ext ((hget i₁ j₁ hv1).trans (hget i₂ j₂ hv2).symm)
                subst hj_eq
                have hi_ne : i₁ ≠ i₂ := fun hi => hpair_ne ⟨hi, rfl⟩
                rcases lt_or_gt_of_ne (fun h => hi_ne (Fin.ext h)) with hlt | hgt
                · refine ⟨phpInjectivityClause n i₁ i₂ j₁, ?_, ?_, ?_⟩
                  · exact List.mem_append_left _ (List.mem_append_left _ (phpInjectivityClause_mem_phpCNF hlt j₁))
                  · intro l' hl'
                    rcases List.mem_cons.mp hl' with rfl | hl'2
                    · exact ⟨⟨e₁, false⟩, List.mem_cons_self, by rw [hm1, hu1_eq], rfl⟩
                    · rw [List.mem_singleton.mp hl'2]
                      exact ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hm2, hu2_eq], rfl⟩
                  · intro l hl u hu
                    rcases List.mem_cons.mp hl with rfl | hl2
                    · rw [hm1] at hu; rw [← Option.some.inj hu, ← hu1_eq]; exact List.mem_cons_self
                    · rw [List.mem_singleton.mp hl2] at hu ⊢
                      rw [hm2] at hu; rw [← Option.some.inj hu, ← hu2_eq]
                      exact List.mem_cons_of_mem _ List.mem_cons_self
                · refine ⟨phpInjectivityClause n i₂ i₁ j₁, ?_, ?_, ?_⟩
                  · exact List.mem_append_left _ (List.mem_append_left _ (phpInjectivityClause_mem_phpCNF hgt j₁))
                  · intro l' hl'
                    rcases List.mem_cons.mp hl' with rfl | hl'2
                    · exact ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hm2, hu2_eq], rfl⟩
                    · rw [List.mem_singleton.mp hl'2]
                      exact ⟨⟨e₁, false⟩, List.mem_cons_self, by rw [hm1, hu1_eq], rfl⟩
                  · intro l hl u hu
                    rcases List.mem_cons.mp hl with rfl | hl2
                    · rw [hm1] at hu; rw [← Option.some.inj hu, ← hu1_eq]
                      exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rw [List.mem_singleton.mp hl2] at hu ⊢
                      rw [hm2] at hu; rw [← Option.some.inj hu, ← hu2_eq]; exact List.mem_cons_self
    · simp [hij] at hi₂

end PNP.ModularCountingPrinciplesCore
