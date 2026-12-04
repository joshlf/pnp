/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.NisanZuckermanExtractorCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Independence Systems, Matroids, Parallel Query Trees, and Hard Oracle Families (KUW88 Core)

This module lays the formal foundation for the parallel search theory of Karp, Upfal, and
Wigderson (*The complexity of parallel search*, J. Comput. System Sci. 36(2):225-253, 1988,
`doi:10.1016/0022-0000(88)90027-x`; preliminary version FOCS '85, `doi:10.1109/sfcs.1985.57`).

We define:
- Finite independence systems `IndepSys n` (`∅ ∈ ℐ` and downward closure), maximal independent
  sets (`IsBasis`), Boolean decidability, and the basis-extension theorem.
- Matroids (`MatroidSys n`, adding the Steinitz exchange axiom), rank functions `rk`, equicardinality
  of bases, and one-round prefix rank-jump characterization of the lexicographically first basis.
- Deterministic parallel `p`-processor query trees `ParQueryAlg n p r` and randomized parallel
  query algorithms `RandParAlg n p r` over exact `ℚ` distributions (`NisanZuckermanExtractorCore.Dist`),
  together with Yao's minimax distributional lower-bound lemma (`yao_minimax_par_search`).
- Canonical structured families used in our lower-bound proofs:
  1. `thresholdPartitionMatroid`: partition matroids with level capacities `t : Fin m → ℕ`.
  2. `chainPairIndepSys`: sequential chain independence systems on `2 * m` elements whose unique
     lexicographically first basis encodes `σ : Fin m → Bool`.

Prior-art note: `cslib-frontier` contains distinct matroid and matching query modules
(`Algorithms/Lean/Query/Matroid/IndepQuery.lean` and `Algorithms/Matching/MVV.lean`); the
self-contained `IndepSys` / `MatroidSys` / `ParQueryAlg` stack here is tailored to Karp-Upfal-Wigderson
parallel round complexity and bridges directly into the local `PNP` probability and complexity library.
-/

namespace PNP.KUW88IndependenceOracleCore

open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Independence Systems and Bases -/

/-- A finite independence system on ground set `Fin n`, represented by a Boolean membership
predicate that holds on `∅` and is closed under taking subsets. -/
structure IndepSys (n : ℕ) : Type where
  -- Boolean oracle answering whether a subset of `Fin n` is independent.
  indep : Finset (Fin n) → Bool
  -- The empty set is independent.
  empty_indep : indep ∅ = true
  -- Every subset of an independent set is independent.
  down_closed : ∀ {A B : Finset (Fin n)}, A ⊆ B → indep B = true → indep A = true

/-- Extensionality for `IndepSys n`. -/
@[ext] theorem IndepSys.ext {n : ℕ} {sys₁ sys₂ : IndepSys n}
    (h : sys₁.indep = sys₂.indep) : sys₁ = sys₂ := by
  cases sys₁
  cases sys₂
  simp only [IndepSys.mk.injEq]
  exact h

/-- A subset `B` is a basis (maximal independent set) of `sys` if `B` is independent and
inserting any element `x ∉ B` produces a dependent set. -/
def IsBasis {n : ℕ} (sys : IndepSys n) (B : Finset (Fin n)) : Prop :=
  sys.indep B = true ∧ ∀ x : Fin n, x ∉ B → sys.indep (insert x B) = false

/-- Computable Boolean check for `IsBasis sys B`. -/
def isBasisBool {n : ℕ} (sys : IndepSys n) (B : Finset (Fin n)) : Bool :=
  sys.indep B && decide (∀ x : Fin n, x ∈ B ∨ sys.indep (insert x B) = false)

/-- Equivalence between `isBasisBool sys B = true` and `IsBasis sys B`. -/
theorem isBasisBool_eq_true_iff {n : ℕ} (sys : IndepSys n) (B : Finset (Fin n)) :
    isBasisBool sys B = true ↔ IsBasis sys B := by
  unfold isBasisBool IsBasis
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hB, hmax⟩
    refine ⟨hB, fun x hx => ?_⟩
    exact (hmax x).resolve_left hx
  · rintro ⟨hB, hmax⟩
    refine ⟨hB, fun x => ?_⟩
    by_cases hx : x ∈ B
    · exact Or.inl hx
    · exact Or.inr (hmax x hx)

/-- Auxiliary induction proving that every independent set `I` with `n - I.card ≤ k`
extends to a basis `B ⊇ I`. -/
private theorem exists_basis_extending_aux {n : ℕ} (sys : IndepSys n) :
    ∀ k (I : Finset (Fin n)), sys.indep I = true → n - I.card ≤ k →
      ∃ B : Finset (Fin n), I ⊆ B ∧ IsBasis sys B := by
  intro k
  induction k with
  | zero =>
      intro I hI hk
      have hcard : n ≤ I.card := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hk)
      have hle : I.card ≤ Fintype.card (Fin n) := Finset.card_le_univ I
      have huniv : I = Finset.univ := by
        refine Finset.eq_univ_of_card I ?_
        rw [Fintype.card_fin]
        exact le_antisymm (by simpa [Fintype.card_fin] using hle) hcard
      refine ⟨I, Finset.Subset.refl I, hI, fun x hx => ?_⟩
      exfalso
      exact hx (huniv ▸ Finset.mem_univ x)
  | succ k ih =>
      intro I hI hk
      by_cases hmax : ∀ x : Fin n, x ∉ I → sys.indep (insert x I) = false
      · exact ⟨I, Finset.Subset.refl I, hI, hmax⟩
      · push Not at hmax
        rcases hmax with ⟨x, hxnotin, hne⟩
        have hxind : sys.indep (insert x I) = true := Bool.eq_true_of_not_eq_false hne
        have hcard_ins : (insert x I).card = I.card + 1 := Finset.card_insert_of_notMem hxnotin
        have hlt : I.card < n := by
          have hss : I ⊂ Finset.univ :=
            Finset.ssubset_univ_iff.mpr (fun h => hxnotin (h ▸ Finset.mem_univ x))
          have hcard_lt := Finset.card_lt_card hss
          simpa [Fintype.card_fin] using hcard_lt
        have hrem : n - (insert x I).card ≤ k := by
          rw [hcard_ins]
          omega
        rcases ih (insert x I) hxind hrem with ⟨B, hsub, hbasis⟩
        exact ⟨B, Finset.Subset.trans (Finset.subset_insert x I) hsub, hbasis⟩

/-- Every independent set of `sys` extends to a basis `B` of `sys`. -/
theorem exists_basis_extending {n : ℕ} (sys : IndepSys n) (I : Finset (Fin n))
    (hI : sys.indep I = true) : ∃ B : Finset (Fin n), I ⊆ B ∧ IsBasis sys B :=
  exists_basis_extending_aux sys n I hI (Nat.sub_le n I.card)

/-- Every independence system on `Fin n` possesses at least one basis. -/
theorem exists_basis {n : ℕ} (sys : IndepSys n) : ∃ B : Finset (Fin n), IsBasis sys B := by
  rcases exists_basis_extending sys ∅ sys.empty_indep with ⟨B, _, hB⟩
  exact ⟨B, hB⟩

/-- Free (complete) independence system where every subset of `Fin n` is independent. -/
def completeIndepSys (n : ℕ) : IndepSys n where
  indep _ := true
  empty_indep := rfl
  down_closed _ _ := rfl

/-- Uniform independence system of rank `k`: subsets of size at most `k` are independent. -/
def uniformIndepSys (n k : ℕ) : IndepSys n where
  indep S := decide (S.card ≤ k)
  empty_indep := by simp
  down_closed {A B} hAB hB := by
    simp only [decide_eq_true_eq] at hB ⊢
    exact le_trans (Finset.card_le_card hAB) hB

/-- Subset independence system whose unique basis is `H`. -/
def subIndepSys {n : ℕ} (H : Finset (Fin n)) : IndepSys n where
  indep S := decide (S ⊆ H)
  empty_indep := by simp
  down_closed {A B} hAB hB := by
    simp only [decide_eq_true_eq] at hB ⊢
    exact Finset.Subset.trans hAB hB

/-- Graph independent-set independence system determined by an adjacency predicate `adj`. -/
def graphIndepSys {n : ℕ} (adj : Fin n → Fin n → Bool) : IndepSys n where
  indep S := decide (∀ u ∈ S, ∀ v ∈ S, adj u v = false)
  empty_indep := by simp
  down_closed {A B} hAB hB := by
    simp only [decide_eq_true_eq] at hB ⊢
    intro u hu v hv
    exact hB u (hAB hu) v (hAB hv)

/-! ## Section 2: Matroids, Rank Functions, and Prefix Lexicographic Bases -/

/-- A finite matroid on `Fin n`, extending `IndepSys n` with the Steinitz augmentation axiom. -/
structure MatroidSys (n : ℕ) : Type extends IndepSys n where
  -- Augmentation (exchange) property for independent sets of different cardinalities.
  exchange : ∀ {A B : Finset (Fin n)}, indep A = true → indep B = true →
    A.card < B.card → ∃ x ∈ B, x ∉ A ∧ indep (insert x A) = true

/-- Rank of a subset `S` in an independence system: maximum cardinality of an independent subset
of `S`. -/
def IndepSys.rk {n : ℕ} (sys : IndepSys n) (S : Finset (Fin n)) : ℕ :=
  (S.powerset.filter (fun T => sys.indep T)).sup Finset.card

/-- The rank of `S` is at most `S.card`. -/
theorem IndepSys.rk_le_card {n : ℕ} (sys : IndepSys n) (S : Finset (Fin n)) :
    sys.rk S ≤ S.card := by
  unfold IndepSys.rk
  rw [Finset.sup_le_iff]
  intro T hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  exact Finset.card_le_card hT.1

/-- Every independent subset `T ⊆ S` has cardinality at most `sys.rk S`. -/
theorem IndepSys.card_le_rk {n : ℕ} (sys : IndepSys n) {T S : Finset (Fin n)}
    (hTS : T ⊆ S) (hT : sys.indep T = true) : T.card ≤ sys.rk S := by
  unfold IndepSys.rk
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hTS, hT⟩

/-- Existence of an independent subset `T ⊆ S` achieving cardinality `sys.rk S`. -/
theorem IndepSys.exists_indep_subset_card_eq_rk {n : ℕ} (sys : IndepSys n)
    (S : Finset (Fin n)) :
    ∃ T : Finset (Fin n), T ⊆ S ∧ sys.indep T = true ∧ T.card = sys.rk S := by
  let fam := S.powerset.filter (fun T => sys.indep T)
  have hne : fam.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset S, sys.empty_indep⟩
  obtain ⟨T, hTfam, hTmax⟩ := Finset.exists_max_image fam Finset.card hne
  have hTmem := hTfam
  rw [Finset.mem_filter, Finset.mem_powerset] at hTmem
  refine ⟨T, hTmem.1, hTmem.2, ?_⟩
  apply le_antisymm
  · exact sys.card_le_rk hTmem.1 hTmem.2
  · unfold IndepSys.rk
    rw [Finset.sup_le_iff]
    intro U hU
    exact hTmax U hU

/-- `sys.rk S = S.card` if and only if `S` itself is independent. -/
theorem IndepSys.rk_eq_card_iff_indep {n : ℕ} (sys : IndepSys n) (S : Finset (Fin n)) :
    sys.rk S = S.card ↔ sys.indep S = true := by
  constructor
  · intro hrk
    obtain ⟨T, hTS, hTind, hTcard⟩ := sys.exists_indep_subset_card_eq_rk S
    have heq : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    simpa [heq] using hTind
  · intro hS
    exact le_antisymm (sys.rk_le_card S) (sys.card_le_rk (Finset.Subset.refl S) hS)

/-- Rank monotonicity under subset inclusion. -/
theorem IndepSys.rk_mono {n : ℕ} (sys : IndepSys n) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    sys.rk A ≤ sys.rk B := by
  unfold IndepSys.rk
  refine Finset.sup_mono ?_
  intro T hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
  exact ⟨Finset.Subset.trans hT.1 hAB, hT.2⟩

/-- Inserting a single element increases rank by at most `1`. -/
theorem IndepSys.rk_insert_le {n : ℕ} (sys : IndepSys n) (x : Fin n) (S : Finset (Fin n)) :
    sys.rk (insert x S) ≤ sys.rk S + 1 := by
  obtain ⟨T, hTsub, hTind, hTcard⟩ := sys.exists_indep_subset_card_eq_rk (insert x S)
  have hTminus : T.erase x ⊆ S := by
    intro y hy
    have hy' := Finset.mem_erase.mp hy
    have hyins := hTsub hy'.2
    exact (Finset.mem_insert.mp hyins).resolve_left hy'.1
  have hTminus_ind : sys.indep (T.erase x) = true :=
    sys.down_closed (Finset.erase_subset x T) hTind
  have hrk_le := sys.card_le_rk hTminus hTminus_ind
  have hcard_erase : T.card ≤ (T.erase x).card + 1 := by
    by_cases hx : x ∈ T
    · rw [← Finset.card_erase_add_one hx]
    · rw [Finset.erase_eq_of_notMem hx]
      omega
  omega

/-- Every basis of a matroid has the same cardinality. -/
theorem matroid_all_bases_same_card {n : ℕ} (M : MatroidSys n) {B₁ B₂ : Finset (Fin n)}
    (hB₁ : IsBasis M.toIndepSys B₁) (hB₂ : IsBasis M.toIndepSys B₂) :
    B₁.card = B₂.card := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, _, hxnot, hins⟩ := M.exchange hB₁.1 hB₂.1 hlt
    exact Bool.false_ne_true ((hB₁.2 x hxnot).symm.trans hins)
  · obtain ⟨x, _, hxnot, hins⟩ := M.exchange hB₂.1 hB₁.1 hgt
    exact Bool.false_ne_true ((hB₂.2 x hxnot).symm.trans hins)

/-- Rank of the whole ground set in a matroid equals the size of any basis. -/
theorem matroid_basis_card_eq_rk_univ {n : ℕ} (M : MatroidSys n) {B : Finset (Fin n)}
    (hB : IsBasis M.toIndepSys B) : B.card = M.toIndepSys.rk Finset.univ := by
  obtain ⟨T, _, hTind, hTcard⟩ := M.toIndepSys.exists_indep_subset_card_eq_rk Finset.univ
  have h1 : B.card ≤ T.card := hTcard.symm ▸ M.toIndepSys.card_le_rk (Finset.subset_univ B) hB.1
  by_contra hne
  have hlt : B.card < T.card := lt_of_le_of_ne h1 (fun h => hne (h.trans hTcard))
  obtain ⟨x, _, hxnot, hins⟩ := M.exchange hB.1 hTind hlt
  exact Bool.false_ne_true ((hB.2 x hxnot).symm.trans hins)

/-- Prefix set `{ i : Fin n | i.val < k }` used for one-round matroid rank extraction. -/
def finPrefix (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

/-- Membership in `finPrefix n k`. -/
@[simp] theorem mem_finPrefix {n k : ℕ} {i : Fin n} :
    i ∈ finPrefix n k ↔ i.val < k := by
  simp [finPrefix]

/-- `finPrefix n (k + 1) = insert ⟨k, hk⟩ (finPrefix n k)`. -/
theorem finPrefix_succ {n k : ℕ} (hk : k < n) :
    finPrefix n (k + 1) = insert ⟨k, hk⟩ (finPrefix n k) := by
  ext i
  simp only [mem_finPrefix, Finset.mem_insert, Fin.ext_iff]
  omega

/-- Auxiliary property of matroid rank: if `I ⊆ S` is a maximal independent subset of `S` and
`I ∪ {x}` is independent, then `rk (insert x S) = rk S + 1`. -/
theorem matroid_rk_insert_of_indep {n : ℕ} (M : MatroidSys n) {S I : Finset (Fin n)} {x : Fin n}
    (hIS : I ⊆ S) (_hI : M.indep I = true) (hImax : I.card = M.toIndepSys.rk S)
    (hxS : x ∉ S) (hxind : M.indep (insert x I) = true) :
    M.toIndepSys.rk (insert x S) = M.toIndepSys.rk S + 1 := by
  have hxI : x ∉ I := fun h => hxS (hIS h)
  have hsub : insert x I ⊆ insert x S := Finset.insert_subset_insert x hIS
  have hge : I.card + 1 ≤ M.toIndepSys.rk (insert x S) := by
    rw [← Finset.card_insert_of_notMem hxI]
    exact M.toIndepSys.card_le_rk hsub hxind
  have hle := M.toIndepSys.rk_insert_le x S
  omega

/-- Auxiliary property of matroid rank: if `I ⊆ S` is independent with `I.card = rk S`,
and `rk (insert x S) = rk S + 1`, then `insert x I` MUST be independent. -/
theorem matroid_indep_insert_of_rk_jump {n : ℕ} (M : MatroidSys n) {S I : Finset (Fin n)} {x : Fin n}
    (hIS : I ⊆ S) (hI : M.indep I = true) (hIcard : I.card = M.toIndepSys.rk S)
    (hjump : M.toIndepSys.rk (insert x S) = M.toIndepSys.rk S + 1) :
    M.indep (insert x I) = true := by
  obtain ⟨T, hTsub, hTind, hTcard⟩ := M.toIndepSys.exists_indep_subset_card_eq_rk (insert x S)
  have hlt : I.card < T.card := by omega
  obtain ⟨y, hyT, hynotI, hyind⟩ := M.exchange hI hTind hlt
  have hyins : y ∈ insert x S := hTsub hyT
  rcases Finset.mem_insert.mp hyins with rfl | hyS
  · exact hyind
  · exfalso
    have hsubS : insert y I ⊆ S := Finset.insert_subset_iff.mpr ⟨hyS, hIS⟩
    have hle := M.toIndepSys.card_le_rk hsubS hyind
    rw [Finset.card_insert_of_notMem hynotI] at hle
    omega

/-- Basis built in one parallel round of `n` matroid rank queries `rk (finPrefix n k)`. -/
def matroidPrefixBasis {n : ℕ} (M : MatroidSys n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => M.toIndepSys.rk (finPrefix n i.val) <
    M.toIndepSys.rk (finPrefix n (i.val + 1)))

/-- Prefix restriction invariant for `matroidPrefixBasis` at index `k`. -/
private theorem matroidPrefixBasis_prefix_inv {n : ℕ} (M : MatroidSys n) :
    ∀ k : ℕ, k ≤ n →
      let Ik := matroidPrefixBasis M ∩ finPrefix n k
      M.indep Ik = true ∧ Ik.card = M.toIndepSys.rk (finPrefix n k) := by
  intro k
  induction k with
  | zero =>
      intro _
      have hemp : matroidPrefixBasis M ∩ finPrefix n 0 = ∅ := by
        ext i
        simp
      dsimp only
      rw [hemp]
      refine ⟨M.empty_indep, ?_⟩
      have h0 : finPrefix n 0 = ∅ := by
        ext i
        simp
      rw [h0]
      symm
      exact ((M.toIndepSys.rk_eq_card_iff_indep ∅).mpr M.empty_indep).trans (by simp)
  | succ k ih =>
      intro hkn
      have hk : k < n := hkn
      obtain ⟨hIk_ind, hIk_card⟩ := ih (Nat.le_of_lt hk)
      let x : Fin n := ⟨k, hk⟩
      have hxnot : x ∉ finPrefix n k := by simp [x]
      have hpref_succ : finPrefix n (k + 1) = insert x (finPrefix n k) := finPrefix_succ hk
      have hmono : M.toIndepSys.rk (finPrefix n k) ≤ M.toIndepSys.rk (finPrefix n (k + 1)) :=
        M.toIndepSys.rk_mono (by rw [hpref_succ]; exact Finset.subset_insert x (finPrefix n k))
      have hle_succ : M.toIndepSys.rk (finPrefix n (k + 1)) ≤ M.toIndepSys.rk (finPrefix n k) + 1 := by
        rw [hpref_succ]
        exact M.toIndepSys.rk_insert_le x (finPrefix n k)
      by_cases hjump : M.toIndepSys.rk (finPrefix n k) < M.toIndepSys.rk (finPrefix n (k + 1))
      · have heq_jump : M.toIndepSys.rk (insert x (finPrefix n k)) =
            M.toIndepSys.rk (finPrefix n k) + 1 := by
          rw [← hpref_succ]
          omega
        have hxmem : x ∈ matroidPrefixBasis M := by
          simp [matroidPrefixBasis, x, hjump]
        have hstep : matroidPrefixBasis M ∩ finPrefix n (k + 1) =
            insert x (matroidPrefixBasis M ∩ finPrefix n k) := by
          rw [hpref_succ]
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hyM, rfl | hyP⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hyM, hyP⟩
          · rintro (rfl | ⟨hyM, hyP⟩)
            · exact ⟨hxmem, Or.inl rfl⟩
            · exact ⟨hyM, Or.inr hyP⟩
        have hins_ind : M.indep (insert x (matroidPrefixBasis M ∩ finPrefix n k)) = true :=
          matroid_indep_insert_of_rk_jump M Finset.inter_subset_right hIk_ind hIk_card heq_jump
        have hxnot_inter : x ∉ matroidPrefixBasis M ∩ finPrefix n k :=
          fun h => hxnot (Finset.mem_inter.mp h).2
        dsimp only
        rw [hstep]
        refine ⟨hins_ind, ?_⟩
        rw [Finset.card_insert_of_notMem hxnot_inter, hIk_card, hpref_succ, heq_jump]
      · have heq_rk : M.toIndepSys.rk (finPrefix n (k + 1)) = M.toIndepSys.rk (finPrefix n k) := by
          omega
        have hxnotmem : x ∉ matroidPrefixBasis M := by
          simp [matroidPrefixBasis, x, hjump]
        have hstep : matroidPrefixBasis M ∩ finPrefix n (k + 1) =
            matroidPrefixBasis M ∩ finPrefix n k := by
          rw [hpref_succ]
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hyM, rfl | hyP⟩
            · exact absurd hyM hxnotmem
            · exact ⟨hyM, hyP⟩
          · rintro ⟨hyM, hyP⟩
            exact ⟨hyM, Or.inr hyP⟩
        dsimp only
        rw [hstep, heq_rk]
        exact ⟨hIk_ind, hIk_card⟩

/-- Exact characterization: `matroidPrefixBasis M` is a basis of `M` computed solely from the `n`
prefix rank values `M.rk (finPrefix n k)`. -/
theorem matroidPrefixBasis_isBasis {n : ℕ} (M : MatroidSys n) :
    IsBasis M.toIndepSys (matroidPrefixBasis M) := by
  have hinv := matroidPrefixBasis_prefix_inv M n (le_refl n)
  have hprefn : finPrefix n n = Finset.univ := by
    ext i
    simp [finPrefix]
  dsimp only at hinv
  rw [hprefn, Finset.inter_univ] at hinv
  refine ⟨hinv.1, fun x hx => ?_⟩
  by_contra hne
  have hxind : M.indep (insert x (matroidPrefixBasis M)) = true := Bool.eq_true_of_not_eq_false hne
  have hlt : (matroidPrefixBasis M).card < (insert x (matroidPrefixBasis M)).card := by
    rw [Finset.card_insert_of_notMem hx]
    exact Nat.lt_succ_self _
  have hle := M.toIndepSys.card_le_rk (Finset.subset_univ (insert x (matroidPrefixBasis M))) hxind
  omega

/-! ## Section 3: Parallel Query Trees, Randomized Algorithms, and Yao's Minimax -/

/-- A deterministic `r`-round parallel query algorithm making `p` independence-oracle queries per
round on ground set `Fin n`. -/
inductive ParQueryAlg (n p : ℕ) : ℕ → Type
  -- Terminal leaf outputting a candidate subset of `Fin n`.
  | done : Finset (Fin n) → ParQueryAlg n p 0
  -- Adaptive round submitting `p` subsets in parallel and branching on the `p` Boolean answers.
  | step {r : ℕ} :
      (Fin p → Finset (Fin n)) →
      ((Fin p → Bool) → ParQueryAlg n p r) →
      ParQueryAlg n p (r + 1)

/-- Deterministic evaluation of `alg : ParQueryAlg n p r` against independence oracle `sys`. -/
def ParQueryAlg.eval {n p : ℕ} : ∀ {r : ℕ}, ParQueryAlg n p r → IndepSys n → Finset (Fin n)
  | 0, ParQueryAlg.done B, _ => B
  | _ + 1, ParQueryAlg.step q next, sys =>
      ParQueryAlg.eval (next (fun j => sys.indep (q j))) sys

/-- Predicate stating that `sys₁` and `sys₂` return identical Boolean answers along `alg`'s
execution path against `sys₁`. -/
def ParQueryAlg.pathAgree {n p : ℕ} :
    ∀ {r : ℕ}, ParQueryAlg n p r → IndepSys n → IndepSys n → Prop
  | 0, ParQueryAlg.done _, _, _ => True
  | _ + 1, ParQueryAlg.step q next, sys₁, sys₂ =>
      (∀ j : Fin p, sys₁.indep (q j) = sys₂.indep (q j)) ∧
      ParQueryAlg.pathAgree (next (fun j => sys₁.indep (q j))) sys₁ sys₂

/-- Two independence systems that agree on all queries made during `alg`'s run on `sys₁`
produce identical final outputs. -/
theorem ParQueryAlg.eval_eq_of_queries_agree {n p : ℕ} :
    ∀ {r : ℕ} (alg : ParQueryAlg n p r) (sys₁ sys₂ : IndepSys n),
      alg.pathAgree sys₁ sys₂ → alg.eval sys₁ = alg.eval sys₂ := by
  intro r alg sys₁ sys₂ hagree
  induction alg with
  | done B => rfl
  | step q next ih =>
      rcases hagree with ⟨hq, hnext⟩
      have hans : (fun j => sys₁.indep (q j)) = (fun j => sys₂.indep (q j)) := by
        funext j
        exact hq j
      simp only [ParQueryAlg.eval]
      rw [← hans]
      exact ih (fun j => sys₁.indep (q j)) hnext

/-- Proposition stating that deterministic `alg` outputs a valid basis of `sys`. -/
def ParQueryAlg.SolvesBasis {n p r : ℕ} (alg : ParQueryAlg n p r) (sys : IndepSys n) : Prop :=
  IsBasis sys (alg.eval sys)

/-- Computable Boolean check for `ParQueryAlg.SolvesBasis alg sys`. -/
def ParQueryAlg.solvesBasisBool {n p r : ℕ} (alg : ParQueryAlg n p r) (sys : IndepSys n) : Bool :=
  isBasisBool sys (alg.eval sys)

/-- Equivalence between `alg.solvesBasisBool sys = true` and `alg.SolvesBasis sys`. -/
theorem ParQueryAlg.solvesBasisBool_eq_true_iff {n p r : ℕ}
    (alg : ParQueryAlg n p r) (sys : IndepSys n) :
    alg.solvesBasisBool sys = true ↔ alg.SolvesBasis sys :=
  isBasisBool_eq_true_iff sys (alg.eval sys)

/-- Exact finite-coin-space randomized `r`-round `p`-processor parallel query algorithm. -/
structure RandParAlg (n p r : ℕ) : Type where
  -- Size of the finite coin space (must be positive when `coins` sums to `1`).
  coinSpace : ℕ
  -- Exact `ℚ` probability distribution over random seeds `Fin coinSpace`.
  coins : NisanZuckermanExtractorCore.Dist (Fin coinSpace)
  -- Deterministic query tree selected for each random seed.
  alg : Fin coinSpace → ParQueryAlg n p r

/-- Embeds a deterministic parallel query algorithm as a 1-seed `RandParAlg`. -/
def RandParAlg.ofDet {n p r : ℕ} (d : ParQueryAlg n p r) : RandParAlg n p r where
  coinSpace := 1
  coins := unifDist (Fin 1)
  alg _ := d

/-- Exact `ℚ` probability that `R` outputs a basis of `sys`. -/
def RandParAlg.successProb {n p r : ℕ} (R : RandParAlg n p r) (sys : IndepSys n) : ℚ :=
  probEvent R.coins (fun c => (R.alg c).solvesBasisBool sys)

/-- Exact `ℚ` probability that `R` satisfies an arbitrary Boolean success predicate `pred`. -/
def RandParAlg.eventProb {n p r : ℕ} (R : RandParAlg n p r)
    (pred : ParQueryAlg n p r → Bool) : ℚ :=
  probEvent R.coins (fun c => pred (R.alg c))

/-- For a deterministic algorithm embedded via `ofDet`, `successProb` is `1` on solved systems
and `0` otherwise. -/
theorem RandParAlg.successProb_ofDet {n p r : ℕ} (d : ParQueryAlg n p r) (sys : IndepSys n) :
    (RandParAlg.ofDet d).successProb sys = if d.solvesBasisBool sys then 1 else 0 := by
  unfold RandParAlg.successProb RandParAlg.ofDet probEvent
  by_cases h : d.solvesBasisBool sys = true <;> simp [h]

/-- `RandParAlg.successProb` always lies in `[0, 1]`. -/
theorem RandParAlg.successProb_nonneg {n p r : ℕ} (R : RandParAlg n p r) (sys : IndepSys n) :
    0 ≤ R.successProb sys :=
  probEvent_nonneg _ _

/-- `RandParAlg.successProb` is at most `1`. -/
theorem RandParAlg.successProb_le_one {n p r : ℕ} (R : RandParAlg n p r) (sys : IndepSys n) :
    R.successProb sys ≤ 1 :=
  probEvent_le_one _ _

/-- General Yao minimax inequality over any finite `ℚ` input distribution `D` and
arbitrary Boolean correctness predicate `pred : α → ParQueryAlg n p r → Bool`. -/
theorem yao_minimax_pred {α : Type} [Fintype α] {n p r : ℕ}
    (D : NisanZuckermanExtractorCore.Dist α) (pred : α → ParQueryAlg n p r → Bool) {ε : ℚ}
    (hdet : ∀ d : ParQueryAlg n p r, probEvent D (fun x => pred x d) ≤ ε)
    (R : RandParAlg n p r) :
    expect D (fun x => R.eventProb (pred x)) ≤ ε := by
  unfold expect RandParAlg.eventProb probEvent
  have hswap :
      (∑ x : α, D.p x * ∑ c : Fin R.coinSpace, if pred x (R.alg c) = true then R.coins.p c else 0) =
      ∑ c : Fin R.coinSpace, R.coins.p c * ∑ x : α, if pred x (R.alg c) = true then D.p x else 0 := by
    calc
      (∑ x : α, D.p x * ∑ c : Fin R.coinSpace, if pred x (R.alg c) = true then R.coins.p c else 0)
        = ∑ x : α, ∑ c : Fin R.coinSpace, D.p x * (if pred x (R.alg c) = true then R.coins.p c else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ c : Fin R.coinSpace, ∑ x : α, D.p x * (if pred x (R.alg c) = true then R.coins.p c else 0) :=
            Finset.sum_comm
      _ = ∑ c : Fin R.coinSpace, R.coins.p c * ∑ x : α, if pred x (R.alg c) = true then D.p x else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> ring
  rw [hswap]
  calc
    (∑ c : Fin R.coinSpace, R.coins.p c * ∑ x : α, if pred x (R.alg c) = true then D.p x else 0)
      ≤ ∑ c : Fin R.coinSpace, R.coins.p c * ε := by
          refine Finset.sum_le_sum fun c _ => ?_
          exact mul_le_mul_of_nonneg_left (hdet (R.alg c)) (R.coins.nonneg c)
    _ = (∑ c : Fin R.coinSpace, R.coins.p c) * ε := by
          rw [← Finset.sum_mul]
    _ = ε := by
          rw [R.coins.sum_one, one_mul]

/-- Existence form of Yao's minimax principle: if every deterministic algorithm succeeds with
`D`-probability at most `ε`, then any randomized algorithm `R` has `eventProb ≤ ε` on some
supported input `x`. -/
theorem yao_minimax_exists {α : Type} [Fintype α] {n p r : ℕ}
    (D : NisanZuckermanExtractorCore.Dist α) (pred : α → ParQueryAlg n p r → Bool) {ε : ℚ}
    (hdet : ∀ d : ParQueryAlg n p r, probEvent D (fun x => pred x d) ≤ ε)
    (R : RandParAlg n p r) :
    ∃ x : α, 0 < D.p x ∧ R.eventProb (pred x) ≤ ε := by
  have hexp := yao_minimax_pred D pred hdet R
  by_contra hnone
  push Not at hnone
  have hgt : ε < expect D (fun x => R.eventProb (pred x)) := by
    have hs : ∃ x : α, 0 < D.p x := by
      by_contra hzero
      push Not at hzero
      have hsum0 : (∑ x : α, D.p x) ≤ 0 := Finset.sum_nonpos fun x _ => hzero x
      linarith [D.sum_one]
    rcases hs with ⟨x₀, hx₀⟩
    unfold expect
    have hsum_lt : (∑ x : α, D.p x * ε) < ∑ x : α, D.p x * R.eventProb (pred x) := by
      refine Finset.sum_lt_sum ?_ ⟨x₀, Finset.mem_univ x₀, ?_⟩
      · intro x _
        by_cases hx : 0 < D.p x
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone x hx)) (le_of_lt hx)
        · have hx0 : D.p x = 0 := le_antisymm (not_lt.mp hx) (D.nonneg x)
          simp [hx0]
      · exact mul_lt_mul_of_pos_left (hnone x₀ hx₀) hx₀
    have hconst : (∑ x : α, D.p x * ε) = ε := by
      rw [← Finset.sum_mul, D.sum_one, one_mul]
    linarith
  linarith

/-- Specialization of Yao's minimax principle to solving `IsBasis` over an indexed family
`F : α → IndepSys n`. -/
theorem yao_minimax_par_search {α : Type} [Fintype α] {n p r : ℕ}
    (D : NisanZuckermanExtractorCore.Dist α) (F : α → IndepSys n) {ε : ℚ}
    (hdet : ∀ d : ParQueryAlg n p r, probEvent D (fun x => d.solvesBasisBool (F x)) ≤ ε)
    (R : RandParAlg n p r) :
    ∃ x : α, 0 < D.p x ∧ R.successProb (F x) ≤ ε :=
  yao_minimax_exists D (fun x d => d.solvesBasisBool (F x)) hdet R

/-! ## Section 4: Canonical Hard Independence Systems -/

/-- Number of elements of `S` assigned to block `j` under partition coloring `f : Fin n → Fin m`. -/
def blockHitCount {n m : ℕ} (f : Fin n → Fin m) (j : Fin m) (S : Finset (Fin n)) : ℕ :=
  (S.filter (fun x => decide (f x = j))).card

/-- Monotonicity of `blockHitCount` under set inclusion. -/
theorem blockHitCount_mono {n m : ℕ} (f : Fin n → Fin m) (j : Fin m) {A B : Finset (Fin n)}
    (hAB : A ⊆ B) : blockHitCount f j A ≤ blockHitCount f j B := by
  unfold blockHitCount
  refine Finset.card_le_card ?_
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hAB hx.1, hx.2⟩

/-- Partition independence system determined by coloring `f : Fin n → Fin m` and block capacities
`t : Fin m → ℕ`: `S` is independent iff `blockHitCount f j S ≤ t j` for every `j`. -/
def thresholdPartitionSys {n m : ℕ} (f : Fin n → Fin m) (t : Fin m → ℕ) : IndepSys n where
  indep S := decide (∀ j : Fin m, blockHitCount f j S ≤ t j)
  empty_indep := by
    simp [blockHitCount]
  down_closed {A B} hAB hB := by
    simp only [decide_eq_true_eq] at hB ⊢
    intro j
    exact le_trans (blockHitCount_mono f j hAB) (hB j)

/-- Equivalence characterizing independence in `thresholdPartitionSys`. -/
theorem mem_thresholdPartitionSys {n m : ℕ} (f : Fin n → Fin m) (t : Fin m → ℕ)
    (S : Finset (Fin n)) :
    (thresholdPartitionSys f t).indep S = true ↔ ∀ j : Fin m, blockHitCount f j S ≤ t j := by
  simp [thresholdPartitionSys]

/-- Sum of `blockHitCount f j S` over all blocks `j : Fin m` equals `S.card`. -/
theorem sum_blockHitCount {n m : ℕ} (f : Fin n → Fin m) (S : Finset (Fin n)) :
    (∑ j : Fin m, blockHitCount f j S) = S.card := by
  unfold blockHitCount
  have hpart :
      (∑ j : Fin m, (S.filter (fun x => decide (f x = j))).card) =
        (Finset.univ.biUnion (fun j : Fin m => S.filter (fun x => decide (f x = j)))).card := by
    symm
    refine Finset.card_biUnion ?_
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter, decide_eq_true_eq] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  rw [hpart]
  congr 1
  ext x
  simp

/-- `thresholdPartitionSys f t` satisfies the Steinitz exchange axiom and therefore defines a
matroid (`MatroidSys n`). -/
def thresholdPartitionMatroid {n m : ℕ} (f : Fin n → Fin m) (t : Fin m → ℕ) : MatroidSys n where
  toIndepSys := thresholdPartitionSys f t
  exchange {A B} hA hB hlt := by
    rw [mem_thresholdPartitionSys] at hA hB
    have hsum_lt : (∑ j : Fin m, blockHitCount f j A) < ∑ j : Fin m, blockHitCount f j B := by
      rw [sum_blockHitCount, sum_blockHitCount]
      exact hlt
    have hex : ∃ j : Fin m, blockHitCount f j A < blockHitCount f j B := by
      by_contra hno
      push Not at hno
      have hle : (∑ j : Fin m, blockHitCount f j B) ≤ ∑ j : Fin m, blockHitCount f j A :=
        Finset.sum_le_sum fun j _ => hno j
      omega
    rcases hex with ⟨j, hj⟩
    have hnot_sub : ¬ (B.filter (fun x => decide (f x = j)) ⊆
        A.filter (fun x => decide (f x = j))) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      exact not_lt_of_ge hle hj
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨x, hxB, hxA⟩
    rw [Finset.mem_filter, decide_eq_true_eq] at hxB
    have hxnotA : x ∉ A := by
      intro hmem
      apply hxA
      rw [Finset.mem_filter, decide_eq_true_eq]
      exact ⟨hmem, hxB.2⟩
    refine ⟨x, hxB.1, hxnotA, ?_⟩
    rw [mem_thresholdPartitionSys]
    intro j'
    by_cases hjj' : f x = j'
    · have hj_eq : j' = j := hjj'.symm.trans hxB.2
      subst hj_eq
      have hcnt : blockHitCount f (f x) (insert x A) = blockHitCount f (f x) A + 1 := by
        unfold blockHitCount
        rw [Finset.filter_insert]
        simp only [decide_true, ↓reduceIte]
        refine Finset.card_insert_of_notMem ?_
        intro hmem
        exact hxnotA (Finset.mem_filter.mp hmem).1
      rw [← hjj', hcnt]
      have hj_lt : blockHitCount f (f x) A < blockHitCount f (f x) B := hjj'.symm ▸ hj
      have hB_le : blockHitCount f (f x) B ≤ t (f x) := hB (f x)
      omega
    · have hcnt : blockHitCount f j' (insert x A) = blockHitCount f j' A := by
        unfold blockHitCount
        rw [Finset.filter_insert]
        simp [hjj']
      rw [hcnt]
      exact hA j'

/-- Canonical choice in pair `i` of `2 * m` elements: even index `2 * i` when `σ i = false`,
odd index `2 * i + 1` when `σ i = true`. -/
def chainElem {m : ℕ} (σ : Fin m → Bool) (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val + if σ i then 1 else 0, by
    have hi := i.isLt
    split_ifs <;> omega⟩

/-- Even element `2 * i` in `Fin (2 * m)`. -/
def evenPairElem {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val, by have hi := i.isLt; omega⟩

/-- Odd element `2 * i + 1` in `Fin (2 * m)`. -/
def oddPairElem {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩

/-- Sequential chain-pair independence system on `2 * m` elements parameterized by `σ : Fin m → Bool`.
At most one element from each pair `{2i, 2i+1}` may appear, and if `σ i = true` then `2i` cannot
appear together with all prior chain choices `{chainElem σ j | j < i}`. -/
def chainPairIndepSys {m : ℕ} (σ : Fin m → Bool) : IndepSys (2 * m) where
  indep S := decide (
    (∀ i : Fin m, ¬(evenPairElem i ∈ S ∧ oddPairElem i ∈ S)) ∧
    (∀ i : Fin m, ¬(σ i = true ∧ evenPairElem i ∈ S ∧
      ∀ j : Fin m, j < i → chainElem σ j ∈ S)))
  empty_indep := by
    simp [evenPairElem, oddPairElem]
  down_closed {A B} hAB hB := by
    simp only [decide_eq_true_eq] at hB ⊢
    refine ⟨fun i ⟨h1, h2⟩ => hB.1 i ⟨hAB h1, hAB h2⟩, ?_⟩
    intro i ⟨hσ, hev, hall⟩
    exact hB.2 i ⟨hσ, hAB hev, fun j hj => hAB (hall j hj)⟩

/-- Characterization of independence in `chainPairIndepSys σ`. -/
theorem mem_chainPairIndepSys {m : ℕ} (σ : Fin m → Bool) (S : Finset (Fin (2 * m))) :
    (chainPairIndepSys σ).indep S = true ↔
      (∀ i : Fin m, ¬(evenPairElem i ∈ S ∧ oddPairElem i ∈ S)) ∧
      (∀ i : Fin m, ¬(σ i = true ∧ evenPairElem i ∈ S ∧
        ∀ j : Fin m, j < i → chainElem σ j ∈ S)) := by
  simp [chainPairIndepSys]

/-- The canonical sequential basis `{ chainElem σ i | i : Fin m }` of `chainPairIndepSys σ`. -/
def chainBasis {m : ℕ} (σ : Fin m → Bool) : Finset (Fin (2 * m)) :=
  Finset.univ.image (chainElem σ)

/-- Membership of `evenPairElem` in `chainBasis σ`. -/
theorem evenPairElem_mem_chainBasis_iff {m : ℕ} (σ : Fin m → Bool) (i : Fin m) :
    evenPairElem i ∈ chainBasis σ ↔ σ i = false := by
  constructor
  · intro h
    rw [chainBasis, Finset.mem_image] at h
    rcases h with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    dsimp [chainElem, evenPairElem] at hval
    have hij : j.val = i.val := by
      split_ifs at hval <;> omega
    have hji : j = i := Fin.ext hij
    subst hji
    by_cases hσ : σ j = true
    · simp [hσ] at hval
    · exact Bool.eq_false_iff.mpr hσ
  · intro hσ
    rw [chainBasis, Finset.mem_image]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext
    simp [chainElem, evenPairElem, hσ]

/-- Odd element `oddPairElem i` lies in `chainBasis σ` iff `σ i = true`. -/
theorem oddPairElem_mem_chainBasis_iff {m : ℕ} (σ : Fin m → Bool) (i : Fin m) :
    oddPairElem i ∈ chainBasis σ ↔ σ i = true := by
  constructor
  · intro h
    rw [chainBasis, Finset.mem_image] at h
    rcases h with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    dsimp [chainElem, oddPairElem] at hval
    have hij : j.val = i.val := by
      split_ifs at hval <;> omega
    have hji : j = i := Fin.ext hij
    subst hji
    by_contra hσ
    have hf : σ j = false := Bool.eq_false_iff.mpr hσ
    simp [hf] at hval
  · intro hσ
    rw [chainBasis, Finset.mem_image]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext
    simp [chainElem, oddPairElem, hσ]

/-- `chainBasis σ` is independent in `chainPairIndepSys σ`. -/
theorem chainBasis_indep {m : ℕ} (σ : Fin m → Bool) :
    (chainPairIndepSys σ).indep (chainBasis σ) = true := by
  rw [mem_chainPairIndepSys]
  constructor
  · intro i ⟨hev, hodd⟩
    rw [evenPairElem_mem_chainBasis_iff] at hev
    rw [oddPairElem_mem_chainBasis_iff] at hodd
    simp [hev] at hodd
  · intro i ⟨hσ, hev, _⟩
    rw [evenPairElem_mem_chainBasis_iff] at hev
    simp [hσ] at hev

/-- Lexicographically-first greedy extension check: `B` is the lexicographically first basis of
`sys` iff `B` is a basis and every `x ∈ Fin n` satisfies
`x ∈ B ↔ sys.indep (insert x (B.filter (< x))) = true`. -/
def IsLexFirstBasis {n : ℕ} (sys : IndepSys n) (B : Finset (Fin n)) : Prop :=
  IsBasis sys B ∧
    ∀ x : Fin n, x ∈ B ↔ sys.indep (insert x (B.filter (fun y => y < x))) = true

/-- Helper decomposition of any `x : Fin (2 * m)` into `evenPairElem` or `oddPairElem`. -/
private theorem eq_even_or_odd_pair {m : ℕ} (x : Fin (2 * m)) :
    let i : Fin m := ⟨x.val / 2, by have hxlt := x.isLt; omega⟩
    x = evenPairElem i ∨ x = oddPairElem i := by
  rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm
  · left
    ext
    dsimp [evenPairElem]
    omega
  · right
    ext
    dsimp [oddPairElem]
    omega

/-- `chainBasis σ` is a basis of `chainPairIndepSys σ` and is in fact its lexicographically
first basis. -/
theorem chainBasis_isLexFirstBasis {m : ℕ} (σ : Fin m → Bool) :
    IsLexFirstBasis (chainPairIndepSys σ) (chainBasis σ) := by
  have hind := chainBasis_indep σ
  have hbasis : IsBasis (chainPairIndepSys σ) (chainBasis σ) := by
    refine ⟨hind, fun x hx => ?_⟩
    by_contra hne
    have hxind : (chainPairIndepSys σ).indep (insert x (chainBasis σ)) = true :=
      Bool.eq_true_of_not_eq_false hne
    rw [mem_chainPairIndepSys] at hxind
    let i : Fin m := ⟨x.val / 2, by have hxlt := x.isLt; omega⟩
    have hpar := eq_even_or_odd_pair x
    change x = evenPairElem i ∨ x = oddPairElem i at hpar
    rcases hpar with hxe | hxo
    · have hev_not : evenPairElem i ∉ chainBasis σ := by
        simpa [hxe] using hx
      have hσ_true : σ i = true := by
        by_contra hne_f
        exact hev_not ((evenPairElem_mem_chainBasis_iff σ i).mpr (Bool.eq_false_iff.mpr hne_f))
      refine hxind.2 i ⟨hσ_true, hxe ▸ Finset.mem_insert_self _ _, fun j _ => ?_⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · have hodd_not : oddPairElem i ∉ chainBasis σ := by
        simpa [hxo] using hx
      have hσ_false : σ i = false := by
        by_contra hne_t
        exact hodd_not ((oddPairElem_mem_chainBasis_iff σ i).mpr (Bool.eq_true_of_not_eq_false hne_t))
      have hev : evenPairElem i ∈ insert x (chainBasis σ) :=
        Finset.mem_insert_of_mem ((evenPairElem_mem_chainBasis_iff σ i).mpr hσ_false)
      exact hxind.1 i ⟨hev, hxo ▸ Finset.mem_insert_self _ _⟩
  refine ⟨hbasis, fun x => ?_⟩
  constructor
  · intro hx
    exact (chainPairIndepSys σ).down_closed
      (Finset.insert_subset_iff.mpr ⟨hx, Finset.filter_subset _ _⟩) hind
  · intro hxins
    by_contra hxnot
    let i : Fin m := ⟨x.val / 2, by have hxlt := x.isLt; omega⟩
    have hpar := eq_even_or_odd_pair x
    change x = evenPairElem i ∨ x = oddPairElem i at hpar
    rw [mem_chainPairIndepSys] at hxins
    rcases hpar with hxe | hxo
    · have hev_not : evenPairElem i ∉ chainBasis σ := by
        simpa [hxe] using hxnot
      have hσ_true : σ i = true := by
        by_contra hne_f
        exact hev_not ((evenPairElem_mem_chainBasis_iff σ i).mpr (Bool.eq_false_iff.mpr hne_f))
      refine hxins.2 i ⟨hσ_true, hxe ▸ Finset.mem_insert_self _ _, fun j hjlt => ?_⟩
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩)
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · rw [hxe]
        change (chainElem σ j).val < (evenPairElem i).val
        dsimp [chainElem, evenPairElem]
        have hjv : j.val < i.val := hjlt
        split_ifs <;> omega
    · have hodd_not : oddPairElem i ∉ chainBasis σ := by
        simpa [hxo] using hxnot
      have hσ_false : σ i = false := by
        by_contra hne_t
        exact hodd_not ((oddPairElem_mem_chainBasis_iff σ i).mpr (Bool.eq_true_of_not_eq_false hne_t))
      have hev :
          evenPairElem i ∈ insert x ((chainBasis σ).filter (fun y => y < x)) := by
        refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · exact (evenPairElem_mem_chainBasis_iff σ i).mpr hσ_false
        · rw [hxo]
          change (evenPairElem i).val < (oddPairElem i).val
          dsimp [evenPairElem, oddPairElem]
          omega
      exact hxins.1 i ⟨hev, hxo ▸ Finset.mem_insert_self _ _⟩

end PNP.KUW88IndependenceOracleCore
