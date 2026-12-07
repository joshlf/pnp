/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResKSwitchingCore
import Mathlib.Data.Fintype.BigOperators

/-!
# Small-Restriction Spaces, Representation Trees, and the Covering-Number Lemma

This module sets up the combinatorial framework behind the switching lemma for small restrictions
of Segerlind, Buss, and Impagliazzo (*A Switching Lemma for Small Restrictions and Lower Bounds for
`k`-DNF Resolution*, *SIAM J. Comput.* 33(5):1171–1200, 2004, `doi:10.1137/S0097539703428555`;
conference version *FOCS 2002*).

All probabilities are exact finite counts. A restriction space is a finite index type `ι` with a
map `R : ι → PartialRes n`, and the probability of an event `P` is `cnt P / Fintype.card ι`.

## Main components

1. **Section 1 (terms and regularity):** term satisfaction `termSatBy`, consistency
   `TermConsistent`, variable-disjointness `PairwiseVarDisjoint`, and the regularity condition
   `SBIRegular R k num den`: for every list of `m` pairwise variable-disjoint consistent terms of
   width at most `k`, at most a `(num / den) ^ m` fraction of the restrictions satisfies none of
   them.
2. **Section 2 (representation trees):** `RepresentableBy φ ρ s` says that the restricted DNF
   `applyResDNF ρ φ` is computed by a decision tree of height at most `s`; `KDNFRepTree` packages
   such a tree, and `repTree_eval` records its exact semantics.
3. **Section 3 (greedy packings and covers):** `greedyDisjoint` builds a maximal packing of
   pairwise variable-disjoint consistent terms, and `sbi_small_cover` shows that its variables
   meet every nonempty consistent term.
4. **Section 4 (covering-number lemma):** `sbi_covering_number_lemma`: if the greedy packing has at
   least `m` terms, then under a regular space the fraction of restrictions that fail to force the
   DNF to `1` is at most `(num / den) ^ m`.
5. **Section 5 (independent small restrictions):** the product space `bernoulliRes n W b`, in which
   each variable independently takes one of `W` codes (`b` codes fix it to `true`, `b` codes fix it
   to `false`, and the remaining `W - 2 * b` leave it free). `bernoulli_sbiRegular` proves it is
   regular with ratio `(W ^ k - b ^ k) / W ^ k`, and `bernoulli_card_allSet` counts the
   restrictions that fix every variable of a given set.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace PNP.SBISmallRestrictionCore

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore

/-! ## Section 1: Terms, Disjointness, and Regular Restriction Spaces -/

/-- The partial restriction `ρ` fixes every literal of the term `t` to `true`. -/
def termSatBy {n : Nat} (ρ : PartialRes n) (t : ResKTerm n) : Prop :=
  ∀ l ∈ t, ρ l.var = some l.sign

/-- The term `t` never mentions a variable with both signs, so some assignment satisfies it. -/
def TermConsistent {n : Nat} (t : ResKTerm n) : Prop :=
  ∀ l ∈ t, ∀ l' ∈ t, l.var = l'.var → l.sign = l'.sign

/-- The terms `t` and `t'` share no variable. -/
def TermsVarDisjoint {n : Nat} (t t' : ResKTerm n) : Prop :=
  ∀ l ∈ t, ∀ l' ∈ t', l.var ≠ l'.var

/-- The terms in `Ts` are pairwise variable-disjoint. -/
def PairwiseVarDisjoint {n : Nat} (Ts : List (ResKTerm n)) : Prop :=
  Ts.Pairwise TermsVarDisjoint

/-- Variable-disjointness of two terms is symmetric. -/
theorem TermsVarDisjoint.symm {n : Nat} {t t' : ResKTerm n} (h : TermsVarDisjoint t t') :
    TermsVarDisjoint t' t :=
  fun l hl l' hl' heq => h l' hl' l hl heq.symm

/-- The number of indices of the finite space `ι` at which the predicate `P` holds. -/
noncomputable def cnt {ι : Type} [Fintype ι] (P : ι → Prop) : Nat :=
  (Finset.univ.filter P).card

/-- `cnt` agrees with the filtered cardinality under any decidability instance. -/
theorem cnt_eq_card {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    cnt P = (Finset.univ.filter P).card := by
  unfold cnt
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Counting is monotone under implication of predicates. -/
theorem cnt_mono {ι : Type} [Fintype ι] {P Q : ι → Prop} (h : ∀ i, P i → Q i) :
    cnt P ≤ cnt Q := by
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

/-- A count never exceeds the size of the space. -/
theorem cnt_le_card {ι : Type} [Fintype ι] (P : ι → Prop) : cnt P ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

/-- Union bound for two events. -/
theorem cnt_or_le {ι : Type} [Fintype ι] (P Q : ι → Prop) :
    cnt (fun i => P i ∨ Q i) ≤ cnt P + cnt Q := by
  dsimp only [cnt]
  refine Nat.le_trans (Finset.card_le_card fun i hi => ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  exact hi

/-- The impossible event has count zero. -/
theorem cnt_false {ι : Type} [Fintype ι] : cnt (fun _ : ι => False) = 0 := by
  simp [cnt]

/-- Union bound over a list of events indexed by `A`. -/
theorem cnt_exists_le_sum {ι α : Type} [Fintype ι] (P : α → ι → Prop) :
    ∀ A : List α, cnt (fun i => ∃ a ∈ A, P a i) ≤ (A.map fun a => cnt (P a)).sum
  | [] => by
      have h0 : cnt (fun i : ι => ∃ a ∈ ([] : List α), P a i) ≤ 0 := by
        rw [← cnt_false (ι := ι)]
        exact cnt_mono fun i ⟨a, ha, _⟩ => by cases ha
      exact Nat.le_trans h0 (Nat.zero_le _)
  | a :: A => by
      have ih := cnt_exists_le_sum P A
      calc cnt (fun i => ∃ x ∈ a :: A, P x i)
          ≤ cnt (fun i => P a i ∨ ∃ x ∈ A, P x i) :=
            cnt_mono fun i hi => by
              obtain ⟨x, hx, hpx⟩ := hi
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inl hpx
              · exact Or.inr ⟨x, hx', hpx⟩
        _ ≤ cnt (P a) + cnt (fun i => ∃ x ∈ A, P x i) := cnt_or_le _ _
        _ ≤ cnt (P a) + (A.map fun x => cnt (P x)).sum := Nat.add_le_add_left ih _
        _ = ((a :: A).map fun x => cnt (P x)).sum := by simp

/-- If fewer than all indices satisfy `P`, some index violates it. -/
theorem exists_not_of_cnt_lt {ι : Type} [Fintype ι] {P : ι → Prop}
    (h : cnt P < Fintype.card ι) : ∃ i, ¬ P i := by
  by_contra hall
  have hP : ∀ i, P i := fun i => by
    by_contra hi
    exact hall ⟨i, hi⟩
  have hge : Fintype.card ι ≤ cnt P := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card fun i _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP i
  omega

/-- **Small-restriction regularity (exact counting form).** For every list `Ts` of `m` pairwise
variable-disjoint consistent terms of width at most `k`, the number of restrictions in the space
`R` satisfying none of the terms is at most a `(num / den) ^ m` fraction of the space. For
independent restrictions in which each literal is fixed to `true` with probability `q`, one may
take `num / den = 1 - q ^ k`. -/
structure SBIRegular {n : Nat} {ι : Type} [Fintype ι] (R : ι → PartialRes n)
    (k num den : Nat) : Prop where
  -- The denominator of the decay ratio is positive.
  den_pos : 0 < den
  -- Exact decay bound for pairwise variable-disjoint consistent terms.
  decay : ∀ Ts : List (ResKTerm n), (∀ t ∈ Ts, t.length ≤ k ∧ TermConsistent t) →
    PairwiseVarDisjoint Ts →
    cnt (fun i => ∀ t ∈ Ts, ¬ termSatBy (R i) t) * den ^ Ts.length ≤
      num ^ Ts.length * Fintype.card ι

/-! ## Section 2: Representation Trees for Restricted `k`-DNFs -/

/-- The restricted DNF `applyResDNF ρ φ` is computed by a decision tree of height at most `s`. -/
def RepresentableBy {n : Nat} (φ : ResKDNF n) (ρ : PartialRes n) (s : Nat) : Prop :=
  ∃ T : ResKDT n, T.height ≤ s ∧ ∀ a : Assignment n, T.eval a = (applyResDNF ρ φ).eval a

/-- Failure event of the switching lemma: `φ` restricted by `ρ` has no decision tree of height at
most `s`. -/
def sbiFail {n : Nat} (φ : ResKDNF n) (s : Nat) (ρ : PartialRes n) : Prop :=
  ¬ RepresentableBy φ ρ s

/-- A representation tree: a decision tree of height at most `s` computing `φ` restricted by `ρ`. -/
structure KDNFRepTree {n : Nat} (φ : ResKDNF n) (ρ : PartialRes n) (s : Nat) where
  -- The decision tree.
  tree : ResKDT n
  -- The height bound.
  height_le : tree.height ≤ s
  -- The tree computes the restricted DNF.
  eval_eq : ∀ a : Assignment n, tree.eval a = (applyResDNF ρ φ).eval a

/-- A representation tree evaluates `φ` on the assignment patched by `ρ`. -/
theorem repTree_eval {n : Nat} {φ : ResKDNF n} {ρ : PartialRes n} {s : Nat}
    (T : KDNFRepTree φ ρ s) (a : Assignment n) :
    T.tree.eval a = φ.eval (patchAssign ρ a) := by
  rw [T.eval_eq a, applyResDNF_eval]

/-- Representability is the same as the existence of a representation tree. -/
theorem representableBy_iff_nonempty {n : Nat} {φ : ResKDNF n} {ρ : PartialRes n} {s : Nat} :
    RepresentableBy φ ρ s ↔ Nonempty (KDNFRepTree φ ρ s) :=
  ⟨fun ⟨T, hT, he⟩ => ⟨⟨T, hT, he⟩⟩, fun ⟨T⟩ => ⟨T.tree, T.height_le, T.eval_eq⟩⟩

/-- Representability is monotone in the height bound. -/
theorem RepresentableBy.mono {n : Nat} {φ : ResKDNF n} {ρ : PartialRes n} {s s' : Nat}
    (hs : s ≤ s') (h : RepresentableBy φ ρ s) : RepresentableBy φ ρ s' := by
  obtain ⟨T, hT, he⟩ := h
  exact ⟨T, Nat.le_trans hT hs, he⟩

/-- Failure is antitone in the height bound. -/
theorem sbiFail_anti {n : Nat} {φ : ResKDNF n} {ρ : PartialRes n} {s s' : Nat}
    (hs : s ≤ s') (h : sbiFail φ s' ρ) : sbiFail φ s ρ :=
  fun hr => h (hr.mono hs)

/-- Representability depends only on the semantics of the restricted DNF. -/
theorem representableBy_congr {n : Nat} {φ ψ : ResKDNF n} {ρ : PartialRes n} {s : Nat}
    (h : ∀ a, φ.eval a = ψ.eval a) : RepresentableBy φ ρ s ↔ RepresentableBy ψ ρ s := by
  have hr : ∀ a, (applyResDNF ρ φ).eval a = (applyResDNF ρ ψ).eval a := fun a => by
    rw [applyResDNF_eval, applyResDNF_eval, h]
  constructor
  · rintro ⟨T, hT, he⟩; exact ⟨T, hT, fun a => (he a).trans (hr a)⟩
  · rintro ⟨T, hT, he⟩; exact ⟨T, hT, fun a => (he a).trans (hr a).symm⟩

/-- A term satisfied by `ρ` restricts to the empty term. -/
theorem applyResTerm_of_termSatBy {n : Nat} {ρ : PartialRes n} {t : ResKTerm n}
    (h : termSatBy ρ t) : applyResTerm ρ t = some [] := by
  have hk : t.any (litKilledBy ρ) = false := by
    rw [List.any_eq_false]
    intro l hl
    have hρ := h l hl
    simp [litKilledBy, hρ]
  have hf : t.filter (fun l => !(litSatBy ρ l)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    have hρ := h l hl
    simp [litSatBy, hρ]
  simp only [applyResTerm, hk, Bool.false_eq_true, ↓reduceIte, hf]

/-- If `ρ` satisfies some term of `φ`, then `φ` restricted by `ρ` is the constant `true`, computed
by a single leaf. -/
theorem representableBy_zero_of_termSatBy {n : Nat} {φ : ResKDNF n} {ρ : PartialRes n}
    {t : ResKTerm n} (ht : t ∈ φ) (h : termSatBy ρ t) : RepresentableBy φ ρ 0 := by
  refine ⟨.leaf true, Nat.le_refl 0, fun a => ?_⟩
  have hmem : ([] : ResKTerm n) ∈ applyResDNF ρ φ :=
    List.mem_filterMap.mpr ⟨t, ht, applyResTerm_of_termSatBy h⟩
  exact ((ResKDNF.eval_eq_true_iff _ a).mpr ⟨[], hmem, rfl⟩).symm

/-- The consistent part of a DNF: the terms that some assignment satisfies. -/
noncomputable def consistentPart {n : Nat} (φ : ResKDNF n) : ResKDNF n :=
  φ.filter fun t => decide (TermConsistent t)

/-- A term true under some assignment is consistent. -/
theorem termConsistent_of_eval {n : Nat} {t : ResKTerm n} {a : Assignment n}
    (h : t.eval a = true) : TermConsistent t := by
  intro l hl l' hl' heq
  have h1 := (ResKTerm.eval_eq_true_iff t a).mp h l hl
  have h2 := (ResKTerm.eval_eq_true_iff t a).mp h l' hl'
  simp only [Lit.eval, beq_iff_eq] at h1 h2
  rw [← h1, ← h2, heq]

/-- Dropping inconsistent terms does not change the semantics of a DNF. -/
theorem consistentPart_eval {n : Nat} (φ : ResKDNF n) (a : Assignment n) :
    (consistentPart φ).eval a = φ.eval a := by
  induction φ with
  | nil => rfl
  | cons t ts ih =>
      dsimp only [consistentPart] at ih ⊢
      rw [List.filter_cons]
      by_cases hc : TermConsistent t
      · simp only [hc, decide_true, ↓reduceIte, ResKDNF.eval, List.any_cons]
        dsimp only [ResKDNF.eval] at ih
        rw [ih]
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hf : t.eval a = false := by
          cases he : t.eval a with
          | false => rfl
          | true => exact absurd (termConsistent_of_eval he) hc
        dsimp only [ResKDNF.eval] at ih ⊢
        rw [List.any_cons, hf, Bool.false_or, ih]

/-- Representability is unchanged by dropping inconsistent terms. -/
theorem representableBy_consistentPart {n : Nat} {φ : ResKDNF n} {ρ : PartialRes n} {s : Nat} :
    RepresentableBy (consistentPart φ) ρ s ↔ RepresentableBy φ ρ s :=
  representableBy_congr (consistentPart_eval φ)

/-- Every term of the consistent part is a consistent term of the original DNF. -/
theorem mem_consistentPart {n : Nat} {φ : ResKDNF n} {t : ResKTerm n} :
    t ∈ consistentPart φ ↔ t ∈ φ ∧ TermConsistent t := by
  simp [consistentPart, List.mem_filter]

/-- The consistent part of a `k`-DNF is a `k`-DNF. -/
theorem isKDNF_consistentPart {n k : Nat} {φ : ResKDNF n} (h : isKDNF k φ = true) :
    isKDNF k (consistentPart φ) = true :=
  isKDNF_eq_true_iff.mpr fun t ht =>
    isKDNF_eq_true_iff.mp h t (mem_consistentPart.mp ht).1

/-! ## Section 3: Greedy Disjoint Packings and Small Covers -/

/-- Greedy scan: add each consistent term that is variable-disjoint from every term selected so
far. The accumulator `sel` holds the selected terms. -/
noncomputable def greedyAux {n : Nat} : List (ResKTerm n) → List (ResKTerm n) → List (ResKTerm n)
  | sel, [] => sel
  | sel, t :: ts =>
      if TermConsistent t ∧ ∀ s ∈ sel, TermsVarDisjoint s t then greedyAux (t :: sel) ts
      else greedyAux sel ts

/-- A maximal greedy packing of pairwise variable-disjoint consistent terms of `φ`. -/
noncomputable def greedyDisjoint {n : Nat} (φ : ResKDNF n) : List (ResKTerm n) :=
  greedyAux [] φ

/-- All variables occurring in a list of terms, with repetition. -/
def termVarList {n : Nat} (Ts : List (ResKTerm n)) : List (Fin n) :=
  Ts.flatMap fun t => t.map Lit.var

/-- Every term selected by the greedy scan is an accumulated term or a scanned term. -/
theorem greedyAux_subset {n : Nat} :
    ∀ (sel ts : List (ResKTerm n)), ∀ s ∈ greedyAux sel ts, s ∈ sel ∨ s ∈ ts
  | sel, [], s, hs => Or.inl hs
  | sel, t :: ts, s, hs => by
      dsimp only [greedyAux] at hs
      split_ifs at hs with h
      · rcases greedyAux_subset (t :: sel) ts s hs with h1 | h1
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h2
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rcases greedyAux_subset sel ts s hs with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- The greedy scan never discards an accumulated term. -/
theorem greedyAux_mono {n : Nat} :
    ∀ (sel ts : List (ResKTerm n)), ∀ s ∈ sel, s ∈ greedyAux sel ts
  | sel, [], s, hs => hs
  | sel, t :: ts, s, hs => by
      dsimp only [greedyAux]
      split_ifs with h
      · exact greedyAux_mono (t :: sel) ts s (List.mem_cons_of_mem _ hs)
      · exact greedyAux_mono sel ts s hs

/-- The greedy scan preserves pairwise variable-disjointness and consistency of the selection. -/
theorem greedyAux_pairwise {n : Nat} :
    ∀ (sel ts : List (ResKTerm n)), PairwiseVarDisjoint sel → (∀ s ∈ sel, TermConsistent s) →
      PairwiseVarDisjoint (greedyAux sel ts) ∧ ∀ s ∈ greedyAux sel ts, TermConsistent s
  | sel, [], hp, hc => ⟨hp, hc⟩
  | sel, t :: ts, hp, hc => by
      dsimp only [greedyAux]
      split_ifs with h
      · refine greedyAux_pairwise (t :: sel) ts ?_ ?_
        · exact List.pairwise_cons.mpr ⟨fun s hs => (h.2 s hs).symm, hp⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact h.1
          · exact hc s hs'
      · exact greedyAux_pairwise sel ts hp hc

/-- Every consistent scanned term is selected or shares a variable with a selected term. -/
theorem greedyAux_cover {n : Nat} :
    ∀ (sel ts : List (ResKTerm n)), ∀ t ∈ ts, TermConsistent t →
      t ∈ greedyAux sel ts ∨ ∃ s ∈ greedyAux sel ts, ¬ TermsVarDisjoint s t
  | sel, [], t, ht, _ => by cases ht
  | sel, t₀ :: ts, t, ht, hct => by
      rcases List.mem_cons.mp ht with rfl | ht'
      · dsimp only [greedyAux]
        split_ifs with h
        · exact Or.inl (greedyAux_mono _ ts t List.mem_cons_self)
        · right
          have hn : ¬ ∀ s ∈ sel, TermsVarDisjoint s t := fun hall => h ⟨hct, hall⟩
          by_contra hno
          apply hn
          intro s hs
          by_contra hd
          exact hno ⟨s, greedyAux_mono sel ts s hs, hd⟩
      · dsimp only [greedyAux]
        split_ifs with h
        · exact greedyAux_cover (t₀ :: sel) ts t ht' hct
        · exact greedyAux_cover sel ts t ht' hct

/-- The greedy packing consists of terms of `φ`. -/
theorem greedyDisjoint_subset {n : Nat} {φ : ResKDNF n} {s : ResKTerm n}
    (hs : s ∈ greedyDisjoint φ) : s ∈ φ := by
  rcases greedyAux_subset [] φ s hs with h | h
  · cases h
  · exact h

/-- The greedy packing is pairwise variable-disjoint and consists of consistent terms. -/
theorem greedyDisjoint_pairwise {n : Nat} (φ : ResKDNF n) :
    PairwiseVarDisjoint (greedyDisjoint φ) ∧ ∀ s ∈ greedyDisjoint φ, TermConsistent s :=
  greedyAux_pairwise [] φ List.Pairwise.nil fun _ h => by cases h

/-- Every variable list built from terms of width at most `j` has length at most `j` times the
number of terms. -/
theorem termVarList_length_le {n j : Nat} :
    ∀ Ts : List (ResKTerm n), (∀ t ∈ Ts, t.length ≤ j) → (termVarList Ts).length ≤ j * Ts.length
  | [], _ => by simp [termVarList]
  | t :: Ts, h => by
      have ih := termVarList_length_le Ts fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
      have ht := h t List.mem_cons_self
      dsimp only [termVarList] at ih ⊢
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.mul_succ]
      omega

/-- **Small cover.** The variables of the greedy packing of a DNF of width at most `j` number at
most `j` times the size of the packing, and they meet every nonempty consistent term. -/
theorem sbi_small_cover {n j : Nat} (φ : ResKDNF n) (hφ : isKDNF j φ = true) :
    (termVarList (greedyDisjoint φ)).length ≤ j * (greedyDisjoint φ).length ∧
      ∀ t ∈ φ, TermConsistent t → t ≠ [] → ∃ l ∈ t, l.var ∈ termVarList (greedyDisjoint φ) := by
  refine ⟨termVarList_length_le _ fun t ht =>
    isKDNF_eq_true_iff.mp hφ t (greedyDisjoint_subset ht), fun t ht hct hne => ?_⟩
  rcases greedyAux_cover [] φ t ht hct with hin | ⟨s, hs, hd⟩
  · obtain ⟨l, ls, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨l, List.mem_cons_self, ?_⟩
    exact List.mem_flatMap.mpr ⟨l :: ls, hin, List.mem_map_of_mem List.mem_cons_self⟩
  · have : ∃ l ∈ s, ∃ l' ∈ t, l.var = l'.var := by
      by_contra hno
      exact hd fun l hl l' hl' heq => hno ⟨l, hl, l', hl', heq⟩
    obtain ⟨l, hl, l', hl', heq⟩ := this
    refine ⟨l', hl', ?_⟩
    rw [← heq]
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hl⟩

/-! ## Section 4: The Covering-Number Lemma -/

/-- **Segerlind–Buss–Impagliazzo covering-number lemma (exact counting form).** Let `R` be a
restriction space that is regular for width-`k` terms with ratio `num / den`, and let `φ` be a
`k`-DNF whose consistent part has a greedy packing of at least `m` pairwise variable-disjoint terms
(so its covering number exceeds `m - 1`). Then at most a `(num / den) ^ m` fraction of the
restrictions fails to force `φ` to `1`; in particular, at most that fraction fails to make `φ`
representable by a decision tree of any height `s`. -/
theorem sbi_covering_number_lemma {n k num den : Nat} {ι : Type} [Fintype ι]
    {R : ι → PartialRes n} (hreg : SBIRegular R k num den) (φ : ResKDNF n)
    (hφ : isKDNF k φ = true) (m : Nat) (hm : m ≤ (greedyDisjoint (consistentPart φ)).length)
    (s : Nat) :
    cnt (fun i => sbiFail φ s (R i)) * den ^ m ≤ num ^ m * Fintype.card ι := by
  let G := greedyDisjoint (consistentPart φ)
  let Ts := G.take m
  have hlen : Ts.length = m := by
    simp only [Ts, List.length_take]
    exact Nat.min_eq_left hm
  obtain ⟨hpw, hcons⟩ := greedyDisjoint_pairwise (consistentPart φ)
  have hTsG : ∀ t ∈ Ts, t ∈ G := fun t ht => List.mem_of_mem_take ht
  have hTsφ : ∀ t ∈ Ts, t ∈ φ := fun t ht =>
    (mem_consistentPart.mp (greedyDisjoint_subset (hTsG t ht))).1
  have hdecay := hreg.decay Ts (fun t ht =>
      ⟨isKDNF_eq_true_iff.mp hφ t (hTsφ t ht), hcons t (hTsG t ht)⟩)
    (hpw.sublist (List.take_sublist m G))
  rw [hlen] at hdecay
  refine Nat.le_trans (Nat.mul_le_mul_right _ (cnt_mono fun i hi => ?_)) hdecay
  intro t ht hsat
  exact hi ((representableBy_zero_of_termSatBy (hTsφ t ht) hsat).mono (Nat.zero_le s))

/-! ## Section 5: Independent Small Restrictions -/

/-- Complementary counts add up to the size of the space. -/
theorem cnt_not_add {ι : Type} [Fintype ι] (P : ι → Prop) :
    cnt (fun i => ¬ P i) + cnt P = Fintype.card ι := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) P
  rw [Finset.card_univ] at h
  rw [cnt_eq_card (fun i => ¬ P i), cnt_eq_card P]
  omega

/-- Counting a coordinatewise box `{f | ∀ v, f v ∈ A v}` in the product space. -/
theorem cnt_box {n W : Nat} (A : Fin n → Finset (Fin W)) :
    cnt (fun f : Fin n → Fin W => ∀ v, f v ∈ A v) = ∏ v, (A v).card := by
  have h : Finset.univ.filter (fun f : Fin n → Fin W => ∀ v, f v ∈ A v) =
      Fintype.piFinset A := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [cnt_eq_card, h, Fintype.card_piFinset]

/-- A product of two constants selected by membership in `S`. -/
theorem prod_ite_mem_const {n : Nat} (S : Finset (Fin n)) (x y : Nat) :
    (∏ v : Fin n, if v ∈ S then x else y) = x ^ S.card * y ^ (n - S.card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun v => v ∈ S)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The shift embedding `d ↦ lo + d` of `Fin b` into `Fin W` (for `lo + b ≤ W`). -/
def shiftEmb (lo b W : Nat) (h : lo + b ≤ W) : Fin b ↪ Fin W where
  toFun d := ⟨lo + d.val, by omega⟩
  inj' := by
    intro d₁ d₂ hd
    have h' : lo + d₁.val = lo + d₂.val := Fin.val_eq_of_eq hd
    exact Fin.ext (by omega)

/-- The value of the shift embedding. -/
theorem shiftEmb_val (lo b W : Nat) (h : lo + b ≤ W) (d : Fin b) :
    (shiftEmb lo b W h d).val = lo + d.val := rfl

/-- The codes `lo, lo + 1, ..., lo + b - 1` of `Fin W` number exactly `b`. -/
theorem card_codes_range {W : Nat} (lo b : Nat) (h : lo + b ≤ W) :
    (Finset.univ.filter (fun c : Fin W => lo ≤ c.val ∧ c.val < lo + b)).card = b := by
  have hset : Finset.univ.filter (fun c : Fin W => lo ≤ c.val ∧ c.val < lo + b) =
      (Finset.univ : Finset (Fin b)).map (shiftEmb lo b W h) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨c.val - lo, by omega⟩, Fin.ext ?_⟩
      rw [shiftEmb_val]
      simp only
      omega
    · rintro ⟨d, hd⟩
      rw [← hd, shiftEmb_val]
      omega
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Decode an outcome code of `Fin W`: codes below `b` fix the variable to `true`, codes in
`[b, 2 * b)` fix it to `false`, and all other codes leave it free. -/
def bernDecode (b : Nat) {W : Nat} (c : Fin W) : Option Bool :=
  if c.val < b then some true else if c.val < 2 * b then some false else none

/-- **Independent small restrictions.** Each variable independently draws one of `W` equally
likely codes; it is fixed to `true` with probability `b / W`, to `false` with probability `b / W`,
and left free with probability `1 - 2 * b / W`. -/
def bernoulliRes (n W b : Nat) (f : Fin n → Fin W) : PartialRes n :=
  fun v => bernDecode b (f v)

/-- The codes fixing a variable to `s` form an interval of length `b`. -/
theorem bernDecode_eq_some_iff {b W : Nat} (c : Fin W) (s : Bool) :
    bernDecode b c = some s ↔ (if s then 0 else b) ≤ c.val ∧ c.val < (if s then 0 else b) + b := by
  unfold bernDecode
  cases s <;> by_cases h1 : c.val < b <;> by_cases h2 : c.val < 2 * b <;> simp [h1, h2] <;> omega

/-- The codes fixing a variable are exactly those below `2 * b`. -/
theorem bernDecode_ne_none_iff {b W : Nat} (c : Fin W) :
    bernDecode b c ≠ none ↔ 0 ≤ c.val ∧ c.val < 0 + 2 * b := by
  unfold bernDecode
  by_cases h1 : c.val < b <;> by_cases h2 : c.val < 2 * b <;> simp [h1, h2] <;> omega

/-- Exactly `b` codes fix a variable to any given value. -/
theorem card_codes_some {b W : Nat} (hb : 2 * b ≤ W) (s : Bool) :
    (Finset.univ.filter (fun c : Fin W => bernDecode b c = some s)).card = b := by
  rw [Finset.filter_congr fun c _ => bernDecode_eq_some_iff c s]
  exact card_codes_range _ b (by cases s <;> simp <;> omega)

/-- Exactly `2 * b` codes fix a variable. -/
theorem card_codes_set {b W : Nat} (hb : 2 * b ≤ W) :
    (Finset.univ.filter (fun c : Fin W => bernDecode b c ≠ none)).card = 2 * b := by
  rw [Finset.filter_congr fun c _ => bernDecode_ne_none_iff c]
  exact card_codes_range 0 (2 * b) (by omega)

/-- Codes compatible with every literal of `t` on variable `v`. -/
noncomputable def termCodes {n : Nat} (b : Nat) {W : Nat} (t : ResKTerm n) (v : Fin n) :
    Finset (Fin W) :=
  Finset.univ.filter fun c => ∀ l ∈ t, l.var = v → bernDecode b c = some l.sign

/-- A term is satisfied by an independent small restriction iff every coordinate lies in its
compatible code set. -/
theorem termSatBy_bernoulli_iff {n W b : Nat} (t : ResKTerm n) (f : Fin n → Fin W) :
    termSatBy (bernoulliRes n W b f) t ↔ ∀ v, f v ∈ termCodes b t v := by
  constructor
  · intro h v
    simp only [termCodes, Finset.mem_filter, Finset.mem_univ, true_and]
    intro l hl hv
    subst hv
    exact h l hl
  · intro h l hl
    have hv := h l.var
    simp only [termCodes, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv l hl rfl

/-- For a consistent term, each variable of the term has `b` compatible codes and every other
variable has `W`. -/
theorem card_termCodes {n W b : Nat} (hb : 2 * b ≤ W) {t : ResKTerm n} (hc : TermConsistent t)
    (v : Fin n) :
    (termCodes (W := W) b t v).card = if v ∈ (t.map Lit.var).toFinset then b else W := by
  split_ifs with hv
  · obtain ⟨l, hl, hlv⟩ : ∃ l ∈ t, l.var = v := by
      simpa [List.mem_toFinset, List.mem_map] using hv
    have hcongr : termCodes (W := W) b t v =
        Finset.univ.filter (fun c : Fin W => bernDecode b c = some l.sign) := by
      ext c
      simp only [termCodes, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h l hl hlv
      · intro h l' hl' hl'v
        rw [hc l' hl' l hl (hl'v.trans hlv.symm)]
        exact h
    rw [hcongr]
    exact card_codes_some hb l.sign
  · have hall : termCodes (W := W) b t v = Finset.univ := by
      ext c
      simp only [termCodes, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro l hl hlv
      exact absurd (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, hlv⟩)) hv
    rw [hall, Finset.card_univ, Fintype.card_fin]

/-- A consistent term of width at most `k` is satisfied by at least a `(b / W) ^ k` fraction of the
independent small restrictions. -/
theorem bernoulli_termSat_count {n W b k : Nat} (hb : 2 * b ≤ W) {t : ResKTerm n}
    (hc : TermConsistent t) (hk : t.length ≤ k) :
    b ^ k * W ^ n ≤ cnt (fun f : Fin n → Fin W => termSatBy (bernoulliRes n W b f) t) * W ^ k := by
  let S := (t.map Lit.var).toFinset
  have hcnt : cnt (fun f : Fin n → Fin W => termSatBy (bernoulliRes n W b f) t) =
      b ^ S.card * W ^ (n - S.card) := by
    have h1 : (fun f : Fin n → Fin W => termSatBy (bernoulliRes n W b f) t) =
        fun f => ∀ v, f v ∈ termCodes b t v :=
      funext fun f => propext (termSatBy_bernoulli_iff t f)
    rw [h1, cnt_box, Finset.prod_congr rfl fun v _ => card_termCodes hb hc v]
    exact prod_ite_mem_const S b W
  rw [hcnt]
  have hdk : S.card ≤ k :=
    Nat.le_trans (List.toFinset_card_le _) (by rw [List.length_map]; exact hk)
  have hdn : S.card ≤ n := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_fin] at this
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hdk
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hdn
  have hny : n - S.card = y := by omega
  have hWn : W ^ n = W ^ (S.card + y) := by rw [← hy]
  rw [hny, he, hWn]
  have hbW : b ^ e ≤ W ^ e := Nat.pow_le_pow_left (by omega) e
  calc b ^ (S.card + e) * W ^ (S.card + y)
      = (b ^ S.card * W ^ y * W ^ S.card) * b ^ e := by ring
    _ ≤ (b ^ S.card * W ^ y * W ^ S.card) * W ^ e := Nat.mul_le_mul_left _ hbW
    _ = b ^ S.card * W ^ y * W ^ (S.card + e) := by ring

/-- Merge two outcome vectors: take `f` on `S` and `g` off `S`. -/
def mergeOn {n W : Nat} (S : Finset (Fin n)) (f g : Fin n → Fin W) : Fin n → Fin W :=
  fun v => if v ∈ S then f v else g v

/-- Merging twice along the same set recovers the first outcome vector. -/
theorem mergeOn_mergeOn {n W : Nat} (S : Finset (Fin n)) (f g : Fin n → Fin W) :
    mergeOn S (mergeOn S f g) (mergeOn S g f) = f := by
  funext v
  by_cases hv : v ∈ S <;> simp [mergeOn, hv]

/-- **Independence in the product space.** If `P` depends only on the coordinates in `S` and `Q`
depends only on the coordinates outside `S`, then
`cnt P * cnt Q = cnt (P ∧ Q) * W ^ n`. -/
theorem cnt_mul_cnt_of_indep {n W : Nat} (S : Finset (Fin n)) (P Q : (Fin n → Fin W) → Prop)
    (hP : ∀ f g, (∀ v ∈ S, f v = g v) → (P f ↔ P g))
    (hQ : ∀ f g, (∀ v, v ∉ S → f v = g v) → (Q f ↔ Q g)) :
    cnt P * cnt Q = cnt (fun f => P f ∧ Q f) * W ^ n := by
  have hmP : ∀ f g, P (mergeOn S f g) ↔ P f := fun f g =>
    hP _ _ fun v hv => by simp [mergeOn, hv]
  have hmQ : ∀ f g, Q (mergeOn S f g) ↔ Q g := fun f g =>
    hQ _ _ fun v hv => by simp [mergeOn, hv]
  have hW : W ^ n = (Finset.univ : Finset (Fin n → Fin W)).card := by simp
  rw [cnt_eq_card P, cnt_eq_card Q, cnt_eq_card (fun f => P f ∧ Q f)]
  rw [← Finset.card_product, hW, ← Finset.card_product]
  refine Finset.card_nbij' (fun p => (mergeOn S p.1 p.2, mergeOn S p.2 p.1))
    (fun p => (mergeOn S p.1 p.2, mergeOn S p.2 p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨f, g⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at h ⊢
    exact ⟨(hmP f g).mpr h.1, (hmQ f g).mpr h.2⟩
  · rintro ⟨f, g⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at h ⊢
    exact ⟨(hmP f g).mpr h.1, (hmQ g f).mpr h.2⟩
  · rintro ⟨f, g⟩ _
    simp only [mergeOn_mergeOn]
  · rintro ⟨f, g⟩ _
    simp only [mergeOn_mergeOn]

/-- **Regularity of independent small restrictions.** The space `bernoulliRes n W b` (with
`2 * b ≤ W`) is regular for width-`k` terms with ratio `(W ^ k - b ^ k) / W ^ k`: for `m` pairwise
variable-disjoint consistent terms of width at most `k`, the probability that none is satisfied is
at most `(1 - (b / W) ^ k) ^ m`. -/
theorem bernoulli_sbiRegular (n W b k : Nat) (hb : 2 * b ≤ W) (hW : 0 < W) :
    SBIRegular (bernoulliRes n W b) k (W ^ k - b ^ k) (W ^ k) := by
  refine ⟨Nat.pow_pos hW, fun Ts hTs hpw => ?_⟩
  induction Ts with
  | nil =>
      simp only [List.length_nil, pow_zero, Nat.mul_one, Nat.one_mul]
      exact cnt_le_card _
  | cons t Ts ih =>
      obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
      have ih' := ih (fun t' ht' => hTs t' (List.mem_cons_of_mem _ ht')) hpw'
      obtain ⟨htk, htc⟩ := hTs t List.mem_cons_self
      let S := (t.map Lit.var).toFinset
      let P : (Fin n → Fin W) → Prop := fun f => ¬ termSatBy (bernoulliRes n W b f) t
      let Q : (Fin n → Fin W) → Prop := fun f => ∀ t' ∈ Ts, ¬ termSatBy (bernoulliRes n W b f) t'
      have hev : (fun f : Fin n → Fin W => ∀ t' ∈ t :: Ts, ¬ termSatBy (bernoulliRes n W b f) t') =
          fun f => P f ∧ Q f := by
        funext f
        simp only [List.forall_mem_cons, P, Q]
      have hP : ∀ f g : Fin n → Fin W, (∀ v ∈ S, f v = g v) → (P f ↔ P g) := by
        intro f g hfg
        have hsat : termSatBy (bernoulliRes n W b f) t ↔ termSatBy (bernoulliRes n W b g) t := by
          have hv : ∀ l ∈ t, f l.var = g l.var := fun l hl =>
            hfg l.var (List.mem_toFinset.mpr (List.mem_map_of_mem hl))
          constructor
          · intro h l hl; have := h l hl; simp only [bernoulliRes] at this ⊢; rwa [← hv l hl]
          · intro h l hl; have := h l hl; simp only [bernoulliRes] at this ⊢; rwa [hv l hl]
        exact not_congr hsat
      have hQ : ∀ f g : Fin n → Fin W, (∀ v, v ∉ S → f v = g v) → (Q f ↔ Q g) := by
        intro f g hfg
        have hv : ∀ t' ∈ Ts, ∀ l ∈ t', f l.var = g l.var := by
          intro t' ht' l hl
          refine hfg l.var fun hmem => ?_
          obtain ⟨l₀, hl₀, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
          exact hdisj t' ht' l₀ hl₀ l hl heq
        constructor
        · intro h t' ht' hs
          refine h t' ht' fun l hl => ?_
          have := hs l hl; simp only [bernoulliRes] at this ⊢; rwa [hv t' ht' l hl]
        · intro h t' ht' hs
          refine h t' ht' fun l hl => ?_
          have := hs l hl; simp only [bernoulliRes] at this ⊢; rwa [← hv t' ht' l hl]
      have hind := cnt_mul_cnt_of_indep S P Q hP hQ
      have hcompl := cnt_not_add (fun f : Fin n → Fin W => termSatBy (bernoulliRes n W b f) t)
      have hsat := bernoulli_termSat_count (k := k) hb htc htk
      simp only [Fintype.card_fun, Fintype.card_fin] at hcompl ih' ⊢
      rw [hev]
      have hWn : 0 < W ^ n := Nat.pow_pos hW
      have hPbound : cnt P * W ^ k ≤ (W ^ k - b ^ k) * W ^ n := by
        have hPeq : cnt P = W ^ n - cnt (fun f : Fin n → Fin W =>
            termSatBy (bernoulliRes n W b f) t) := by
          show cnt (fun f : Fin n → Fin W => ¬ termSatBy (bernoulliRes n W b f) t) = _
          omega
        rw [hPeq, Nat.sub_mul, Nat.sub_mul, Nat.mul_comm (W ^ k) (W ^ n)]
        exact Nat.sub_le_sub_left hsat _
      refine Nat.le_of_mul_le_mul_right ?_ hWn
      calc cnt (fun f => P f ∧ Q f) * (W ^ k) ^ (t :: Ts).length * W ^ n
          = (cnt P * W ^ k) * (cnt Q * (W ^ k) ^ Ts.length) := by
            rw [List.length_cons, pow_succ]
            calc cnt (fun f => P f ∧ Q f) * ((W ^ k) ^ Ts.length * W ^ k) * W ^ n
                = (cnt (fun f => P f ∧ Q f) * W ^ n) * (W ^ k * (W ^ k) ^ Ts.length) := by ring
              _ = (cnt P * cnt Q) * (W ^ k * (W ^ k) ^ Ts.length) := by rw [hind]
              _ = (cnt P * W ^ k) * (cnt Q * (W ^ k) ^ Ts.length) := by ring
        _ ≤ ((W ^ k - b ^ k) * W ^ n) * ((W ^ k - b ^ k) ^ Ts.length * W ^ n) :=
            Nat.mul_le_mul hPbound ih'
        _ = (W ^ k - b ^ k) ^ (t :: Ts).length * W ^ n * W ^ n := by
            rw [List.length_cons, pow_succ]; ring

/-- **Smallness.** The number of independent small restrictions fixing every variable of a set `S`
is exactly `(2 * b) ^ |S| * W ^ (n - |S|)`, i.e. a `(2 * b / W) ^ |S|` fraction. -/
theorem bernoulli_card_allSet {n W b : Nat} (hb : 2 * b ≤ W) (S : Finset (Fin n)) :
    cnt (fun f : Fin n → Fin W => ∀ v ∈ S, bernoulliRes n W b f v ≠ none) =
      (2 * b) ^ S.card * W ^ (n - S.card) := by
  let A : Fin n → Finset (Fin W) := fun v =>
    if v ∈ S then Finset.univ.filter (fun c : Fin W => bernDecode b c ≠ none) else Finset.univ
  have h1 : (fun f : Fin n → Fin W => ∀ v ∈ S, bernoulliRes n W b f v ≠ none) =
      fun f => ∀ v, f v ∈ A v := by
    funext f
    apply propext
    constructor
    · intro h v
      by_cases hv : v ∈ S
      · simp only [A, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h v hv
      · simp [A, hv]
    · intro h v hv
      have := h v
      simp only [A, hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  rw [h1, cnt_box]
  have h2 : ∀ v, (A v).card = if v ∈ S then 2 * b else W := by
    intro v
    by_cases hv : v ∈ S
    · simp only [A, hv, ↓reduceIte]; exact card_codes_set hb
    · simp [A, hv]
  rw [Finset.prod_congr rfl fun v _ => h2 v]
  exact prod_ite_mem_const S (2 * b) W

/-- **Most variables stay free.** For each variable `v`, the restrictions leaving `v` free form a
`(W - 2 * b) / W` fraction of the independent small-restriction space. -/
theorem bernoulli_card_free {n W b : Nat} (hb : 2 * b ≤ W) (v : Fin n) :
    cnt (fun f : Fin n → Fin W => bernoulliRes n W b f v = none) * W = (W - 2 * b) * W ^ n := by
  have hset := bernoulli_card_allSet (n := n) (W := W) hb {v}
  have hcompl := cnt_not_add (fun f : Fin n → Fin W => bernoulliRes n W b f v = none)
  have h1 : (fun f : Fin n → Fin W => ∀ u ∈ ({v} : Finset (Fin n)), bernoulliRes n W b f u ≠ none) =
      fun f => ¬ bernoulliRes n W b f v = none := by
    funext f; simp
  rw [h1, Finset.card_singleton, pow_one] at hset
  simp only [Fintype.card_fun, Fintype.card_fin] at hcompl
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt)
  have hWn : W ^ n = W ^ (n - 1) * W := by
    rw [← pow_succ]; congr 1; omega
  have hfree : cnt (fun f : Fin n → Fin W => bernoulliRes n W b f v = none) =
      W ^ n - 2 * b * W ^ (n - 1) := by omega
  rw [hfree, Nat.sub_mul, Nat.sub_mul, hWn]
  congr 1 <;> ring

end PNP.SBISmallRestrictionCore
