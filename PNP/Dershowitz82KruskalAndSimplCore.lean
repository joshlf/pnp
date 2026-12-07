/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Dershowitz82TermOrderCore
import Mathlib.Order.WellQuasiOrder

/-!
# Higman's Lemma, Kruskal's Tree Theorem, and Dershowitz's Simplification-Ordering Theorem

This module formalizes the well-quasi-order engine and **Theorem 1** of Nachum Dershowitz,
*"Orderings for term-rewriting systems"*, *Theoretical Computer Science* **17**(3):279–301
(March 1982), `doi:10.1016/0304-3975(82)90026-3`.

## Main Results

1. **WQO calculus and well-foundedness extraction (`IsWQO`, `Bad`, `wf_of_isWQO_compat`):**
   Bridges Mathlib's `WellQuasiOrdered` with bad-sequence reasoning and proves that any strict
   partial order containing the strict part of a WQO is well-founded.
2. **Nash-Williams Minimal Bad Sequence Theorem (`exists_minimal_bad_seq`):** Given any
   `Nat`-valued rank function `rank : α → Nat` and any bad sequence for `R`, constructs a
   pointwise rank-minimal bad sequence.
3. **Higman's Lemma (`higman_lemma`, `higman_finite_alphabet`):** If `R` is a reflexive,
   transitive WQO on `α`, then `ListEmb R` is a WQO on `List α` (proved via Nash-Williams
   minimal bad sequences ranked by `List.length`).
4. **Kruskal's Tree Theorem (`kruskal_tree_theorem`, `kruskal_finite_signature`,
   `kruskal_ground_trees`):** If `leF` and `leV` are reflexive, transitive WQOs on `F` and `V`,
   then `HomeoEmb leF leV` is a WQO on `FTerm F V` (proved via Nash-Williams minimal bad
   sequences ranked by `FTerm.size` and Higman's Lemma on immediate subterms). In particular,
   over any finite signature `F`, `TreeEmb F Empty` is a WQO on ground trees.
5. **Flagship Theorem 1 — Dershowitz's Simplification-Ordering Theorem
   (`dershowitz_simplification_wf_finite`, `dershowitz_simplification_wf_ground`,
   `dershowitz_simplification_wf_stable`, `dershowitz_simplification_termination`,
   `dershowitz_fixedArity_simplification_wf_finite`,
   `dershowitz_fixedArity_simplification_wf_stable`):** Over a finite signature, every
   simplification ordering (varyadic with deletion, or fixed-arity without deletion) contains
   strict homeomorphic embedding and is therefore well-founded without a separate
   well-foundedness proof; when additionally closed under substitutions, it immediately yields
   a `ReductionOrdering` and proves `SN R`.
6. **Self-embedding obstruction (`no_simplification_ordering_of_treeEmb`,
   `no_fixedArity_simplification_ordering_of_treeEmb`):** Any rule `l → r` with `l ⊴_emb r`
   cannot be oriented by any simplification ordering.

## Prior Art and References

* Graham Higman (1952), *"Ordering by divisibility in abstract algebras"*, *Proc. LMS*.
* Joseph B. Kruskal (1960), *"Well-quasi-ordering, the tree theorem, and Vazsonyi's
  conjecture"*, *Trans. AMS* 95:210–225.
* C. St. J. A. Nash-Williams (1963), *"On well-quasi-ordering finite trees"*, *Proc. Cambridge
  Philos. Soc.* 59:833–835.
* Nachum Dershowitz (1982), *"Orderings for term-rewriting systems"*, *TCS* 17(3):279–301,
  `doi:10.1016/0304-3975(82)90026-3`.
* Prior mechanizations include Isabelle AFP `Well_Quasi_Orders` (Sternagel), `IsaFoR`/CeTA,
  and `CoLoR` (Coq).
-/

namespace PNP.Dershowitz82KruskalAndSimplCore

open PNP.Dershowitz82TermOrderCore

/-! ## Section 1: Well-Quasi-Orders, Bad Sequences, and Well-Foundedness -/

/-- Well-quasi-order predicate: every infinite sequence has indices `i < j` with `R (f i) (f j)`.
Definitionally equal to Mathlib's `WellQuasiOrdered`. -/
abbrev IsWQO {α : Type} (R : α → α → Prop) : Prop :=
  WellQuasiOrdered R

/-- A sequence `f : Nat → α` is bad for `R` when no earlier entry relates to a later entry. -/
def Bad {α : Type} (R : α → α → Prop) (f : Nat → α) : Prop :=
  ∀ i j, i < j → ¬ R (f i) (f j)

/-- A relation is a WQO if and only if it admits no bad sequence. -/
theorem isWQO_iff_not_exists_bad {α : Type} {R : α → α → Prop} :
    IsWQO R ↔ ¬ ∃ f : Nat → α, Bad R f := by
  constructor
  · rintro hwqo ⟨f, hbad⟩
    rcases hwqo f with ⟨i, j, hij, hrel⟩
    exact hbad i j hij hrel
  · intro hno f
    exact Classical.byContradiction fun h =>
      hno ⟨f, fun i j hij hrel => h ⟨i, j, hij, hrel⟩⟩

/-- Equality on any finite type is a WQO (by pigeonhole). -/
theorem isWQO_eq_of_finite (α : Type) [Finite α] : IsWQO (@Eq α) :=
  Finite.wellQuasiOrdered (@Eq α)

/-- Weakening preserves `IsWQO`. -/
theorem isWQO_mono {α : Type} {R S : α → α → Prop} (hsub : ∀ a b, R a b → S a b)
    (hR : IsWQO R) : IsWQO S := by
  intro f
  rcases hR f with ⟨i, j, hij, hrel⟩
  exact ⟨i, j, hij, hsub _ _ hrel⟩

/-- Restricting a WQO to any subtype `{x : α // P x}` yields a WQO. -/
theorem isWQO_subtype {α : Type} {R : α → α → Prop} (P : α → Prop) (hR : IsWQO R) :
    IsWQO (fun (a b : {x : α // P x}) => R a.1 b.1) := by
  intro f
  exact hR (fun n => (f n).1)

/-- Monotone subsequence extraction for a reflexive, transitive WQO. -/
theorem isWQO_exists_monotone_subseq {α : Type} {R : α → α → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hR : IsWQO R) (f : Nat → α) :
    ∃ φ : Nat → Nat, StrictMono φ ∧ ∀ i j, i ≤ j → R (f (φ i)) (f (φ j)) := by
  have : IsPreorder α R :=
    { refl := hrefl
      trans := fun _ _ _ => htrans }
  rcases hR.exists_monotone_subseq f with ⟨g, hg⟩
  exact ⟨g, g.strictMono, hg⟩

/-- Product of two WQOs (with the first a preorder) is a WQO. -/
theorem isWQO_prod {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hR : IsWQO R) (hS : IsWQO S) :
    IsWQO (fun p q : α × β => R p.1 q.1 ∧ S p.2 q.2) := by
  have : IsPreorder α R :=
    { refl := hrefl
      trans := fun _ _ _ => htrans }
  exact hR.prod hS

/-- **WQO-to-Well-Foundedness Lemma:**
If `R` is a WQO on `α`, `gt` is a strict partial order on `α`, and `R` implies the reflexive
closure of `flip gt` (`∀ a b, R a b → a = b ∨ gt b a`), then `flip gt` is well-founded. -/
theorem wf_of_isWQO_compat {α : Type} {R gt : α → α → Prop}
    (hR : IsWQO R)
    (hirrefl : ∀ a, ¬ gt a a)
    (htrans : ∀ {a b c}, gt a b → gt b c → gt a c)
    (hcompat : ∀ {a b}, R a b → a = b ∨ gt b a) :
    WellFounded (flip gt) := by
  classical
  refine ⟨fun a => ?_⟩
  by_contra hnot
  have hstep : ∀ x, ¬ Acc (flip gt) x → ∃ y, gt x y ∧ ¬ Acc (flip gt) y := by
    intro x hx
    by_contra hall
    exact hx (Acc.intro x fun y hy => Classical.byContradiction fun hny => hall ⟨y, hy, hny⟩)
  let seq : Nat → {x : α // ¬ Acc (flip gt) x} :=
    Nat.rec ⟨a, hnot⟩ fun _ cur =>
      let h := hstep cur.1 cur.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  have hchain : ∀ n, gt (seq n).1 (seq (n + 1)).1 := fun n =>
    (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1
  have hdesc : ∀ i j, i < j → gt (seq i).1 (seq j).1 := by
    intro i j hij
    induction j with
    | zero => omega
    | succ k ih =>
      by_cases h : i = k
      · subst h; exact hchain i
      · exact htrans (ih (by omega)) (hchain k)
  rcases hR (fun n => (seq n).1) with ⟨i, j, hij, hrel⟩
  have hgt : gt (seq i).1 (seq j).1 := hdesc i j hij
  rcases hcompat hrel with heq | hrev
  · rw [heq] at hgt
    exact hirrefl _ hgt
  · exact hirrefl _ (htrans hgt hrev)

/-! ## Section 2: Nash-Williams Minimal Bad Sequence Theorem -/

/-- A finite prefix `p : List α` is extendable to an infinite `R`-bad sequence. -/
private def Extendable {α : Type} (R : α → α → Prop) (p : List α) : Prop :=
  ∃ g : Nat → α, Bad R g ∧ ∀ i (hi : i < p.length), g i = p[i]

/-- **Nash-Williams Minimal Bad Sequence Theorem (1963):**
If `R` admits a bad sequence and `rank : α → Nat` is any natural-number measure, then `R`
admits a bad sequence `m : Nat → α` that is pointwise `rank`-minimal: no bad sequence `g`
agreeing with `m` on `< n` can satisfy `rank (g n) < rank (m n)`. -/
theorem exists_minimal_bad_seq {α : Type} (R : α → α → Prop) (rank : α → Nat)
    (hbad : ∃ f : Nat → α, Bad R f) :
    ∃ m : Nat → α, Bad R m ∧
      ∀ (n : Nat) (g : Nat → α), (∀ i < n, g i = m i) → rank (g n) < rank (m n) → ¬ Bad R g := by
  classical
  have h0 : Extendable R ([] : List α) := by
    rcases hbad with ⟨f, hf⟩
    exact ⟨f, hf, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  have hexStep : ∀ (p : List α), Extendable R p →
      ∃ k : Nat, ∃ a : α, rank a = k ∧ Extendable R (p ++ [a]) := by
    rintro p ⟨g, hg, hagree⟩
    refine ⟨rank (g p.length), g p.length, rfl, g, hg, fun i hi => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < p.length
    · rw [List.getElem_append_left hlt]
      exact hagree i hlt
    · have heq : i = p.length := by omega
      subst heq
      simp
  let nextElem : (p : List α) → Extendable R p →
      {a : α // Extendable R (p ++ [a]) ∧ ∀ b, rank b < rank a → ¬ Extendable R (p ++ [b])} :=
    fun p hp =>
      let h := hexStep p hp
      let kmin := Nat.find h
      let hspec := Nat.find_spec h
      let a := Classical.choose hspec
      let ha := Classical.choose_spec hspec
      ⟨a, ha.2, fun b hlt hExt =>
        Nat.find_min h (ha.1 ▸ hlt) ⟨b, rfl, hExt⟩⟩
  let pref : (n : Nat) → {p : List α // p.length = n ∧ Extendable R p} :=
    Nat.rec ⟨[], rfl, h0⟩ fun n cur =>
      let nxt := nextElem cur.1 cur.2.2
      ⟨cur.1 ++ [nxt.1], by simp [cur.2.1], nxt.2.1⟩
  have hpref_succ : ∀ n, (pref (n + 1)).1 =
      (pref n).1 ++ [(nextElem (pref n).1 (pref n).2.2).1] := fun _ => rfl
  let m : Nat → α := fun n =>
    (pref (n + 1)).1[n]'(by rw [(pref (n + 1)).2.1]; exact Nat.lt_succ_self n)
  have hm_eq : ∀ n, m n = (nextElem (pref n).1 (pref n).2.2).1 := by
    intro n
    simp only [m, hpref_succ]
    have hlen : (pref n).1.length = n := (pref n).2.1
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  have hcoh : ∀ n i (hi : i < (pref n).1.length), (pref n).1[i] = m i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [(pref 0).2.1] at hi
      exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      have hlenk : (pref k).1.length = k := (pref k).2.1
      have hlen : (pref (k + 1)).1.length = k + 1 := (pref (k + 1)).2.1
      by_cases hlt : i < k
      · simp only [hpref_succ]
        rw [List.getElem_append_left (by omega)]
        exact ih i (by omega)
      · have heq : i = k := by omega
        subst heq
        rfl
  refine ⟨m, ?_, ?_⟩
  · -- `Bad R m`
    intro i j hij
    rcases (pref (j + 1)).2.2 with ⟨g, hg, hagree⟩
    have hlen : (pref (j + 1)).1.length = j + 1 := (pref (j + 1)).2.1
    have hgi : g i = m i := (hagree i (by omega)).trans (hcoh (j + 1) i (by omega))
    have hgj : g j = m j := (hagree j (by omega)).trans (hcoh (j + 1) j (by omega))
    rw [← hgi, ← hgj]
    exact hg i j hij
  · -- Pointwise `rank`-minimality
    intro n g hagree hrank hgbad
    have hmin := (nextElem (pref n).1 (pref n).2.2).2.2 (g n) (by rw [← hm_eq n]; exact hrank)
    refine hmin ⟨g, hgbad, fun i hi => ?_⟩
    have hlen : (pref n).1.length = n := (pref n).2.1
    rw [List.length_append, List.length_singleton, hlen] at hi
    by_cases hlt : i < n
    · rw [List.getElem_append_left (by omega)]
      rw [hcoh n i (by omega)]
      exact hagree i hlt
    · have heq : i = n := by omega
      subst heq
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

/-! ## Section 3: Higman's Lemma -/

/-- **Higman's Lemma (1952):**
If `R` is a reflexive, transitive well-quasi-order on `α`, then the subsequence embedding
relation `ListEmb R` is a well-quasi-order on `List α`. Proved via Nash-Williams minimal bad
sequences ranked by `List.length`. -/
theorem higman_lemma {α : Type} {R : α → α → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hR : IsWQO R) : IsWQO (ListEmb R) := by
  rw [isWQO_iff_not_exists_bad]
  intro hbad
  rcases exists_minimal_bad_seq (ListEmb R) List.length hbad with ⟨m, hmbad, hmmin⟩
  have hne : ∀ n, m n ≠ [] := by
    intro n hnil
    exact hmbad n (n + 1) (Nat.lt_succ_self n) (hnil ▸ ListEmb.nil_left (m (n + 1)))
  let hd : Nat → α := fun n => (m n).head (hne n)
  let tl : Nat → List α := fun n => (m n).tail
  have hdecomp : ∀ n, m n = hd n :: tl n := fun n => (List.cons_head_tail (hne n)).symm
  rcases isWQO_exists_monotone_subseq hrefl htrans hR hd with ⟨φ, hφ_mono, hφ_rel⟩
  let g : Nat → List α := fun k =>
    if k < φ 0 then m k else tl (φ (k - φ 0))
  have hagree : ∀ i < φ 0, g i = m i := fun i hi => by simp [g, hi]
  have hrank : (g (φ 0)).length < (m (φ 0)).length := by
    simp only [g, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
    rw [hdecomp (φ 0)]
    simp
  have hnotbad : ¬ Bad (ListEmb R) g := hmmin (φ 0) g hagree hrank
  apply hnotbad
  intro a b hab hgab
  by_cases ha : a < φ 0
  · by_cases hb : b < φ 0
    · simp only [g, ha, hb, ↓reduceIte] at hgab
      exact hmbad a b hab hgab
    · simp only [g, ha, hb, ↓reduceIte] at hgab
      have htail : ListEmb R (tl (φ (b - φ 0))) (m (φ (b - φ 0))) := by
        rw [hdecomp (φ (b - φ 0))]
        exact ListEmb.tail_self hrefl _ _
      have hemb : ListEmb R (m a) (m (φ (b - φ 0))) :=
        @ListEmb.trans α R htrans _ _ _ hgab htail
      have hlt : a < φ (b - φ 0) :=
        Nat.lt_of_lt_of_le ha (hφ_mono.monotone (Nat.zero_le _))
      exact hmbad a (φ (b - φ 0)) hlt hemb
  · have hb : ¬ b < φ 0 := by omega
    simp only [g, ha, hb, ↓reduceIte] at hgab
    have hsub_lt : a - φ 0 < b - φ 0 := by omega
    have hhd : R (hd (φ (a - φ 0))) (hd (φ (b - φ 0))) :=
      hφ_rel (a - φ 0) (b - φ 0) (Nat.le_of_lt hsub_lt)
    have hemb : ListEmb R (m (φ (a - φ 0))) (m (φ (b - φ 0))) := by
      rw [hdecomp (φ (a - φ 0)), hdecomp (φ (b - φ 0))]
      exact ListEmb.cons hhd hgab
    exact hmbad (φ (a - φ 0)) (φ (b - φ 0)) (hφ_mono hsub_lt) hemb

/-- **Higman's Lemma over a finite alphabet:** Subsequence embedding `ListEmb Eq` on
`List α` is a WQO whenever `α` is finite. -/
theorem higman_finite_alphabet (α : Type) [Finite α] : IsWQO (ListEmb (@Eq α)) :=
  higman_lemma (fun _ => rfl) Eq.trans (isWQO_eq_of_finite α)

/-! ## Section 4: Kruskal's Tree Theorem -/

/-- **Kruskal's Tree Theorem (1960; Nash-Williams 1963 proof):**
If `leF` and `leV` are reflexive, transitive well-quasi-orders on function symbols `F` and
variables `V`, then homeomorphic embedding `HomeoEmb leF leV` is a well-quasi-order on
first-order terms `FTerm F V`. -/
theorem kruskal_tree_theorem {F V : Type} {leF : F → F → Prop} {leV : V → V → Prop}
    (hFrefl : ∀ f, leF f f) (hFtrans : ∀ {f g h}, leF f g → leF g h → leF f h)
    (hVrefl : ∀ x, leV x x) (hVtrans : ∀ {x y z}, leV x y → leV y z → leV x z)
    (hFWQO : IsWQO leF) (hVWQO : IsWQO leV) :
    IsWQO (HomeoEmb leF leV) := by
  classical
  rw [isWQO_iff_not_exists_bad]
  intro hbad
  rcases exists_minimal_bad_seq (HomeoEmb leF leV) FTerm.size hbad with ⟨m, hmbad, hmmin⟩
  -- Immediate subterms appearing as arguments of application nodes in `m`
  let SubT : Type := {u : FTerm F V // ∃ n f args, m n = .app f args ∧ u ∈ args}
  let subRel : SubT → SubT → Prop := fun a b => HomeoEmb leF leV a.1 b.1
  -- Claim 1: `HomeoEmb leF leV` is a WQO on `SubT`.
  have hSubWQO : IsWQO subRel := by
    rw [isWQO_iff_not_exists_bad]
    rintro ⟨u, hubad⟩
    -- For each `k`, choose an index `idx k` where `(u k).1` is an immediate child of `m (idx k)`.
    let idx : Nat → Nat := fun k => Classical.choose (u k).2
    have hidx : ∀ k, ∃ f args, m (idx k) = .app f args ∧ (u k).1 ∈ args :=
      fun k => Classical.choose_spec (u k).2
    have hexIdx : ∃ n : Nat, ∃ k : Nat, idx k = n := ⟨idx 0, 0, rfl⟩
    let N : Nat := Nat.find hexIdx
    have hNspec : ∃ k : Nat, idx k = N := Nat.find_spec hexIdx
    let k₀ : Nat := Classical.choose hNspec
    have hk₀ : idx k₀ = N := Classical.choose_spec hNspec
    have hNmin : ∀ k, N ≤ idx k := fun k =>
      Nat.find_min' hexIdx ⟨k, rfl⟩
    let g : Nat → FTerm F V := fun i =>
      if i < N then m i else (u (k₀ + (i - N))).1
    have hagree : ∀ i < N, g i = m i := fun i hi => by simp [g, hi]
    have hrank : (g N).size < (m N).size := by
      simp only [g, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.add_zero]
      rcases hidx k₀ with ⟨f, args, hmN, hmem⟩
      rw [hk₀] at hmN
      rw [hmN]
      exact FTerm.size_lt_app hmem
    have hnotbad : ¬ Bad (HomeoEmb leF leV) g := hmmin N g hagree hrank
    apply hnotbad
    intro a b hab hgab
    by_cases ha : a < N
    · by_cases hb : b < N
      · simp only [g, ha, hb, ↓reduceIte] at hgab
        exact hmbad a b hab hgab
      · simp only [g, ha, hb, ↓reduceIte] at hgab
        let j := k₀ + (b - N)
        rcases hidx j with ⟨f, args, hmj, hmem⟩
        have hemb : HomeoEmb leF leV (m a) (m (idx j)) := by
          rw [hmj]
          exact HomeoEmb.sub hmem hgab
        have hlt : a < idx j := Nat.lt_of_lt_of_le ha (hNmin j)
        exact hmbad a (idx j) hlt hemb
    · have hb : ¬ b < N := by omega
      simp only [g, ha, hb, ↓reduceIte] at hgab
      have hlt : k₀ + (a - N) < k₀ + (b - N) := by omega
      exact hubad (k₀ + (a - N)) (k₀ + (b - N)) hlt hgab
  -- Claim 2: Only finitely many indices `n` have `m n = .var x`.
  have hfinVar : ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ x, m n ≠ .var x := by
    by_contra hinf
    have hnext : ∀ N : Nat, ∃ n ≥ N, ∃ x, m n = .var x := by
      intro N
      by_contra hno
      exact hinf ⟨N, fun n hn x hmx => hno ⟨n, hn, x, hmx⟩⟩
    let pick : Nat → {n : Nat // ∃ x, m n = .var x} :=
      Nat.rec
        (let h := hnext 0; ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
        (fun _ cur =>
          let h := hnext (cur.1 + 1)
          ⟨Classical.choose h, (Classical.choose_spec h).2⟩)
    have hpick_lt : ∀ k, (pick k).1 < (pick (k + 1)).1 := fun k => by
      have hge := (Classical.choose_spec (hnext ((pick k).1 + 1))).1
      exact Nat.lt_of_succ_le hge
    have hpick_mono : StrictMono (fun k => (pick k).1) :=
      strictMono_nat_of_lt_succ hpick_lt
    let xs : Nat → V := fun k => Classical.choose (pick k).2
    have hxs : ∀ k, m (pick k).1 = .var (xs k) := fun k => Classical.choose_spec (pick k).2
    rcases hVWQO xs with ⟨i, j, hij, hrel⟩
    have hemb : HomeoEmb leF leV (m (pick i).1) (m (pick j).1) := by
      rw [hxs i, hxs j]
      exact HomeoEmb.var hrel
    exact hmbad (pick i).1 (pick j).1 (hpick_mono hij) hemb
  -- Claim 3: Apply product WQO + Higman's Lemma to the tail `n ≥ N₀` of application nodes.
  rcases hfinVar with ⟨N₀, hN₀⟩
  have happ : ∀ k : Nat, ∃ f args, m (N₀ + k) = .app f args := by
    intro k
    cases h : m (N₀ + k) with
    | var x => exact absurd h (hN₀ (N₀ + k) (Nat.le_add_right N₀ k) x)
    | app f args => exact ⟨f, args, rfl⟩
  have hSubRefl : ∀ a : SubT, subRel a a := fun a => HomeoEmb.refl hFrefl hVrefl a.1
  have hSubTrans : ∀ {a b c : SubT}, subRel a b → subRel b c → subRel a c :=
    fun h1 h2 => @HomeoEmb.trans F V leF leV hFtrans hVtrans _ _ _ h1 h2
  have hListWQO : IsWQO (ListEmb subRel) := higman_lemma hSubRefl hSubTrans hSubWQO
  have hProdWQO : IsWQO (fun p q : F × List SubT => leF p.1 q.1 ∧ ListEmb subRel p.2 q.2) :=
    isWQO_prod hFrefl hFtrans hFWQO hListWQO
  let liftList : (n : Nat) → (f : F) → (args : List (FTerm F V)) →
      m n = .app f args → List SubT :=
    fun n f args hmn =>
      args.attach.map fun ⟨u, hu⟩ => ⟨u, n, f, args, hmn, hu⟩
  have hlift_map : ∀ n f args (hmn : m n = .app f args),
      (liftList n f args hmn).map Subtype.val = args := by
    intro n f args hmn
    simp [liftList]
  let seq : Nat → F × List SubT := fun k =>
    let f := Classical.choose (happ k)
    let hf := Classical.choose_spec (happ k)
    let args := Classical.choose hf
    let hmn := Classical.choose_spec hf
    (f, liftList (N₀ + k) f args hmn)
  rcases hProdWQO seq with ⟨i, j, hij, hleF, hleArgs⟩
  have hlistEmb : ListEmb (HomeoEmb leF leV) ((seq i).2.map Subtype.val)
      ((seq j).2.map Subtype.val) :=
    ListEmb.map Subtype.val (fun h => h) hleArgs
  have hmi : m (N₀ + i) = .app (seq i).1 ((seq i).2.map Subtype.val) := by
    dsimp only [seq]
    rw [hlift_map (N₀ + i) (Classical.choose (happ i))
      (Classical.choose (Classical.choose_spec (happ i)))
      (Classical.choose_spec (Classical.choose_spec (happ i)))]
    exact Classical.choose_spec (Classical.choose_spec (happ i))
  have hmj : m (N₀ + j) = .app (seq j).1 ((seq j).2.map Subtype.val) := by
    dsimp only [seq]
    rw [hlift_map (N₀ + j) (Classical.choose (happ j))
      (Classical.choose (Classical.choose_spec (happ j)))
      (Classical.choose_spec (Classical.choose_spec (happ j)))]
    exact Classical.choose_spec (Classical.choose_spec (happ j))
  have hemb : HomeoEmb leF leV (m (N₀ + i)) (m (N₀ + j)) := by
    rw [hmi, hmj]
    exact HomeoEmb.couple hleF hlistEmb
  exact hmbad (N₀ + i) (N₀ + j) (Nat.add_lt_add_left hij N₀) hemb

/-- **Kruskal's Tree Theorem over a finite signature and finite variable set:**
`TreeEmb F V` is a WQO on `FTerm F V`. -/
theorem kruskal_finite_signature (F V : Type) [Finite F] [Finite V] :
    IsWQO (TreeEmb F V) :=
  kruskal_tree_theorem (fun _ => rfl) Eq.trans (fun _ => rfl) Eq.trans
    (isWQO_eq_of_finite F) (isWQO_eq_of_finite V)

/-- **Kruskal's Tree Theorem on ground finite trees:**
Over any finite signature `F`, `TreeEmb F Empty` is a WQO on `FTerm F Empty`. -/
theorem kruskal_ground_trees (F : Type) [Finite F] :
    IsWQO (TreeEmb F Empty) :=
  kruskal_finite_signature F Empty

/-! ## Section 5: Flagship Theorem 1 — Dershowitz's Simplification-Ordering Theorem (1982) -/

/-- **Dershowitz's Theorem 1 (Finite Signature & Finite Variables):**
Over a finite signature `F` and finite variable set `V`, every varyadic simplification
ordering `ord` is well-founded (`WellFounded (flip ord.gt)`). -/
theorem dershowitz_simplification_wf_finite {F V : Type} [Finite F] [Finite V]
    (ord : SimplificationOrdering F V) :
    WellFounded (flip ord.gt) :=
  wf_of_isWQO_compat (kruskal_finite_signature F V) ord.irrefl ord.trans
    (fun h => ord.treeEmb_le h)

/-- **Dershowitz's Theorem 1 (Ground Terms):**
Over any finite signature `F`, every simplification ordering on ground trees `FTerm F Empty`
is well-founded. -/
theorem dershowitz_simplification_wf_ground {F : Type} [Finite F]
    (ord : SimplificationOrdering F Empty) :
    WellFounded (flip ord.gt) :=
  dershowitz_simplification_wf_finite ord

/-- **Dershowitz's Theorem 1 (Arbitrary Variables, Substitution-Closed):**
Over any finite nonempty signature `F` and arbitrary (possibly infinite) variable type `V`,
every substitution-closed simplification ordering `ord` is well-founded. -/
theorem dershowitz_simplification_wf_stable {F V : Type} [Finite F] [Nonempty F]
    (ord : SimplificationOrdering F V)
    (hstab : ∀ (σ : Subst F V) {s t}, ord.gt s t → ord.gt (applySubst σ s) (applySubst σ t)) :
    WellFounded (flip ord.gt) := by
  let f₀ : F := Classical.arbitrary F
  let ρ : V → FTerm F Empty := fun _ => .app f₀ []
  let groundOrd : SimplificationOrdering F Empty :=
    { gt := fun s t => ord.gt (FTerm.groundToTerm s) (FTerm.groundToTerm t)
      irrefl := fun t => ord.irrefl _
      trans := fun h1 h2 => ord.trans h1 h2
      mono_arg := fun f l s t r hst => by
        simp only [FTerm.groundToTerm, FTerm.mapVar, FTerm.mapVarList_eq_map,
          List.map_append, List.map_cons]
        exact ord.mono_arg f (l.map FTerm.groundToTerm) (r.map FTerm.groundToTerm) hst
      subterm := fun f args t ht => by
        simp only [FTerm.groundToTerm, FTerm.mapVar, FTerm.mapVarList_eq_map]
        exact ord.subterm f _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      deletion := fun f l t r => by
        simp only [FTerm.groundToTerm, FTerm.mapVar, FTerm.mapVarList_eq_map,
          List.map_append, List.map_cons]
        exact ord.deletion f (l.map FTerm.groundToTerm) (FTerm.groundToTerm t)
          (r.map FTerm.groundToTerm) }
  have hwfG : WellFounded (flip groundOrd.gt) := dershowitz_simplification_wf_ground groundOrd
  refine Subrelation.wf (r := InvImage (flip groundOrd.gt) (groundEval ρ))
    (fun {t s} hgt => ?_) (InvImage.wf (groundEval ρ) hwfG)
  change ord.gt (FTerm.groundToTerm (groundEval ρ s)) (FTerm.groundToTerm (groundEval ρ t))
  rw [groundToTerm_groundEval, groundToTerm_groundEval]
  exact hstab (fun x => FTerm.groundToTerm (ρ x)) hgt

/-- Promote any substitution-closed simplification ordering over a finite nonempty signature to
a `ReductionOrdering F V` via Dershowitz's Theorem 1. -/
noncomputable def dershowitz_simplification_to_reductionOrdering {F V : Type} [Finite F]
    [Nonempty F] (ord : SimplificationOrdering F V)
    (hstab : ∀ (σ : Subst F V) {s t}, ord.gt s t → ord.gt (applySubst σ s) (applySubst σ t)) :
    ReductionOrdering F V where
  gt := ord.gt
  irrefl := ord.irrefl
  trans := ord.trans
  wf := dershowitz_simplification_wf_stable ord hstab
  ctxt_closed := ord.ctxt_closed
  subst_closed := hstab

/-- **Termination via Dershowitz's Simplification-Ordering Theorem:**
Any TRS over a finite nonempty signature oriented by a substitution-closed simplification
ordering is strongly normalizing (`SN R`). -/
theorem dershowitz_simplification_termination {F V : Type} [Finite F] [Nonempty F]
    (ord : SimplificationOrdering F V)
    (hstab : ∀ (σ : Subst F V) {s t}, ord.gt s t → ord.gt (applySubst σ s) (applySubst σ t))
    (R : Rule F V → Prop) (horient : ∀ r, R r → ord.gt r.lhs r.rhs) : SN R :=
  manna_ness_termination (dershowitz_simplification_to_reductionOrdering ord hstab) R horient

/-- **Dershowitz's Theorem 1 (Fixed-Arity Simplification Orderings, Finite Variables):**
Over a finite signature `F` with fixed arity `ar` and finite variable set `V`, every
`FixedAritySimplificationOrdering` (requiring no deletion axiom) is well-founded on all
`WellArity ar` terms. -/
theorem dershowitz_fixedArity_simplification_wf_finite {F V : Type} [Finite F] [Finite V]
    {ar : F → Nat} (ord : FixedAritySimplificationOrdering ar V) :
    WellFounded (fun (t s : {u : FTerm F V // FTerm.WellArity ar u}) => ord.gt s.1 t.1) := by
  have hWQO : IsWQO (fun (a b : {u : FTerm F V // FTerm.WellArity ar u}) =>
      TreeEmb F V a.1 b.1) :=
    isWQO_subtype (FTerm.WellArity ar) (kruskal_finite_signature F V)
  refine wf_of_isWQO_compat (gt := fun s t => ord.gt s.1 t.1) hWQO
    (fun a => ord.irrefl a.1) (fun {a b c} h1 h2 => ord.trans (s := a.1) (t := b.1) (u := c.1) h1 h2) ?_
  intro a b hab
  rcases ord.treeEmb_le a.2 b.2 hab with heq | hgt
  · exact Or.inl (Subtype.ext heq)
  · exact Or.inr hgt

/-- **Dershowitz's Theorem 1 (Fixed-Arity Simplification Orderings, Arbitrary Variables):**
If a finite fixed-arity signature admits at least one well-arity ground term `c`, then every
substitution-closed `FixedAritySimplificationOrdering` is well-founded on all well-arity terms
over arbitrary (possibly infinite) `V`. -/
theorem dershowitz_fixedArity_simplification_wf_stable {F V : Type} [Finite F]
    {ar : F → Nat} (c : FTerm F Empty) (hc : FTerm.WellArity ar c)
    (ord : FixedAritySimplificationOrdering ar V)
    (hstab : ∀ (σ : Subst F V) {s t}, ord.gt s t → ord.gt (applySubst σ s) (applySubst σ t)) :
    WellFounded (fun (t s : {u : FTerm F V // FTerm.WellArity ar u}) => ord.gt s.1 t.1) := by
  let ρ : V → FTerm F Empty := fun _ => c
  let groundOrd : FixedAritySimplificationOrdering ar Empty :=
    { gt := fun s t => ord.gt (FTerm.groundToTerm s) (FTerm.groundToTerm t)
      irrefl := fun t => ord.irrefl _
      trans := fun h1 h2 => ord.trans h1 h2
      mono_arg := fun f l s t r hst => by
        simp only [FTerm.groundToTerm, FTerm.mapVar, FTerm.mapVarList_eq_map,
          List.map_append, List.map_cons]
        exact ord.mono_arg f (l.map FTerm.groundToTerm) (r.map FTerm.groundToTerm) hst
      subterm := fun f args t ht => by
        simp only [FTerm.groundToTerm, FTerm.mapVar, FTerm.mapVarList_eq_map]
        exact ord.subterm f _ (List.mem_map.mpr ⟨t, ht, rfl⟩) }
  have hwfG := dershowitz_fixedArity_simplification_wf_finite groundOrd
  let mapG : {u : FTerm F V // FTerm.WellArity ar u} →
      {u : FTerm F Empty // FTerm.WellArity ar u} :=
    fun u => ⟨groundEval ρ u.1, groundEval_wellArity (fun _ => hc) u.2⟩
  refine Subrelation.wf (r := InvImage (fun t s => groundOrd.gt s.1 t.1) mapG)
    (fun {t s} hgt => ?_) (InvImage.wf mapG hwfG)
  change ord.gt (FTerm.groundToTerm (groundEval ρ s.1)) (FTerm.groundToTerm (groundEval ρ t.1))
  rw [groundToTerm_groundEval, groundToTerm_groundEval]
  exact hstab (fun x => FTerm.groundToTerm (ρ x)) hgt

/-! ## Section 6: Self-Embedding Obstruction and Bundled Flagship Theorem 1 -/

/-- **Self-Embedding Obstruction (Varyadic):**
If `l ⊴_emb r` (`TreeEmb F V l r`), then no varyadic `SimplificationOrdering` can orient
`ord.gt l r`. -/
theorem no_simplification_ordering_of_treeEmb {F V : Type} {l r : FTerm F V}
    (hemb : TreeEmb F V l r) (ord : SimplificationOrdering F V) : ¬ ord.gt l r := by
  intro hgt
  rcases ord.treeEmb_le hemb with heq | hrev
  · rw [heq] at hgt
    exact ord.irrefl _ hgt
  · exact ord.irrefl _ (ord.trans hgt hrev)

/-- **Self-Embedding Obstruction (Fixed-Arity):**
If `l` and `r` are well-arity and `l ⊴_emb r`, then no `FixedAritySimplificationOrdering` can
orient `ord.gt l r`. -/
theorem no_fixedArity_simplification_ordering_of_treeEmb {F V : Type} {ar : F → Nat}
    {l r : FTerm F V} (hl : FTerm.WellArity ar l) (hr : FTerm.WellArity ar r)
    (hemb : TreeEmb F V l r) (ord : FixedAritySimplificationOrdering ar V) : ¬ ord.gt l r := by
  intro hgt
  rcases ord.treeEmb_le hl hr hemb with heq | hrev
  · rw [heq] at hgt
    exact ord.irrefl _ hgt
  · exact ord.irrefl _ (ord.trans hgt hrev)

/-- **Flagship Theorem 1 — Dershowitz (1982) Simplification-Ordering & Kruskal Package:**
Over any finite nonempty signature `F`:
1. Higman's Lemma holds on `List F`,
2. Kruskal's Tree Theorem holds on ground trees `FTerm F Empty`,
3. Every simplification ordering on ground trees is well-founded, and
4. Every TRS over arbitrary variables `V` oriented by a substitution-closed simplification
   ordering is strongly normalizing (`SN R`). -/
theorem dershowitz82_flagship_theorem1 (F V : Type) [Finite F] [Nonempty F] :
    IsWQO (ListEmb (@Eq F)) ∧
    IsWQO (TreeEmb F Empty) ∧
    (∀ ord : SimplificationOrdering F Empty, WellFounded (flip ord.gt)) ∧
    (∀ (ord : SimplificationOrdering F V),
      (∀ (σ : Subst F V) {s t}, ord.gt s t → ord.gt (applySubst σ s) (applySubst σ t)) →
      ∀ (R : Rule F V → Prop), (∀ r, R r → ord.gt r.lhs r.rhs) → SN R) :=
  ⟨higman_finite_alphabet F,
   kruskal_ground_trees F,
   dershowitz_simplification_wf_ground,
   fun ord hstab R horient => dershowitz_simplification_termination ord hstab R horient⟩

end PNP.Dershowitz82KruskalAndSimplCore
