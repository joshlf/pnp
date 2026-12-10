/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AtseriasHakoniemiSizeDegree

/-!
# Relativized Clique Core: Domain-Degree, `k-Clique(G)`, `DAGRes` Upper Bound, & `k-Block` Transfer

This module establishes the foundational proof-complexity primitives for Lauria and Nordström
(*CCC* 2015, `https://doi.org/10.4230/LIPIcs.CCC.2015.448`; ECCC `TR15-053`,
`https://eccc.weizmann.ac.il/report/2015/053/`):

1. **Domain-Degree & Domain-Width (`monoDomainDeg`, `polyDomainDeg`, `clauseDomainWidth`):**
   - Formalizes domain maps `dom : Fin n → Option (Fin D)`, proving subadditivity of domain-degree
     under multilinear multiplication (`polyDomainDeg_mul_le`), compression monotonicity
     (`polyDomainDeg_compress_le`), and variable-substitution preservation
     (`polyDomainDeg_substPoly_le`).
   - Defines `sosProofDomainDeg` for static `SoSProof`s and proves `1 ≤ sosProofDomainDeg` for
     non-empty-clause CNFs with full domain assignment.

2. **Resolution Lifting & Chain Refutation (`Fact 2.5` & `Lemma 2.7`):**
   - `dagRes_lift_of_sub_append` (`Fact 2.5`): lifts any `DAGResProof` on a restricted CNF into
     a `2 * S`-step, `(w + |A|)`-width `DAGRes` derivation of `A` from the parent CNF.
   - `chainLemma27DAG` (`Lemma 2.7`): generic `DAGRes` chain resolution over `k` blocks of length
     `m i` in width `max baseW (max 3 (k + 1))` and size `O(k · ∏ m_i)`.

3. **The `k-Clique(G)` Formula (`Definition 3.1`) & `DAGRes` Refutation (`Proposition 3.2`):**
   - Defines simple undirected graphs `CliqueGraph` and `k`-partite graphs `PartiteGraph k`, the
     `3`-CNF formula `cliqueCNF k G` (`(3.1a)`–`(3.1e)`), exact satisfiability equivalence
     `cliqueCNF_satisfiable_iff`, the `k = 1` satisfiability witness `one_clique_satisfiable`,
     and the explicit `DAGRes` refutation `cliqueCNF_dagRes_refutation` of width `≤ k + 1` and
     size `O(k^2 · |V|^k)` for `2 ≤ k` whenever `G` has no `k`-clique.

4. **`k-Block(G)` Polynomial Encoding (`Definition 3.3`) & Transfer (`Proposition 3.4`):**
   - Defines `BlockSoSProof G` encoding `∑_{v ∈ V_i} x_v = 1`, `x_u x_v = 0` (`u ≠ v ∈ V_i`), and
     `1 - x_u - x_v ≥ 0` (`i ≠ i'`, `{u, v} ∉ E(G)`), proves the one-hot ideal decomposition lemma
     via hypercube uniqueness, and transfers any `SoSProof (cliqueCNF k G.toCliqueGraph)` of
     domain-degree `d` into a `BlockSoSProof G` of domain-degree `≤ d + 1`
     (`clique_sos_to_block_sos`).
-/

namespace PNP.RelativizedCliqueCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.AtseriasHakoniemiSizeDegree

/-! ## Section 1: Domain-Degree, Domain-Width, & Polynomial Substitution -/

/-- Set of domain indices in `Fin D` mentioned by the variables of monomial `m`. -/
def monoDomainSet {n D : Nat} (dom : Fin n → Option (Fin D)) (m : Monomial n) : Finset (Fin D) :=
  (m.vars.filterMap dom).toFinset

/-- Membership in `monoDomainSet dom m`. -/
theorem mem_monoDomainSet_iff {n D : Nat} (dom : Fin n → Option (Fin D)) (m : Monomial n)
    (i : Fin D) : i ∈ monoDomainSet dom m ↔ ∃ v ∈ m.vars, dom v = some i := by
  simp [monoDomainSet, List.mem_toFinset, List.mem_filterMap]

/-- Domain-degree of monomial `m`: number of distinct domain elements mentioned by `m`. -/
def monoDomainDeg {n D : Nat} (dom : Fin n → Option (Fin D)) (m : Monomial n) : Nat :=
  (monoDomainSet dom m).card

/-- `monoDomainSet` of the constant monomial `1` is empty. -/
@[simp] theorem monoDomainSet_one {n D : Nat} (dom : Fin n → Option (Fin D)) :
    monoDomainSet dom (Monomial.one n) = ∅ := by
  simp [monoDomainSet, Monomial.one]

/-- `monoDomainDeg` of the constant monomial `1` is `0`. -/
@[simp] theorem monoDomainDeg_one {n D : Nat} (dom : Fin n → Option (Fin D)) :
    monoDomainDeg dom (Monomial.one n) = 0 := by
  simp [monoDomainDeg]

/-- `monoDomainSet` of a single-variable monomial `x_v`. -/
theorem monoDomainSet_var {n D : Nat} (dom : Fin n → Option (Fin D)) (v : Fin n) :
    monoDomainSet dom (Monomial.var v) =
      match dom v with
      | none => ∅
      | some i => {i} := by
  ext i
  rw [mem_monoDomainSet_iff]
  simp only [Monomial.var, List.mem_singleton, exists_eq_left]
  cases h : dom v <;> simp [eq_comm]

/-- Domain-degree of a single-variable monomial is at most `1`. -/
theorem monoDomainDeg_var_le_one {n D : Nat} (dom : Fin n → Option (Fin D)) (v : Fin n) :
    monoDomainDeg dom (Monomial.var v) ≤ 1 := by
  unfold monoDomainDeg
  rw [monoDomainSet_var]
  cases dom v <;> simp

/-- `monoDomainSet` distributes over multilinear monomial multiplication as union. -/
theorem monoDomainSet_mul {n D : Nat} (dom : Fin n → Option (Fin D)) (m₁ m₂ : Monomial n) :
    monoDomainSet dom (m₁.mul m₂) = monoDomainSet dom m₁ ∪ monoDomainSet dom m₂ := by
  ext i
  simp only [mem_monoDomainSet_iff, Finset.mem_union, Monomial.mem_mul]
  constructor
  · rintro ⟨v, hv | hv, hd⟩
    · exact Or.inl ⟨v, hv, hd⟩
    · exact Or.inr ⟨v, hv, hd⟩
  · rintro (⟨v, hv, hd⟩ | ⟨v, hv, hd⟩)
    · exact ⟨v, Or.inl hv, hd⟩
    · exact ⟨v, Or.inr hv, hd⟩

/-- Domain-degree is subadditive under multilinear monomial multiplication. -/
theorem monoDomainDeg_mul_le {n D : Nat} (dom : Fin n → Option (Fin D)) (m₁ m₂ : Monomial n) :
    monoDomainDeg dom (m₁.mul m₂) ≤ monoDomainDeg dom m₁ + monoDomainDeg dom m₂ := by
  unfold monoDomainDeg
  rw [monoDomainSet_mul]
  exact Finset.card_union_le _ _

/-- Domain-degree of a monomial never exceeds its ordinary variable degree. -/
theorem monoDomainDeg_le_deg {n D : Nat} (dom : Fin n → Option (Fin D)) (m : Monomial n) :
    monoDomainDeg dom m ≤ m.deg := by
  unfold monoDomainDeg monoDomainSet Monomial.deg
  exact Nat.le_trans (List.toFinset_card_le _) (List.length_filterMap_le dom m.vars)

/-- Maximum syntactic domain-degree among nonzero-coefficient terms of `p : QMLPoly n`. -/
def polyDomainDeg {n D : Nat} (dom : Fin n → Option (Fin D)) (p : QMLPoly n) : Nat :=
  p.terms.foldl (fun d mc => if mc.2 = 0 then d else max d (monoDomainDeg dom mc.1)) 0

private theorem polyDomainDeg_foldl_bound {n D : Nat} (dom : Fin n → Option (Fin D))
    (ts : List (Monomial n × ℚ)) (init : Nat) :
    init ≤ ts.foldl (fun d mc => if mc.2 = 0 then d else max d (monoDomainDeg dom mc.1)) init ∧
    (∀ mc ∈ ts, mc.2 ≠ 0 →
      monoDomainDeg dom mc.1 ≤
        ts.foldl (fun d mc => if mc.2 = 0 then d else max d (monoDomainDeg dom mc.1)) init) := by
  induction ts generalizing init with
  | nil => exact ⟨Nat.le_refl init, fun _ h => nomatch h⟩
  | cons mc rest ih =>
      dsimp only [List.foldl_cons]
      split_ifs with hc
      · have hrec := ih init
        refine ⟨hrec.1, ?_⟩
        intro x hx hnz
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact absurd hc hnz
        · exact hrec.2 x hrest hnz
      · have hrec := ih (max init (monoDomainDeg dom mc.1))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hrec.1, ?_⟩
        intro x hx hnz
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact Nat.le_trans (Nat.le_max_right _ _) hrec.1
        · exact hrec.2 x hrest hnz

private theorem polyDomainDeg_foldl_le {n D : Nat} (dom : Fin n → Option (Fin D))
    (ts : List (Monomial n × ℚ)) (init B : Nat) (hinit : init ≤ B)
    (hall : ∀ mc ∈ ts, mc.2 ≠ 0 → monoDomainDeg dom mc.1 ≤ B) :
    ts.foldl (fun d mc => if mc.2 = 0 then d else max d (monoDomainDeg dom mc.1)) init ≤ B := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons mc rest ih =>
      dsimp only [List.foldl_cons]
      split_ifs with hc
      · exact ih init hinit (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      · exact ih (max init (monoDomainDeg dom mc.1))
          (Nat.max_le.mpr ⟨hinit, hall mc (List.mem_cons_self ..) hc⟩)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Every nonzero term in `p.terms` has domain-degree at most `polyDomainDeg dom p`. -/
theorem monoDomainDeg_le_polyDomainDeg_of_mem {n D : Nat} (dom : Fin n → Option (Fin D))
    {p : QMLPoly n} {mc : Monomial n × ℚ} (hmem : mc ∈ p.terms) (hnz : mc.2 ≠ 0) :
    monoDomainDeg dom mc.1 ≤ polyDomainDeg dom p :=
  (polyDomainDeg_foldl_bound dom p.terms 0).2 mc hmem hnz

/-- `polyDomainDeg dom p ≤ B` iff every nonzero term in `p.terms` has domain-degree `≤ B`. -/
theorem polyDomainDeg_le_iff {n D : Nat} (dom : Fin n → Option (Fin D)) (p : QMLPoly n)
    (B : Nat) :
    polyDomainDeg dom p ≤ B ↔ ∀ mc ∈ p.terms, mc.2 ≠ 0 → monoDomainDeg dom mc.1 ≤ B :=
  ⟨fun h _ hmem hnz => Nat.le_trans (monoDomainDeg_le_polyDomainDeg_of_mem dom hmem hnz) h,
   fun hall => polyDomainDeg_foldl_le dom p.terms 0 B (Nat.zero_le B) hall⟩

/-- Every monomial with nonzero coefficient in `p` has domain-degree at most `polyDomainDeg dom p`. -/
theorem monoDomainDeg_le_polyDomainDeg_of_coeff_ne_zero {n D : Nat}
    (dom : Fin n → Option (Fin D)) {p : QMLPoly n} {m : Monomial n} (h : p.coeff m ≠ 0) :
    monoDomainDeg dom m ≤ polyDomainDeg dom p := by
  by_contra hgt
  apply h
  apply ratSum_zero_of_all
  intro mc hmem
  by_cases h1 : mc.1 = m
  · subst h1
    by_cases h2 : mc.2 = 0
    · simp [h2]
    · exact absurd (monoDomainDeg_le_polyDomainDeg_of_mem dom hmem h2) hgt
  · simp [h1]

/-- Compression never increases `polyDomainDeg`. -/
theorem polyDomainDeg_compress_le {n D : Nat} (dom : Fin n → Option (Fin D)) (p : QMLPoly n) :
    polyDomainDeg dom p.compress ≤ polyDomainDeg dom p := by
  rw [polyDomainDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_map.mp hmem with ⟨m, _, rfl⟩
  exact monoDomainDeg_le_polyDomainDeg_of_coeff_ne_zero dom hnz

/-- Syntactic domain-degree of `QMLPoly.zero` is `0`. -/
@[simp] theorem polyDomainDeg_zero {n D : Nat} (dom : Fin n → Option (Fin D)) :
    polyDomainDeg dom (QMLPoly.zero n) = 0 := rfl

/-- Syntactic domain-degree of `QMLPoly.one` is `0`. -/
@[simp] theorem polyDomainDeg_one {n D : Nat} (dom : Fin n → Option (Fin D)) :
    polyDomainDeg dom (QMLPoly.one n) = 0 := by
  simp [polyDomainDeg, QMLPoly.one]

/-- Syntactic domain-degree of `QMLPoly.const` is `0`. -/
@[simp] theorem polyDomainDeg_const {n D : Nat} (dom : Fin n → Option (Fin D)) (c : ℚ) :
    polyDomainDeg dom (QMLPoly.const n c) = 0 := by
  unfold polyDomainDeg QMLPoly.const
  split <;> simp

/-- Syntactic domain-degree of `QMLPoly.var v` is at most `1`. -/
theorem polyDomainDeg_var_le {n D : Nat} (dom : Fin n → Option (Fin D)) (v : Fin n) :
    polyDomainDeg dom (QMLPoly.var v) ≤ 1 := by
  rw [polyDomainDeg_le_iff]
  intro mc hmem _
  simp only [QMLPoly.var, List.mem_singleton] at hmem
  subst hmem
  exact monoDomainDeg_var_le_one dom v

/-- Domain-degree bound for `QMLPoly.ofMono m c`. -/
theorem polyDomainDeg_ofMono_le {n D : Nat} (dom : Fin n → Option (Fin D)) (m : Monomial n)
    (c : ℚ) : polyDomainDeg dom (QMLPoly.ofMono m c) ≤ monoDomainDeg dom m := by
  rw [polyDomainDeg_le_iff]
  unfold QMLPoly.ofMono
  split
  · intro _ h; simp at h
  · intro mc h _; simp at h; subst h; exact Nat.le_refl _

/-- Domain-degree bound for `p.add q`. -/
theorem polyDomainDeg_add_le {n D : Nat} (dom : Fin n → Option (Fin D)) (p q : QMLPoly n) :
    polyDomainDeg dom (p.add q) ≤ max (polyDomainDeg dom p) (polyDomainDeg dom q) := by
  rw [polyDomainDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_append.mp hmem with hm | hm
  · exact Nat.le_trans (monoDomainDeg_le_polyDomainDeg_of_mem dom hm hnz) (Nat.le_max_left _ _)
  · exact Nat.le_trans (monoDomainDeg_le_polyDomainDeg_of_mem dom hm hnz) (Nat.le_max_right _ _)

/-- Domain-degree bound for `p.scale c`. -/
theorem polyDomainDeg_scale_le {n D : Nat} (dom : Fin n → Option (Fin D)) (c : ℚ)
    (p : QMLPoly n) : polyDomainDeg dom (p.scale c) ≤ polyDomainDeg dom p := by
  rw [polyDomainDeg_le_iff]
  unfold QMLPoly.scale
  split
  · intro _ h; simp at h
  · intro mc hmem hnz
    rcases List.mem_map.mp hmem with ⟨⟨m₀, c₀⟩, hmem₀, hmc⟩
    cases hmc
    have hnz₀ : c₀ ≠ 0 := right_ne_zero_of_mul hnz
    simpa using monoDomainDeg_le_polyDomainDeg_of_mem dom hmem₀ hnz₀

/-- Domain-degree bound for `p.neg`. -/
theorem polyDomainDeg_neg_le {n D : Nat} (dom : Fin n → Option (Fin D)) (p : QMLPoly n) :
    polyDomainDeg dom p.neg ≤ polyDomainDeg dom p :=
  polyDomainDeg_scale_le dom (-1) p

/-- Domain-degree bound for `p.sub q`. -/
theorem polyDomainDeg_sub_le {n D : Nat} (dom : Fin n → Option (Fin D)) (p q : QMLPoly n) :
    polyDomainDeg dom (p.sub q) ≤ max (polyDomainDeg dom p) (polyDomainDeg dom q) :=
  Nat.le_trans (polyDomainDeg_add_le dom p q.neg)
    (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (polyDomainDeg_neg_le dom q)
      (Nat.le_max_right _ _)⟩)

/-- Subadditivity of `polyDomainDeg` under multiplication `p.mul q`. -/
theorem polyDomainDeg_mul_le {n D : Nat} (dom : Fin n → Option (Fin D)) (p q : QMLPoly n) :
    polyDomainDeg dom (p.mul q) ≤ polyDomainDeg dom p + polyDomainDeg dom q := by
  rw [polyDomainDeg_le_iff]
  intro mc hmem hnz
  rcases List.mem_flatMap.mp hmem with ⟨mc₁, h₁, hmem₂⟩
  rcases List.mem_map.mp hmem₂ with ⟨mc₂, h₂, rfl⟩
  exact Nat.le_trans (monoDomainDeg_mul_le dom mc₁.1 mc₂.1)
    (Nat.add_le_add (monoDomainDeg_le_polyDomainDeg_of_mem dom h₁ (left_ne_zero_of_mul hnz))
      (monoDomainDeg_le_polyDomainDeg_of_mem dom h₂ (right_ne_zero_of_mul hnz)))

/-- Domain-degree of any literal polynomial is at most `1`. -/
theorem polyDomainDeg_ofLit_le {n D : Nat} (dom : Fin n → Option (Fin D)) (l : Lit n) :
    polyDomainDeg dom (QMLPoly.ofLit l) ≤ 1 := by
  rw [polyDomainDeg_le_iff]
  intro mc hmem hnz
  have hm : mc.1.deg ≤ 1 := by
    have h1 := QMLPoly.deg_le_maxDeg_of_mem hmem hnz
    have h2 := QMLPoly.maxDeg_ofLit_le l
    omega
  exact Nat.le_trans (monoDomainDeg_le_deg dom mc.1) hm

/-- Set of domain indices mentioned by variables of clause `c`. -/
def clauseDomainSet {n D : Nat} (dom : Fin n → Option (Fin D)) (c : Clause n) : Finset (Fin D) :=
  ((c.map Lit.var).filterMap dom).toFinset

/-- Membership in `clauseDomainSet dom c`. -/
theorem mem_clauseDomainSet_iff {n D : Nat} (dom : Fin n → Option (Fin D)) (c : Clause n)
    (i : Fin D) : i ∈ clauseDomainSet dom c ↔ ∃ l ∈ c, dom l.var = some i := by
  simp [clauseDomainSet, List.mem_toFinset, List.mem_filterMap]

/-- Domain-width of clause `c`: number of distinct domain indices mentioned by `c`. -/
def clauseDomainWidth {n D : Nat} (dom : Fin n → Option (Fin D)) (c : Clause n) : Nat :=
  (clauseDomainSet dom c).card

/-- Domain-width is monotone under literal inclusion. -/
theorem clauseDomainWidth_subset_le {n D : Nat} (dom : Fin n → Option (Fin D))
    {c₁ c₂ : Clause n} (h : ∀ l ∈ c₁, l ∈ c₂) :
    clauseDomainWidth dom c₁ ≤ clauseDomainWidth dom c₂ := by
  apply Finset.card_le_card
  intro i hi
  rw [mem_clauseDomainSet_iff] at hi ⊢
  rcases hi with ⟨l, hl, hd⟩
  exact ⟨l, h l hl, hd⟩

/-- Domain-width of a CNF formula (maximum domain-width over its clauses). -/
def cnfDomainWidth {n D : Nat} (dom : Fin n → Option (Fin D)) (cnf : CNF n) : Nat :=
  cnf.foldl (fun d c => max d (clauseDomainWidth dom c)) 0

/-- If every clause of `cnf` has domain-width `≤ B`, then `cnfDomainWidth dom cnf ≤ B`. -/
theorem cnfDomainWidth_le_of_all {n D : Nat} (dom : Fin n → Option (Fin D)) {cnf : CNF n}
    {B : Nat} (h : ∀ c ∈ cnf, clauseDomainWidth dom c ≤ B) :
    cnfDomainWidth dom cnf ≤ B := by
  suffices hgen : ∀ (cs : CNF n) (init : Nat), init ≤ B → (∀ c ∈ cs, clauseDomainWidth dom c ≤ B) →
      cs.foldl (fun d c => max d (clauseDomainWidth dom c)) init ≤ B from
    hgen cnf 0 (Nat.zero_le B) h
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons c rest ih =>
      intro init hi hcs
      exact ih (max init (clauseDomainWidth dom c))
        (Nat.max_le.mpr ⟨hi, hcs c List.mem_cons_self⟩)
        (fun x hx => hcs x (List.mem_cons_of_mem _ hx))

/-- Domain-degree of a static `SoSProof`: maximum of `2 * polyDomainDeg q_i` over square terms
and `2 * polyDomainDeg r_j + clauseDomainWidth C_j` over axiom terms. -/
def sosProofDomainDeg {n D : Nat} (dom : Fin n → Option (Fin D)) {cnf : CNF n}
    (π : SoSProof cnf) : Nat :=
  max
    (π.sqTerms.foldl (fun d t => max d (2 * polyDomainDeg dom t.poly)) 0)
    (π.axTerms.foldl (fun d t => max d (2 * polyDomainDeg dom t.mult + clauseDomainWidth dom t.clause)) 0)

private theorem foldl_max_ge_dom {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun d x => max d (f x)) init ∧
    (∀ x ∈ xs, f x ≤ xs.foldl (fun d y => max d (f y)) init) := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl init, fun _ h => nomatch h⟩
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have hrec := ih (max init (f x))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hrec.1, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) hrec.1
      · exact hrec.2 y hmem

private theorem foldl_max_le_dom {α : Type} (xs : List α) (f : α → Nat) (init B : Nat)
    (hi : init ≤ B) (h : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun d x => max d (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x rest ih =>
      simp only [List.foldl_cons]
      exact ih (max init (f x)) (Nat.max_le.mpr ⟨hi, h x List.mem_cons_self⟩)
        (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Characterization of `sosProofDomainDeg dom π ≤ B`. -/
theorem sosProofDomainDeg_le_iff {n D : Nat} (dom : Fin n → Option (Fin D)) {cnf : CNF n}
    (π : SoSProof cnf) (B : Nat) :
    sosProofDomainDeg dom π ≤ B ↔
      (∀ t ∈ π.sqTerms, 2 * polyDomainDeg dom t.poly ≤ B) ∧
      (∀ t ∈ π.axTerms, 2 * polyDomainDeg dom t.mult + clauseDomainWidth dom t.clause ≤ B) := by
  unfold sosProofDomainDeg
  rw [Nat.max_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => Nat.le_trans ((foldl_max_ge_dom π.sqTerms
        (fun t => 2 * polyDomainDeg dom t.poly) 0).2 t ht) h1,
      fun t ht => Nat.le_trans ((foldl_max_ge_dom π.axTerms
        (fun t => 2 * polyDomainDeg dom t.mult + clauseDomainWidth dom t.clause) 0).2 t ht) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨foldl_max_le_dom _ _ 0 B (Nat.zero_le B) h1,
      foldl_max_le_dom _ _ 0 B (Nat.zero_le B) h2⟩

/-- Every square term in `π` has `2 * polyDomainDeg ≤ sosProofDomainDeg dom π`. -/
theorem sosProofDomainDeg_sq_le {n D : Nat} (dom : Fin n → Option (Fin D)) {cnf : CNF n}
    (π : SoSProof cnf) {t : SoSSquareTerm n} (ht : t ∈ π.sqTerms) :
    2 * polyDomainDeg dom t.poly ≤ sosProofDomainDeg dom π :=
  ((sosProofDomainDeg_le_iff dom π _).mp (Nat.le_refl _)).1 t ht

/-- Every axiom term in `π` has `2 * polyDomainDeg + clauseDomainWidth ≤ sosProofDomainDeg dom π`. -/
theorem sosProofDomainDeg_ax_le {n D : Nat} (dom : Fin n → Option (Fin D)) {cnf : CNF n}
    (π : SoSProof cnf) {t : SoSAxiomTerm n} (ht : t ∈ π.axTerms) :
    2 * polyDomainDeg dom t.mult + clauseDomainWidth dom t.clause ≤ sosProofDomainDeg dom π :=
  ((sosProofDomainDeg_le_iff dom π _).mp (Nat.le_refl _)).2 t ht

/-- Any `SoSProof cnf` where `cnf` contains no empty clause and every variable of `cnf` maps to
`some` domain index has `1 ≤ sosProofDomainDeg dom π`. -/
theorem one_le_sosProofDomainDeg {n D : Nat} (dom : Fin n → Option (Fin D)) {cnf : CNF n}
    (hne : ∀ C ∈ cnf, C ≠ []) (hdom : ∀ C ∈ cnf, ∀ l ∈ C, ∃ i, dom l.var = some i)
    (π : SoSProof cnf) : 1 ≤ sosProofDomainDeg dom π := by
  have hax_ne : π.axTerms ≠ [] := by
    intro hnil
    have heq : (sosCombPoly π.sqTerms π.axTerms).Equiv (QMLPoly.const n (-1)) :=
      (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    have hev : (sosCombPoly π.sqTerms π.axTerms).evalQ (fun _ => false) = -1 := by
      simpa using QMLPoly.evalQ_eq_of_equiv heq (fun _ => false)
    have hnn : 0 ≤ (sosCombPoly π.sqTerms π.axTerms).evalQ (fun _ => false) := by
      unfold sosCombPoly
      rw [QMLPoly.evalQ_add, hnil]
      simp only [List.foldr_nil, QMLPoly.evalQ_zero, add_zero]
      induction π.sqTerms with
      | nil => simp
      | cons t rest ih =>
          simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
          exact add_nonneg (mul_nonneg t.coeff_nonneg (mul_self_nonneg _)) ih
    linarith
  rcases List.exists_mem_of_ne_nil π.axTerms hax_ne with ⟨t, ht⟩
  have hmem : t.clause ∈ cnf := of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
  rcases List.exists_mem_of_ne_nil t.clause (hne t.clause hmem) with ⟨l, hl⟩
  obtain ⟨i, hi⟩ := hdom t.clause hmem l hl
  have hpos : 1 ≤ clauseDomainWidth dom t.clause :=
    Finset.card_pos.mpr ⟨i, (mem_clauseDomainSet_iff dom t.clause i).mpr ⟨l, hl, hi⟩⟩
  have hax := sosProofDomainDeg_ax_le dom π ht
  omega

/-- Multilinear polynomial substitution replacing each variable `v : Fin n₁` with `σ v : QMLPoly n₂`. -/
def substMono {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (m : Monomial n₁) : QMLPoly n₂ :=
  m.vars.foldr (fun v acc => (σ v).mul acc) (QMLPoly.one n₂)

/-- Substitute `σ : Fin n₁ → QMLPoly n₂` throughout `p : QMLPoly n₁`. -/
def substPoly {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (p : QMLPoly n₁) : QMLPoly n₂ :=
  p.terms.foldr (fun mc acc => ((substMono σ mc.1).scale mc.2).add acc) (QMLPoly.zero n₂)

/-- Evaluation of `substMono σ m` on assignment `a` equals the product over `m.vars`. -/
theorem substMono_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (m : Monomial n₁)
    (a : Assignment n₂) :
    (substMono σ m).evalQ a = (m.vars.map (fun v => (σ v).evalQ a)).prod := by
  unfold substMono
  induction m.vars with
  | nil => simp
  | cons v rest ih => simp [QMLPoly.evalQ_mul, ih]

/-- If `σ` takes Boolean `{0, 1}` values at `a`, then `substMono σ` respects `Monomial.mul`. -/
theorem substMono_mul_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (m₁ m₂ : Monomial n₁)
    (a : Assignment n₂) (hbool : ∀ v : Fin n₁, (σ v).evalQ a = 0 ∨ (σ v).evalQ a = 1) :
    (substMono σ (m₁.mul m₂)).evalQ a = (substMono σ m₁).evalQ a * (substMono σ m₂).evalQ a := by
  rw [substMono_evalQ, substMono_evalQ, substMono_evalQ]
  have hprod_01 : ∀ vs : List (Fin n₁),
      ((vs.map (fun v => (σ v).evalQ a)).prod = 1 ∧ ∀ v ∈ vs, (σ v).evalQ a = 1) ∨
      ((vs.map (fun v => (σ v).evalQ a)).prod = 0 ∧ ¬ ∀ v ∈ vs, (σ v).evalQ a = 1) := by
    intro vs
    induction vs with
    | nil => simp
    | cons v rest ih =>
        rcases ih with ⟨hp1, ha1⟩ | ⟨hp0, ha0⟩ <;> rcases hbool v with hv0 | hv1
        · right; simp [hv0]
        · left
          exact ⟨by simp [hv1, hp1], fun x hx =>
            (List.mem_cons.mp hx).elim (fun h => h ▸ hv1) (fun h => ha1 x h)⟩
        · right; simp [hv0]
        · right; simp [hv1, hp0, ha0]
  have hiff : (∀ v ∈ (m₁.mul m₂).vars, (σ v).evalQ a = 1) ↔
      (∀ v ∈ m₁.vars, (σ v).evalQ a = 1) ∧ (∀ v ∈ m₂.vars, (σ v).evalQ a = 1) := by
    simp only [Monomial.mem_mul]
    constructor
    · intro h; exact ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩
    · rintro ⟨h1, h2⟩ v (hv | hv)
      · exact h1 v hv
      · exact h2 v hv
  rcases hprod_01 (m₁.mul m₂).vars with ⟨hp12, ha12⟩ | ⟨hp12, ha12⟩ <;>
    rcases hprod_01 m₁.vars with ⟨hp1, ha1⟩ | ⟨hp1, ha1⟩ <;>
    rcases hprod_01 m₂.vars with ⟨hp2, ha2⟩ | ⟨hp2, ha2⟩
  · rw [hp12, hp1, hp2]; norm_num
  · exact absurd (hiff.mp ha12).2 ha2
  · exact absurd (hiff.mp ha12).1 ha1
  · exact absurd (hiff.mp ha12).1 ha1
  · exact absurd (hiff.mpr ⟨ha1, ha2⟩) ha12
  · rw [hp12, hp1, hp2]; norm_num
  · rw [hp12, hp1, hp2]; norm_num
  · rw [hp12, hp1, hp2]; norm_num

/-- Evaluation of `substPoly σ p` on assignment `a`. -/
theorem substPoly_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (p : QMLPoly n₁)
    (a : Assignment n₂) :
    (substPoly σ p).evalQ a = ratSum p.terms (fun mc => mc.2 * (substMono σ mc.1).evalQ a) := by
  unfold substPoly
  induction p.terms with
  | nil => simp [ratSum]
  | cons mc rest ih => simp [QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ratSum_cons, ih]

/-- `substPoly` respects `QMLPoly.Equiv` at every assignment `a`. -/
theorem substPoly_evalQ_of_equiv {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) {p q : QMLPoly n₁}
    (h : p.Equiv q) (a : Assignment n₂) :
    (substPoly σ p).evalQ a = (substPoly σ q).evalQ a := by
  rw [substPoly_evalQ, substPoly_evalQ]
  let S := uniqueMonos (p.terms.map Prod.fst ++ q.terms.map Prod.fst)
  have hps : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hm =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hm))
  have hqs : ∀ mc ∈ q.terms, mc.1 ∈ S := fun mc hm =>
    (mem_uniqueMonos _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hm))
  rw [QMLPoly.ratSum_terms_eq_on_support p S (nodup_uniqueMonos _) hps
      (fun m => (substMono σ m).evalQ a),
    QMLPoly.ratSum_terms_eq_on_support q S (nodup_uniqueMonos _) hqs
      (fun m => (substMono σ m).evalQ a)]
  apply ratSum_congr
  intro m _
  rw [h m]

/-- `substPoly σ (p.add q)` evaluates to `(substPoly σ p).evalQ a + (substPoly σ q).evalQ a`. -/
theorem substPoly_add_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (p q : QMLPoly n₁)
    (a : Assignment n₂) :
    (substPoly σ (p.add q)).evalQ a = (substPoly σ p).evalQ a + (substPoly σ q).evalQ a := by
  rw [substPoly_evalQ, substPoly_evalQ, substPoly_evalQ]
  exact ratSum_append p.terms q.terms _

/-- `substPoly σ (p.scale c)` evaluates to `c * (substPoly σ p).evalQ a`. -/
theorem substPoly_scale_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (c : ℚ) (p : QMLPoly n₁)
    (a : Assignment n₂) :
    (substPoly σ (p.scale c)).evalQ a = c * (substPoly σ p).evalQ a := by
  rw [substPoly_evalQ, substPoly_evalQ]
  unfold QMLPoly.scale
  split
  · rename_i hc; subst hc; simp [ratSum]
  · rw [ratSum_map]
    have hstep : ratSum p.terms (fun x => (c * x.2) * (substMono σ x.1).evalQ a) =
        ratSum p.terms (fun mc => c * (mc.2 * (substMono σ mc.1).evalQ a)) :=
      ratSum_congr (fun mc _ => by ring)
    rw [hstep, ratSum_mul_left]

/-- `substPoly σ (p.mul q)` equals `(substPoly σ p).evalQ a * (substPoly σ q).evalQ a`
at every assignment `a` where each `σ v` evaluates in `{0, 1}`. -/
theorem substPoly_mul_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (p q : QMLPoly n₁)
    (a : Assignment n₂) (hbool : ∀ v : Fin n₁, (σ v).evalQ a = 0 ∨ (σ v).evalQ a = 1) :
    (substPoly σ (p.mul q)).evalQ a = (substPoly σ p).evalQ a * (substPoly σ q).evalQ a := by
  rw [substPoly_evalQ, substPoly_evalQ, substPoly_evalQ]
  unfold QMLPoly.mul
  rw [ratSum_flatMap]
  have hinner :
      ratSum p.terms (fun mc₁ => ratSum (q.terms.map (fun mc₂ =>
        (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2))) (fun mc => mc.2 * (substMono σ mc.1).evalQ a)) =
      ratSum p.terms (fun mc₁ =>
        (mc₁.2 * (substMono σ mc₁.1).evalQ a) *
          ratSum q.terms (fun mc₂ => mc₂.2 * (substMono σ mc₂.1).evalQ a)) := by
    apply ratSum_congr
    intro mc₁ _
    rw [ratSum_map]
    have hstep : ratSum q.terms (fun mc₂ =>
        (mc₁.2 * mc₂.2) * (substMono σ (mc₁.1.mul mc₂.1)).evalQ a) =
        ratSum q.terms (fun mc₂ => (mc₁.2 * (substMono σ mc₁.1).evalQ a) *
          (mc₂.2 * (substMono σ mc₂.1).evalQ a)) := by
      apply ratSum_congr
      intro mc₂ _
      rw [substMono_mul_evalQ σ mc₁.1 mc₂.1 a hbool]
      ring
    rw [hstep, ratSum_mul_left]
  rw [hinner, ratSum_mul_right]

/-- `substPoly σ (QMLPoly.const n₁ c)` evaluates to `c`. -/
@[simp] theorem substPoly_const_evalQ {n₁ n₂ : Nat} (σ : Fin n₁ → QMLPoly n₂) (c : ℚ)
    (a : Assignment n₂) : (substPoly σ (QMLPoly.const n₁ c)).evalQ a = c := by
  unfold QMLPoly.const
  split
  · rename_i hc; subst hc; simp [substPoly_evalQ, ratSum]
  · simp [substPoly_evalQ, ratSum, substMono, Monomial.one]

/-- Domain-degree preservation under `substPoly` when each `σ v` maps domain `dom₁ v` into
`(dom₁ v).map f` in `Fin D₂`. -/
theorem polyDomainDeg_substPoly_le {n₁ n₂ D₁ D₂ : Nat}
    (dom₁ : Fin n₁ → Option (Fin D₁)) (dom₂ : Fin n₂ → Option (Fin D₂))
    (f : Fin D₁ → Fin D₂) (σ : Fin n₁ → QMLPoly n₂)
    (hdom : ∀ v : Fin n₁, ∀ mc ∈ (σ v).terms, mc.2 ≠ 0 →
      ∀ j ∈ monoDomainSet dom₂ mc.1,
        ∃ i : Fin D₁, dom₁ v = some i ∧ f i = j)
    (p : QMLPoly n₁) :
    polyDomainDeg dom₂ (substPoly σ p) ≤ polyDomainDeg dom₁ p := by
  have hvs_dom : ∀ (vs : List (Fin n₁)) (mc : Monomial n₂ × ℚ),
      mc ∈ (vs.foldr (fun v acc => (σ v).mul acc) (QMLPoly.one n₂)).terms → mc.2 ≠ 0 →
      monoDomainSet dom₂ mc.1 ⊆ (vs.filterMap dom₁).toFinset.image f := by
    intro vs
    induction vs with
    | nil =>
        intro mc hmem _ j hj
        simp only [List.foldr_nil, QMLPoly.one, List.mem_singleton] at hmem
        subst hmem
        simp at hj
    | cons v rest ih =>
        intro mc hmem hnz j hj
        simp only [List.foldr_cons] at hmem
        rcases List.mem_flatMap.mp hmem with ⟨mc₁, h₁, hmem₂⟩
        rcases List.mem_map.mp hmem₂ with ⟨mc₂, h₂, rfl⟩
        have hj' := hj
        rw [monoDomainSet_mul, Finset.mem_union] at hj'
        rcases hj' with h1 | h2
        · obtain ⟨i, hdv, rfl⟩ := hdom v mc₁ h₁ (left_ne_zero_of_mul hnz) j h1
          exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr
            (List.mem_filterMap.mpr ⟨v, List.mem_cons_self, hdv⟩), rfl⟩
        · have ih' := ih mc₂ h₂ (right_ne_zero_of_mul hnz) h2
          rcases Finset.mem_image.mp ih' with ⟨i, hi, rfl⟩
          rw [List.mem_toFinset, List.mem_filterMap] at hi
          rcases hi with ⟨w, hw, hdw⟩
          exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr
            (List.mem_filterMap.mpr ⟨w, List.mem_cons_of_mem _ hw, hdw⟩), rfl⟩
  have hmono_dom : ∀ (m : Monomial n₁) (mc : Monomial n₂ × ℚ),
      mc ∈ (substMono σ m).terms → mc.2 ≠ 0 →
      monoDomainSet dom₂ mc.1 ⊆ (monoDomainSet dom₁ m).image f := fun m => hvs_dom m.vars
  rw [polyDomainDeg_le_iff]
  unfold substPoly
  suffices hts : ∀ ts : List (Monomial n₁ × ℚ),
      (∀ mc ∈ ts, mc.2 ≠ 0 → monoDomainDeg dom₁ mc.1 ≤ polyDomainDeg dom₁ p) →
      ∀ mc' ∈ (ts.foldr (fun mc acc => ((substMono σ mc.1).scale mc.2).add acc) (QMLPoly.zero n₂)).terms,
        mc'.2 ≠ 0 → monoDomainDeg dom₂ mc'.1 ≤ polyDomainDeg dom₁ p from
    hts p.terms (fun mc hmem hnz => monoDomainDeg_le_polyDomainDeg_of_mem dom₁ hmem hnz)
  intro ts
  induction ts with
  | nil => intro _ mc' hm; simp [QMLPoly.zero] at hm
  | cons mc rest ih =>
      intro hts mc' hmem hnz
      simp only [List.foldr_cons, QMLPoly.add, List.mem_append] at hmem
      rcases hmem with hhead | htail
      · unfold QMLPoly.scale at hhead
        split at hhead
        · simp at hhead
        · rename_i hmc0
          rcases List.mem_map.mp hhead with ⟨mc₀, h₀, rfl⟩
          have hsub := hmono_dom mc.1 mc₀ h₀ (right_ne_zero_of_mul hnz)
          have hcard : monoDomainDeg dom₂ mc₀.1 ≤ ((monoDomainSet dom₁ mc.1).image f).card :=
            Finset.card_le_card hsub
          have himg : ((monoDomainSet dom₁ mc.1).image f).card ≤ monoDomainDeg dom₁ mc.1 :=
            Finset.card_image_le
          exact Nat.le_trans hcard (Nat.le_trans himg (hts mc List.mem_cons_self hmc0))
      · exact ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)) mc' htail hnz

/-! ## Section 2: `Fact 2.5` Lifting & `Lemma 2.7` `DAGRes` Chain Combinator -/

/-- Valid `DAGRes` derivation prefix together with validity invariant. -/
structure DAGDerivation {n : Nat} (cnf : CNF n) where
  -- List of resolution steps accumulated so far.
  steps : List (DAGResStep n)
  -- Proof that all steps form a valid derivation from `cnf`.
  valid : dagStepsValid cnf [] steps = true

/-- Empty `DAGDerivation`. -/
def DAGDerivation.empty {n : Nat} (cnf : CNF n) : DAGDerivation cnf where
  steps := []
  valid := rfl

/-- Clauses derived so far in a `DAGDerivation`. -/
def DAGDerivation.clauses {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf) : List (Clause n) :=
  d.steps.map DAGResStep.clause

/-- Length of `d.clauses` equals `d.steps.length`. -/
@[simp] theorem DAGDerivation.clauses_length {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf) :
    d.clauses.length = d.steps.length := List.length_map _

/-- Appending one valid step `s` extends `DAGDerivation cnf`. -/
def DAGDerivation.pushStep {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf)
    (s : DAGResStep n) (hs : s.isValid cnf d.clauses = true) : DAGDerivation cnf where
  steps := d.steps ++ [s]
  valid := by
    have ha : ∀ {s₁ s₂ : List (DAGResStep n)} {prev : List (Clause n)},
        dagStepsValid cnf prev (s₁ ++ s₂) =
          (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
      intro s₁
      induction s₁ with
      | nil => intro s₂ prev; simp [dagStepsValid]
      | cons x xs ih =>
          intro s₂ prev
          simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
            List.nil_append, Bool.and_assoc]
    rw [ha, d.valid, List.nil_append]
    simp only [dagStepsValid, Bool.true_and, Bool.and_true]
    exact hs

/-- Every clause already in `d.clauses` remains at the same index after `d.pushStep`. -/
theorem DAGDerivation.clauses_pushStep {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf)
    (s : DAGResStep n) (hs : s.isValid cnf d.clauses = true) :
    (d.pushStep s hs).clauses = d.clauses ++ [s.clause] := by
  simp [DAGDerivation.pushStep, DAGDerivation.clauses]

/-- Preserved lookup across `d.pushStep`. -/
theorem DAGDerivation.getElem?_pushStep_old {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf)
    (s : DAGResStep n) (hs : s.isValid cnf d.clauses = true) {idx : Nat} {C : Clause n}
    (hidx : d.clauses[idx]? = some C) :
    (d.pushStep s hs).clauses[idx]? = some C := by
  have hlt : idx < d.clauses.length := (List.getElem?_eq_some_iff.mp hidx).1
  rw [d.clauses_pushStep s hs, List.getElem?_append_left hlt]
  exact hidx

/-- Lookup of the newly pushed step in `d.pushStep`. -/
theorem DAGDerivation.getElem?_pushStep_new {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf)
    (s : DAGResStep n) (hs : s.isValid cnf d.clauses = true) :
    (d.pushStep s hs).clauses[d.steps.length]? = some s.clause := by
  rw [d.clauses_pushStep s hs, ← d.clauses_length,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Appending an independent valid block of steps `ss` (shifted by `d.steps.length`) extends
`DAGDerivation cnf`. -/
def DAGDerivation.pushBlock {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf)
    (ss : List (DAGResStep n)) (hs : dagStepsValid cnf [] ss = true) : DAGDerivation cnf where
  steps := d.steps ++ ss.map (shiftDAGStep d.steps.length)
  valid := by
    have ha : ∀ {s₁ s₂ : List (DAGResStep n)} {prev : List (Clause n)},
        dagStepsValid cnf prev (s₁ ++ s₂) =
          (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
      intro s₁
      induction s₁ with
      | nil => intro s₂ prev; simp [dagStepsValid]
      | cons x xs ih =>
          intro s₂ prev
          simp only [List.cons_append, dagStepsValid, List.map_cons, ih, List.append_assoc,
            List.nil_append, Bool.and_assoc]
    have hshift : ∀ (pref : List (Clause n)) (ts : List (DAGResStep n)) (prev : List (Clause n)),
        dagStepsValid cnf prev ts = true →
        dagStepsValid cnf (pref ++ prev) (ts.map (shiftDAGStep pref.length)) = true := by
      intro pref ts
      induction ts with
      | nil => intro _ _; rfl
      | cons x xs ih =>
          intro prev hv
          simp only [dagStepsValid, Bool.and_eq_true] at hv
          simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
          have hx : (shiftDAGStep pref.length x).isValid cnf (pref ++ prev) = true := by
            cases x with
            | axiomClause c => exact hv.1
            | weaken idx c =>
                have hv1 := hv.1
                dsimp only [DAGResStep.isValid] at hv1
                rcases hget : prev[idx]? with _ | c₀
                · rw [hget] at hv1; cases hv1
                · rw [hget] at hv1
                  have hge : pref.length ≤ pref.length + idx := Nat.le_add_right _ _
                  dsimp only [shiftDAGStep, DAGResStep.isValid]
                  rw [List.getElem?_append_right hge, Nat.add_sub_cancel_left, hget]
                  exact hv1
            | resolve v iL iR c =>
                have hv1 := hv.1
                dsimp only [DAGResStep.isValid] at hv1
                rcases hL : prev[iL]? with _ | cL
                · rw [hL] at hv1; cases hv1
                · rcases hR : prev[iR]? with _ | cR
                  · rw [hL, hR] at hv1; cases hv1
                  · rw [hL, hR] at hv1
                    dsimp only [shiftDAGStep, DAGResStep.isValid]
                    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hL,
                      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hR]
                    exact hv1
          refine ⟨hx, ?_⟩
          have hrec := ih (prev ++ [x.clause]) hv.2
          rwa [← List.append_assoc, ← shiftDAGStep_clause] at hrec
    rw [ha, d.valid, List.nil_append]
    simpa [DAGDerivation.clauses, List.length_map] using hshift d.clauses ss [] hs

/-- Lookup of an old clause is preserved by `d.pushBlock`. -/
theorem DAGDerivation.getElem?_pushBlock_old {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf)
    (ss : List (DAGResStep n)) (hs : dagStepsValid cnf [] ss = true) {idx : Nat} {C : Clause n}
    (hidx : d.clauses[idx]? = some C) :
    (d.pushBlock ss hs).clauses[idx]? = some C := by
  have hlt : idx < d.clauses.length := (List.getElem?_eq_some_iff.mp hidx).1
  simp only [DAGDerivation.pushBlock, DAGDerivation.clauses, List.map_append]
  rw [List.getElem?_append_left (by simpa [DAGDerivation.clauses, List.length_map] using hlt)]
  exact hidx

/-- Lookup of the final clause of a nonempty appended block in `d.pushBlock`. -/
theorem DAGDerivation.getElem?_pushBlock_last {n : Nat} {cnf : CNF n} (d : DAGDerivation cnf)
    (ss : List (DAGResStep n)) (hs : dagStepsValid cnf [] ss = true) (hne : ss ≠ []) :
    (d.pushBlock ss hs).clauses[d.steps.length + ss.length - 1]? =
      some (ss.getLast hne).clause := by
  have hpos : 0 < ss.length := List.length_pos_of_ne_nil hne
  simp only [DAGDerivation.pushBlock, DAGDerivation.clauses, List.map_append, List.map_map]
  have hmap_eq : (ss.map (DAGResStep.clause ∘ shiftDAGStep d.steps.length)) =
      ss.map DAGResStep.clause := by
    congr 1; funext x; exact shiftDAGStep_clause _ x
  have hlen_l : d.steps.length ≤ d.steps.length + ss.length - 1 := by omega
  rw [hmap_eq, List.getElem?_append_right (by rw [List.length_map]; exact hlen_l), List.length_map]
  have hidx : d.steps.length + ss.length - 1 - d.steps.length = ss.length - 1 := by omega
  rw [hidx, List.getElem?_eq_getElem (by rw [List.length_map]; omega),
    List.getElem_map, ← List.getLast_eq_getElem hne]

/-- **Fact 2.5 (`dagRes_lift_of_sub_append`):**
if every clause `C ∈ cnf₁` has a superclause `C₀ ∈ cnf₂` contained in `C ++ A`, then any
`π : DAGResProof cnf₁` lifts to a `DAGRes` derivation from `cnf₂` ending in `A` of size
`2 * π.size` and width at most `π.width + clauseWidth A`. -/
theorem dagRes_lift_of_sub_append {n : Nat} {cnf₁ cnf₂ : CNF n} (A : Clause n)
    (hsub : ∀ C ∈ cnf₁, ∃ C₀ ∈ cnf₂, ∀ l ∈ C₀, l ∈ C ∨ l ∈ A)
    (π : DAGResProof cnf₁) :
    ∃ steps : List (DAGResStep n),
      dagStepsValid cnf₂ [] steps = true ∧
      ∃ hne : steps ≠ [], (steps.getLast hne).clause = A ∧
      steps.length = 2 * π.size ∧
      dagStepsWidth steps ≤ π.width + clauseWidth A := by
  classical
  have hgo : ∀ (ss : List (DAGResStep n)) (pref : List (Clause n)) (outPrev : List (Clause n)),
      outPrev.length = 2 * pref.length →
      (∀ k : Nat, ∀ C : Clause n, pref[k]? = some C → outPrev[2 * k + 1]? = some (C ++ A)) →
      dagStepsValid cnf₁ pref ss = true →
      ∃ out : List (DAGResStep n),
        dagStepsValid cnf₂ outPrev out = true ∧
        out.length = 2 * ss.length ∧
        (∀ s ∈ out, clauseWidth s.clause ≤ max (dagStepsWidth ss + clauseWidth A) (clauseWidth A)) ∧
        ∀ k C, getElem? (pref ++ ss.map DAGResStep.clause) k = some C →
          getElem? (outPrev ++ out.map DAGResStep.clause) (2 * k + 1) = some (C ++ A) := by
    intro ss
    induction ss with
    | nil =>
        intro pref outPrev _ hmap _
        refine ⟨[], rfl, rfl, (fun _ h => nomatch h), fun k C hk => ?_⟩
        simp only [List.map_nil, List.append_nil] at hk ⊢
        exact hmap k C hk
    | cons s ss ih =>
        intro pref outPrev hlen hmap hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        have hs_sub : ∃ p₂ : List (DAGResStep n),
            dagStepsValid cnf₂ outPrev p₂ = true ∧
            p₂.length = 2 ∧
            p₂.map DAGResStep.clause = [
              (match s with
               | .axiomClause C =>
                 if h : C ∈ cnf₁ then Classical.choose (hsub C h) else C
               | _ => s.clause ++ A),
              s.clause ++ A] ∧
            (∀ x ∈ p₂, clauseWidth x.clause ≤ clauseWidth s.clause + clauseWidth A) := by
          cases s with
          | axiomClause C =>
              have hC : C ∈ cnf₁ := of_decide_eq_true hv.1
              let C₀ := Classical.choose (hsub C hC)
              have hspec := Classical.choose_spec (hsub C hC)
              refine ⟨[.axiomClause C₀, .weaken outPrev.length (C ++ A)], ?_, rfl, ?_, ?_⟩
              · simp only [dagStepsValid, DAGResStep.isValid, C₀, decide_eq_true hspec.1,
                  DAGResStep.clause, Bool.true_and, Bool.and_true]
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                simp only [List.getElem?_cons_zero, List.all_eq_true, decide_eq_true_eq,
                  List.mem_append]
                exact hspec.2
              · simp [DAGResStep.clause, C₀, hC]
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx2
                · refine Nat.le_trans (clauseWidth_subset_le fun l hl => ?_)
                    (clauseWidth_append_le C A)
                  exact List.mem_append.mpr (hspec.2 l hl)
                · rcases List.mem_singleton.mp hx2 with rfl
                  exact clauseWidth_append_le C A
          | weaken j C =>
              have hv1 := hv.1
              dsimp only [DAGResStep.isValid] at hv1
              rcases hj : pref[j]? with _ | C₀
              · rw [hj] at hv1; cases hv1
              · rw [hj] at hv1
                have hC0 := hmap j C₀ hj
                have hw1 : (DAGResStep.weaken (2 * j + 1) (C ++ A)).isValid cnf₂ outPrev = true := by
                  simp only [DAGResStep.isValid, hC0, List.all_eq_true, decide_eq_true_eq,
                    List.mem_append]
                  intro lt hlt
                  rcases hlt with h1 | h2
                  · exact Or.inl (of_decide_eq_true (List.all_eq_true.mp hv1 lt h1))
                  · exact Or.inr h2
                refine ⟨[.weaken (2 * j + 1) (C ++ A), .weaken outPrev.length (C ++ A)],
                  ?_, rfl, rfl, ?_⟩
                · rw [dagStepsValid, hw1, Bool.true_and]
                  simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause, Bool.and_true]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                  simp only [List.getElem?_cons_zero, List.all_eq_true, decide_eq_true_eq,
                    List.mem_append]
                  intro lt hlt; exact hlt
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx2
                  · exact clauseWidth_append_le C A
                  · rcases List.mem_singleton.mp hx2 with rfl
                    exact clauseWidth_append_le C A
          | resolve v iL iR C =>
              have hv1 := hv.1
              dsimp only [DAGResStep.isValid] at hv1
              rcases hL : pref[iL]? with _ | cL
              · rw [hL] at hv1; cases hv1
              · rcases hR : pref[iR]? with _ | cR
                · rw [hL, hR] at hv1; cases hv1
                · rw [hL, hR] at hv1
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hv1
                  have hcL' := hmap iL cL hL
                  have hcR' := hmap iR cR hR
                  have hr1 : (DAGResStep.resolve v (2 * iL + 1) (2 * iR + 1)
                      (C ++ A)).isValid cnf₂ outPrev = true := by
                    simp only [DAGResStep.isValid, hcL', hcR', Bool.and_eq_true,
                      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.mem_append]
                    refine ⟨⟨⟨Or.inl hv1.1.1.1, Or.inl hv1.1.1.2⟩, fun lt hlt => ?_⟩,
                      fun lt hlt => ?_⟩
                    · rcases hlt with h1 | h2
                      · rcases hv1.1.2 lt h1 with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl hinc)
                      · exact Or.inr (Or.inr h2)
                    · rcases hlt with h1 | h2
                      · rcases hv1.2 lt h1 with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl hinc)
                      · exact Or.inr (Or.inr h2)
                  refine ⟨[.resolve v (2 * iL + 1) (2 * iR + 1) (C ++ A),
                      .weaken outPrev.length (C ++ A)], ?_, rfl, rfl, ?_⟩
                  · rw [dagStepsValid, hr1, Bool.true_and]
                    simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause, Bool.and_true]
                    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                    simp only [List.getElem?_cons_zero, List.all_eq_true, decide_eq_true_eq,
                      List.mem_append]
                    intro lt hlt; exact hlt
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx2
                    · exact clauseWidth_append_le C A
                    · rcases List.mem_singleton.mp hx2 with rfl
                      exact clauseWidth_append_le C A
        obtain ⟨p₂, hp₂_val, hp₂_len, hp₂_map, hp₂_w⟩ := hs_sub
        have hlen' : (outPrev ++ p₂.map DAGResStep.clause).length =
            2 * (pref ++ [s.clause]).length := by
          simp [List.length_append, List.length_map, hlen, hp₂_len]; omega
        have hmap' : ∀ k C, getElem? (pref ++ [s.clause]) k = some C →
            getElem? (outPrev ++ p₂.map DAGResStep.clause) (2 * k + 1) = some (C ++ A) := by
          intro k C hk
          by_cases hlt : k < pref.length
          · rw [List.getElem?_append_left hlt] at hk
            have hk2 : 2 * k + 1 < outPrev.length := by omega
            rw [List.getElem?_append_left hk2]
            exact hmap k C hk
          · have hkge : pref.length ≤ k := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right hkge] at hk
            have hkz : k - pref.length = 0 := by
              by_contra hnz
              have hge1 : 1 ≤ k - pref.length := Nat.pos_of_ne_zero hnz
              rw [List.getElem?_eq_none (by simp [hge1])] at hk
              cases hk
            have hkeq : k = pref.length := by omega
            subst hkeq
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
            subst hk
            have hge2 : outPrev.length ≤ 2 * pref.length + 1 := by omega
            rw [List.getElem?_append_right hge2, hp₂_map]
            have hsub1 : 2 * pref.length + 1 - outPrev.length = 1 := by omega
            rw [hsub1]
            rfl
        obtain ⟨outRest, hout_val, hout_len, hout_w, hout_map⟩ :=
          ih (pref ++ [s.clause]) (outPrev ++ p₂.map DAGResStep.clause) hlen' hmap' hv.2
        have happ : ∀ {s₁ s₂ : List (DAGResStep n)} {p : List (Clause n)},
            dagStepsValid cnf₂ p (s₁ ++ s₂) =
              (dagStepsValid cnf₂ p s₁ && dagStepsValid cnf₂ (p ++ s₁.map DAGResStep.clause) s₂) := by
          intro s₁
          induction s₁ with
          | nil => intro s₂ p; simp [dagStepsValid]
          | cons x xs ihx =>
              intro s₂ p
              simp only [List.cons_append, dagStepsValid, List.map_cons, ihx, List.append_assoc,
                List.nil_append, Bool.and_assoc]
        refine ⟨p₂ ++ outRest, ?_, ?_, ?_, ?_⟩
        · rw [happ, hp₂_val, hout_val]; rfl
        · simp [hp₂_len, hout_len, List.length_append]; omega
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · have hw1 := hp₂_w x h1
            have hw2 : clauseWidth s.clause ≤ dagStepsWidth (s :: ss) :=
              clauseWidth_le_dagStepsWidth List.mem_cons_self
            exact Nat.le_trans hw1 (Nat.le_trans (Nat.add_le_add_right hw2 _) (Nat.le_max_left _ _))
          · have hw1 := hout_w x h2
            have hw2 : dagStepsWidth ss ≤ dagStepsWidth (s :: ss) :=
              dagStepsWidth_le_of_all fun y hy =>
                clauseWidth_le_dagStepsWidth (List.mem_cons_of_mem _ hy)
            exact Nat.le_trans hw1 (Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_right hw2 _)
              (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
        · intro k C hk
          have h1 : pref ++ (s :: ss).map DAGResStep.clause =
              (pref ++ [s.clause]) ++ ss.map DAGResStep.clause := by simp [List.append_assoc]
          have h2 : outPrev ++ (p₂ ++ outRest).map DAGResStep.clause =
              (outPrev ++ p₂.map DAGResStep.clause) ++ outRest.map DAGResStep.clause := by
            simp [List.map_append, List.append_assoc]
          rw [h1] at hk
          rw [h2]
          exact hout_map k C hk
  obtain ⟨out, hout_val, hout_len, hout_w, hout_map⟩ :=
    hgo π.steps [] [] rfl (fun _ _ h => by cases h) π.valid
  have hne : out ≠ [] := by
    intro hnil
    have hl := congrArg List.length hnil
    rw [hout_len, List.length_nil] at hl
    have hp := π.one_le_size
    dsimp only [DAGResProof.size] at hp
    omega
  have hlast_eq : (out.getLast hne).clause = A := by
    let outC := out.map DAGResStep.clause
    let piC := π.steps.map DAGResStep.clause
    have hlen_lt : π.steps.length - 1 < piC.length := by
      dsimp only [piC]; rw [List.length_map]
      exact Nat.sub_lt π.one_le_size Nat.one_pos
    have hpi_last : getElem? ([] ++ piC) (π.steps.length - 1) = some [] := by
      rw [List.nil_append, List.getElem?_eq_getElem hlen_lt, Option.some.injEq]
      dsimp only [piC]
      rw [List.getElem_map, ← List.getLast_eq_getElem π.nonempty]
      exact π.last_nil
    have hm := hout_map (π.steps.length - 1) [] hpi_last
    change getElem? ([] ++ outC) (2 * (π.steps.length - 1) + 1) = some ([] ++ A) at hm
    have hidx : 2 * (π.steps.length - 1) + 1 = out.length - 1 := by
      have hp := π.one_le_size
      dsimp only [DAGResProof.size] at hp
      omega
    have hlt_out : 2 * (π.steps.length - 1) + 1 < outC.length := by
      dsimp only [outC]; rw [List.length_map]; omega
    rw [List.nil_append, List.nil_append, List.getElem?_eq_getElem hlt_out, Option.some.injEq] at hm
    rw [List.getLast_eq_getElem hne]
    have hidx_lt : out.length - 1 < out.length := by omega
    have hidx_lt' : 2 * (π.steps.length - 1) + 1 < out.length := by omega
    have heq_step : out[out.length - 1]'hidx_lt = out[2 * (π.steps.length - 1) + 1]'hidx_lt' := by
      congr 1; exact hidx.symm
    rw [heq_step]
    have helem : outC[2 * (π.steps.length - 1) + 1]'hlt_out =
        (out[2 * (π.steps.length - 1) + 1]'hidx_lt').clause := by
      dsimp only [outC]; rw [List.getElem_map]
    rw [← helem, hm]
  refine ⟨out, hout_val, hne, hlast_eq, hout_len, ?_⟩
  apply dagStepsWidth_le_of_all
  intro s hs
  have hw := hout_w s hs
  have ha0 : clauseWidth A ≤ π.width + clauseWidth A := Nat.le_add_left _ _
  exact Nat.le_trans hw (Nat.max_le.mpr ⟨Nat.le_refl _, ha0⟩)

/-- **Lemma 2.7 (`chainLemma27DAG`):**
Given `k` positive-length blocks `m i ≥ 1` with chain axioms `y_{i,0}`,
`¬y_{i,j} ∨ x_{i,j} ∨ y_{i,j+1}`, `¬y_{i,m_i}`, and derived leaf clauses contained in
`List.ofFn (fun i => ⟨xVar i (f i), false⟩)`, constructs a `DAGDerivation` ending in `[]`
in width `≤ max baseW (max 3 (k + 1))` and adding at most `(8 * k + 1) * ∏ i, m i` steps. -/
theorem chainLemma27DAG {n baseW : Nat} {cnf : CNF n} (k : Nat) (m : Fin k → Nat)
    (hm : ∀ i, 1 ≤ m i)
    (yVar : (i : Fin k) → Fin (m i + 1) → Fin n)
    (xVar : (i : Fin k) → Fin (m i) → Fin n)
    (hy0 : ∀ i, [⟨yVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩] ∈ cnf)
    (hychain : ∀ i (j : Fin (m i)),
      [⟨yVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
       ⟨xVar i j, true⟩,
       ⟨yVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩] ∈ cnf)
    (hym : ∀ i, [⟨yVar i ⟨m i, Nat.lt_succ_self _⟩, false⟩] ∈ cnf)
    (d₀ : DAGDerivation cnf)
    (leafIdx : (∀ i, Fin (m i)) → Nat)
    (hleaf : ∀ f : ∀ i, Fin (m i),
      ∃ C, d₀.clauses[leafIdx f]? = some C ∧
        ∀ l ∈ C, ∃ i : Fin k, l = ⟨xVar i (f i), false⟩)
    (hbaseW : ∀ s ∈ d₀.steps, clauseWidth s.clause ≤ baseW) :
    ∃ d : DAGDerivation cnf,
      d.steps.length ≤ d₀.steps.length + (8 * k + 1) * ((List.finRange k).map m).prod ∧
      (∃ hne : d.steps ≠ [], (d.steps.getLast hne).clause = []) ∧
      ∀ s ∈ d.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1)) := by
  classical
  have hrem : ∀ (rem : Nat) (i : Nat) (hi : i ≤ k) (hrem_eq : rem = k - i),
      ∀ (pref : (r : Fin i) → Fin (m ⟨r.val, by omega⟩))
        (dIn : DAGDerivation cnf)
        (hleafIn : ∀ f : ∀ r, Fin (m r),
          ∃ C, dIn.clauses[leafIdx f]? = some C ∧
            ∀ l ∈ C, ∃ r : Fin k, l = ⟨xVar r (f r), false⟩)
        (hdW : ∀ s ∈ dIn.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1))),
        ∃ dOut : DAGDerivation cnf,
          dOut.steps.length ≤ dIn.steps.length +
            (8 * rem + 1) * ((List.finRange rem).map fun t => m ⟨i + t.val, by omega⟩).prod ∧
          (∃ idxOut : Nat, dOut.clauses[idxOut]? =
            some (List.ofFn fun r : Fin i => ⟨xVar ⟨r.val, by omega⟩ (pref r), false⟩)) ∧
          (∀ (idx : Nat) (C : Clause n), dIn.clauses[idx]? = some C → dOut.clauses[idx]? = some C) ∧
          (∀ s ∈ dOut.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1))) := by
    intro rem
    induction rem with
    | zero =>
        intro i hi hrem0 pref dIn hleafIn hdW
        have hik : i = k := by omega
        let f : ∀ r : Fin k, Fin (m r) := fun r => pref ⟨r.val, by omega⟩
        obtain ⟨C, hCidx, hCsub⟩ := hleafIn f
        let A : Clause n := List.ofFn fun r : Fin i => ⟨xVar ⟨r.val, by omega⟩ (pref r), false⟩
        have hwValid : (DAGResStep.weaken (leafIdx f) A).isValid cnf dIn.clauses = true := by
          simp only [DAGResStep.isValid, hCidx, List.all_eq_true, decide_eq_true_eq]
          intro lt hlt
          obtain ⟨r, rfl⟩ := hCsub lt hlt
          exact List.mem_ofFn.mpr ⟨⟨r.val, by omega⟩, by simp [f]⟩
        let dOut := dIn.pushStep (.weaken (leafIdx f) A) hwValid
        have hA_width : clauseWidth A ≤ i := by
          have hlen : A.length = i := List.length_ofFn
          exact Nat.le_trans (length_dedupLits_le A) (Nat.le_of_eq hlen)
        refine ⟨dOut, ?_, ⟨dIn.steps.length, ?_⟩, ?_, ?_⟩
        · simp [dOut, DAGDerivation.pushStep]
        · exact dIn.getElem?_pushStep_new _ hwValid
        · intro idx C₀ hidx
          exact dIn.getElem?_pushStep_old _ hwValid hidx
        · intro s hs
          simp only [dOut, DAGDerivation.pushStep, List.mem_append, List.mem_singleton] at hs
          rcases hs with h1 | rfl
          · exact hdW s h1
          · exact Nat.le_trans hA_width (Nat.le_trans (by omega)
              (Nat.le_trans (Nat.le_max_right 3 _) (Nat.le_max_right baseW _)))
    | succ rem ih =>
        intro i hi hremS pref dIn hleafIn hdW
        have hilt : i < k := by omega
        let ik : Fin k := ⟨i, hilt⟩
        let A : Clause n := List.ofFn fun r : Fin i => ⟨xVar ⟨r.val, by omega⟩ (pref r), false⟩
        have hA_len : A.length = i := List.length_ofFn
        have hmpos : 1 ≤ m ik := hm ik
        let remP : Nat := ((List.finRange rem).map fun t => m ⟨(i + 1) + t.val, by omega⟩).prod
        have hremP_pos : 1 ≤ remP := by
          have h1 : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x) → 1 ≤ xs.prod := by
            intro xs hxs
            induction xs with
            | nil => simp
            | cons x rest ihx =>
                rw [List.prod_cons]
                exact Nat.mul_pos (hxs x List.mem_cons_self)
                  (ihx fun y hy => hxs y (List.mem_cons_of_mem _ hy))
          apply h1
          intro x hx
          rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
          exact hm _
        -- Step 1: accumulate sub-derivations for each `u : Fin (m ik)`
        have hloop : ∀ (j : Nat) (hj : j ≤ m ik),
            ∃ (dAfter : DAGDerivation cnf) (uIdx : (u : Fin j) → Nat),
              dAfter.steps.length ≤ dIn.steps.length + j * ((8 * rem + 1) * remP) ∧
              (∀ u : Fin j, dAfter.clauses[uIdx u]? =
                some (A ++ [⟨xVar ik ⟨u.val, by omega⟩, false⟩])) ∧
              (∀ (idx : Nat) (C : Clause n), dIn.clauses[idx]? = some C →
                dAfter.clauses[idx]? = some C) ∧
              (∀ s ∈ dAfter.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1))) := by
          intro j
          induction j with
          | zero =>
              intro _
              exact ⟨dIn, fun u => Fin.elim0 u, by simp, fun u => Fin.elim0 u,
                fun _ _ h => h, hdW⟩
          | succ j ihj =>
              intro hj
              obtain ⟨dCur, uIdx, hlenCur, huIdx, hpresCur, hdCurW⟩ := ihj (by omega)
              let uLast : Fin (m ik) := ⟨j, hj⟩
              let pref' : (r : Fin (i + 1)) → Fin (m ⟨r.val, by omega⟩) := fun r =>
                if hr : r.val < i then pref ⟨r.val, hr⟩
                else cast (congrArg (fun x : Fin k => Fin (m x))
                  (Fin.ext (by
                    dsimp only [ik]
                    have hri : r.val < i + 1 := r.isLt
                    omega))) uLast
              have hA'_eq : (List.ofFn fun r : Fin (i + 1) =>
                  ⟨xVar ⟨r.val, by omega⟩ (pref' r), false⟩) =
                  A ++ [⟨xVar ik uLast, false⟩] := by
                apply List.ext_getElem
                · simp [hA_len]
                · intro t ht1 ht2
                  rw [List.getElem_ofFn]
                  by_cases hti : t < i
                  · have hltA : t < A.length := by rw [hA_len]; exact hti
                    rw [List.getElem_append_left hltA]
                    simp only [A, List.getElem_ofFn, pref', hti, ↓reduceDIte]
                  · have hteq : t = i := by simp only [List.length_ofFn] at ht1; omega
                    have hgeA : A.length ≤ t := by rw [hA_len, hteq]
                    rw [List.getElem_append_right hgeA]
                    have hsub0 : t - A.length = 0 := by rw [hA_len, hteq, Nat.sub_self]
                    simp only [hsub0, List.getElem_cons_zero]
                    dsimp only [pref']
                    simp only [hti, ↓reduceDIte]
                    have harg : ∀ (j₁ j₂ : Fin k) (h : Fin (m j₁) = Fin (m j₂)) (u : Fin (m j₁)),
                        j₁ = j₂ → xVar j₂ (cast h u) = xVar j₁ u := by
                      rintro j₁ j₂ h u rfl; rfl
                    congr 1
                    exact harg ik ⟨t, by have := ht1; simp only [List.length_ofFn] at this; omega⟩
                      _ uLast (Fin.ext (by dsimp only [ik]; exact hteq.symm))
              have hleafCur : ∀ f, ∃ C, dCur.clauses[leafIdx f]? = some C ∧
                  ∀ l ∈ C, ∃ r : Fin k, l = ⟨xVar r (f r), false⟩ := by
                intro f
                obtain ⟨C, hCidx, hCsub⟩ := hleafIn f
                exact ⟨C, hpresCur _ _ hCidx, hCsub⟩
              obtain ⟨dNext, hlenNext, ⟨idxLast, hidxLast⟩, hpresNext, hdNextW⟩ :=
                ih (i + 1) (by omega) (by omega) pref' dCur hleafCur hdCurW
              have hremP_eq : ((List.finRange rem).map fun t => m ⟨(i + 1) + t.val, by omega⟩).prod =
                  remP := rfl
              rw [hremP_eq] at hlenNext
              rw [hA'_eq] at hidxLast
              let uIdx' : Fin (j + 1) → Nat := fun u =>
                if hu : u.val < j then uIdx ⟨u.val, hu⟩ else idxLast
              refine ⟨dNext, uIdx', ?_, ?_, ?_, hdNextW⟩
              · rw [Nat.succ_mul]
                omega
              · intro u
                dsimp only [uIdx']
                split_ifs with hu
                · exact hpresNext _ _ (huIdx ⟨u.val, hu⟩)
                · have hueq : u.val = j := by omega
                  have heq_u : (⟨u.val, by omega⟩ : Fin (m ik)) = uLast := Fin.ext hueq
                  rw [heq_u]
                  exact hidxLast
              · intro idx C hidx
                exact hpresNext _ _ (hpresCur _ _ hidx)
        obtain ⟨dAfter, uIdx, hlenAfter, huIdx, hpresAfter, hdAfterW⟩ := hloop (m ik) (Nat.le_refl _)
        -- Step 2: push `y_{i, 0}`, weaken to `A ++ [y_{i, 0}]`, walk `j = 0 .. m_i`, resolve `¬y_{i, m_i}`.
        let stepY0 : DAGResStep n := .axiomClause [⟨yVar ik ⟨0, Nat.zero_lt_succ _⟩, true⟩]
        have hY0_valid : stepY0.isValid cnf dAfter.clauses = true := by
          dsimp only [stepY0, DAGResStep.isValid]
          exact decide_eq_true (hy0 ik)
        let d0 := dAfter.pushStep stepY0 hY0_valid
        have hd0W : ∀ s ∈ d0.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1)) := by
          intro s hs
          simp only [d0, DAGDerivation.pushStep, List.mem_append, List.mem_singleton] at hs
          rcases hs with h1 | rfl
          · exact hdAfterW s h1
          · have hw : clauseWidth stepY0.clause ≤ 1 := by
              simp [stepY0, DAGResStep.clause, clauseWidth_singleton]
            exact Nat.le_trans hw (Nat.le_trans (by omega)
              (Nat.le_trans (Nat.le_max_left 3 _) (Nat.le_max_right baseW _)))
        let stepW0 : DAGResStep n := .weaken dAfter.steps.length
          (A ++ [⟨yVar ik ⟨0, Nat.zero_lt_succ _⟩, true⟩])
        have hW0_valid : stepW0.isValid cnf d0.clauses = true := by
          dsimp only [stepW0, DAGResStep.isValid]
          rw [show d0.clauses[dAfter.steps.length]? = some stepY0.clause from
            dAfter.getElem?_pushStep_new stepY0 hY0_valid]
          simp only [stepY0, DAGResStep.clause, List.all_eq_true,
            decide_eq_true_eq, List.mem_append, List.mem_cons]
          intro x hx
          rcases hx with rfl | hx'
          · exact Or.inr (Or.inl rfl)
          · cases hx'
        let d0w := d0.pushStep stepW0 hW0_valid
        have hd0wW : ∀ s ∈ d0w.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1)) := by
          intro s hs
          simp only [d0w, DAGDerivation.pushStep, List.mem_append, List.mem_singleton] at hs
          rcases hs with h1 | rfl
          · exact hd0W s h1
          · have hw : clauseWidth stepW0.clause ≤ A.length + 1 := by
              have h1 := clauseWidth_append_le A [⟨yVar ik ⟨0, Nat.zero_lt_succ _⟩, true⟩]
              have h2 : clauseWidth [⟨yVar ik ⟨0, Nat.zero_lt_succ _⟩, true⟩] = 1 :=
                clauseWidth_singleton _
              have hlenA : clauseWidth A ≤ A.length := length_dedupLits_le A
              simpa [stepW0, DAGResStep.clause, h2] using
                Nat.le_trans h1 (Nat.add_le_add_right hlenA 1)
            have hle : A.length + 1 ≤ k + 1 := by rw [hA_len]; omega
            exact Nat.le_trans (Nat.le_trans hw hle)
              (Nat.le_trans (Nat.le_max_right 3 _) (Nat.le_max_right baseW _))
        have hwalk : ∀ (j : Nat) (hj : j ≤ m ik),
            ∃ (dWalk : DAGDerivation cnf) (idxY : Nat),
              dWalk.steps.length ≤ d0w.steps.length + 3 * j ∧
              dWalk.clauses[idxY]? = some (A ++ [⟨yVar ik ⟨j, by omega⟩, true⟩]) ∧
              (∀ (idx : Nat) (C : Clause n), d0w.clauses[idx]? = some C → dWalk.clauses[idx]? = some C) ∧
              (∀ s ∈ dWalk.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1))) := by
          intro j
          induction j with
          | zero =>
              intro _
              refine ⟨d0w, d0.steps.length, Nat.le_refl _,
                d0.getElem?_pushStep_new stepW0 hW0_valid, fun _ _ h => h, hd0wW⟩
          | succ j ihw =>
              intro hj
              obtain ⟨dCur, idxY, hlenCur, hidxY, hpresCur, hdCurW⟩ := ihw (by omega)
              let jFin : Fin (m ik) := ⟨j, hj⟩
              let cChain : Clause n := [⟨yVar ik ⟨j, Nat.lt_succ_of_lt hj⟩, false⟩,
                ⟨xVar ik jFin, true⟩,
                ⟨yVar ik ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩]
              let sChain : DAGResStep n := .axiomClause cChain
              have hsChain_val : sChain.isValid cnf dCur.clauses = true := by
                dsimp only [sChain, DAGResStep.isValid, cChain]
                exact decide_eq_true (hychain ik jFin)
              let d1 := dCur.pushStep sChain hsChain_val
              let idxChain := dCur.steps.length
              let cMid := A ++ [⟨xVar ik jFin, true⟩, ⟨yVar ik ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩]
              let sResY : DAGResStep n := .resolve (yVar ik ⟨j, Nat.lt_succ_of_lt hj⟩) idxY idxChain cMid
              have hsResY_val : sResY.isValid cnf d1.clauses = true := by
                have hL := dCur.getElem?_pushStep_old sChain hsChain_val hidxY
                have hR := dCur.getElem?_pushStep_new sChain hsChain_val
                dsimp only [sResY, DAGResStep.isValid]
                rw [show d1.clauses[idxY]? = some (A ++ [⟨yVar ik ⟨j, by omega⟩, true⟩]) from hL,
                  show d1.clauses[idxChain]? = some sChain.clause from hR]
                simp only [sChain, DAGResStep.clause, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false, cChain, cMid]
                refine ⟨⟨⟨Or.inr trivial, Or.inl trivial⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                · rcases hlt with h1 | rfl
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inl rfl
                · rcases hlt with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr rfl))
              let d2 := d1.pushStep sResY hsResY_val
              let idxMid := d1.steps.length
              let cNext := A ++ [⟨yVar ik ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩]
              let sResX : DAGResStep n := .resolve (xVar ik jFin) idxMid (uIdx jFin) cNext
              have huJ_d2 : d2.clauses[uIdx jFin]? = some (A ++ [⟨xVar ik jFin, false⟩]) :=
                d1.getElem?_pushStep_old sResY hsResY_val
                  (dCur.getElem?_pushStep_old sChain hsChain_val
                    (hpresCur _ _
                      (d0.getElem?_pushStep_old stepW0 hW0_valid
                        (dAfter.getElem?_pushStep_old stepY0 hY0_valid (huIdx jFin)))))
              have hsResX_val : sResX.isValid cnf d2.clauses = true := by
                have hL := d1.getElem?_pushStep_new sResY hsResY_val
                dsimp only [sResX, DAGResStep.isValid]
                rw [show d2.clauses[idxMid]? = some sResY.clause from hL,
                  show d2.clauses[uIdx jFin]? = some (A ++ [⟨xVar ik jFin, false⟩]) from huJ_d2]
                simp only [sResY, DAGResStep.clause, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false, cMid, cNext]
                refine ⟨⟨⟨Or.inr (Or.inl trivial), Or.inr trivial⟩, fun lt hlt => ?_⟩,
                  fun lt hlt => ?_⟩
                · rcases hlt with h1 | rfl | rfl
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                · rcases hlt with h1 | rfl
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inl rfl
              let d3 := d2.pushStep sResX hsResX_val
              refine ⟨d3, d2.steps.length, ?_, d2.getElem?_pushStep_new sResX hsResX_val,
                fun idx C hidx => d2.getElem?_pushStep_old sResX hsResX_val
                  (d1.getElem?_pushStep_old sResY hsResY_val
                    (dCur.getElem?_pushStep_old sChain hsChain_val (hpresCur idx C hidx))), ?_⟩
              · simp [d3, d2, d1, DAGDerivation.pushStep]
                omega
              · intro s hs
                simp only [d3, d2, d1, DAGDerivation.pushStep, List.mem_append,
                  List.mem_singleton] at hs
                rcases hs with ((h1 | rfl) | rfl) | rfl
                · exact hdCurW s h1
                · have hw : clauseWidth sChain.clause ≤ 3 := by
                    simp only [sChain, DAGResStep.clause, cChain]
                    exact Nat.le_trans (length_dedupLits_le _) (by simp)
                  exact Nat.le_trans hw (Nat.le_trans (Nat.le_max_left 3 _) (Nat.le_max_right baseW _))
                · have hw : clauseWidth sResY.clause ≤ A.length + 2 := by
                    have h1 := clauseWidth_append_le A
                      [⟨xVar ik jFin, true⟩, ⟨yVar ik ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩]
                    have h2 : clauseWidth
                        [⟨xVar ik jFin, true⟩, ⟨yVar ik ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩] ≤ 2 :=
                      Nat.le_trans (length_dedupLits_le _) (by simp)
                    have hlenA : clauseWidth A ≤ A.length := length_dedupLits_le A
                    simpa [sResY, DAGResStep.clause, cMid] using Nat.le_trans h1 (Nat.add_le_add hlenA h2)
                  have hle : A.length + 2 ≤ k + 1 := by rw [hA_len]; omega
                  exact Nat.le_trans (Nat.le_trans hw hle)
                    (Nat.le_trans (Nat.le_max_right 3 _) (Nat.le_max_right baseW _))
                · have hw : clauseWidth sResX.clause ≤ A.length + 1 := by
                    have h1 := clauseWidth_append_le A [⟨yVar ik ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩]
                    have h2 : clauseWidth [⟨yVar ik ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩] = 1 :=
                      clauseWidth_singleton _
                    have hlenA : clauseWidth A ≤ A.length := length_dedupLits_le A
                    simpa [sResX, DAGResStep.clause, cNext, h2] using
                      Nat.le_trans h1 (Nat.add_le_add_right hlenA 1)
                  have hle : A.length + 1 ≤ k + 1 := by rw [hA_len]; omega
                  exact Nat.le_trans (Nat.le_trans hw hle)
                    (Nat.le_trans (Nat.le_max_right 3 _) (Nat.le_max_right baseW _))
        -- Apply `hwalk` at `m ik`, then resolve against `¬y_{i, m_i}` to get `A`.
        obtain ⟨dWalk, idxY, hlenWalk, hidxY, hpresWalk, hdWalkW⟩ := hwalk (m ik) (Nat.le_refl _)
        let sYm : DAGResStep n := .axiomClause [⟨yVar ik ⟨m ik, Nat.lt_succ_self _⟩, false⟩]
        have hsYm_val : sYm.isValid cnf dWalk.clauses = true := by
          dsimp only [sYm, DAGResStep.isValid]
          exact decide_eq_true (hym ik)
        let dYm := dWalk.pushStep sYm hsYm_val
        let sFinal : DAGResStep n := .resolve (yVar ik ⟨m ik, Nat.lt_succ_self _⟩) idxY
          dWalk.steps.length A
        have hsFinal_val : sFinal.isValid cnf dYm.clauses = true := by
          have hL := dWalk.getElem?_pushStep_old sYm hsYm_val hidxY
          have hR := dWalk.getElem?_pushStep_new sYm hsYm_val
          dsimp only [sFinal, DAGResStep.isValid]
          rw [show dYm.clauses[idxY]? = some (A ++ [⟨yVar ik ⟨m ik, Nat.lt_succ_self _⟩, true⟩]) from hL,
            show dYm.clauses[dWalk.steps.length]? = some sYm.clause from hR]
          simp only [sYm, DAGResStep.clause, Bool.and_eq_true, decide_eq_true_eq,
            List.all_eq_true, Bool.or_eq_true, List.mem_append, List.mem_singleton]
          refine ⟨⟨⟨Or.inr trivial, trivial⟩, fun lt hlt => ?_⟩, fun lt hlt => Or.inl hlt⟩
          rcases hlt with h1 | rfl
          · exact Or.inr h1
          · exact Or.inl rfl
        let dOut := dYm.pushStep sFinal hsFinal_val
        have hprod_eq : ((List.finRange (rem + 1)).map fun t => m ⟨i + t.val, by omega⟩).prod =
            m ik * remP := by
          rw [List.finRange_succ, List.map_cons, List.prod_cons]
          simp only [ik]
          congr 2
          rw [List.map_map]
          refine List.map_congr_left fun t _ => ?_
          dsimp only [Function.comp_def]
          have hfe : (⟨i + t.succ.val, by omega⟩ : Fin k) = ⟨(i + 1) + t.val, by omega⟩ := by
            ext; simp [Fin.val_succ]; omega
          rw [hfe]
        refine ⟨dOut, ?_, ⟨dYm.steps.length, dYm.getElem?_pushStep_new sFinal hsFinal_val⟩, ?_, ?_⟩
        · have hlen_d0w : d0w.steps.length = dAfter.steps.length + 2 := by
            simp [d0w, d0, DAGDerivation.pushStep]
          have hlen_dOut : dOut.steps.length = dWalk.steps.length + 2 := by
            simp [dOut, dYm, DAGDerivation.pushStep]
          have hmul3 : 3 * m ik + 4 ≤ 7 * m ik := by omega
          have hmul7 : 7 * m ik ≤ 7 * (m ik * remP) := by
            calc 7 * m ik = 7 * (m ik * 1) := by ring
              _ ≤ 7 * (m ik * remP) := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left _ hremP_pos)
          rw [hprod_eq]
          calc dOut.steps.length
              = dWalk.steps.length + 2 := hlen_dOut
            _ ≤ d0w.steps.length + 3 * m ik + 2 := by omega
            _ = dAfter.steps.length + (3 * m ik + 4) := by omega
            _ ≤ dIn.steps.length + m ik * ((8 * rem + 1) * remP) + 7 * (m ik * remP) := by omega
            _ = dIn.steps.length + (8 * (rem + 1)) * (m ik * remP) := by ring
            _ ≤ dIn.steps.length + (8 * (rem + 1) + 1) * (m ik * remP) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
        · intro idx C hidx
          exact dYm.getElem?_pushStep_old sFinal hsFinal_val
            (dWalk.getElem?_pushStep_old sYm hsYm_val
              (hpresWalk idx C
                (d0.getElem?_pushStep_old stepW0 hW0_valid
                  (dAfter.getElem?_pushStep_old stepY0 hY0_valid (hpresAfter idx C hidx)))))
        · intro s hs
          simp only [dOut, dYm, DAGDerivation.pushStep, List.mem_append, List.mem_singleton] at hs
          rcases hs with (h1 | rfl) | rfl
          · exact hdWalkW s h1
          · have hw : clauseWidth sYm.clause ≤ 1 := by
              simp [sYm, DAGResStep.clause, clauseWidth_singleton]
            exact Nat.le_trans hw (Nat.le_trans (by omega)
              (Nat.le_trans (Nat.le_max_left 3 _) (Nat.le_max_right baseW _)))
          · have hw : clauseWidth sFinal.clause ≤ A.length := by
              dsimp only [sFinal, DAGResStep.clause]
              exact length_dedupLits_le A
            exact Nat.le_trans hw (Nat.le_trans (by omega)
              (Nat.le_trans (Nat.le_max_right 3 _) (Nat.le_max_right baseW _)))
  have hd₀W : ∀ s ∈ d₀.steps, clauseWidth s.clause ≤ max baseW (max 3 (k + 1)) := fun s hs =>
    Nat.le_trans (hbaseW s hs) (Nat.le_max_left _ _)
  obtain ⟨dOut, hlenOut, ⟨idxOut, hidxOut⟩, _, hdOutW⟩ :=
    hrem k 0 (Nat.zero_le k) rfl (fun r => Fin.elim0 r) d₀ hleaf hd₀W
  have hnil : (List.ofFn fun r : Fin 0 =>
      (⟨xVar ⟨r.val, by omega⟩ (Fin.elim0 r), false⟩ : Lit n)) = [] := rfl
  rw [hnil] at hidxOut
  have htake_val : ∀ (ts : List (DAGResStep n)) (prev : List (Clause n)) (t : Nat),
      dagStepsValid cnf prev ts = true → dagStepsValid cnf prev (ts.take t) = true := by
    intro ts
    induction ts with
    | nil => intro prev t _; simp [dagStepsValid]
    | cons x xs ih =>
        intro prev t hv
        cases t with
        | zero => simp [dagStepsValid]
        | succ t' =>
            simp only [List.take_succ_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
            exact ⟨hv.1, ih (prev ++ [x.clause]) t' hv.2⟩
  have hidx_out : idxOut < dOut.steps.length := by
    have := (List.getElem?_eq_some_iff.mp hidxOut).1
    simpa [DAGDerivation.clauses_length] using this
  let dTrim : DAGDerivation cnf := ⟨dOut.steps.take (idxOut + 1), htake_val dOut.steps [] (idxOut + 1) dOut.valid⟩
  have htrim_len : dTrim.steps.length = idxOut + 1 := by
    simp [dTrim, List.length_take]; omega
  have htrim_ne : dTrim.steps ≠ [] := by
    intro heq
    have hl := congrArg List.length heq
    rw [htrim_len, List.length_nil] at hl
    omega
  have htrim_last : (dTrim.steps.getLast htrim_ne).clause = [] := by
    rw [List.getLast_eq_getElem htrim_ne]
    have htake_eq : dTrim.steps[dTrim.steps.length - 1] = dOut.steps[idxOut] := by
      have hi : dTrim.steps.length - 1 = idxOut := by omega
      simp only [dTrim, hi, List.getElem_take]
    rw [htake_eq]
    have helem := (List.getElem?_eq_some_iff.mp hidxOut).2
    simpa [DAGDerivation.clauses] using helem
  refine ⟨dTrim, ?_, ⟨htrim_ne, htrim_last⟩, ?_⟩
  · have hprod_eq : ((List.finRange k).map fun t => m ⟨0 + t.val, by omega⟩).prod =
        ((List.finRange k).map m).prod := by
      congr 1; apply List.map_congr_left; intro t _; congr 1; exact Fin.ext (Nat.zero_add t.val)
    rw [hprod_eq] at hlenOut
    exact Nat.le_trans (by rw [htrim_len]; omega) hlenOut
  · intro s hs
    exact hdOutW s (List.mem_of_mem_take hs)

/-! ## Section 3: The `k-Clique(G)` Formula (`Definition 3.1`) & `Proposition 3.2` -/

/-- Simple undirected graph on `numV` vertices with symmetric, irreflexive computable adjacency. -/
structure CliqueGraph where
  -- Number of vertices.
  numV : Nat
  -- Symmetric irreflexive edge predicate.
  adj : Fin numV → Fin numV → Bool
  -- Symmetry of adjacency.
  symm : ∀ u v, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u, adj u u = false

/-- A `k`-partite simple graph with explicit block assignment `blockOf` whose parts are
independent sets. -/
structure PartiteGraph (k : Nat) extends CliqueGraph where
  -- Partition of vertices into `k` blocks.
  blockOf : Fin numV → Fin k
  -- Every block is an independent set.
  indep_block : ∀ u v, blockOf u = blockOf v → adj u v = false

/-- Graph `G` contains a clique of size `k`. -/
def HasClique (G : CliqueGraph) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin G.numV, ∀ i j : Fin k, i ≠ j → G.adj (f i) (f j) = true

/-- Number of propositional variables in `k-Clique(G)` (`Definition 3.1`):
for each slot `i ∈ Fin k`, `N` vertex variables `x_{i, u}` and `N + 1` chain variables `z_{i, j}`. -/
def cliqueN (k N : Nat) : Nat := k * (2 * N + 1)

/-- Variable index `(i, t)` in `k-Clique(G)`. -/
def cliqueVar {k N : Nat} (i : Fin k) (t : Fin (2 * N + 1)) : Fin (cliqueN k N) :=
  ⟨i.val * (2 * N + 1) + t.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have ht : t.val < 2 * N + 1 := t.isLt
    unfold cliqueN
    nlinarith⟩

/-- Recover block index `i ∈ Fin k` from variable `v : Fin (cliqueN k N)`. -/
def cliqueVarBlock {k N : Nat} (v : Fin (cliqueN k N)) : Fin k :=
  ⟨v.val / (2 * N + 1), by
    have hlt : v.val < k * (2 * N + 1) := v.isLt
    have hk : 0 < k := by
      by_contra h
      have hz : k = 0 := by omega
      subst hz
      simp at hlt
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩

/-- Recover within-block offset `t ∈ Fin (2 * N + 1)` from variable `v : Fin (cliqueN k N)`. -/
def cliqueVarOffset {k N : Nat} (v : Fin (cliqueN k N)) : Fin (2 * N + 1) :=
  ⟨v.val % (2 * N + 1), Nat.mod_lt _ (by omega)⟩

/-- `cliqueVarBlock` recovers `i` on `cliqueVar i t`. -/
@[simp] theorem cliqueVarBlock_cliqueVar {k N : Nat} (i : Fin k) (t : Fin (2 * N + 1)) :
    cliqueVarBlock (cliqueVar i t) = i := by
  ext
  simp only [cliqueVarBlock, cliqueVar]
  rw [Nat.mul_comm i.val (2 * N + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.isLt]
  simp

/-- `cliqueVarOffset` recovers `t` on `cliqueVar i t`. -/
@[simp] theorem cliqueVarOffset_cliqueVar {k N : Nat} (i : Fin k) (t : Fin (2 * N + 1)) :
    cliqueVarOffset (cliqueVar i t) = t := by
  ext
  simp only [cliqueVarOffset, cliqueVar]
  rw [Nat.mul_comm i.val (2 * N + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]

/-- Variable `x_{i, u}` representing vertex `u` chosen as the `i`-th clique member. -/
def cliqueXVar {k N : Nat} (i : Fin k) (u : Fin N) : Fin (cliqueN k N) :=
  cliqueVar i ⟨u.val, by omega⟩

/-- Chain extension variable `z_{i, j}` (`0 ≤ j ≤ N`) encoding `∨_{t ≥ j} x_{i, t}`. -/
def cliqueZVar {k N : Nat} (i : Fin k) (j : Fin (N + 1)) : Fin (cliqueN k N) :=
  cliqueVar i ⟨N + j.val, by omega⟩

/-- Domain map for `k-Clique(G)`: every variable belongs to its slot index `i ∈ Fin k`. -/
def cliqueDom (k N : Nat) : Fin (cliqueN k N) → Option (Fin k) :=
  fun v => some (cliqueVarBlock v)

/-- `cliqueDom` recovers slot `i` on `cliqueVar i t`. -/
@[simp] theorem cliqueDom_cliqueVar {k N : Nat} (i : Fin k) (t : Fin (2 * N + 1)) :
    cliqueDom k N (cliqueVar i t) = some i := by
  simp [cliqueDom]

/-- `cliqueVar` is injective in both coordinates. -/
theorem cliqueVar_eq_iff {k N : Nat} {i i' : Fin k} {t t' : Fin (2 * N + 1)} :
    cliqueVar i t = cliqueVar i' t' ↔ i = i' ∧ t = t' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg cliqueVarBlock h, by simpa using congrArg cliqueVarOffset h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `cliqueXVar` is injective. -/
theorem cliqueXVar_eq_iff {k N : Nat} {i i' : Fin k} {u u' : Fin N} :
    cliqueXVar i u = cliqueXVar i' u' ↔ i = i' ∧ u = u' := by
  simp only [cliqueXVar, cliqueVar_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Fin.ext (by have := congrArg Fin.val h2; simp only at this; omega)⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- `cliqueZVar` is injective. -/
theorem cliqueZVar_eq_iff {k N : Nat} {i i' : Fin k} {j j' : Fin (N + 1)} :
    cliqueZVar i j = cliqueZVar i' j' ↔ i = i' ∧ j = j' := by
  simp only [cliqueZVar, cliqueVar_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Fin.ext (by have := congrArg Fin.val h2; simp only at this; omega)⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- `cliqueXVar` and `cliqueZVar` are always disjoint. -/
theorem cliqueXVar_ne_cliqueZVar {k N : Nat} (i i' : Fin k) (u : Fin N) (j : Fin (N + 1)) :
    cliqueXVar i u ≠ cliqueZVar i' j := by
  intro h
  rw [cliqueXVar, cliqueZVar, cliqueVar_eq_iff] at h
  have hval := congrArg Fin.val h.2
  simp only at hval
  omega

/-- Clauses `(3.1a)`: non-edge exclusion `¬x_{i, u} ∨ ¬x_{i', v}` for `i ≠ i'` and `{u, v} ∉ E(G)`. -/
def cliqueNonEdgeClauses (k : Nat) (G : CliqueGraph) : CNF (cliqueN k G.numV) :=
  (List.finRange k).flatMap fun i =>
    (List.finRange k).flatMap fun i' =>
      if i = i' then []
      else (List.finRange G.numV).flatMap fun u =>
        (List.finRange G.numV).flatMap fun v =>
          if G.adj u v = false then [[⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i' v, false⟩]]
          else []

/-- Clauses `(3.1b)`: uniqueness `¬x_{i, u} ∨ ¬x_{i, v}` for `i ∈ Fin k`, `u ≠ v`. -/
def cliqueUniqueClauses (k : Nat) (G : CliqueGraph) : CNF (cliqueN k G.numV) :=
  (List.finRange k).flatMap fun i =>
    (List.finRange G.numV).flatMap fun u =>
      (List.finRange G.numV).flatMap fun v =>
        if u = v then [] else [[⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i v, false⟩]]

/-- Clauses `(3.1c)`–`(3.1e)`: 3-CNF chain encoding `⋁_{u} x_{i, u}` for each `i ∈ Fin k`. -/
def cliqueChainClauses (k : Nat) (G : CliqueGraph) : CNF (cliqueN k G.numV) :=
  (List.finRange k).map (fun i => [⟨cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩]) ++
  ((List.finRange k).flatMap fun i =>
    (List.finRange G.numV).map fun j =>
      [⟨cliqueZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
       ⟨cliqueXVar i j, true⟩,
       ⟨cliqueZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]) ++
  (List.finRange k).map (fun i => [⟨cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩])

/-- **Definition 3.1 (`cliqueCNF k G`):** the `3`-CNF formula encoding `k-Clique(G)`. -/
def cliqueCNF (k : Nat) (G : CliqueGraph) : CNF (cliqueN k G.numV) :=
  cliqueNonEdgeClauses k G ++ cliqueUniqueClauses k G ++ cliqueChainClauses k G

/-- Membership in `cliqueNonEdgeClauses k G`. -/
theorem mem_cliqueNonEdgeClauses_iff {k : Nat} {G : CliqueGraph} {C : Clause (cliqueN k G.numV)} :
    C ∈ cliqueNonEdgeClauses k G ↔
      ∃ (i i' : Fin k) (u v : Fin G.numV), i ≠ i' ∧ G.adj u v = false ∧
        C = [⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i' v, false⟩] := by
  unfold cliqueNonEdgeClauses
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, i', h⟩
    split_ifs at h with hii
    · cases h
    · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h
      rcases h with ⟨u, v, huv⟩
      split_ifs at huv with hadj
      · rcases List.mem_singleton.mp huv with rfl
        exact ⟨i, i', u, v, hii, hadj, rfl⟩
      · cases huv
  · rintro ⟨i, i', u, v, hii, hadj, rfl⟩
    refine ⟨i, i', ?_⟩
    simp only [hii, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨u, v, by simp [hadj]⟩

/-- Membership in `cliqueUniqueClauses k G`. -/
theorem mem_cliqueUniqueClauses_iff {k : Nat} {G : CliqueGraph} {C : Clause (cliqueN k G.numV)} :
    C ∈ cliqueUniqueClauses k G ↔
      ∃ (i : Fin k) (u v : Fin G.numV), u ≠ v ∧
        C = [⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i v, false⟩] := by
  unfold cliqueUniqueClauses
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, u, v, h⟩
    split_ifs at h with huv
    · cases h
    · rcases List.mem_singleton.mp h with rfl
      exact ⟨i, u, v, huv, rfl⟩
  · rintro ⟨i, u, v, huv, rfl⟩
    refine ⟨i, u, v, ?_⟩
    simp [huv]

/-- Membership in `cliqueChainClauses k G`. -/
theorem mem_cliqueChainClauses_iff {k : Nat} {G : CliqueGraph} {C : Clause (cliqueN k G.numV)} :
    C ∈ cliqueChainClauses k G ↔
      (∃ i : Fin k, C = [⟨cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩]) ∨
      (∃ (i : Fin k) (j : Fin G.numV),
        C = [⟨cliqueZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
             ⟨cliqueXVar i j, true⟩,
             ⟨cliqueZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩]) ∨
      (∃ i : Fin k, C = [⟨cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩]) := by
  unfold cliqueChainClauses
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · rintro (⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, j, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩

/-- Every clause of `cliqueCNF k G` has length `1`, `2`, or `3` (so `cliqueCNF` is a `3`-CNF). -/
theorem cliqueCNF_width_le_three (k : Nat) (G : CliqueGraph) :
    cnfWidth (cliqueCNF k G) ≤ 3 := by
  apply cnfWidth_le_of_all
  intro C hC
  refine Nat.le_trans (length_dedupLits_le C) ?_
  simp only [cliqueCNF, List.mem_append] at hC
  rcases hC with (h1 | h2) | h3
  · obtain ⟨i, i', u, v, _, _, rfl⟩ := mem_cliqueNonEdgeClauses_iff.mp h1
    simp
  · obtain ⟨i, u, v, _, rfl⟩ := mem_cliqueUniqueClauses_iff.mp h2
    simp
  · rcases mem_cliqueChainClauses_iff.mp h3 with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩ <;> simp

/-- Every clause of `cliqueCNF k G` is non-empty. -/
theorem cliqueCNF_clauses_nonempty (k : Nat) (G : CliqueGraph) :
    ∀ C ∈ cliqueCNF k G, C ≠ [] := by
  intro C hC
  simp only [cliqueCNF, List.mem_append] at hC
  rcases hC with (h1 | h2) | h3
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := mem_cliqueNonEdgeClauses_iff.mp h1; simp
  · obtain ⟨_, _, _, _, rfl⟩ := mem_cliqueUniqueClauses_iff.mp h2; simp
  · rcases mem_cliqueChainClauses_iff.mp h3 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- Every clause of `cliqueCNF k G` has domain-width at most `2` (`Observation 4.3`). -/
theorem cliqueCNF_domainWidth_le_two (k : Nat) (G : CliqueGraph) :
    cnfDomainWidth (cliqueDom k G.numV) (cliqueCNF k G) ≤ 2 := by
  apply cnfDomainWidth_le_of_all
  intro C hC
  simp only [cliqueCNF, List.mem_append] at hC
  rcases hC with (h1 | h2) | h3
  · obtain ⟨i, i', u, v, _, _, rfl⟩ := mem_cliqueNonEdgeClauses_iff.mp h1
    have hsub : clauseDomainSet (cliqueDom k G.numV)
        [⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i' v, false⟩] ⊆ {i, i'} := by
      intro x hx
      rw [mem_clauseDomainSet_iff] at hx
      rcases hx with ⟨l, hl, hd⟩
      rcases List.mem_cons.mp hl with rfl | hl2
      · simp [cliqueXVar] at hd; subst hd; simp
      · rcases List.mem_singleton.mp hl2 with rfl
        simp [cliqueXVar] at hd; subst hd; simp
    exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · obtain ⟨i, u, v, _, rfl⟩ := mem_cliqueUniqueClauses_iff.mp h2
    have hsub : clauseDomainSet (cliqueDom k G.numV)
        [⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i v, false⟩] ⊆ {i} := by
      intro x hx
      rw [mem_clauseDomainSet_iff] at hx
      rcases hx with ⟨l, hl, hd⟩
      rcases List.mem_cons.mp hl with rfl | hl2
      · simp [cliqueXVar] at hd; subst hd; simp
      · rcases List.mem_singleton.mp hl2 with rfl
        simp [cliqueXVar] at hd; subst hd; simp
    exact Nat.le_trans (Finset.card_le_card hsub) (by simp)
  · rcases mem_cliqueChainClauses_iff.mp h3 with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
    · have hsub : clauseDomainSet (cliqueDom k G.numV)
          [⟨cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩] ⊆ {i} := by
        intro x hx; rw [mem_clauseDomainSet_iff] at hx
        rcases hx with ⟨l, hl, hd⟩
        rcases List.mem_singleton.mp hl with rfl
        simp [cliqueZVar] at hd; subst hd; simp
      exact Nat.le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : clauseDomainSet (cliqueDom k G.numV)
          [⟨cliqueZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
           ⟨cliqueXVar i j, true⟩,
           ⟨cliqueZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩] ⊆ {i} := by
        intro x hx; rw [mem_clauseDomainSet_iff] at hx
        rcases hx with ⟨l, hl, hd⟩
        rcases List.mem_cons.mp hl with rfl | h2
        · simp [cliqueZVar] at hd; subst hd; simp
        · rcases List.mem_cons.mp h2 with rfl | h3
          · simp [cliqueXVar] at hd; subst hd; simp
          · rcases List.mem_singleton.mp h3 with rfl
            simp [cliqueZVar] at hd; subst hd; simp
      exact Nat.le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : clauseDomainSet (cliqueDom k G.numV)
          [⟨cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩] ⊆ {i} := by
        intro x hx; rw [mem_clauseDomainSet_iff] at hx
        rcases hx with ⟨l, hl, hd⟩
        rcases List.mem_singleton.mp hl with rfl
        simp [cliqueZVar] at hd; subst hd; simp
      exact Nat.le_trans (Finset.card_le_card hsub) (by simp)

/-- Exact satisfiability equivalence: `cliqueCNF k G` is satisfiable iff `G` has a `k`-clique. -/
theorem cliqueCNF_satisfiable_iff (k : Nat) (G : CliqueGraph) :
    (∃ a : Assignment (cliqueN k G.numV), (cliqueCNF k G).eval a = true) ↔ HasClique G k := by
  constructor
  · rintro ⟨a, ha⟩
    rw [CNF.eval_eq_true_iff] at ha
    have hchain_witness : ∀ i : Fin k, ∃ u : Fin G.numV, a (cliqueXVar i u) = true := by
      intro i
      have h0 : a (cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩) = true := by
        have hmem : [⟨cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩] ∈ cliqueCNF k G := by
          simp only [cliqueCNF, List.mem_append]
          exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inl ⟨i, rfl⟩))
        have hev := (Clause.eval_eq_true_iff _ a).mp (ha _ hmem)
        rcases hev with ⟨l, hl, hlev⟩
        rcases List.mem_singleton.mp hl with rfl
        simpa [Lit.eval] using hlev
      have hN : a (cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩) = false := by
        have hmem : [⟨cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩] ∈ cliqueCNF k G := by
          simp only [cliqueCNF, List.mem_append]
          exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩)))
        have hev := (Clause.eval_eq_true_iff _ a).mp (ha _ hmem)
        rcases hev with ⟨l, hl, hlev⟩
        rcases List.mem_singleton.mp hl with rfl
        simpa [Lit.eval] using hlev
      have hwalk : ∀ (j : Nat) (hj : j ≤ G.numV),
          (∃ u : Fin G.numV, u.val < j ∧ a (cliqueXVar i u) = true) ∨
          a (cliqueZVar i ⟨j, by omega⟩) = true := by
        intro j hj
        induction j with
        | zero => exact Or.inr h0
        | succ j ih =>
            rcases ih (by omega) with ⟨u, hu, hua⟩ | hzj
            · exact Or.inl ⟨u, by omega, hua⟩
            · let jf : Fin G.numV := ⟨j, hj⟩
              have hmem : [⟨cliqueZVar i ⟨j, Nat.lt_succ_of_lt hj⟩, false⟩,
                  ⟨cliqueXVar i jf, true⟩,
                  ⟨cliqueZVar i ⟨j + 1, Nat.succ_lt_succ hj⟩, true⟩] ∈ cliqueCNF k G := by
                simp only [cliqueCNF, List.mem_append]
                exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inr (Or.inl ⟨i, jf, rfl⟩)))
              have hev := (Clause.eval_eq_true_iff _ a).mp (ha _ hmem)
              rcases hev with ⟨l, hl, hlev⟩
              rcases List.mem_cons.mp hl with rfl | h2
              · simp [Lit.eval, hzj] at hlev
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact Or.inl ⟨jf, by simp [jf], by simpa [Lit.eval] using hlev⟩
                · rcases List.mem_singleton.mp h3 with rfl
                  exact Or.inr (by simpa [Lit.eval] using hlev)
      rcases hwalk G.numV (Nat.le_refl _) with ⟨u, _, hua⟩ | hbad
      · exact ⟨u, hua⟩
      · rw [hN] at hbad; cases hbad
    choose f hf using hchain_witness
    refine ⟨f, fun i j hij => ?_⟩
    by_contra hadj
    have hadjf : G.adj (f i) (f j) = false := Bool.eq_false_iff.mpr hadj
    have hmem : [⟨cliqueXVar i (f i), false⟩, ⟨cliqueXVar j (f j), false⟩] ∈ cliqueCNF k G := by
      simp only [cliqueCNF, List.mem_append]
      exact Or.inl (Or.inl (mem_cliqueNonEdgeClauses_iff.mpr ⟨i, j, f i, f j, hij, hadjf, rfl⟩))
    have hev := (Clause.eval_eq_true_iff _ a).mp (ha _ hmem)
    rcases hev with ⟨l, hl, hlev⟩
    rcases List.mem_cons.mp hl with rfl | hl2
    · simp [Lit.eval, hf i] at hlev
    · rcases List.mem_singleton.mp hl2 with rfl
      simp [Lit.eval, hf j] at hlev
  · rintro ⟨f, hf⟩
    let a : Assignment (cliqueN k G.numV) := fun v =>
      let b := cliqueVarBlock v
      let off := cliqueVarOffset v
      if off.val < G.numV then decide (off.val = (f b).val)
      else decide (off.val - G.numV ≤ (f b).val)
    have haX : ∀ i u, a (cliqueXVar i u) = decide (u = f i) := by
      intro i u
      dsimp only [a, cliqueXVar]
      rw [cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar]
      simp only [u.isLt, ↓reduceIte, Fin.ext_iff]
    have haZ : ∀ i (j : Fin (G.numV + 1)), a (cliqueZVar i j) = decide (j.val ≤ (f i).val) := by
      intro i j
      dsimp only [a, cliqueZVar]
      rw [cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar]
      have hnot : ¬ (G.numV + j.val < G.numV) := by omega
      simp only [hnot, ↓reduceIte]
      have hsub : G.numV + j.val - G.numV = j.val := by omega
      rw [hsub]
    refine ⟨a, (CNF.eval_eq_true_iff _ a).mpr fun C hC => ?_⟩
    simp only [cliqueCNF, List.mem_append] at hC
    rcases hC with (h1 | h2) | h3
    · obtain ⟨i, i', u, v, hii, hadj, rfl⟩ := mem_cliqueNonEdgeClauses_iff.mp h1
      by_cases hu : u = f i
      · subst hu
        have hv : v ≠ f i' := fun h => by
          subst h
          rw [hf i i' hii] at hadj
          cases hadj
        exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          by simp [Lit.eval, haX, hv]⟩
      · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by simp [Lit.eval, haX, hu]⟩
    · obtain ⟨i, u, v, huv, rfl⟩ := mem_cliqueUniqueClauses_iff.mp h2
      by_cases hu : u = f i
      · subst hu
        exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
          by simp [Lit.eval, haX, Ne.symm huv]⟩
      · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by simp [Lit.eval, haX, hu]⟩
    · rcases mem_cliqueChainClauses_iff.mp h3 with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, rfl⟩
      · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by simp [Lit.eval, haZ]⟩
      · by_cases hj : j.val < (f i).val
        · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self), by simp [Lit.eval, haZ, hj]⟩
        · by_cases hjeq : j.val = (f i).val
          · have hfeq : j = f i := Fin.ext hjeq
            exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
              by simp [Lit.eval, haX, hfeq]⟩
          · have hgt : ¬ j.val ≤ (f i).val := by omega
            exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self,
              by simp [Lit.eval, haZ, hgt]⟩
      · have hnot : ¬ G.numV ≤ (f i).val := Nat.not_le_of_gt (f i).isLt
        exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self,
          by simp [Lit.eval, haZ, hnot]⟩

/-- **`[TR15-E1]` Satisfiability Counterexample at `k = 1` (`one_clique_satisfiable`):**
for any graph `G` with `1 ≤ G.numV`, `cliqueCNF 1 G` is satisfiable regardless of any graph
edges (`1-Clique` cannot detect unsatisfiability of an underlying CSP). -/
theorem one_clique_satisfiable (G : CliqueGraph) (hV : 1 ≤ G.numV) :
    ∃ a : Assignment (cliqueN 1 G.numV), (cliqueCNF 1 G).eval a = true := by
  rw [cliqueCNF_satisfiable_iff]
  refine ⟨fun _ => ⟨0, hV⟩, fun i j hij => ?_⟩
  exfalso
  exact hij (Subsingleton.elim i j)

/-- Unsatisfiability of `cliqueCNF k G` whenever `G` has no `k`-clique. -/
theorem cliqueCNF_unsat_of_not_hasClique (k : Nat) (G : CliqueGraph) (h : ¬HasClique G k) :
    (cliqueCNF k G).Unsatisfiable := by
  intro a
  cases ha : (cliqueCNF k G).eval a with
  | false => rfl
  | true => exact absurd ((cliqueCNF_satisfiable_iff k G).mp ⟨a, ha⟩) h

/-- **Proposition 3.2 (`cliqueCNF_dagRes_refutation`):**
if `2 ≤ k` and `G` has no `k`-clique, then `cliqueCNF k G` has an explicit `DAGResProof` of
width at most `k + 1` and size at most `(16 * k * max G.numV 1) ^ k + 3`. -/
theorem cliqueCNF_dagRes_refutation {k : Nat} (hk : 2 ≤ k) (G : CliqueGraph)
    (hno : ¬HasClique G k) :
    ∃ π : DAGResProof (cliqueCNF k G),
      π.width ≤ k + 1 ∧ π.size ≤ (16 * k * max G.numV 1) ^ k + 3 := by
  classical
  by_cases hV0 : G.numV = 0
  · let i0 : Fin k := ⟨0, by omega⟩
    let vZ := @cliqueZVar k G.numV i0 ⟨0, Nat.zero_lt_succ _⟩
    let c0 : Clause (cliqueN k G.numV) := [⟨vZ, true⟩]
    let c1 : Clause (cliqueN k G.numV) := [⟨vZ, false⟩]
    have hc0 : c0 ∈ cliqueCNF k G := by
      simp only [cliqueCNF, List.mem_append]
      exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inl ⟨i0, rfl⟩))
    have hc1 : c1 ∈ cliqueCNF k G := by
      simp only [cliqueCNF, List.mem_append]
      refine Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inr (Or.inr ⟨i0, ?_⟩)))
      simp [c1, vZ, hV0]
    let steps : List (DAGResStep (cliqueN k G.numV)) :=
      [.axiomClause c0, .axiomClause c1, .resolve vZ 0 1 []]
    have hval : dagStepsValid (cliqueCNF k G) [] steps = true := by
      dsimp only [steps]
      rw [dagStepsValid, DAGResStep.isValid, decide_eq_true hc0, Bool.true_and]
      rw [dagStepsValid, DAGResStep.isValid, decide_eq_true hc1, Bool.true_and]
      rw [dagStepsValid, DAGResStep.isValid]
      simp [DAGResStep.clause, c0, c1, dagStepsValid]
    let π : DAGResProof (cliqueCNF k G) := ⟨steps, hval, by simp [steps], rfl⟩
    refine ⟨π, ?_, ?_⟩
    · apply dagStepsWidth_le_of_all
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs1
      · simp [DAGResStep.clause, c0, clauseWidth_singleton]
      · rcases List.mem_cons.mp hs1 with rfl | hs2
        · simp [DAGResStep.clause, c1, clauseWidth_singleton]
        · rcases List.mem_singleton.mp hs2 with rfl
          dsimp only [DAGResStep.clause]; exact Nat.zero_le _
    · simp [π, DAGResProof.size, steps]
  · have hVpos : 1 ≤ G.numV := Nat.pos_of_ne_zero hV0
    -- Build `d₀` containing all `(3.1a)` non-edge axioms in `O(k^2 * N^2)` steps.
    let nonEdgeCands : List (Clause (cliqueN k G.numV)) := cliqueNonEdgeClauses k G
    have hnonEdge_sub : ∀ C ∈ nonEdgeCands, C ∈ cliqueCNF k G := fun C hC => by
      simp only [cliqueCNF, List.mem_append]
      exact Or.inl (Or.inl hC)
    let d₀ : DAGDerivation (cliqueCNF k G) :=
      ⟨nonEdgeCands.map DAGResStep.axiomClause, by
        have hgo : ∀ (cs : List (Clause (cliqueN k G.numV))) (prev : List (Clause (cliqueN k G.numV))),
            (∀ c ∈ cs, c ∈ cliqueCNF k G) →
            dagStepsValid (cliqueCNF k G) prev (cs.map DAGResStep.axiomClause) = true := by
          intro cs
          induction cs with
          | nil => intro _ _; rfl
          | cons c rest ih =>
              intro prev hcs
              simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, DAGResStep.isValid,
                decide_eq_true_eq]
              exact ⟨hcs c List.mem_cons_self,
                ih (prev ++ [c]) (fun x hx => hcs x (List.mem_cons_of_mem _ hx))⟩
        exact hgo nonEdgeCands [] hnonEdge_sub⟩
    have hd₀W : ∀ s ∈ d₀.steps, clauseWidth s.clause ≤ 2 := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨C, hC, rfl⟩
      obtain ⟨_, _, _, _, _, _, rfl⟩ := mem_cliqueNonEdgeClauses_iff.mp hC
      simp only [DAGResStep.clause]
      exact Nat.le_trans (length_dedupLits_le _) (by simp)
    have hd₀_len : d₀.steps.length ≤ k * k * G.numV * G.numV := by
      have h1 : ∀ {α β : Type} (ls : List α) (g : α → List β) (B : Nat),
          (∀ x ∈ ls, (g x).length ≤ B) → (ls.flatMap g).length ≤ ls.length * B := by
        intro α β ls g B hB
        induction ls with
        | nil => simp
        | cons x rest ih =>
            rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            have h1x := hB x List.mem_cons_self
            have h2x := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
            omega
      have hl1 : nonEdgeCands.length ≤ k * (k * (G.numV * G.numV)) := by
        unfold nonEdgeCands cliqueNonEdgeClauses
        refine Nat.le_trans (h1 _ _ (k * (G.numV * G.numV)) fun i _ => ?_) (by simp [List.length_finRange])
        refine Nat.le_trans (h1 _ _ (G.numV * G.numV) fun i' _ => ?_) (by simp [List.length_finRange])
        split_ifs
        · simp
        · refine Nat.le_trans (h1 _ _ G.numV fun u _ => ?_) (by simp [List.length_finRange])
          refine Nat.le_trans (h1 _ _ 1 fun v _ => ?_) (by simp [List.length_finRange])
          split_ifs <;> simp
      simp only [d₀, List.length_map]
      nlinarith
    have hclauses_eq : d₀.clauses = nonEdgeCands := by
      simp [d₀, DAGDerivation.clauses, List.map_map, Function.comp_def, DAGResStep.clause]
    have hleaf_ex : ∀ f : Fin k → Fin G.numV,
        ∃ idx : Nat, ∃ C : Clause (cliqueN k G.numV),
          d₀.clauses[idx]? = some C ∧
          ∀ l ∈ C, ∃ i : Fin k, l = ⟨cliqueXVar i (f i), false⟩ := by
      intro f
      have hbad : ∃ i j : Fin k, i ≠ j ∧ G.adj (f i) (f j) = false := by
        by_contra hall
        push Not at hall
        exact hno ⟨f, fun i j hij => Bool.eq_true_of_not_eq_false (hall i j hij)⟩
      rcases hbad with ⟨i, j, hij, hadj⟩
      let C : Clause (cliqueN k G.numV) := [⟨cliqueXVar i (f i), false⟩, ⟨cliqueXVar j (f j), false⟩]
      have hCmem : C ∈ nonEdgeCands :=
        mem_cliqueNonEdgeClauses_iff.mpr ⟨i, j, f i, f j, hij, hadj, rfl⟩
      rw [← hclauses_eq] at hCmem
      obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hCmem
      refine ⟨idx, C, ?_, fun l hl => ?_⟩
      · rw [List.getElem?_eq_getElem hlt, hget]
      · rcases List.mem_cons.mp hl with rfl | h2
        · exact ⟨i, rfl⟩
        · rcases List.mem_singleton.mp h2 with rfl
          exact ⟨j, rfl⟩
    let leafIdx : (Fin k → Fin G.numV) → Nat := fun f => Classical.choose (hleaf_ex f)
    have hleaf : ∀ f, ∃ C, d₀.clauses[leafIdx f]? = some C ∧
        ∀ l ∈ C, ∃ i : Fin k, l = ⟨cliqueXVar i (f i), false⟩ :=
      fun f => Classical.choose_spec (hleaf_ex f)
    have hy0 : ∀ i, [⟨cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩] ∈ cliqueCNF k G := fun i => by
      simp only [cliqueCNF, List.mem_append]
      exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inl ⟨i, rfl⟩))
    have hychain : ∀ i (j : Fin G.numV),
        [⟨cliqueZVar i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩,
         ⟨cliqueXVar i j, true⟩,
         ⟨cliqueZVar i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, true⟩] ∈ cliqueCNF k G := fun i j => by
      simp only [cliqueCNF, List.mem_append]
      exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inr (Or.inl ⟨i, j, rfl⟩)))
    have hym : ∀ i, [⟨cliqueZVar i ⟨G.numV, Nat.lt_succ_self _⟩, false⟩] ∈ cliqueCNF k G :=
      fun i => by
        simp only [cliqueCNF, List.mem_append]
        exact Or.inr (mem_cliqueChainClauses_iff.mpr (Or.inr (Or.inr ⟨i, rfl⟩)))
    obtain ⟨dOut, hdOut_len, ⟨hne, hlast⟩, hdOutW⟩ :=
      chainLemma27DAG (baseW := 2) k (fun _ => G.numV) (fun _ => hVpos)
        cliqueZVar cliqueXVar hy0 hychain hym d₀ leafIdx hleaf hd₀W
    let π : DAGResProof (cliqueCNF k G) := ⟨dOut.steps, dOut.valid, hne, hlast⟩
    refine ⟨π, ?_, ?_⟩
    · apply dagStepsWidth_le_of_all
      intro s hs
      have h1 := hdOutW s hs
      have hmax : max 2 (max 3 (k + 1)) = k + 1 := by omega
      omega
    · have hprod : ((List.finRange k).map fun _ : Fin k => G.numV).prod = G.numV ^ k := by
        simp [List.map_const', List.prod_replicate]
      rw [hprod] at hdOut_len
      have hmax : max G.numV 1 = G.numV := Nat.max_eq_left hVpos
      rw [hmax]
      have hkk : k * k * G.numV * G.numV ≤ k * k * G.numV ^ k := by
        have hgp : G.numV * G.numV ≤ G.numV ^ k := by
          rw [← Nat.pow_two]
          exact Nat.pow_le_pow_right hVpos hk
        calc k * k * G.numV * G.numV = (k * k) * (G.numV * G.numV) := by ring
          _ ≤ (k * k) * G.numV ^ k := Nat.mul_le_mul_left _ hgp
      have hcoef : k * k + (8 * k + 1) ≤ (16 * k) ^ k := by
        have h1 : k * k + (8 * k + 1) ≤ 6 * k * k := by nlinarith
        have h2 : 6 * k * k ≤ (16 * k) ^ 2 := by nlinarith
        have h3 : (16 * k) ^ 2 ≤ (16 * k) ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
      have htot : dOut.steps.length ≤ (k * k + (8 * k + 1)) * G.numV ^ k := by
        calc dOut.steps.length
            ≤ d₀.steps.length + (8 * k + 1) * G.numV ^ k := hdOut_len
          _ ≤ k * k * G.numV * G.numV + (8 * k + 1) * G.numV ^ k := Nat.add_le_add_right hd₀_len _
          _ ≤ k * k * G.numV ^ k + (8 * k + 1) * G.numV ^ k := Nat.add_le_add_right hkk _
          _ = (k * k + (8 * k + 1)) * G.numV ^ k := by ring
      have hpow : (16 * k) ^ k * G.numV ^ k = (16 * k * G.numV) ^ k :=
        (Nat.mul_pow (16 * k) G.numV k).symm
      dsimp only [DAGResProof.size]
      exact Nat.le_trans htot (Nat.le_trans (Nat.mul_le_mul_right _ hcoef)
        (by rw [hpow]; exact Nat.le_add_right _ 3))

/-! ## Section 4: `k-Block(G)` Encoding (`Definition 3.3`) & `Proposition 3.4` Transfer -/

/-- Domain map for `k-Block(G)` (`Definition 3.3`): maps vertex `v` to `some (G.blockOf v)`. -/
def blockDom {k : Nat} (G : PartiteGraph k) : Fin G.numV → Option (Fin k) :=
  fun v => some (G.blockOf v)

/-- Equality polynomial `(3.3a)` for block `i`: `(∑_{v ∈ V_i} x_v) - 1`. -/
def blockEqPoly {k : Nat} (G : PartiteGraph k) (i : Fin k) : QMLPoly G.numV :=
  ((List.finRange G.numV).filter (fun v => G.blockOf v == i)).foldr
    (fun v acc => (QMLPoly.var v).add acc) (QMLPoly.const G.numV (-1))

/-- Evaluation of `blockEqPoly G i` on `{0, 1}` assignment `a`. -/
theorem blockEqPoly_evalQ {k : Nat} (G : PartiteGraph k) (i : Fin k) (a : Assignment G.numV) :
    (blockEqPoly G i).evalQ a =
      (((List.finRange G.numV).filter (fun v => G.blockOf v == i)).map
        (fun v => if a v then (1 : ℚ) else 0)).sum - 1 := by
  unfold blockEqPoly
  have hvar : ∀ v : Fin G.numV, (QMLPoly.var v).evalQ a = if a v then (1 : ℚ) else 0 := by
    intro v
    simp [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil, monoEvalQ, Monomial.eval, Monomial.var]
  suffices h : ∀ xs : List (Fin G.numV),
      (xs.foldr (fun v acc => (QMLPoly.var v).add acc) (QMLPoly.const G.numV (-1))).evalQ a =
        (xs.map (fun v => if a v then (1 : ℚ) else 0)).sum - 1 from
    h _
  intro xs
  induction xs with
  | nil => simp
  | cons v rest ih =>
      simp only [List.foldr_cons, QMLPoly.evalQ_add, hvar v, ih, List.map_cons, List.sum_cons]
      ring

/-- Combined polynomial for a `BlockSoSProof G`. -/
def blockCombPoly {k : Nat} (G : PartiteGraph k)
    (eqBlockTerms : List (Fin k × QMLPoly G.numV))
    (eqSameBlockTerms : List (Fin G.numV × Fin G.numV × QMLPoly G.numV))
    (sqTerms : List (SoSSquareTerm G.numV))
    (axTerms : List (SoSAxiomTerm G.numV)) : QMLPoly G.numV :=
  (eqBlockTerms.foldr (fun ig acc => (ig.2.mul (blockEqPoly G ig.1)).add acc) (QMLPoly.zero G.numV)).add
    ((eqSameBlockTerms.foldr
        (fun uvg acc => (uvg.2.2.mul ((QMLPoly.var uvg.1).mul (QMLPoly.var uvg.2.1))).add acc)
        (QMLPoly.zero G.numV)).add
      (sosCombPoly sqTerms axTerms))

/-- Static Sum-of-Squares refutation of `k-Block(G)` (`Definition 3.3`):
combines equality constraints `(3.3a)` (`∑_{v ∈ V_i} x_v = 1`), same-block exclusion
`x_u x_v = 0` (`u ≠ v ∈ V_i`), nonnegative squares, and cross-block non-edge axioms `(3.3b)`. -/
structure BlockSoSProof {k : Nat} (G : PartiteGraph k) where
  -- Block-sum equality terms `g * (∑_{v ∈ V_i} x_v - 1)`.
  eqBlockTerms : List (Fin k × QMLPoly G.numV)
  -- Same-block exclusion equality terms `g * (x_u * x_v)` for `u ≠ v` in the same block.
  eqSameBlockTerms : List (Fin G.numV × Fin G.numV × QMLPoly G.numV)
  -- Validity check for same-block pairs `u ≠ v ∧ G.blockOf u = G.blockOf v`.
  same_valid : eqSameBlockTerms.all
    (fun t => decide (t.1 ≠ t.2.1 ∧ G.blockOf t.1 = G.blockOf t.2.1)) = true
  -- Nonnegative-weighted square terms `c * q^2`.
  sqTerms : List (SoSSquareTerm G.numV)
  -- Nonnegative-weighted cross-block non-edge terms `d * r^2 * (1 - x_u - x_v)`.
  axTerms : List (SoSAxiomTerm G.numV)
  -- Validity check ensuring every `axTerm` encodes `[¬x_u, ¬x_v]` for a cross-block non-edge.
  ax_valid : axTerms.all (fun t =>
    match t.clause with
    | [⟨u, false⟩, ⟨v, false⟩] => decide (G.blockOf u ≠ G.blockOf v ∧ G.adj u v = false)
    | _ => false) = true
  -- Refutation identity `blockCombPoly ≡ -1`.
  refutes : (blockCombPoly G eqBlockTerms eqSameBlockTerms sqTerms axTerms).equivBool
    (QMLPoly.const G.numV (-1)) = true

/-- Domain-degree of a `BlockSoSProof G`. -/
def BlockSoSProof.domainDeg {k : Nat} {G : PartiteGraph k} (π : BlockSoSProof G) : Nat :=
  max
    (max
      (π.eqBlockTerms.foldl (fun d t => max d (polyDomainDeg (blockDom G) t.2 + 1)) 0)
      (π.eqSameBlockTerms.foldl
        (fun d t => max d (polyDomainDeg (blockDom G) (t.2.2.mul ((QMLPoly.var t.1).mul (QMLPoly.var t.2.1))))) 0))
    (max
      (π.sqTerms.foldl (fun d t => max d (2 * polyDomainDeg (blockDom G) t.poly)) 0)
      (π.axTerms.foldl (fun d t => max d (2 * polyDomainDeg (blockDom G) t.mult + 2)) 0))

/-- Characterization of `BlockSoSProof.domainDeg π ≤ B`. -/
theorem BlockSoSProof.domainDeg_le_iff {k : Nat} {G : PartiteGraph k}
    (π : BlockSoSProof G) (B : Nat) :
    π.domainDeg ≤ B ↔
      (∀ t ∈ π.eqBlockTerms, polyDomainDeg (blockDom G) t.2 + 1 ≤ B) ∧
      (∀ t ∈ π.eqSameBlockTerms,
        polyDomainDeg (blockDom G) (t.2.2.mul ((QMLPoly.var t.1).mul (QMLPoly.var t.2.1))) ≤ B) ∧
      (∀ t ∈ π.sqTerms, 2 * polyDomainDeg (blockDom G) t.poly ≤ B) ∧
      (∀ t ∈ π.axTerms, 2 * polyDomainDeg (blockDom G) t.mult + 2 ≤ B) := by
  unfold BlockSoSProof.domainDeg
  rw [Nat.max_le, Nat.max_le, Nat.max_le]
  have h1 : π.eqBlockTerms.foldl (fun d t => max d (polyDomainDeg (blockDom G) t.2 + 1)) 0 ≤ B ↔
      ∀ t ∈ π.eqBlockTerms, polyDomainDeg (blockDom G) t.2 + 1 ≤ B :=
    ⟨fun h t ht => Nat.le_trans ((foldl_max_ge_dom π.eqBlockTerms
        (fun t => polyDomainDeg (blockDom G) t.2 + 1) 0).2 t ht) h,
     fun h => foldl_max_le_dom _ _ 0 B (Nat.zero_le B) h⟩
  have h2 : π.eqSameBlockTerms.foldl
      (fun d t => max d (polyDomainDeg (blockDom G) (t.2.2.mul ((QMLPoly.var t.1).mul (QMLPoly.var t.2.1)))))
      0 ≤ B ↔
      ∀ t ∈ π.eqSameBlockTerms,
        polyDomainDeg (blockDom G) (t.2.2.mul ((QMLPoly.var t.1).mul (QMLPoly.var t.2.1))) ≤ B :=
    ⟨fun h t ht => Nat.le_trans ((foldl_max_ge_dom π.eqSameBlockTerms
        (fun t => polyDomainDeg (blockDom G) (t.2.2.mul ((QMLPoly.var t.1).mul (QMLPoly.var t.2.1)))) 0).2 t ht) h,
     fun h => foldl_max_le_dom _ _ 0 B (Nat.zero_le B) h⟩
  have h3 : π.sqTerms.foldl (fun d t => max d (2 * polyDomainDeg (blockDom G) t.poly)) 0 ≤ B ↔
      ∀ t ∈ π.sqTerms, 2 * polyDomainDeg (blockDom G) t.poly ≤ B :=
    ⟨fun h t ht => Nat.le_trans ((foldl_max_ge_dom π.sqTerms
        (fun t => 2 * polyDomainDeg (blockDom G) t.poly) 0).2 t ht) h,
     fun h => foldl_max_le_dom _ _ 0 B (Nat.zero_le B) h⟩
  have h4 : π.axTerms.foldl (fun d t => max d (2 * polyDomainDeg (blockDom G) t.mult + 2)) 0 ≤ B ↔
      ∀ t ∈ π.axTerms, 2 * polyDomainDeg (blockDom G) t.mult + 2 ≤ B :=
    ⟨fun h t ht => Nat.le_trans ((foldl_max_ge_dom π.axTerms
        (fun t => 2 * polyDomainDeg (blockDom G) t.mult + 2) 0).2 t ht) h,
     fun h => foldl_max_le_dom _ _ 0 B (Nat.zero_le B) h⟩
  rw [h1, h2, h3, h4, and_assoc]

/-- One-hot assignment predicate on `G.numV`: at most one vertex is chosen in each block `V_i`. -/
def IsOneHot {k : Nat} (G : PartiteGraph k) (a : Assignment G.numV) : Prop :=
  ∀ u v : Fin G.numV, u ≠ v → G.blockOf u = G.blockOf v → a u = true → a v = false

private theorem nodup_sublist_eq_local {n : Nat} {xs ys : List (Fin n)}
    (hxnd : xs.Nodup) (hsub : ∀ v ∈ xs, v ∈ ys) (hlen : ys.length ≤ xs.length) :
    ∀ v : Fin n, v ∈ xs ↔ v ∈ ys := by
  classical
  have hcard : ∀ (u v : List (Fin n)), u.Nodup → (∀ x ∈ u, x ∈ v) → u.length ≤ v.length := by
    intro u
    induction u with
    | nil => intro _ _ _; simp
    | cons a rest ih =>
        intro v hund hsubv
        obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hund
        have hav : a ∈ v := hsubv a List.mem_cons_self
        have her : (v.erase a).length + 1 = v.length := by
          have := List.length_erase_of_mem hav
          have hpos : 0 < v.length := List.length_pos_of_mem hav
          omega
        have hsub' : ∀ x ∈ rest, x ∈ v.erase a := fun x hx =>
          (List.mem_erase_of_ne (fun hxa => ha (by rw [← hxa]; exact hx))).mpr
            (hsubv x (List.mem_cons_of_mem _ hx))
        have ih' := ih (v.erase a) hrest hsub'
        simp only [List.length_cons]
        omega
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨v, hv⟩
  have hvmem : v ∈ ys ∧ v ∉ xs := by
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (hsub v h1) h2
    · exact ⟨h2, h1⟩
  have hsub' : ∀ x ∈ xs, x ∈ ys.erase v := fun x hx =>
    (List.mem_erase_of_ne (fun hxv => hvmem.2 (by rw [← hxv]; exact hx))).mpr (hsub x hx)
  have hle' := hcard xs (ys.erase v) hxnd hsub'
  have her : (ys.erase v).length + 1 = ys.length := by
    have := List.length_erase_of_mem hvmem.1
    have hpos : 0 < ys.length := List.length_pos_of_mem hvmem.1
    omega
  omega

private theorem list_findSome_exists {α β : Type} (xs : List α) (f : α → Option β) :
    (∃ a ∈ xs, (f a).isSome = true) → ∃ a ∈ xs, ∃ b, xs.findSome? f = some b ∧ f a = some b := by
  intro ⟨a, ha, hfa⟩
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      dsimp only [List.findSome?]
      cases hx : f x with
      | some b => exact ⟨x, List.mem_cons_self, b, rfl, hx⟩
      | none =>
          rcases List.mem_cons.mp ha with rfl | hrest
          · rw [hx] at hfa; cases hfa
          · obtain ⟨a', ha', b, hfind, hfa'⟩ := ih hrest
            exact ⟨a', List.mem_cons_of_mem _ ha', b, hfind, hfa'⟩

/-- Every polynomial `R : QMLPoly G.numV` that vanishes on all one-hot assignments decomposes
as a sum of `g * (x_u * x_v)` terms (`u ≠ v` in the same block) of domain-degree at most
`polyDomainDeg (blockDom G) R`. -/
theorem oneHot_ideal_decomp {k : Nat} (G : PartiteGraph k) (R : QMLPoly G.numV)
    (hvanish : ∀ a : Assignment G.numV, IsOneHot G a → R.evalQ a = 0) :
    ∃ ts : List (Fin G.numV × Fin G.numV × QMLPoly G.numV),
      ts.all (fun t => decide (t.1 ≠ t.2.1 ∧ G.blockOf t.1 = G.blockOf t.2.1)) = true ∧
      (∀ t ∈ ts,
        polyDomainDeg (blockDom G) (t.2.2.mul ((QMLPoly.var t.1).mul (QMLPoly.var t.2.1))) ≤
          polyDomainDeg (blockDom G) R) ∧
      (ts.foldr (fun uvg acc => (uvg.2.2.mul ((QMLPoly.var uvg.1).mul (QMLPoly.var uvg.2.1))).add acc)
        (QMLPoly.zero G.numV)).Equiv R := by
  classical
  have hcoeff_zero : ∀ d : Nat, ∀ m : Monomial G.numV, m.deg = d →
      (∀ u ∈ m.vars, ∀ v ∈ m.vars, G.blockOf u = G.blockOf v → u = v) → R.coeff m = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro m hdeg hone
        let a_m : Assignment G.numV := fun v => decide (v ∈ m.vars)
        have ha_oh : IsOneHot G a_m := by
          intro u v huv hblk hau
          by_contra hnv
          have hvt : a_m v = true := Bool.eq_true_of_not_eq_false hnv
          have hum : u ∈ m.vars := of_decide_eq_true (by simpa [a_m] using hau)
          have hvm : v ∈ m.vars := of_decide_eq_true (by simpa [a_m] using hvt)
          exact huv (hone u hum v hvm hblk)
        have hev := hvanish a_m ha_oh
        let S := uniqueMonos (R.terms.map Prod.fst)
        have hSnd : S.Nodup := nodup_uniqueMonos _
        have hSsub : ∀ mc ∈ R.terms, mc.1 ∈ S := fun mc hm =>
          (mem_uniqueMonos _ _).mpr (List.mem_map_of_mem hm)
        rw [QMLPoly.evalQ, QMLPoly.ratSum_terms_eq_on_support R S hSnd hSsub
          (fun x => monoEvalQ x a_m)] at hev
        by_cases hmS : m ∈ S
        · have hother : ∀ x ∈ S, x ≠ m → R.coeff x * monoEvalQ x a_m = 0 := by
            intro x hx hne
            by_cases hlt : x.deg < d
            · by_cases hsub : ∀ v ∈ x.vars, v ∈ m.vars
              · have hxone : ∀ u ∈ x.vars, ∀ v ∈ x.vars, G.blockOf u = G.blockOf v → u = v :=
                  fun u hu v hv => hone u (hsub u hu) v (hsub v hv)
                rw [ih x.deg hlt x rfl hxone, zero_mul]
              · push Not at hsub
                rcases hsub with ⟨v, hvx, hvm⟩
                have hfalse : x.eval a_m = false := by
                  by_contra hnt
                  have ht := Bool.eq_true_of_not_eq_false hnt
                  have hm' := List.all_eq_true.mp ht v hvx
                  simp [a_m] at hm'
                  exact hvm hm'
                simp [monoEvalQ, hfalse]
            · have hfalse : x.eval a_m = false := by
                by_contra hnt
                have ht := Bool.eq_true_of_not_eq_false hnt
                have hmem : ∀ v ∈ x.vars, v ∈ m.vars := fun v hv => by
                  simpa [a_m] using List.all_eq_true.mp ht v hv
                have hlen : m.vars.length ≤ x.vars.length := by
                  have hd' : d ≤ x.deg := Nat.le_of_not_lt hlt
                  change m.deg ≤ x.deg; omega
                exact hne (Monomial.ext_mem (nodup_sublist_eq_local
                  (nodup_of_isMonoSorted x.sorted) hmem hlen))
              simp [monoEvalQ, hfalse]
          have hsin := ratSum_single_nodup hSnd hmS
            (f := fun x => R.coeff x * monoEvalQ x a_m) hother
          rw [hsin] at hev
          have hm1 : monoEvalQ m a_m = 1 := by
            have hmt : m.eval a_m = true := List.all_eq_true.mpr (fun v hv => by simp [a_m, hv])
            simp [monoEvalQ, hmt]
          rw [hm1, mul_one] at hev
          exact hev
        · exact R.coeff_eq_zero_of_not_mem m fun mc hmem heq =>
            hmS (heq ▸ hSsub mc hmem)
  -- Every monomial `m` in `R.distinctMonos` has a same-block distinct pair `(u, v)`.
  let factorMono (m : Monomial G.numV) : Option (Fin G.numV × Fin G.numV × Monomial G.numV) :=
    (m.vars.findSome? fun u =>
      m.vars.findSome? fun v =>
        if u ≠ v && G.blockOf u == G.blockOf v then
          some (u, v, Monomial.ofList ((m.vars.erase u).erase v))
        else none)
  have hfactor : ∀ m ∈ R.distinctMonos,
      ∃ u v m', factorMono m = some (u, v, m') ∧
        u ≠ v ∧ G.blockOf u = G.blockOf v ∧
        m = m'.mul ((Monomial.var u).mul (Monomial.var v)) ∧
        monoDomainDeg (blockDom G) m' ≤ monoDomainDeg (blockDom G) m := by
    intro m hm
    have hnz : R.coeff m ≠ 0 := (R.mem_distinctMonos_iff m).mp hm
    have hnot : ¬ ∀ u ∈ m.vars, ∀ v ∈ m.vars, G.blockOf u = G.blockOf v → u = v := fun h =>
      hnz (hcoeff_zero m.deg m rfl h)
    have hex_pair : ∃ u ∈ m.vars, ∃ v ∈ m.vars, u ≠ v ∧ G.blockOf u = G.blockOf v := by
      by_contra hno; push Not at hno
      exact hnot fun u hu v hv hb => by by_contra hne; exact hno u hu v hv hne hb
    have hex_witness : ∃ u ∈ m.vars, (m.vars.findSome? fun v =>
        if u ≠ v && G.blockOf u == G.blockOf v then
          some (u, v, Monomial.ofList ((m.vars.erase u).erase v))
        else none).isSome = true := by
      rcases hex_pair with ⟨u₀, hu₀, v₀, hv₀, huv₀, hblk₀⟩
      have hinner_is : (m.vars.findSome? fun v =>
          if u₀ ≠ v && G.blockOf u₀ == G.blockOf v then
            some (u₀, v, Monomial.ofList ((m.vars.erase u₀).erase v))
          else none).isSome = true := by
        obtain ⟨v', _, b, hfind, _⟩ := list_findSome_exists m.vars
          (fun v => if u₀ ≠ v && G.blockOf u₀ == G.blockOf v then
            some (u₀, v, Monomial.ofList ((m.vars.erase u₀).erase v)) else none)
          ⟨v₀, hv₀, by simp [huv₀, hblk₀]⟩
        rw [hfind]; rfl
      exact ⟨u₀, hu₀, hinner_is⟩
    obtain ⟨u_hit, hu_mem, res, hfm, hinner_hit⟩ := list_findSome_exists m.vars
      (fun u => m.vars.findSome? fun v =>
        if u ≠ v && G.blockOf u == G.blockOf v then
          some (u, v, Monomial.ofList ((m.vars.erase u).erase v))
        else none)
      (by rcases hex_witness with ⟨u₀, hu₀, hi⟩; exact ⟨u₀, hu₀, hi⟩)
    have hinner_is : ∃ v ∈ m.vars, (if u_hit ≠ v && G.blockOf u_hit == G.blockOf v then
        some (u_hit, v, Monomial.ofList ((m.vars.erase u_hit).erase v)) else none).isSome = true := by
      by_contra hnone
      push Not at hnone
      have hnil_gen : ∀ vs : List (Fin G.numV),
          (∀ v ∈ vs, (if u_hit ≠ v && G.blockOf u_hit == G.blockOf v then
            some (u_hit, v, Monomial.ofList ((m.vars.erase u_hit).erase v)) else none).isSome ≠
            true) →
          (vs.findSome? fun v =>
            if u_hit ≠ v && G.blockOf u_hit == G.blockOf v then
              some (u_hit, v, Monomial.ofList ((m.vars.erase u_hit).erase v)) else none) = none := by
        intro vs hvs
        induction vs with
        | nil => rfl
        | cons z zs ih =>
            dsimp only [List.findSome?]
            have hz := hvs z List.mem_cons_self
            split_ifs at hz ⊢ with hc
            · simp at hz
            · exact ih fun y hy => hvs y (List.mem_cons_of_mem _ hy)
      have hnil := hnil_gen m.vars hnone
      rw [hnil] at hinner_hit
      cases hinner_hit
    obtain ⟨v_hit, hv_mem, res2, hinner_find, hcond⟩ := list_findSome_exists m.vars
      (fun v => if u_hit ≠ v && G.blockOf u_hit == G.blockOf v then
        some (u_hit, v, Monomial.ofList ((m.vars.erase u_hit).erase v)) else none)
      hinner_is
    rw [hinner_find] at hinner_hit
    have hres_eq : res = res2 := Option.some.inj hinner_hit.symm
    subst hres_eq
    split_ifs at hcond with hc
    · have hres_val : res = (u_hit, v_hit, Monomial.ofList ((m.vars.erase u_hit).erase v_hit)) :=
        (Option.some.inj hcond).symm
      rw [hres_val] at hfm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hm_eq : m = (Monomial.ofList ((m.vars.erase u_hit).erase v_hit)).mul
          ((Monomial.var u_hit).mul (Monomial.var v_hit)) := by
        apply Monomial.ext_mem
        intro w
        rw [Monomial.mem_mul, Monomial.mem_mul, Monomial.mem_ofList]
        simp only [Monomial.var, List.mem_singleton]
        by_cases hwu : w = u_hit
        · subst hwu; simp [hu_mem]
        · by_cases hwv : w = v_hit
          · subst hwv; simp [hv_mem]
          · have h1 : w ∈ (m.vars.erase u_hit).erase v_hit ↔ w ∈ m.vars := by
              rw [List.mem_erase_of_ne hwv, List.mem_erase_of_ne hwu]
            simp [h1, hwu, hwv]
      have hdom_le : monoDomainDeg (blockDom G) (Monomial.ofList ((m.vars.erase u_hit).erase v_hit)) ≤
          monoDomainDeg (blockDom G) m := by
        apply Finset.card_le_card
        intro i hi
        rw [mem_monoDomainSet_iff] at hi ⊢
        rcases hi with ⟨w, hw, hdw⟩
        rw [Monomial.mem_ofList] at hw
        exact ⟨w, List.mem_of_mem_erase (List.mem_of_mem_erase hw), hdw⟩
      exact ⟨u_hit, v_hit, Monomial.ofList ((m.vars.erase u_hit).erase v_hit),
        hfm, hc.1, hc.2, hm_eq, hdom_le⟩
  let ts : List (Fin G.numV × Fin G.numV × QMLPoly G.numV) :=
    R.distinctMonos.filterMap fun m =>
      match factorMono m with
      | some (u, v, m') => some (u, v, QMLPoly.ofMono m' (R.coeff m))
      | none => none
  refine ⟨ts, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro t ht
    obtain ⟨m, hm, hfm⟩ := List.mem_filterMap.mp ht
    obtain ⟨u, v, m', hfac, huv, hblk, _, _⟩ := hfactor m hm
    rw [hfac] at hfm
    simp only [Option.some.injEq] at hfm
    subst hfm
    simp [huv, hblk]
  · intro t ht
    obtain ⟨m, hm, hfm⟩ := List.mem_filterMap.mp ht
    obtain ⟨u, v, m', hfac, _, _, hm_eq, _⟩ := hfactor m hm
    rw [hfac] at hfm
    simp only [Option.some.injEq] at hfm
    subst hfm
    have h2 := monoDomainDeg_le_polyDomainDeg_of_coeff_ne_zero (blockDom G)
      ((R.mem_distinctMonos_iff m).mp hm)
    have hdeg_le : polyDomainDeg (blockDom G)
        ((QMLPoly.ofMono m' (R.coeff m)).mul ((QMLPoly.var u).mul (QMLPoly.var v))) ≤
        monoDomainDeg (blockDom G) m := by
      rw [polyDomainDeg_le_iff]
      intro mc hmc hnz
      rcases List.mem_flatMap.mp hmc with ⟨mc₁, h₁, hmem₂⟩
      rcases List.mem_map.mp hmem₂ with ⟨mc₂, h₂, rfl⟩
      unfold QMLPoly.ofMono at h₁
      split at h₁
      · simp at h₁
      · simp only [List.mem_singleton] at h₁
        subst h₁
        rcases List.mem_flatMap.mp h₂ with ⟨mc_u, hu, hmem_v⟩
        rcases List.mem_map.mp hmem_v with ⟨mc_v, hv, rfl⟩
        simp only [QMLPoly.var, List.mem_singleton] at hu hv
        subst hu; subst hv
        rw [← hm_eq]
    exact Nat.le_trans hdeg_le h2
  · apply qmlPoly_equiv_of_evalQ_eq
    intro a
    rw [← QMLPoly.evalQ_eq_of_equiv R.compress_equiv a]
    unfold QMLPoly.compress
    have hfold : ∀ ms : List (Monomial G.numV),
        (∀ m ∈ ms, m ∈ R.distinctMonos) →
        ((ms.filterMap fun m =>
          match factorMono m with
          | some (u, v, m') => some (u, v, QMLPoly.ofMono m' (R.coeff m))
          | none => none).foldr
          (fun uvg acc => (uvg.2.2.mul ((QMLPoly.var uvg.1).mul (QMLPoly.var uvg.2.1))).add acc)
          (QMLPoly.zero G.numV)).evalQ a =
        (⟨ms.map (fun m => (m, R.coeff m))⟩ : QMLPoly G.numV).evalQ a := by
      intro ms hms
      induction ms with
      | nil => simp [QMLPoly.evalQ, QMLPoly.zero, ratSum_nil]
      | cons m rest ih =>
          obtain ⟨u, v, m', hfac, _, _, hm_eq, _⟩ := hfactor m (hms m List.mem_cons_self)
          simp only [List.filterMap_cons, hfac, List.foldr_cons, QMLPoly.evalQ_add,
            QMLPoly.evalQ_mul, List.map_cons]
          have ih' := ih fun x hx => hms x (List.mem_cons_of_mem _ hx)
          rw [ih']
          have hhead : (QMLPoly.ofMono m' (R.coeff m)).evalQ a *
              ((QMLPoly.var u).evalQ a * (QMLPoly.var v).evalQ a) =
              R.coeff m * monoEvalQ m a := by
            have hvar : ∀ w : Fin G.numV, (QMLPoly.var w).evalQ a = monoEvalQ (Monomial.var w) a :=
              fun w => by simp [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil]
            have hmono : (QMLPoly.ofMono m' (R.coeff m)).evalQ a = R.coeff m * monoEvalQ m' a := by
              rw [QMLPoly.evalQ_eq_evalLinearQ, evalLinearQ_ofMono]
            rw [hmono, hvar u, hvar v, mul_assoc, ← monoEvalQ_mul, ← monoEvalQ_mul, ← hm_eq]
          rw [hhead]
          simp [QMLPoly.evalQ, ratSum_cons]
    exact hfold R.distinctMonos (fun _ h => h)

/-- **Proposition 3.4 (`clique_sos_to_block_sos`):**
for any `k`-partite graph `G : PartiteGraph k` and any `SoSProof (cliqueCNF k G.toCliqueGraph)`
of domain-degree `d`, `k-Block(G)` admits a `BlockSoSProof G` of domain-degree at most `d + 1`. -/
theorem clique_sos_to_block_sos {k : Nat} (G : PartiteGraph k)
    (π : SoSProof (cliqueCNF k G.toCliqueGraph)) :
    ∃ π' : BlockSoSProof G, π'.domainDeg ≤ sosProofDomainDeg (cliqueDom k G.numV) π + 1 := by
  classical
  let σ : Fin (cliqueN k G.numV) → QMLPoly G.numV := fun v =>
    let i := cliqueVarBlock v
    let off := cliqueVarOffset v
    if h : off.val < G.numV then
      let u : Fin G.numV := ⟨off.val, h⟩
      if G.blockOf u == i then QMLPoly.var u else QMLPoly.zero G.numV
    else
      let j := off.val - G.numV
      ((List.finRange G.numV).filter (fun w => j ≤ w.val && G.blockOf w == i)).foldr
        (fun w acc => (QMLPoly.var w).add acc) (QMLPoly.zero G.numV)
  have hσ_dom : ∀ v : Fin (cliqueN k G.numV), ∀ mc ∈ (σ v).terms, mc.2 ≠ 0 →
      ∀ j ∈ monoDomainSet (blockDom G) mc.1,
        ∃ i : Fin k, cliqueDom k G.numV v = some i ∧ i = j := by
    intro v mc hm _ j hj
    dsimp only [σ] at hm
    split_ifs at hm with hlt hblk
    · simp only [QMLPoly.var, List.mem_singleton] at hm
      subst hm
      rw [mem_monoDomainSet_iff] at hj
      rcases hj with ⟨w, hw, hdw⟩
      simp only [Monomial.var, List.mem_singleton] at hw
      subst hw
      simp only [blockDom, Option.some.injEq] at hdw
      subst hdw
      simp only [beq_iff_eq] at hblk
      refine ⟨cliqueVarBlock v, rfl, hblk.symm⟩
    · simp [QMLPoly.zero] at hm
    · have hmem_fold : ∀ (xs : List (Fin G.numV)) (mc₀ : Monomial G.numV × ℚ),
          (∀ w ∈ xs, G.blockOf w = cliqueVarBlock v) →
          mc₀ ∈ (xs.foldr (fun w acc => (QMLPoly.var w).add acc) (QMLPoly.zero G.numV)).terms →
          ∀ j ∈ monoDomainSet (blockDom G) mc₀.1, j = cliqueVarBlock v := by
        intro xs mc₀ hxs hm₀ j hj₀
        induction xs with
        | nil => simp [QMLPoly.zero] at hm₀
        | cons w rest ih =>
            simp only [List.foldr_cons, QMLPoly.add, List.mem_append] at hm₀
            rcases hm₀ with hw | hr
            · simp only [QMLPoly.var, List.mem_singleton] at hw
              subst hw
              rw [mem_monoDomainSet_iff] at hj₀
              rcases hj₀ with ⟨z, hz, hdz⟩
              simp only [Monomial.var, List.mem_singleton] at hz
              subst hz
              simp only [blockDom, Option.some.injEq] at hdz
              rw [← hdz]
              exact hxs _ List.mem_cons_self
            · exact ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hr
      have hxs : ∀ w ∈ (List.finRange G.numV).filter
          (fun w => (cliqueVarOffset v).val - G.numV ≤ w.val &&
            G.blockOf w == cliqueVarBlock v),
          G.blockOf w = cliqueVarBlock v := fun w hw => by
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hw
        exact hw.2.2
      exact ⟨cliqueVarBlock v, rfl, (hmem_fold _ mc hxs hm j hj).symm⟩
  have hσ_x : ∀ (i : Fin k) (u : Fin G.numV),
      σ (cliqueXVar i u) = if G.blockOf u == i then QMLPoly.var u else QMLPoly.zero G.numV := by
    intro i u
    dsimp only [σ, cliqueXVar]
    rw [cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar]
    simp [u.isLt]
  have hσ_z : ∀ (i : Fin k) (j : Fin (G.numV + 1)),
      σ (cliqueZVar i j) =
        ((List.finRange G.numV).filter (fun w => j.val ≤ w.val && G.blockOf w == i)).foldr
          (fun w acc => (QMLPoly.var w).add acc) (QMLPoly.zero G.numV) := by
    intro i j
    dsimp only [σ, cliqueZVar]
    rw [cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar]
    have hnot : ¬ (G.numV + j.val < G.numV) := by omega
    have hsub : G.numV + j.val - G.numV = j.val := by omega
    simp [hnot, hsub]
  have hvar_ev : ∀ (w : Fin G.numV) (a : Assignment G.numV),
      (QMLPoly.var w).evalQ a = if a w then 1 else 0 := fun w a => by
    simp [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil, monoEvalQ, Monomial.eval, Monomial.var]
  have hfold_ev : ∀ (xs : List (Fin G.numV)) (a : Assignment G.numV),
      (xs.foldr (fun w acc => (QMLPoly.var w).add acc) (QMLPoly.zero G.numV)).evalQ a =
        (xs.map (fun w => if a w then (1 : ℚ) else 0)).sum := by
    intro xs a
    induction xs with
    | nil => simp [QMLPoly.evalQ_zero]
    | cons w rest ih => simp [QMLPoly.evalQ_add, hvar_ev, ih]
  have hσ_oneHot : ∀ a : Assignment G.numV, IsOneHot G a →
      ∀ v : Fin (cliqueN k G.numV), (σ v).evalQ a = 0 ∨ (σ v).evalQ a = 1 := by
    intro a ha v
    dsimp only [σ]
    split_ifs with hlt hblk
    · rw [hvar_ev]; split_ifs <;> simp
    · simp [QMLPoly.evalQ_zero]
    · rw [hfold_ev]
      have hsum_01 : ∀ xs : List (Fin G.numV), xs.Nodup →
          (∀ w₁ ∈ xs, ∀ w₂ ∈ xs, w₁ ≠ w₂ → a w₁ = true → a w₂ = false) →
          (xs.map (fun w => if a w then (1 : ℚ) else 0)).sum = 0 ∨
          (xs.map (fun w => if a w then (1 : ℚ) else 0)).sum = 1 := by
        intro xs hnd hoh
        induction xs with
        | nil => exact Or.inl rfl
        | cons w rest ih =>
            obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, List.sum_cons]
            cases haw : a w
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              exact ih hrest_nd fun w₁ h1 w₂ h2 => hoh w₁ (List.mem_cons_of_mem _ h1) w₂
                (List.mem_cons_of_mem _ h2)
            · have hz : (rest.map (fun w' => if a w' then (1 : ℚ) else 0)).sum = 0 := by
                have h0 : ∀ w' ∈ rest, a w' = false := fun w' hw' =>
                  hoh w List.mem_cons_self w' (List.mem_cons_of_mem _ hw')
                    (fun e => hw_nin (e ▸ hw')) haw
                clear ih hoh hrest_nd hw_nin hnd
                induction rest with
                | nil => rfl
                | cons y ys ihy =>
                    simp [h0 y List.mem_cons_self, ihy (fun z hz => h0 z (List.mem_cons_of_mem _ hz))]
              rw [hz, add_zero]
              simp
      apply hsum_01 _ ((List.nodup_finRange G.numV).filter _)
      intro w₁ hw₁ w₂ hw₂ hne haw₁
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hw₁ hw₂
      exact ha w₁ w₂ hne (hw₁.2.2.trans hw₂.2.2.symm) haw₁
  let sqBase : List (SoSSquareTerm G.numV) :=
    π.sqTerms.map (fun t => ⟨t.coeff, t.coeff_nonneg, substPoly σ t.poly⟩)
  -- Helper transforming each `t ∈ π.axTerms` into `eqBlockTerms`, `sqTerms`, `axTerms`.
  let transAx (t : SoSAxiomTerm (cliqueN k G.numV)) :
      List (Fin k × QMLPoly G.numV) × List (SoSSquareTerm G.numV) × List (SoSAxiomTerm G.numV) :=
    let r' := substPoly σ t.mult
    match t.clause with
    | [⟨v₁, false⟩, ⟨v₂, false⟩] =>
        let i₁ := cliqueVarBlock v₁; let o₁ := cliqueVarOffset v₁
        let i₂ := cliqueVarBlock v₂; let o₂ := cliqueVarOffset v₂
        if h1 : o₁.val < G.numV then
          if h2 : o₂.val < G.numV then
            let u₁ : Fin G.numV := ⟨o₁.val, h1⟩
            let u₂ : Fin G.numV := ⟨o₂.val, h2⟩
            if i₁ = i₂ then
              -- `(3.1b)` same slot `i₁ = i₂`:
              if G.blockOf u₁ == i₁ then
                if G.blockOf u₂ == i₁ then
                  let restSq := ((List.finRange G.numV).filter
                    (fun w => G.blockOf w == i₁ && w != u₁ && w != u₂)).map
                    (fun w => ⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.var w)⟩)
                  ([(i₁, (r'.mul r').scale (-t.coeff))], restSq, [])
                else ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u₁, false⟩)⟩], [])
              else if G.blockOf u₂ == i₁ then
                ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u₂, false⟩)⟩], [])
              else ([], [⟨t.coeff, t.coeff_nonneg, r'⟩], [])
            else
              -- `(3.1a)` distinct slots `i₁ ≠ i₂`:
              if G.blockOf u₁ == i₁ then
                if G.blockOf u₂ == i₂ then
                  ([], [], [⟨t.coeff, t.coeff_nonneg, r', [⟨u₁, false⟩, ⟨u₂, false⟩]⟩])
                else ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u₁, false⟩)⟩], [])
              else if G.blockOf u₂ == i₂ then
                ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u₂, false⟩)⟩], [])
              else ([], [⟨t.coeff, t.coeff_nonneg, r'⟩], [])
          else ([], [], [])
        else ([], [], [])
    | [⟨v₁, true⟩] =>
        ([(cliqueVarBlock v₁, (r'.mul r').scale t.coeff)], [], [])
    | _ => ([], [], [])
  let axTrans := π.axTerms.map transAx
  let eqBlockTerms : List (Fin k × QMLPoly G.numV) := axTrans.flatMap Prod.fst
  let sqTerms : List (SoSSquareTerm G.numV) := sqBase ++ axTrans.flatMap (fun p => p.2.1)
  let axTerms : List (SoSAxiomTerm G.numV) := axTrans.flatMap (fun p => p.2.2)
  let D := sosProofDomainDeg (cliqueDom k G.numV) π
  have hsqBase_deg : ∀ s ∈ sqBase, 2 * polyDomainDeg (blockDom G) s.poly ≤ D + 1 := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
    have h1 := polyDomainDeg_substPoly_le (cliqueDom k G.numV) (blockDom G) id σ hσ_dom t.poly
    have h2 := sosProofDomainDeg_sq_le (cliqueDom k G.numV) π ht
    exact Nat.le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_trans h2 (Nat.le_succ D))
  have haxTrans_valid : ∀ t ∈ π.axTerms,
      (∀ ig ∈ (transAx t).1, polyDomainDeg (blockDom G) ig.2 + 1 ≤ D + 1) ∧
      (∀ s ∈ (transAx t).2.1, 2 * polyDomainDeg (blockDom G) s.poly ≤ D + 1) ∧
      (∀ a ∈ (transAx t).2.2, 2 * polyDomainDeg (blockDom G) a.mult + 2 ≤ D + 1 ∧
        match a.clause with
        | [⟨u, false⟩, ⟨v, false⟩] => G.blockOf u ≠ G.blockOf v ∧ G.adj u v = false
        | _ => False) := by
    intro t ht
    have hmem : t.clause ∈ cliqueCNF k G.toCliqueGraph :=
      of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
    have hax_deg := sosProofDomainDeg_ax_le (cliqueDom k G.numV) π ht
    have hr_deg : polyDomainDeg (blockDom G) (substPoly σ t.mult) ≤
        polyDomainDeg (cliqueDom k G.numV) t.mult :=
      polyDomainDeg_substPoly_le (cliqueDom k G.numV) (blockDom G) id σ hσ_dom t.mult
    simp only [cliqueCNF, List.mem_append] at hmem
    rcases hmem with (h31a | h31b) | h31c
    · obtain ⟨i, i', u, v, hii, hadj, hcl⟩ := mem_cliqueNonEdgeClauses_iff.mp h31a
      have hcw : clauseDomainWidth (cliqueDom k G.numV) t.clause = 2 := by
        rw [hcl]; unfold clauseDomainWidth
        have heq : clauseDomainSet (cliqueDom k G.numV)
            [⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i' v, false⟩] = {i, i'} := by
          ext x; rw [mem_clauseDomainSet_iff]
          simp [cliqueXVar, Finset.mem_insert, Finset.mem_singleton, eq_comm]
        rw [heq, Finset.card_pair hii]
      have htrans_eq : transAx t =
          let r' := substPoly σ t.mult
          if G.blockOf u == i then
            if G.blockOf v == i' then
              ([], [], [⟨t.coeff, t.coeff_nonneg, r', [⟨u, false⟩, ⟨v, false⟩]⟩])
            else ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u, false⟩)⟩], [])
          else if G.blockOf v == i' then
            ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨v, false⟩)⟩], [])
          else ([], [⟨t.coeff, t.coeff_nonneg, r'⟩], []) := by
        dsimp only [transAx]
        rw [hcl]
        simp only [cliqueXVar, cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar,
          u.isLt, v.isLt, ↓reduceDIte, hii, ↓reduceIte, Fin.eta]
      rw [htrans_eq]
      split_ifs with hbu hbv
      · refine ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun a ha => ?_⟩
        simp only [List.mem_singleton] at ha; subst ha
        simp only [beq_iff_eq] at hbu hbv
        refine ⟨by dsimp only [D] at *; omega, ?_⟩
        dsimp only
        rw [hbu, hbv]
        exact ⟨hii, hadj⟩
      · refine ⟨(fun _ h => nomatch h), fun s hs => ?_, (fun _ h => nomatch h)⟩
        simp only [List.mem_singleton] at hs; subst hs
        have hmul := polyDomainDeg_mul_le (blockDom G) (substPoly σ t.mult) (QMLPoly.ofLit ⟨u, false⟩)
        have hlit := polyDomainDeg_ofLit_le (blockDom G) ⟨u, false⟩
        dsimp only [D] at *; omega
      · refine ⟨(fun _ h => nomatch h), fun s hs => ?_, (fun _ h => nomatch h)⟩
        simp only [List.mem_singleton] at hs; subst hs
        have hmul := polyDomainDeg_mul_le (blockDom G) (substPoly σ t.mult) (QMLPoly.ofLit ⟨v, false⟩)
        have hlit := polyDomainDeg_ofLit_le (blockDom G) ⟨v, false⟩
        dsimp only [D] at *; omega
      · refine ⟨(fun _ h => nomatch h), fun s hs => ?_, (fun _ h => nomatch h)⟩
        simp only [List.mem_singleton] at hs; subst hs
        dsimp only [D] at *; omega
    · obtain ⟨i, u, v, huv, hcl⟩ := mem_cliqueUniqueClauses_iff.mp h31b
      have hcw : clauseDomainWidth (cliqueDom k G.numV) t.clause = 1 := by
        rw [hcl]; unfold clauseDomainWidth
        have heq : clauseDomainSet (cliqueDom k G.numV)
            [⟨cliqueXVar i u, false⟩, ⟨cliqueXVar i v, false⟩] = {i} := by
          ext x; rw [mem_clauseDomainSet_iff]
          simp [cliqueXVar, Finset.mem_singleton, eq_comm]
        rw [heq, Finset.card_singleton]
      have htrans_eq : transAx t =
          let r' := substPoly σ t.mult
          if G.blockOf u == i then
            if G.blockOf v == i then
              let restSq := ((List.finRange G.numV).filter
                (fun w => G.blockOf w == i && w != u && w != v)).map
                (fun w => ⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.var w)⟩)
              ([(i, (r'.mul r').scale (-t.coeff))], restSq, [])
            else ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u, false⟩)⟩], [])
          else if G.blockOf v == i then
            ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨v, false⟩)⟩], [])
          else ([], [⟨t.coeff, t.coeff_nonneg, r'⟩], []) := by
        dsimp only [transAx]
        rw [hcl]
        simp only [cliqueXVar, cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar,
          u.isLt, v.isLt, ↓reduceDIte, ↓reduceIte, Fin.eta]
      rw [htrans_eq]
      split_ifs with hbu hbv
      · refine ⟨fun ig hig => ?_, fun s hs => ?_, (fun _ h => nomatch h)⟩
        · simp only [List.mem_singleton] at hig; subst hig
          have h1 := polyDomainDeg_scale_le (blockDom G) (-t.coeff)
            ((substPoly σ t.mult).mul (substPoly σ t.mult))
          have h2 := polyDomainDeg_mul_le (blockDom G) (substPoly σ t.mult) (substPoly σ t.mult)
          dsimp only [D] at *; omega
        · rcases List.mem_map.mp hs with ⟨w, _, rfl⟩
          have h1 := polyDomainDeg_mul_le (blockDom G) (substPoly σ t.mult) (QMLPoly.var w)
          have h2 := polyDomainDeg_var_le (blockDom G) w
          dsimp only [D] at *; omega
      · refine ⟨(fun _ h => nomatch h), fun s hs => ?_, (fun _ h => nomatch h)⟩
        simp only [List.mem_singleton] at hs; subst hs
        have h1 := polyDomainDeg_mul_le (blockDom G) (substPoly σ t.mult) (QMLPoly.ofLit ⟨u, false⟩)
        have h2 := polyDomainDeg_ofLit_le (blockDom G) ⟨u, false⟩
        dsimp only [D] at *; omega
      · refine ⟨(fun _ h => nomatch h), fun s hs => ?_, (fun _ h => nomatch h)⟩
        simp only [List.mem_singleton] at hs; subst hs
        have h1 := polyDomainDeg_mul_le (blockDom G) (substPoly σ t.mult) (QMLPoly.ofLit ⟨v, false⟩)
        have h2 := polyDomainDeg_ofLit_le (blockDom G) ⟨v, false⟩
        dsimp only [D] at *; omega
      · refine ⟨(fun _ h => nomatch h), fun s hs => ?_, (fun _ h => nomatch h)⟩
        simp only [List.mem_singleton] at hs; subst hs
        dsimp only [D] at *; omega
    · rcases mem_cliqueChainClauses_iff.mp h31c with ⟨i, hcl⟩ | ⟨i, j, hcl⟩ | ⟨i, hcl⟩
      · have hcw : clauseDomainWidth (cliqueDom k G.numV) t.clause = 1 := by
          rw [hcl]; unfold clauseDomainWidth
          have heq : clauseDomainSet (cliqueDom k G.numV)
              [⟨cliqueZVar i ⟨0, Nat.zero_lt_succ _⟩, true⟩] = {i} := by
            ext x; rw [mem_clauseDomainSet_iff]
            simp [cliqueZVar, Finset.mem_singleton, eq_comm]
          rw [heq, Finset.card_singleton]
        have htrans_eq : transAx t =
            ([(i, ((substPoly σ t.mult).mul (substPoly σ t.mult)).scale t.coeff)], [], []) := by
          dsimp only [transAx]; rw [hcl]; simp [cliqueZVar]
        rw [htrans_eq]
        refine ⟨fun ig hig => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        simp only [List.mem_singleton] at hig; subst hig
        have h1 := polyDomainDeg_scale_le (blockDom G) t.coeff
          ((substPoly σ t.mult).mul (substPoly σ t.mult))
        have h2 := polyDomainDeg_mul_le (blockDom G) (substPoly σ t.mult) (substPoly σ t.mult)
        dsimp only [D] at *; omega
      · have htrans_eq : transAx t = ([], [], []) := by
          dsimp only [transAx]; rw [hcl]
        rw [htrans_eq]
        exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      · have htrans_eq : transAx t = ([], [], []) := by
          dsimp only [transAx]; rw [hcl]
        rw [htrans_eq]
        exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  -- Prove evaluation agreement between `substPoly σ (sosCombPoly ...)` and `blockCombPoly ... [] ...`
  -- on every one-hot assignment `a`.
  have hax_eval : ∀ t ∈ π.axTerms, ∀ a : Assignment G.numV, IsOneHot G a →
      (substPoly σ (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff)).evalQ a =
        (blockCombPoly G (transAx t).1 [] (transAx t).2.1 (transAx t).2.2).evalQ a := by
    intro t ht a ha
    have hmem : t.clause ∈ cliqueCNF k G.toCliqueGraph :=
      of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
    have hoh := hσ_oneHot a ha
    rw [substPoly_scale_evalQ, substPoly_mul_evalQ σ _ _ a hoh, substPoly_mul_evalQ σ _ _ a hoh]
    let r' := substPoly σ t.mult
    have hl_ev : ∀ l : Lit (cliqueN k G.numV),
        (substPoly σ (QMLPoly.ofLit l)).evalQ a =
          if l.sign then (σ l.var).evalQ a else 1 - (σ l.var).evalQ a := by
      rintro ⟨lv, lsign⟩
      cases lsign
      · have heqv : (QMLPoly.ofLit ⟨lv, false⟩).Equiv ((QMLPoly.one _).sub (QMLPoly.var lv)) := by
          apply qmlPoly_equiv_of_evalQ_eq
          intro b
          simp only [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, Lit.eval,
            QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
            QMLPoly.evalQ_one]
          have hvb : (QMLPoly.var lv).evalQ b = if b lv then 1 else 0 := by
            simp [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil, monoEvalQ, Monomial.eval,
              Monomial.var]
          rw [hvb]; by_cases hbl : b lv = true <;> simp [hbl]
        rw [substPoly_evalQ_of_equiv σ heqv, QMLPoly.sub, QMLPoly.neg, substPoly_add_evalQ,
          substPoly_scale_evalQ]
        have hone : (substPoly σ (QMLPoly.one (cliqueN k G.numV))).evalQ a = 1 :=
          substPoly_const_evalQ σ 1 a
        have hvar : (substPoly σ (QMLPoly.var lv)).evalQ a = (σ lv).evalQ a := by
          simp [substPoly_evalQ, QMLPoly.var, ratSum_cons, ratSum_nil, substMono, Monomial.var]
        rw [hone, hvar]; simp; ring
      · have heqv : (QMLPoly.ofLit ⟨lv, true⟩).Equiv (QMLPoly.var lv) := by
          apply qmlPoly_equiv_of_evalQ_eq
          intro b
          simp only [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, Lit.eval]
          have hvb : (QMLPoly.var lv).evalQ b = if b lv then 1 else 0 := by
            simp [QMLPoly.var, QMLPoly.evalQ, ratSum_cons, ratSum_nil, monoEvalQ, Monomial.eval,
              Monomial.var]
          rw [hvb]; by_cases hbl : b lv = true <;> simp [hbl]
        rw [substPoly_evalQ_of_equiv σ heqv]
        have hvar : (substPoly σ (QMLPoly.var lv)).evalQ a = (σ lv).evalQ a := by
          simp [substPoly_evalQ, QMLPoly.var, ratSum_cons, ratSum_nil, substMono, Monomial.var]
        rw [hvar]; simp
    have hcl_ev : ∀ c : Clause (cliqueN k G.numV),
        (substPoly σ (QMLPoly.ofClause c)).evalQ a =
          (c.map (fun l => (substPoly σ (QMLPoly.ofLit l)).evalQ a)).sum - 1 := by
      intro c
      have heq : (QMLPoly.ofClause c).Equiv
          ((c.foldr (fun l acc => (QMLPoly.ofLit l).add acc)
            (QMLPoly.zero (cliqueN k G.numV))).sub (QMLPoly.one _)) := by
        apply qmlPoly_equiv_of_evalQ_eq
        intro b
        unfold QMLPoly.ofClause clausePoly
        rw [QMLPoly.evalQ_ofMLPoly, MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _)]
        simp only [QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_one, MLPoly.eval_add, MLPoly.eval_const]
        have hsum : (c.foldr (fun l acc => MLPoly.add (litPoly l) acc) (MLPoly.zero _)).eval b =
            (c.foldr (fun l acc => (QMLPoly.ofLit l).add acc)
              (QMLPoly.zero (cliqueN k G.numV))).evalQ b := by
          induction c with
          | nil => simp [MLPoly.eval_zero, QMLPoly.evalQ_zero]
          | cons l rest ih =>
              rw [List.foldr_cons, List.foldr_cons, MLPoly.eval_add, Int.cast_add,
                QMLPoly.evalQ_add, ih, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly]
        push_cast
        rw [hsum]; ring
      rw [substPoly_evalQ_of_equiv σ heq, QMLPoly.sub, QMLPoly.neg, substPoly_add_evalQ,
        substPoly_scale_evalQ]
      have hone : (substPoly σ (QMLPoly.one (cliqueN k G.numV))).evalQ a = 1 :=
        substPoly_const_evalQ σ 1 a
      rw [hone]
      have hfs : ∀ ts : List (Lit (cliqueN k G.numV)),
          (substPoly σ (ts.foldr (fun l acc => (QMLPoly.ofLit l).add acc)
            (QMLPoly.zero (cliqueN k G.numV)))).evalQ a =
            (ts.map (fun l => (substPoly σ (QMLPoly.ofLit l)).evalQ a)).sum := by
        intro ts
        induction ts with
        | nil => rfl
        | cons l rest ih =>
            rw [List.foldr_cons, substPoly_add_evalQ, ih, List.map_cons, List.sum_cons]
      rw [hfs c]; ring
    have hlit_ev : ∀ u : Fin G.numV, (QMLPoly.ofLit ⟨u, false⟩).evalQ a = if a u then 0 else 1 := by
      intro u
      simp only [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, Lit.eval]
      by_cases hau : a u = true <;> simp [hau]
    have hcl_2 : ∀ u v : Fin G.numV,
        (QMLPoly.ofClause [⟨u, false⟩, ⟨v, false⟩]).evalQ a =
          (if a u then 0 else 1) + (if a v then 0 else 1) - 1 := by
      intro u v
      unfold QMLPoly.ofClause clausePoly
      rw [QMLPoly.evalQ_ofMLPoly, MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _)]
      simp only [List.foldr_cons, List.foldr_nil, MLPoly.eval_add, MLPoly.eval_const,
        MLPoly.eval_zero, litPoly_eval, Lit.eval]
      by_cases hau : a u = true <;> by_cases hav : a v = true <;> simp [hau, hav]
    simp only [cliqueCNF, List.mem_append] at hmem
    rcases hmem with (h31a | h31b) | h31c
    · obtain ⟨i, i', u, v, hii, hadj, hcl⟩ := mem_cliqueNonEdgeClauses_iff.mp h31a
      have htrans_eq : transAx t =
          if G.blockOf u == i then
            if G.blockOf v == i' then
              ([], [], [⟨t.coeff, t.coeff_nonneg, r', [⟨u, false⟩, ⟨v, false⟩]⟩])
            else ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u, false⟩)⟩], [])
          else if G.blockOf v == i' then
            ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨v, false⟩)⟩], [])
          else ([], [⟨t.coeff, t.coeff_nonneg, r'⟩], []) := by
        dsimp only [transAx]; rw [hcl]
        simp only [cliqueXVar, cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar,
          u.isLt, v.isLt, ↓reduceDIte, hii, ↓reduceIte, Fin.eta]
        rfl
      rw [htrans_eq, hcl, hcl_ev]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hl_ev,
        hσ_x, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hbu hbv
      · simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
          QMLPoly.evalQ_add, sosCombPoly, List.foldr_cons, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
          hcl_2 u v, hvar_ev u, hvar_ev v, r']
        cases a u <;> cases a v <;> simp
      · simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
          QMLPoly.evalQ_add, sosCombPoly, List.foldr_cons, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
          hlit_ev u, hvar_ev u, r']
        cases a u <;> simp
      · simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
          QMLPoly.evalQ_add, sosCombPoly, List.foldr_cons, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
          hlit_ev v, hvar_ev v, r']
        cases a v <;> simp
      · simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
          QMLPoly.evalQ_add, sosCombPoly, List.foldr_cons, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, r']
        ring
    · obtain ⟨i, u, v, huv, hcl⟩ := mem_cliqueUniqueClauses_iff.mp h31b
      have htrans_eq : transAx t =
          if G.blockOf u == i then
            if G.blockOf v == i then
              let restSq := ((List.finRange G.numV).filter
                (fun w => G.blockOf w == i && w != u && w != v)).map
                (fun w => ⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.var w)⟩)
              ([(i, (r'.mul r').scale (-t.coeff))], restSq, [])
            else ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨u, false⟩)⟩], [])
          else if G.blockOf v == i then
            ([], [⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.ofLit ⟨v, false⟩)⟩], [])
          else ([], [⟨t.coeff, t.coeff_nonneg, r'⟩], []) := by
        dsimp only [transAx]; rw [hcl]
        simp only [cliqueXVar, cliqueVarBlock_cliqueVar, cliqueVarOffset_cliqueVar,
          u.isLt, v.isLt, ↓reduceDIte, ↓reduceIte, Fin.eta]
        rfl
      rw [htrans_eq, hcl, hcl_ev]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hl_ev,
        hσ_x, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hbu hbv
      · simp only [blockCombPoly, List.foldr_cons, List.foldr_nil, QMLPoly.evalQ_zero, add_zero,
          zero_add, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, sosCombPoly,
          blockEqPoly_evalQ, hvar_ev u, hvar_ev v, r']
        have hrest_sum : (((((List.finRange G.numV).filter
            (fun w => G.blockOf w == i && w != u && w != v)).map
            (fun w => (⟨t.coeff, t.coeff_nonneg, r'.mul (QMLPoly.var w)⟩ : SoSSquareTerm G.numV))).foldr
            (fun (t' : SoSSquareTerm G.numV) acc => ((t'.poly.mul t'.poly).scale t'.coeff).add acc)
            (QMLPoly.zero G.numV)).evalQ a) =
            t.coeff * (r'.evalQ a * r'.evalQ a) *
              (((List.finRange G.numV).filter (fun w => G.blockOf w == i && w != u && w != v)).map
                (fun w => if a w then (1 : ℚ) else 0)).sum := by
          induction (List.finRange G.numV).filter (fun w => G.blockOf w == i && w != u && w != v) with
          | nil => simp [QMLPoly.evalQ_zero]
          | cons w rest ih =>
              simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
                QMLPoly.evalQ_mul, ih, hvar_ev w, List.sum_cons]
              cases a w
              · simp
              · simp; ring
        rw [hrest_sum]
        have hpart : (((List.finRange G.numV).filter (fun w => G.blockOf w == i)).map
            (fun w => if a w then (1 : ℚ) else 0)).sum =
            (if a u then (1 : ℚ) else 0) + (if a v then (1 : ℚ) else 0) +
              (((List.finRange G.numV).filter (fun w => G.blockOf w == i && w != u && w != v)).map
                (fun w => if a w then (1 : ℚ) else 0)).sum := by
          have hgen : ∀ (xs : List (Fin G.numV)), xs.Nodup → u ∈ xs → v ∈ xs → u ≠ v →
              G.blockOf u = i → G.blockOf v = i →
              ((xs.filter (fun w => G.blockOf w == i)).map
                (fun w => if a w then (1 : ℚ) else 0)).sum =
              (if a u then (1 : ℚ) else 0) + (if a v then (1 : ℚ) else 0) +
              ((xs.filter (fun w => G.blockOf w == i && w != u && w != v)).map
                (fun w => if a w then (1 : ℚ) else 0)).sum := by
            intro xs hnd
            induction xs with
            | nil => intro hu; cases hu
            | cons w rest ih =>
                intro hu hv hne hbi hbj
                obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
                rw [List.filter_cons, List.filter_cons]
                by_cases hwu : w = u
                · subst hwu
                  have hwv : w ≠ v := hne
                  have hv_rest : v ∈ rest := by
                    rcases List.mem_cons.mp hv with rfl | hr
                    · exact absurd rfl hwv
                    · exact hr
                  have hu_nin : w ∉ rest := hw_nin
                  have hfilt_rest :
                      (rest.filter (fun w' => G.blockOf w' == i && w' != w && w' != v)).map
                        (fun w' => if a w' then (1 : ℚ) else 0) =
                      (rest.filter (fun w' => G.blockOf w' == i && w' != v)).map
                        (fun w' => if a w' then (1 : ℚ) else 0) := by
                    congr 1; apply List.filter_congr
                    intro w' hw'
                    have hnw : (w' != w) = true := bne_iff_ne.mpr fun e => hu_nin (e ▸ hw')
                    simp [hnw]
                  have hsub : ∀ xs' : List (Fin G.numV), xs'.Nodup → v ∈ xs' → G.blockOf v = i →
                      ((xs'.filter (fun w' => G.blockOf w' == i)).map
                        (fun w' => if a w' then (1 : ℚ) else 0)).sum =
                      (if a v then (1 : ℚ) else 0) +
                        ((xs'.filter (fun w' => G.blockOf w' == i && w' != v)).map
                          (fun w' => if a w' then (1 : ℚ) else 0)).sum := by
                    intro xs' hnd'
                    induction xs' with
                    | nil => intro hv'; cases hv'
                    | cons y ys ihy =>
                        intro hv' hbv'
                        obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd'
                        rw [List.filter_cons, List.filter_cons]
                        by_cases hyv : y = v
                        · subst hyv
                          have h1 : (ys.filter (fun w' => G.blockOf w' == i && w' != y)) =
                              (ys.filter (fun w' => G.blockOf w' == i)) := by
                            apply List.filter_congr
                            intro w' hw'
                            have hne' : (w' != y) = true := bne_iff_ne.mpr fun e => hy_nin (e ▸ hw')
                            simp [hne']
                          simp [hbv', h1]
                        · have hvy : v ∈ ys := (List.mem_cons.mp hv').resolve_left (Ne.symm hyv)
                          have hne' : (y != v) = true := bne_iff_ne.mpr hyv
                          by_cases hby : G.blockOf y == i
                          · simp [hby, hne', ihy hys_nd hvy hbv']; ring
                          · simp [hby, hne', ihy hys_nd hvy hbv']
                  simp [hbi, hfilt_rest, hsub rest hrest_nd hv_rest hbj]
                  ring
                · by_cases hwv : w = v
                  · subst hwv
                    have hu_rest : u ∈ rest := (List.mem_cons.mp hu).resolve_left (Ne.symm hwu)
                    have hw_nin' : w ∉ rest := hw_nin
                    have hfilt_rest :
                        (rest.filter (fun w' => G.blockOf w' == i && w' != u && w' != w)).map
                          (fun w' => if a w' then (1 : ℚ) else 0) =
                        (rest.filter (fun w' => G.blockOf w' == i && w' != u)).map
                          (fun w' => if a w' then (1 : ℚ) else 0) := by
                      congr 1; apply List.filter_congr
                      intro w' hw'
                      have hnw : (w' != w) = true := bne_iff_ne.mpr fun e => hw_nin' (e ▸ hw')
                      simp [hnw]
                    have hsub : ∀ xs' : List (Fin G.numV), xs'.Nodup → u ∈ xs' → G.blockOf u = i →
                        ((xs'.filter (fun w' => G.blockOf w' == i)).map
                          (fun w' => if a w' then (1 : ℚ) else 0)).sum =
                        (if a u then (1 : ℚ) else 0) +
                          ((xs'.filter (fun w' => G.blockOf w' == i && w' != u)).map
                            (fun w' => if a w' then (1 : ℚ) else 0)).sum := by
                      intro xs' hnd'
                      induction xs' with
                      | nil => intro hu'; cases hu'
                      | cons y ys ihy =>
                          intro hu' hbu'
                          obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd'
                          rw [List.filter_cons, List.filter_cons]
                          by_cases hyu : y = u
                          · subst hyu
                            have h1 : (ys.filter (fun w' => G.blockOf w' == i && w' != y)) =
                                (ys.filter (fun w' => G.blockOf w' == i)) := by
                              apply List.filter_congr
                              intro w' hw'
                              have hne' : (w' != y) = true := bne_iff_ne.mpr fun e => hy_nin (e ▸ hw')
                              simp [hne']
                            simp [hbu', h1]
                          · have huy : u ∈ ys := (List.mem_cons.mp hu').resolve_left (Ne.symm hyu)
                            have hne' : (y != u) = true := bne_iff_ne.mpr hyu
                            by_cases hby : G.blockOf y == i
                            · simp [hby, hne', ihy hys_nd huy hbu']; ring
                            · simp [hby, hne', ihy hys_nd huy hbu']
                    simp [hbj, hfilt_rest, hsub rest hrest_nd hu_rest hbi]
                    ring
                  · have hu_rest : u ∈ rest := (List.mem_cons.mp hu).resolve_left (Ne.symm hwu)
                    have hv_rest : v ∈ rest := (List.mem_cons.mp hv).resolve_left (Ne.symm hwv)
                    have hnu : (w != u) = true := bne_iff_ne.mpr hwu
                    have hnv : (w != v) = true := bne_iff_ne.mpr hwv
                    by_cases hbw : G.blockOf w == i
                    · simp [hbw, hnu, hnv, ih hrest_nd hu_rest hv_rest hne hbi hbj]; ring
                    · simp [hbw, hnu, hnv, ih hrest_nd hu_rest hv_rest hne hbi hbj]
          exact hgen (List.finRange G.numV) (List.nodup_finRange G.numV) (List.mem_finRange u)
            (List.mem_finRange v) huv (beq_iff_eq.mp hbu) (beq_iff_eq.mp hbv)
        rw [hpart]
        ring
      · simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
          QMLPoly.evalQ_add, sosCombPoly, List.foldr_cons, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
          hlit_ev u, hvar_ev u, r']
        cases a u <;> simp
      · simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
          QMLPoly.evalQ_add, sosCombPoly, List.foldr_cons, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
          hlit_ev v, hvar_ev v, r']
        cases a v <;> simp
      · simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
          QMLPoly.evalQ_add, sosCombPoly, List.foldr_cons, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, r']
        ring
    · rcases mem_cliqueChainClauses_iff.mp h31c with ⟨i, hcl⟩ | ⟨i, j, hcl⟩ | ⟨i, hcl⟩
      · have htrans_eq : transAx t =
            ([(i, ((substPoly σ t.mult).mul (substPoly σ t.mult)).scale t.coeff)], [], []) := by
          dsimp only [transAx]; rw [hcl]; simp [cliqueZVar]
        rw [htrans_eq, hcl, hcl_ev]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hl_ev,
          hσ_z, ↓reduceIte, hfold_ev, blockCombPoly, List.foldr_cons,
          List.foldr_nil, QMLPoly.evalQ_zero, add_zero, QMLPoly.evalQ_add,
          QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, sosCombPoly, blockEqPoly_evalQ]
        have hfilt : (List.finRange G.numV).filter (fun w => 0 ≤ w.val && G.blockOf w == i) =
            (List.finRange G.numV).filter (fun w => G.blockOf w == i) :=
          List.filter_congr (fun w _ => by simp)
        rw [hfilt]
        ring
      · have htrans_eq : transAx t = ([], [], []) := by dsimp only [transAx]; rw [hcl]
        rw [htrans_eq, hcl, hcl_ev]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hl_ev,
          hσ_z, hσ_x, Bool.false_eq_true, ↓reduceIte, hfold_ev,
          blockCombPoly, List.foldr_nil, add_zero, sosCombPoly]
        have hsplit : (((List.finRange G.numV).filter
            (fun w => j.val ≤ w.val && G.blockOf w == i)).map
            (fun w => if a w then (1 : ℚ) else 0)).sum =
            (if G.blockOf j == i then (if a j then (1 : ℚ) else 0) else 0) +
              (((List.finRange G.numV).filter
                (fun w => j.val + 1 ≤ w.val && G.blockOf w == i)).map
                (fun w => if a w then (1 : ℚ) else 0)).sum := by
          have hgen : ∀ (xs : List (Fin G.numV)), xs.Nodup → j ∈ xs →
              ((xs.filter (fun w => j.val ≤ w.val && G.blockOf w == i)).map
                (fun w => if a w then (1 : ℚ) else 0)).sum =
              (if G.blockOf j == i then (if a j then (1 : ℚ) else 0) else 0) +
              ((xs.filter (fun w => j.val + 1 ≤ w.val && G.blockOf w == i)).map
                (fun w => if a w then (1 : ℚ) else 0)).sum := by
            intro xs hnd
            induction xs with
            | nil => intro hj; cases hj
            | cons w rest ih =>
                intro hj
                obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
                rw [List.filter_cons, List.filter_cons]
                by_cases hwj : w = j
                · subst hwj
                  have hle : (decide (w.val ≤ w.val) && G.blockOf w == i) = (G.blockOf w == i) := by
                    simp
                  have hlt : (decide (w.val + 1 ≤ w.val) && G.blockOf w == i) = false := by
                    simp
                  have hrest_eq :
                      (rest.filter (fun w' => w.val ≤ w'.val && G.blockOf w' == i)).map
                        (fun w' => if a w' then (1 : ℚ) else 0) =
                      (rest.filter (fun w' => w.val + 1 ≤ w'.val && G.blockOf w' == i)).map
                        (fun w' => if a w' then (1 : ℚ) else 0) := by
                    congr 1; apply List.filter_congr
                    intro w' hw'
                    have hne : w'.val ≠ w.val := fun e => hw_nin (Fin.ext e ▸ hw')
                    by_cases h1 : w.val ≤ w'.val
                    · have h2 : w.val + 1 ≤ w'.val := by omega
                      simp only [decide_eq_true h1, decide_eq_true h2]
                    · have h2 : ¬ w.val + 1 ≤ w'.val := by omega
                      rw [decide_eq_false h1, decide_eq_false h2]
                  simp only [hle, hlt, Bool.false_eq_true, ↓reduceIte]
                  cases hbi : G.blockOf w == i
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [hrest_eq, zero_add]
                  · simp only [↓reduceIte, List.map_cons, List.sum_cons]
                    rw [hrest_eq]
                · have hjr : j ∈ rest := (List.mem_cons.mp hj).resolve_left (Ne.symm hwj)
                  have hne_val : w.val ≠ j.val := fun e => hwj (Fin.ext e)
                  have heqv : (decide (j.val ≤ w.val) && G.blockOf w == i) =
                      (decide (j.val + 1 ≤ w.val) && G.blockOf w == i) := by
                    by_cases h1 : j.val ≤ w.val
                    · have h2 : j.val + 1 ≤ w.val := by omega
                      simp only [decide_eq_true h1, decide_eq_true h2]
                    · have h2 : ¬ j.val + 1 ≤ w.val := by omega
                      rw [decide_eq_false h1, decide_eq_false h2]
                  rw [heqv]
                  by_cases hbw : G.blockOf w == i
                  · by_cases hjw : j.val + 1 ≤ w.val
                    · simp only [hbw, decide_eq_true hjw, Bool.true_and, ↓reduceIte, List.map_cons,
                        List.sum_cons]
                      rw [ih hrest_nd hjr]; ring
                    · rw [decide_eq_false hjw, Bool.false_and]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ih hrest_nd hjr
                  · have hbwf : (G.blockOf w == i) = false := Bool.eq_false_iff.mpr hbw
                    rw [hbwf, Bool.and_false]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ih hrest_nd hjr
          exact hgen (List.finRange G.numV) (List.nodup_finRange G.numV) (List.mem_finRange j)
        rw [hsplit]
        cases hbj : G.blockOf j == i
        · simp [QMLPoly.evalQ_zero]
        · simp only [↓reduceIte]
          rw [hvar_ev j]
          cases a j <;> simp
      · have htrans_eq : transAx t = ([], [], []) := by dsimp only [transAx]; rw [hcl]
        rw [htrans_eq, hcl, hcl_ev]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hl_ev,
          hσ_z, Bool.false_eq_true, ↓reduceIte, hfold_ev, blockCombPoly, List.foldr_nil,
          add_zero, sosCombPoly]
        have hnil : (List.finRange G.numV).filter
            (fun w => G.numV ≤ w.val && G.blockOf w == i) = [] := by
          rw [List.filter_eq_nil_iff]
          intro w _
          have hnot : ¬ G.numV ≤ w.val := Nat.not_le_of_gt w.isLt
          simp [hnot]
        rw [hnil]
        simp
  -- Assemble `R := const(-1) - blockCombPoly G eqBlockTerms [] sqTerms axTerms` and apply `oneHot_ideal_decomp`.
  let baseBlock := blockCombPoly G eqBlockTerms [] sqTerms axTerms
  let R := (QMLPoly.const G.numV (-1)).sub baseBlock
  have hfold_add_app : ∀ {α : Type} (l₁ l₂ : List α) (f : α → QMLPoly G.numV) (a : Assignment G.numV),
      ((l₁ ++ l₂).foldr (fun x acc => (f x).add acc) (QMLPoly.zero G.numV)).evalQ a =
        (l₁.foldr (fun x acc => (f x).add acc) (QMLPoly.zero G.numV)).evalQ a +
        (l₂.foldr (fun x acc => (f x).add acc) (QMLPoly.zero G.numV)).evalQ a := by
    intro α l₁ l₂ f a
    induction l₁ with
    | nil => simp [QMLPoly.evalQ_zero]
    | cons x rest ih =>
        simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]
        ring
  have hR_vanish : ∀ a : Assignment G.numV, IsOneHot G a → R.evalQ a = 0 := by
    intro a ha
    have href : (sosCombPoly π.sqTerms π.axTerms).Equiv (QMLPoly.const (cliqueN k G.numV) (-1)) :=
      (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
    have hsubst_ref : (substPoly σ (sosCombPoly π.sqTerms π.axTerms)).evalQ a = -1 := by
      rw [substPoly_evalQ_of_equiv σ href a, substPoly_const_evalQ]
    have hoh := hσ_oneHot a ha
    have hsq_eq : (substPoly σ (π.sqTerms.foldr
        (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero _))).evalQ a =
        (sqBase.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
          (QMLPoly.zero G.numV)).evalQ a := by
      dsimp only [sqBase]
      induction π.sqTerms with
      | nil => rfl
      | cons t rest ih =>
          simp only [List.foldr_cons, List.map_cons] at ih ⊢
          rw [substPoly_add_evalQ, substPoly_scale_evalQ, substPoly_mul_evalQ σ _ _ a hoh,
            QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, ih]
    have hax_eq : (substPoly σ (π.axTerms.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero _))).evalQ a =
        (blockCombPoly G eqBlockTerms [] (axTrans.flatMap fun p => p.2.1) axTerms).evalQ a := by
      have hlist : ∀ ts : List (SoSAxiomTerm (cliqueN k G.numV)),
          (∀ t ∈ ts, (substPoly σ (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale
              t.coeff)).evalQ a =
            (blockCombPoly G (transAx t).1 [] (transAx t).2.1 (transAx t).2.2).evalQ a) →
          (substPoly σ (ts.foldr
            (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
            (QMLPoly.zero _))).evalQ a =
          (blockCombPoly G ((ts.map transAx).flatMap Prod.fst) []
            ((ts.map transAx).flatMap fun p => p.2.1)
            ((ts.map transAx).flatMap fun p => p.2.2)).evalQ a := by
        intro ts hts
        induction ts with
        | nil => rfl
        | cons t rest ih =>
            simp only [List.foldr_cons, List.map_cons, List.flatMap_cons]
            rw [substPoly_add_evalQ, hts t List.mem_cons_self,
              ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))]
            simp only [blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
              QMLPoly.evalQ_add, sosCombPoly]
            rw [hfold_add_app (transAx t).1 ((rest.map transAx).flatMap Prod.fst)
                (fun (ig : Fin k × QMLPoly G.numV) => ig.2.mul (blockEqPoly G ig.1)) a,
              hfold_add_app (transAx t).2.1 ((rest.map transAx).flatMap fun p => p.2.1)
                (fun (s : SoSSquareTerm G.numV) => (s.poly.mul s.poly).scale s.coeff) a,
              hfold_add_app (transAx t).2.2 ((rest.map transAx).flatMap fun p => p.2.2)
                (fun (s : SoSAxiomTerm G.numV) =>
                  ((s.mult.mul s.mult).mul (QMLPoly.ofClause s.clause)).scale s.coeff) a]
            ring
      exact hlist π.axTerms (fun t ht => hax_eval t ht a ha)
    have hcomb_eq : (substPoly σ (sosCombPoly π.sqTerms π.axTerms)).evalQ a =
        baseBlock.evalQ a := by
      dsimp only [sosCombPoly, baseBlock, blockCombPoly]
      rw [substPoly_add_evalQ, hsq_eq, hax_eq]
      simp only [blockCombPoly, sosCombPoly, sqTerms, List.foldr_nil, QMLPoly.evalQ_zero,
        zero_add, QMLPoly.evalQ_add]
      rw [hfold_add_app sqBase (axTrans.flatMap fun p => p.2.1)
        (fun s => (s.poly.mul s.poly).scale s.coeff) a]
      ring
    simp only [R, QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
      QMLPoly.evalQ_const, ← hcomb_eq, hsubst_ref]
    ring
  obtain ⟨eqSame, hsame_val, hsame_deg, hsame_equiv⟩ := oneHot_ideal_decomp G R hR_vanish
  have heqBlock_deg : ∀ ig ∈ eqBlockTerms, polyDomainDeg (blockDom G) ig.2 + 1 ≤ D + 1 := by
    intro ig hig
    obtain ⟨p, hp, hig'⟩ := List.mem_flatMap.mp hig
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact (haxTrans_valid t ht).1 ig hig'
  have hsq_deg : ∀ s ∈ sqTerms, 2 * polyDomainDeg (blockDom G) s.poly ≤ D + 1 := by
    intro s hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact hsqBase_deg s h1
    · obtain ⟨p, hp, hs'⟩ := List.mem_flatMap.mp h2
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact (haxTrans_valid t ht).2.1 s hs'
  have hax_deg : ∀ a ∈ axTerms, 2 * polyDomainDeg (blockDom G) a.mult + 2 ≤ D + 1 := by
    intro a ha
    obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact ((haxTrans_valid t ht).2.2 a ha').1
  have hax_val : axTerms.all (fun t =>
      match t.clause with
      | [⟨u, false⟩, ⟨v, false⟩] => decide (G.blockOf u ≠ G.blockOf v ∧ G.adj u v = false)
      | _ => false) = true := by
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have hspec := ((haxTrans_valid t ht).2.2 a ha').2
    cases hcl : a.clause with
    | nil => rw [hcl] at hspec; exact False.elim hspec
    | cons l₁ rest₁ =>
        cases l₁ with
        | mk u s₁ =>
            cases s₁ with
            | true => rw [hcl] at hspec; exact False.elim hspec
            | false =>
                cases rest₁ with
                | nil => rw [hcl] at hspec; exact False.elim hspec
                | cons l₂ rest₂ =>
                    cases l₂ with
                    | mk v s₂ =>
                        cases s₂ with
                        | true => rw [hcl] at hspec; exact False.elim hspec
                        | false =>
                            cases rest₂ with
                            | cons _ _ => rw [hcl] at hspec; exact False.elim hspec
                            | nil =>
                                rw [hcl] at hspec
                                exact decide_eq_true hspec
  have hblockEq_deg : ∀ i : Fin k, polyDomainDeg (blockDom G) (blockEqPoly G i) ≤ 1 := by
    intro i
    rw [polyDomainDeg_le_iff]
    intro mc hmc _
    have hfold_deg : ∀ (xs : List (Fin G.numV)) (mc₀ : Monomial G.numV × ℚ),
        mc₀ ∈ (xs.foldr (fun v acc => (QMLPoly.var v).add acc) (QMLPoly.const G.numV (-1))).terms →
        monoDomainDeg (blockDom G) mc₀.1 ≤ 1 := by
      intro xs mc₀ hmem₀
      induction xs with
      | nil =>
          unfold QMLPoly.const at hmem₀
          split at hmem₀ <;> simp at hmem₀
          subst hmem₀; simp
      | cons v rest ih =>
          simp only [List.foldr_cons, QMLPoly.add, List.mem_append] at hmem₀
          rcases hmem₀ with h1 | h2
          · simp only [QMLPoly.var, List.mem_singleton] at h1
            subst h1; exact monoDomainDeg_var_le_one (blockDom G) v
          · exact ih h2
    exact hfold_deg _ mc hmc
  have hR_deg : polyDomainDeg (blockDom G) R ≤ D + 1 := by
    refine Nat.le_trans (polyDomainDeg_sub_le (blockDom G) (QMLPoly.const G.numV (-1)) baseBlock) ?_
    rw [polyDomainDeg_const]
    apply Nat.max_le.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    dsimp only [baseBlock, blockCombPoly]
    refine Nat.le_trans (polyDomainDeg_add_le (blockDom G) _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
    · have hfold_eb : ∀ ts : List (Fin k × QMLPoly G.numV),
          (∀ ig ∈ ts, polyDomainDeg (blockDom G) ig.2 + 1 ≤ D + 1) →
          polyDomainDeg (blockDom G) (ts.foldr (fun ig acc => (ig.2.mul (blockEqPoly G ig.1)).add acc)
            (QMLPoly.zero G.numV)) ≤ D + 1 := by
        intro ts hts
        induction ts with
        | nil => simp [polyDomainDeg_zero]
        | cons ig rest ih =>
            simp only [List.foldr_cons]
            refine Nat.le_trans (polyDomainDeg_add_le (blockDom G) _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
            · have h1 := polyDomainDeg_mul_le (blockDom G) ig.2 (blockEqPoly G ig.1)
              have h2 := hts ig List.mem_cons_self
              have h3 := hblockEq_deg ig.1
              omega
            · exact ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
      exact hfold_eb eqBlockTerms heqBlock_deg
    · refine Nat.le_trans (polyDomainDeg_add_le (blockDom G) _ _)
        (Nat.max_le.mpr ⟨by simp [polyDomainDeg_zero], ?_⟩)
      dsimp only [sosCombPoly]
      refine Nat.le_trans (polyDomainDeg_add_le (blockDom G) _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
      · have hfold_sq : ∀ ts : List (SoSSquareTerm G.numV),
            (∀ s ∈ ts, 2 * polyDomainDeg (blockDom G) s.poly ≤ D + 1) →
            polyDomainDeg (blockDom G)
              (ts.foldr (fun s acc => ((s.poly.mul s.poly).scale s.coeff).add acc)
                (QMLPoly.zero G.numV)) ≤ D + 1 := by
          intro ts hts
          induction ts with
          | nil => simp [polyDomainDeg_zero]
          | cons s rest ih =>
              simp only [List.foldr_cons]
              refine Nat.le_trans (polyDomainDeg_add_le (blockDom G) _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
              · have h1 := polyDomainDeg_scale_le (blockDom G) s.coeff (s.poly.mul s.poly)
                have h2 := polyDomainDeg_mul_le (blockDom G) s.poly s.poly
                have h3 := hts s List.mem_cons_self
                omega
              · exact ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
        exact hfold_sq sqTerms hsq_deg
      · have hfold_ax : ∀ ts : List (SoSAxiomTerm G.numV),
            (∀ a ∈ ts, 2 * polyDomainDeg (blockDom G) a.mult + 2 ≤ D + 1) →
            polyDomainDeg (blockDom G)
              (ts.foldr (fun a acc => (((a.mult.mul a.mult).mul (QMLPoly.ofClause a.clause)).scale
                a.coeff).add acc) (QMLPoly.zero G.numV)) ≤ D + 1 := by
          intro ts hts
          induction ts with
          | nil => simp [polyDomainDeg_zero]
          | cons a rest ih =>
              simp only [List.foldr_cons]
              refine Nat.le_trans (polyDomainDeg_add_le (blockDom G) _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
              · have h1 := polyDomainDeg_scale_le (blockDom G) a.coeff
                  ((a.mult.mul a.mult).mul (QMLPoly.ofClause a.clause))
                have h2 := polyDomainDeg_mul_le (blockDom G) (a.mult.mul a.mult) (QMLPoly.ofClause a.clause)
                have h3 := polyDomainDeg_mul_le (blockDom G) a.mult a.mult
                have h4 : polyDomainDeg (blockDom G) (QMLPoly.ofClause a.clause) ≤ 1 := by
                  rw [polyDomainDeg_le_iff]
                  intro mc hmc hnz
                  have hd : mc.1.deg ≤ 1 := by
                    have hm1 := QMLPoly.deg_le_maxDeg_of_mem hmc hnz
                    have hm2 := QMLPoly.maxDeg_ofClause_le a.clause
                    have hm3 : clauseAxDeg a.clause ≤ 1 := by
                      dsimp only [clauseAxDeg]; split_ifs <;> omega
                    omega
                  exact Nat.le_trans (monoDomainDeg_le_deg (blockDom G) mc.1) hd
                have h5 := hts a List.mem_cons_self
                omega
              · exact ih fun x hx => hts x (List.mem_cons_of_mem _ hx)
        exact hfold_ax axTerms hax_deg
  let π' : BlockSoSProof G :=
    { eqBlockTerms := eqBlockTerms
      eqSameBlockTerms := eqSame
      same_valid := hsame_val
      sqTerms := sqTerms
      axTerms := axTerms
      ax_valid := hax_val
      refutes := by
        rw [QMLPoly.equivBool_eq_true_iff]
        apply qmlPoly_equiv_of_evalQ_eq
        intro a
        have heq := QMLPoly.evalQ_eq_of_equiv hsame_equiv a
        dsimp only [blockCombPoly]
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add]
        have heval_base : (eqBlockTerms.foldr (fun ig acc => (ig.2.mul (blockEqPoly G ig.1)).add acc)
            (QMLPoly.zero G.numV)).evalQ a + (sosCombPoly sqTerms axTerms).evalQ a =
            baseBlock.evalQ a := by
          simp only [baseBlock, blockCombPoly, List.foldr_nil, QMLPoly.evalQ_zero, zero_add,
            QMLPoly.evalQ_add]
        dsimp only [R] at heq
        simp only [QMLPoly.sub, QMLPoly.neg, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_const] at heq
        simp only [QMLPoly.evalQ_const]
        linarith }
  refine ⟨π', ?_⟩
  rw [BlockSoSProof.domainDeg_le_iff]
  refine ⟨heqBlock_deg, fun t ht => Nat.le_trans (hsame_deg t ht) hR_deg, hsq_deg, hax_deg⟩
