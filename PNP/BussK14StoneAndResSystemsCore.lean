/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FregeTreeAndDepthCore

/-!
# Stone Tautologies, Pool Resolution, `regWRTL`, and `regRTI` Core

This module lays the zero-Mathlib foundation for Samuel R. Buss and Leszek Aleksander
Kołodziejczyk's *Small Stone in Pool* (LMCS 2014, `arXiv:1405.5626v2`,
`https://doi.org/10.2168/LMCS-10(2:16)2014`), over the single clean anchor
`PNP.FregeTreeAndDepthCore`.

## Main Components

1. **Pairing, Variables, Literals, Clauses, and `BForm` Soundness (`Section 1`):**
   - Total injective pairing `pairNat2`, `StoneVar` (`p(i, j)` and `r(j)`), `Lit`, `Clause`,
     decidable subset/equivalence (`Clause.Subset`, `Clause.Eqv`), and the semantic bridge to
     `PNP.FregeTreeAndDepth.BForm` (`clauseToBForm`, `cnfToBForm`, `refutation_bForm_tautology`).
2. **Stone DAGs and `Stone(G, m)` (`Section 2`):**
   - `StoneDAG` enforcing topological ordering `i < pred1 i, pred2 i ≤ N` and **distinct**
     predecessors `pred1 i ≠ pred2 i`, plus `stoneClauses G m`, `stoneClauses_unsat`, and the
     `m = 1` empty induction-clause boundary observation.
3. **Resolution Trees and Proof Systems (`Section 3`):**
   - Binary `ResTree` with `axiomLeaf`, `lemmaLeaf`, and `node`, resolution rules
     (`strict`, `wres`, `degen`), regularity (`IsRegularFrom`), postorder learned clauses
     (`PostorderLearned`), input subderivations (`IsInputDeriv`), unified `ValidDeriv` and
     decidable `verifyDerivBool` for `regRTL`, `regWRTL`, `PoolRes`, and `regRTI`, plus soundness.
4. **Constructive Proposition 1.8 (`Section 4`):**
   - `regWRTLToPool` translating any `regWRTL` derivation into a `PoolRes` derivation of a
     subclause of equal size while **preserving exact binary tree topology** (including
     degenerate resolution nodes) and maintaining a `lemma_map` (`orig ≈> new ⊆ orig`).
5. **Generic Spine Combinator and `Theorems 2.2 & 2.3` (`Section 5`):**
   - Reusable `resolveSpine` combinator and the `O(m^2)` 1/2/3-learning (`buildLearnClause`)
     and side-literal (`buildLearnClauseSide`) derivations for both `regWRTL` and `regRTI`.
-/

namespace PNP.BussK14

open PNP.FregeTreeAndDepth

/-! ## Section 1: Variables, Literals, Clauses, and `BForm` Soundness Bridge -/

/-- Total pairing function `Nat × Nat → Nat` using `(i + j) * (i + j + 1) + 2 * j`,
avoiding division so injectivity and concrete kernel evaluation stay fast. -/
def pairNat2 (i j : Nat) : Nat :=
  (i + j) * (i + j + 1) + 2 * j

private theorem pairNat2_lt_next_sum (i j : Nat) :
    pairNat2 i j < (i + j + 1) * (i + j + 2) := by
  dsimp only [pairNat2]
  have h1 : (i + j + 1) * (i + j + 2) = (i + j) * (i + j + 1) + 2 * (i + j) + 2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  omega

private theorem pairNat2_lt_of_sum_lt {i₁ j₁ i₂ j₂ : Nat} (h : i₁ + j₁ < i₂ + j₂) :
    pairNat2 i₁ j₁ < pairNat2 i₂ j₂ := by
  have h1 : pairNat2 i₁ j₁ < (i₁ + j₁ + 1) * (i₁ + j₁ + 2) := pairNat2_lt_next_sum i₁ j₁
  have hs : i₁ + j₁ + 1 ≤ i₂ + j₂ := h
  have h2 : (i₁ + j₁ + 1) * (i₁ + j₁ + 2) ≤ (i₂ + j₂) * (i₂ + j₂ + 1) :=
    Nat.mul_le_mul hs (by omega)
  have h3 : (i₂ + j₂) * (i₂ + j₂ + 1) ≤ pairNat2 i₂ j₂ := Nat.le_add_right _ _
  omega

/-- Injectivity of `pairNat2`. -/
theorem pairNat2_inj {i₁ j₁ i₂ j₂ : Nat} (h : pairNat2 i₁ j₁ = pairNat2 i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hsum : i₁ + j₁ = i₂ + j₂ := by
    rcases Nat.lt_trichotomy (i₁ + j₁) (i₂ + j₂) with hlt | heq | hgt
    · have := pairNat2_lt_of_sum_lt hlt; omega
    · exact heq
    · have := pairNat2_lt_of_sum_lt hgt; omega
  dsimp only [pairNat2] at h
  rw [hsum] at h
  omega

/-- Propositional variables of the Stone principle `Stone(G, m)`. -/
inductive StoneVar where
  | p (i j : Nat)
  | r (j : Nat)
  deriving DecidableEq, Repr

/-- Injective encoding of `StoneVar` into `Nat` (`r j ↦ 2 * j`, `p i j ↦ 2 * pairNat2 i j + 1`). -/
def StoneVar.toNat : StoneVar → Nat
  | .r j => 2 * j
  | .p i j => 2 * pairNat2 i j + 1

/-- Injectivity of `StoneVar.toNat`. -/
theorem StoneVar.toNat_inj {v₁ v₂ : StoneVar} (h : v₁.toNat = v₂.toNat) : v₁ = v₂ := by
  cases v₁ with
  | r j₁ =>
    cases v₂ with
    | r j₂ => dsimp only [StoneVar.toNat] at h; congr 1; omega
    | p i₂ j₂ => dsimp only [StoneVar.toNat] at h; omega
  | p i₁ j₁ =>
    cases v₂ with
    | r j₂ => dsimp only [StoneVar.toNat] at h; omega
    | p i₂ j₂ =>
      dsimp only [StoneVar.toNat] at h
      have hp : pairNat2 i₁ j₁ = pairNat2 i₂ j₂ := by omega
      obtain ⟨rfl, rfl⟩ := pairNat2_inj hp
      rfl

/-- Propositional literal over a `Nat`-indexed variable with Boolean polarity. -/
structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

/-- Complement `¬l` of a literal `l`. -/
def Lit.neg (l : Lit) : Lit :=
  { var := l.var, pos := !l.pos }

/-- Double negation on literals is the identity. -/
@[simp] theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

/-- Complement preserves the underlying variable index. -/
@[simp] theorem Lit.var_neg (l : Lit) : l.neg.var = l.var := rfl

/-- Complement always differs from the original literal. -/
theorem Lit.neg_ne (l : Lit) : l.neg ≠ l := by
  cases l with
  | mk v p => cases p <;> simp [Lit.neg]

/-- Mirror of `Lit.neg_ne`. -/
theorem Lit.ne_neg (l : Lit) : l ≠ l.neg :=
  (Lit.neg_ne l).symm

/-- Boolean truth evaluation of a literal under assignment `ρ`. -/
def Lit.eval (ρ : Nat → Bool) (l : Lit) : Bool :=
  if l.pos then ρ l.var else !(ρ l.var)

/-- Complement flips truth value. -/
@[simp] theorem Lit.eval_neg (ρ : Nat → Bool) (l : Lit) :
    l.neg.eval ρ = !(l.eval ρ) := by
  cases l with
  | mk v p => cases p <;> simp [Lit.neg, Lit.eval]

/-- Positive pebble literal `p_{i,j}`. -/
def pLit (i j : Nat) : Lit := ⟨(StoneVar.p i j).toNat, true⟩

/-- Negative pebble literal `¬p_{i,j}`. -/
def npLit (i j : Nat) : Lit := ⟨(StoneVar.p i j).toNat, false⟩

/-- Positive color literal `r_j`. -/
def rLit (j : Nat) : Lit := ⟨(StoneVar.r j).toNat, true⟩

/-- Negative color literal `¬r_j`. -/
def nrLit (j : Nat) : Lit := ⟨(StoneVar.r j).toNat, false⟩

/-- Complement of `pLit i j` is `npLit i j`. -/
@[simp] theorem pLit_neg (i j : Nat) : (pLit i j).neg = npLit i j := rfl

/-- Complement of `npLit i j` is `pLit i j`. -/
@[simp] theorem npLit_neg (i j : Nat) : (npLit i j).neg = pLit i j := rfl

/-- Complement of `rLit j` is `nrLit j`. -/
@[simp] theorem rLit_neg (j : Nat) : (rLit j).neg = nrLit j := rfl

/-- Complement of `nrLit j` is `rLit j`. -/
@[simp] theorem nrLit_neg (j : Nat) : (nrLit j).neg = rLit j := rfl

/-- Equality characterization for `pLit`. -/
@[simp] theorem pLit_inj {i₁ j₁ i₂ j₂ : Nat} :
    pLit i₁ j₁ = pLit i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hv : (StoneVar.p i₁ j₁).toNat = (StoneVar.p i₂ j₂).toNat := congrArg Lit.var h
    have hp := StoneVar.toNat_inj hv
    cases hp; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Equality characterization for `npLit`. -/
@[simp] theorem npLit_inj {i₁ j₁ i₂ j₂ : Nat} :
    npLit i₁ j₁ = npLit i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have hv : (StoneVar.p i₁ j₁).toNat = (StoneVar.p i₂ j₂).toNat := congrArg Lit.var h
    have hp := StoneVar.toNat_inj hv
    cases hp; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Equality characterization for `rLit`. -/
@[simp] theorem rLit_inj {j₁ j₂ : Nat} : rLit j₁ = rLit j₂ ↔ j₁ = j₂ := by
  constructor
  · intro h
    have hv : (StoneVar.r j₁).toNat = (StoneVar.r j₂).toNat := congrArg Lit.var h
    have hr := StoneVar.toNat_inj hv
    cases hr; rfl
  · rintro rfl; rfl

/-- Equality characterization for `nrLit`. -/
@[simp] theorem nrLit_inj {j₁ j₂ : Nat} : nrLit j₁ = nrLit j₂ ↔ j₁ = j₂ := by
  constructor
  · intro h
    have hv : (StoneVar.r j₁).toNat = (StoneVar.r j₂).toNat := congrArg Lit.var h
    have hr := StoneVar.toNat_inj hv
    cases hr; rfl
  · rintro rfl; rfl

/-- Disjointness between `pLit` and `npLit`. -/
@[simp] theorem pLit_ne_npLit (i₁ j₁ i₂ j₂ : Nat) : pLit i₁ j₁ ≠ npLit i₂ j₂ := by
  intro h; have := congrArg Lit.pos h; cases this

/-- Disjointness between `npLit` and `pLit`. -/
@[simp] theorem npLit_ne_pLit (i₁ j₁ i₂ j₂ : Nat) : npLit i₁ j₁ ≠ pLit i₂ j₂ :=
  (pLit_ne_npLit i₂ j₂ i₁ j₁).symm

/-- Disjointness between `rLit` and `nrLit`. -/
@[simp] theorem rLit_ne_nrLit (j₁ j₂ : Nat) : rLit j₁ ≠ nrLit j₂ := by
  intro h; have := congrArg Lit.pos h; cases this

/-- Disjointness between `nrLit` and `rLit`. -/
@[simp] theorem nrLit_ne_rLit (j₁ j₂ : Nat) : nrLit j₁ ≠ rLit j₂ :=
  (rLit_ne_nrLit j₂ j₁).symm

/-- Disjointness between `pLit`/`npLit` and `rLit`/`nrLit` via parity of variable codes. -/
@[simp] theorem pLit_var_ne_rLit_var (i j k : Nat) :
    (StoneVar.p i j).toNat ≠ (StoneVar.r k).toNat := by
  dsimp only [StoneVar.toNat]; omega

/-- Disjointness between `pLit` and `rLit`. -/
@[simp] theorem pLit_ne_rLit (i j k : Nat) : pLit i j ≠ rLit k := by
  intro h; exact pLit_var_ne_rLit_var i j k (congrArg Lit.var h)

/-- Disjointness between `pLit` and `nrLit`. -/
@[simp] theorem pLit_ne_nrLit (i j k : Nat) : pLit i j ≠ nrLit k := by
  intro h; exact pLit_var_ne_rLit_var i j k (congrArg Lit.var h)

/-- Disjointness between `npLit` and `rLit`. -/
@[simp] theorem npLit_ne_rLit (i j k : Nat) : npLit i j ≠ rLit k := by
  intro h; exact pLit_var_ne_rLit_var i j k (congrArg Lit.var h)

/-- Disjointness between `npLit` and `nrLit`. -/
@[simp] theorem npLit_ne_nrLit (i j k : Nat) : npLit i j ≠ nrLit k := by
  intro h; exact pLit_var_ne_rLit_var i j k (congrArg Lit.var h)

/-- Disjointness between `rLit` and `pLit`. -/
@[simp] theorem rLit_ne_pLit (k i j : Nat) : rLit k ≠ pLit i j := (pLit_ne_rLit i j k).symm

/-- Disjointness between `rLit` and `npLit`. -/
@[simp] theorem rLit_ne_npLit (k i j : Nat) : rLit k ≠ npLit i j := (npLit_ne_rLit i j k).symm

/-- Disjointness between `nrLit` and `pLit`. -/
@[simp] theorem nrLit_ne_pLit (k i j : Nat) : nrLit k ≠ pLit i j := (pLit_ne_nrLit i j k).symm

/-- Disjointness between `nrLit` and `npLit`. -/
@[simp] theorem nrLit_ne_npLit (k i j : Nat) : nrLit k ≠ npLit i j := (npLit_ne_nrLit i j k).symm

/-- Simplify a decidable `if` branch when the condition holds. -/
theorem ite_true_of {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split <;> trivial

/-- Simplify a decidable `if` branch when the condition fails. -/
theorem ite_false_of {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split <;> trivial

/-- Mapping an injective function preserves list `Nodup`. -/
theorem nodup_map_of_inj {α β : Type _} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons]
    obtain ⟨ha, has⟩ := List.nodup_cons.mp hl
    refine ⟨?_, ih has⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hfb⟩ := hm
    exact ha (hinj b a hfb ▸ hb)

/-- Equivalence between `List.contains` and `List.Mem`. -/
theorem contains_true_iff_mem {α : Type _} [DecidableEq α] {l : List α} {a : α} :
    l.contains a = true ↔ a ∈ l := by
  simp [List.contains_eq_mem]

/-- Strong natural-number induction helper without Mathlib. -/
theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n :=
  h n (fun m _ => nat_strong_ind h m)
termination_by n

/-- Removing one key `k` from a duplicate-free `List Nat` reduces length by at most one. -/
theorem nodup_filter_length_add_one {l : List Nat} (hn : l.Nodup) (k : Nat) :
    l.length ≤ (l.filter (· != k)).length + 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rcases List.nodup_cons.mp hn with ⟨ha, has⟩
    rw [List.filter_cons, List.length_cons]
    by_cases heq : a = k
    · subst heq
      have hne : (a != a) = false := by simp
      rw [hne]
      have hfilt : as.filter (· != a) = as := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [bne_iff_ne, ne_eq]
        intro hxa; exact ha (hxa ▸ hx)
      rw [ite_false_of (by simp), hfilt]
      omega
    · have hne : (a != k) = true := by simp [heq]
      rw [hne, ite_true_of rfl, List.length_cons]
      have := ih has
      omega

/-- A duplicate-free list of naturals strictly below `n` has length at most `n`. -/
theorem nodup_length_le_of_lt {l : List Nat} {n : Nat}
    (hn : l.Nodup) (hlt : ∀ x ∈ l, x < n) : l.length ≤ n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp
    | cons a _ => have := hlt a (List.mem_cons_self ..); omega
  | succ k ih =>
    let l' := l.filter (· != k)
    have hn' : l'.Nodup := hn.filter _
    have hlt' : ∀ x ∈ l', x < k := by
      intro x hx
      obtain ⟨hxm, hxk⟩ := List.mem_filter.mp hx
      have hxk' : x ≠ k := by simpa using hxk
      have hxs : x < k + 1 := hlt x hxm
      omega
    have ih' := ih hn' hlt'
    have hstep := nodup_filter_length_add_one hn k
    dsimp only [l'] at ih'
    omega

private theorem exists_false_of_not_all {α : Type _} {p : α → Bool} {l : List α}
    (h : ¬∀ x ∈ l, p x = true) : ∃ x ∈ l, p x = false := by
  induction l with
  | nil => exact absurd (fun _ hmem => nomatch hmem) h
  | cons a as ih =>
    cases ha : p a
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · have has : ¬∀ x ∈ as, p x = true := by
        intro hall
        apply h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ha
        · exact hall x hmem
      obtain ⟨x, hx, hxf⟩ := ih has
      exact ⟨x, List.mem_cons_of_mem _ hx, hxf⟩

/-- A propositional clause represented as a list of literals (interpreted as a set). -/
abbrev Clause := List Lit

/-- Set-level inclusion of clauses (`A ⊆ B`). -/
def Clause.Subset (A B : Clause) : Prop :=
  ∀ l : Lit, l ∈ A → l ∈ B

/-- Set-level equality of clauses (`A ≈ B`). -/
def Clause.Eqv (A B : Clause) : Prop :=
  ∀ l : Lit, l ∈ A ↔ l ∈ B

/-- Variable indices occurring in a clause. -/
def Clause.vars (c : Clause) : List Nat :=
  c.map Lit.var

/-- Variable membership in `c.vars`. -/
theorem mem_vars_iff {c : Clause} {v : Nat} :
    v ∈ c.vars ↔ ∃ l ∈ c, l.var = v := by
  simp [Clause.vars, List.mem_map]

/-- If `l ∈ c` then `l.var ∈ c.vars`. -/
theorem var_mem_vars {c : Clause} {l : Lit} (hl : l ∈ c) : l.var ∈ c.vars :=
  mem_vars_iff.mpr ⟨l, hl, rfl⟩

/-- Reflexivity of `Clause.Subset`. -/
theorem Clause.subset_refl (A : Clause) : Clause.Subset A A := fun _ h => h

/-- Transitivity of `Clause.Subset`. -/
theorem Clause.subset_trans {A B C : Clause}
    (h1 : Clause.Subset A B) (h2 : Clause.Subset B C) : Clause.Subset A C :=
  fun l hl => h2 l (h1 l hl)

/-- Reflexivity of `Clause.Eqv`. -/
theorem Clause.eqv_refl (A : Clause) : Clause.Eqv A A := fun _ => Iff.rfl

/-- Symmetry of `Clause.Eqv`. -/
theorem Clause.eqv_symm {A B : Clause} (h : Clause.Eqv A B) : Clause.Eqv B A :=
  fun l => (h l).symm

/-- Transitivity of `Clause.Eqv`. -/
theorem Clause.eqv_trans {A B C : Clause}
    (h1 : Clause.Eqv A B) (h2 : Clause.Eqv B C) : Clause.Eqv A C :=
  fun l => (h1 l).trans (h2 l)

/-- Antisymmetry between `Subset` and `Eqv`. -/
theorem Clause.eqv_iff_subset {A B : Clause} :
    Clause.Eqv A B ↔ Clause.Subset A B ∧ Clause.Subset B A := by
  constructor
  · intro h; exact ⟨fun l hl => (h l).mp hl, fun l hl => (h l).mpr hl⟩
  · rintro ⟨h1, h2⟩ l; exact ⟨h1 l, h2 l⟩

/-- Empty clause has only empty subclauses. -/
theorem Clause.subset_nil_iff {A : Clause} : Clause.Subset A [] ↔ A = [] := by
  constructor
  · intro h
    cases A with
    | nil => rfl
    | cons l _ => exact absurd (h l (by simp)) (by simp)
  · rintro rfl; exact Clause.subset_refl []

/-- Decidable Boolean check for `Clause.Subset A B`. -/
def Clause.subsetb (A B : Clause) : Bool :=
  A.all (fun l => B.contains l)

/-- Decidable Boolean check for `Clause.Eqv A B`. -/
def Clause.eqvb (A B : Clause) : Bool :=
  A.subsetb B && B.subsetb A

/-- Soundness and completeness of `Clause.subsetb`. -/
theorem Clause.subsetb_eq_true_iff {A B : Clause} :
    A.subsetb B = true ↔ Clause.Subset A B := by
  dsimp only [Clause.subsetb, Clause.Subset]
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_iff]

/-- Soundness and completeness of `Clause.eqvb`. -/
theorem Clause.eqvb_eq_true_iff {A B : Clause} :
    A.eqvb B = true ↔ Clause.Eqv A B := by
  dsimp only [Clause.eqvb]
  rw [Bool.and_eq_true, Clause.subsetb_eq_true_iff, Clause.subsetb_eq_true_iff, Clause.eqv_iff_subset]

/-- Boolean evaluation of a clause (disjunction of its literals). -/
def Clause.eval (ρ : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval ρ)

/-- A clause evaluates to `true` iff some member literal evaluates to `true`. -/
theorem Clause.eval_eq_true_iff {ρ : Nat → Bool} {c : Clause} :
    c.eval ρ = true ↔ ∃ l ∈ c, l.eval ρ = true := by
  simp [Clause.eval, List.any_eq_true]

/-- Evaluation invariance under `Clause.Eqv`. -/
theorem Clause.eval_of_eqv {ρ : Nat → Bool} {A B : Clause} (h : Clause.Eqv A B) :
    A.eval ρ = B.eval ρ := by
  cases ha : A.eval ρ <;> cases hb : B.eval ρ
  · rfl
  · rw [Clause.eval_eq_true_iff] at hb
    obtain ⟨l, hl, hlt⟩ := hb
    have hta : A.eval ρ = true := Clause.eval_eq_true_iff.mpr ⟨l, (h l).mpr hl, hlt⟩
    rw [ha] at hta; contradiction
  · rw [Clause.eval_eq_true_iff] at ha
    obtain ⟨l, hl, hlt⟩ := ha
    have htb : B.eval ρ = true := Clause.eval_eq_true_iff.mpr ⟨l, (h l).mp hl, hlt⟩
    rw [hb] at htb; contradiction
  · rfl

/-- Evaluation monotonicity under `Clause.Subset`. -/
theorem Clause.eval_mono {ρ : Nat → Bool} {A B : Clause}
    (hsub : Clause.Subset A B) (ha : A.eval ρ = true) : B.eval ρ = true := by
  obtain ⟨l, hl, hlt⟩ := Clause.eval_eq_true_iff.mp ha
  exact Clause.eval_eq_true_iff.mpr ⟨l, hsub l hl, hlt⟩

/-- Embed a single literal as a `BForm` from `PNP.FregeTreeAndDepthCore`. -/
def Lit.toBForm (l : Lit) : BForm :=
  if l.pos then .var l.var else .neg (.var l.var)

/-- Agreement between `Lit.toBForm` and `Lit.eval`. -/
@[simp] theorem bEval_litToBForm (ρ : Nat → Bool) (l : Lit) :
    l.toBForm.bEval ρ = l.eval ρ := by
  cases l with
  | mk v p => cases p <;> simp [Lit.toBForm, Lit.eval, BForm.bEval]

/-- Embed a clause as a right-nested disjunction of `BForm` literals. -/
def clauseToBForm : Clause → BForm
  | [] => .bot
  | l :: ls => .or l.toBForm (clauseToBForm ls)

/-- Agreement between `clauseToBForm` and `Clause.eval`. -/
@[simp] theorem bEval_clauseToBForm (ρ : Nat → Bool) (c : Clause) :
    (clauseToBForm c).bEval ρ = c.eval ρ := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    dsimp only [clauseToBForm, BForm.bEval, Clause.eval, List.any_cons]
    rw [bEval_litToBForm, ih]
    rfl

/-- Embed a CNF clause list as a right-nested conjunction of `BForm` clauses. -/
def cnfToBForm : List Clause → BForm
  | [] => .top
  | c :: cs => .and (clauseToBForm c) (cnfToBForm cs)

/-- Agreement between `cnfToBForm` and `List.all (Clause.eval ρ)`. -/
@[simp] theorem bEval_cnfToBForm (ρ : Nat → Bool) (Γ : List Clause) :
    (cnfToBForm Γ).bEval ρ = Γ.all (Clause.eval ρ) := by
  induction Γ with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [cnfToBForm, BForm.bEval, List.all_cons]
    rw [bEval_clauseToBForm, ih]

/-- Unsatisfiability of a CNF clause list guarantees `(cnfToBForm Γ).neg.IsTautology`. -/
theorem cnf_unsat_implies_bForm_neg_taut {Γ : List Clause}
    (hunsat : ∀ ρ : Nat → Bool, ∃ c ∈ Γ, c.eval ρ = false) :
    (cnfToBForm Γ).neg.IsTautology := by
  intro ρ
  dsimp only [BForm.bEval]
  rw [bEval_cnfToBForm]
  obtain ⟨c, hc, hcf⟩ := hunsat ρ
  cases hall : Γ.all (Clause.eval ρ)
  · rfl
  · rw [List.all_eq_true] at hall
    have := hall c hc
    rw [hcf] at this
    contradiction

/-! ## Section 2: Stone DAGs (`Def. 1.2`) and `Stone(G, m)` Clause Set -/

/-- `1`-based integer list `[1, ..., m]`. -/
def range1 (m : Nat) : List Nat :=
  (List.range m).map (· + 1)

/-- Membership in `range1 m` characterizes `1 ≤ x ∧ x ≤ m`. -/
@[simp] theorem mem_range1 {m x : Nat} : x ∈ range1 m ↔ 1 ≤ x ∧ x ≤ m := by
  dsimp only [range1]
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · intro ⟨h1, hm⟩
    exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩

/-- Length of `range1 m` equals `m`. -/
@[simp] theorem length_range1 (m : Nat) : (range1 m).length = m := by
  simp [range1]

/-- A topological DAG `G = (V, E)` for `Stone(G, m)` with `V = {1, ..., N}`,
non-source vertices `{1, ..., n}` (`n < N`), and **distinct** predecessors `pred1 i ≠ pred2 i`
with `i < pred1 i, pred2 i ≤ N` for every non-source vertex `1 ≤ i ≤ n`. -/
structure StoneDAG where
  N : Nat
  n : Nat
  n_lt_N : n < N
  pred1 : Nat → Nat
  pred2 : Nat → Nat
  pred_spec : ∀ i, 1 ≤ i → i ≤ n →
    i < pred1 i ∧ pred1 i ≤ N ∧ i < pred2 i ∧ pred2 i ≤ N ∧ pred1 i ≠ pred2 i

/-- Every `StoneDAG` has at least one vertex (`1 ≤ N`). -/
theorem StoneDAG.N_pos (G : StoneDAG) : 1 ≤ G.N :=
  Nat.lt_of_le_of_lt (Nat.zero_le G.n) G.n_lt_N

/-- Vertex-pebbling clause `⋁_{j=1}^m p_{i,j}` for vertex `i`. -/
def stoneVertexClause (m i : Nat) : Clause :=
  (range1 m).map (pLit i)

/-- Source-coloring clause `¬p_{i,j} ∨ r_j` for source `i > n` and stone `j`. -/
def stoneSourceClause (i j : Nat) : Clause :=
  [npLit i j, rLit j]

/-- Sink-non-red clause `¬p_{1,j} ∨ ¬r_j` for stone `j`. -/
def stoneSinkClause (j : Nat) : Clause :=
  [npLit 1 j, nrLit j]

/-- Induction clause `¬p_{i',j'} ∨ ¬r_{j'} ∨ ¬p_{i'',j''} ∨ ¬r_{j''} ∨ ¬p_{i,j} ∨ r_j`. -/
def stoneIndClause (G : StoneDAG) (i j' j'' j : Nat) : Clause :=
  [npLit (G.pred1 i) j', nrLit j', npLit (G.pred2 i) j'', nrLit j'', npLit i j, rLit j]

/-- Symmetric induction clause ordering `(pred2, pred1)` (set-equivalent to `stoneIndClause`). -/
theorem stoneIndClause_swap_eqv (G : StoneDAG) (i j' j'' j : Nat) :
    Clause.Eqv
      [npLit (G.pred2 i) j'', nrLit j'', npLit (G.pred1 i) j', nrLit j', npLit i j, rLit j]
      (stoneIndClause G i j' j'' j) := by
  intro l
  dsimp only [stoneIndClause]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h | h) <;> simp [h]
  · rintro (h | h | h | h | h | h) <;> simp [h]

/-- All vertex clauses `⋁_{j=1}^m p_{i,j}` for `1 ≤ i ≤ N`. -/
def stoneVertexClauses (G : StoneDAG) (m : Nat) : List Clause :=
  (range1 G.N).map (stoneVertexClause m)

/-- All source clauses `¬p_{i,j} ∨ r_j` for `n + 1 ≤ i ≤ N`, `1 ≤ j ≤ m`. -/
def stoneSourceClauses (G : StoneDAG) (m : Nat) : List Clause :=
  ((range1 G.N).filter (fun i => decide (G.n < i))).flatMap fun i =>
    (range1 m).map (stoneSourceClause i)

/-- All sink clauses `¬p_{1,j} ∨ ¬r_j` for `1 ≤ j ≤ m`. -/
def stoneSinkClauses (m : Nat) : List Clause :=
  (range1 m).map stoneSinkClause

/-- All induction clauses for `1 ≤ i ≤ n` and `j', j'', j ∈ {1, ..., m}` with `j ∉ {j', j''}`. -/
def stoneIndClauses (G : StoneDAG) (m : Nat) : List Clause :=
  (range1 G.n).flatMap fun i =>
    (range1 m).flatMap fun j' =>
      (range1 m).flatMap fun j'' =>
        ((range1 m).filter (fun j => decide (j ≠ j' ∧ j ≠ j''))).map fun j =>
          stoneIndClause G i j' j'' j

/-- The complete CNF clause list `Stone(G, m)`. -/
def stoneClauses (G : StoneDAG) (m : Nat) : List Clause :=
  stoneVertexClauses G m ++ stoneSourceClauses G m ++ stoneSinkClauses m ++ stoneIndClauses G m

/-- Vertex clauses belong to `stoneClauses G m`. -/
theorem stoneVertexClause_mem {G : StoneDAG} {m i : Nat} (hi1 : 1 ≤ i) (hiN : i ≤ G.N) :
    stoneVertexClause m i ∈ stoneClauses G m := by
  dsimp only [stoneClauses, stoneVertexClauses]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨i, mem_range1.mpr ⟨hi1, hiN⟩, rfl⟩

/-- Source clauses belong to `stoneClauses G m`. -/
theorem stoneSourceClause_mem {G : StoneDAG} {m i j : Nat}
    (hin : G.n < i) (hiN : i ≤ G.N) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    stoneSourceClause i j ∈ stoneClauses G m := by
  dsimp only [stoneClauses, stoneSourceClauses]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, ?_, List.mem_map.mpr ⟨j, mem_range1.mpr ⟨hj1, hjm⟩, rfl⟩⟩
  exact List.mem_filter.mpr ⟨mem_range1.mpr ⟨by omega, hiN⟩, decide_eq_true hin⟩

/-- Sink clauses belong to `stoneClauses G m`. -/
theorem stoneSinkClause_mem {G : StoneDAG} {m j : Nat} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    stoneSinkClause j ∈ stoneClauses G m := by
  dsimp only [stoneClauses, stoneSinkClauses]
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨j, mem_range1.mpr ⟨hj1, hjm⟩, rfl⟩

/-- Induction clauses belong to `stoneClauses G m`. -/
theorem stoneIndClause_mem {G : StoneDAG} {m i j' j'' j : Nat}
    (hi1 : 1 ≤ i) (hin : i ≤ G.n)
    (hj'1 : 1 ≤ j') (hj'm : j' ≤ m)
    (hj''1 : 1 ≤ j'') (hj''m : j'' ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hne1 : j ≠ j') (hne2 : j ≠ j'') :
    stoneIndClause G i j' j'' j ∈ stoneClauses G m := by
  dsimp only [stoneClauses, stoneIndClauses]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, mem_range1.mpr ⟨hi1, hin⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨j', mem_range1.mpr ⟨hj'1, hj'm⟩, ?_⟩
  refine List.mem_flatMap.mpr ⟨j'', mem_range1.mpr ⟨hj''1, hj''m⟩, ?_⟩
  refine List.mem_map.mpr ⟨j, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨mem_range1.mpr ⟨hj1, hjm⟩, decide_eq_true ⟨hne1, hne2⟩⟩

/-- Boundary observation (`[BK14-E1]`): for `m = 1`, `Stone(G, 1)` contains zero induction clauses. -/
theorem stoneIndClauses_empty_of_m_one (G : StoneDAG) :
    stoneIndClauses G 1 = [] := by
  dsimp only [stoneIndClauses, range1]
  simp

/-- Semantic unsatisfiability of `Stone(G, m)` for all `m ≥ 0`. -/
theorem stoneClauses_unsat (G : StoneDAG) (m : Nat) (ρ : Nat → Bool) :
    ∃ c ∈ stoneClauses G m, c.eval ρ = false := by
  classical
  by_cases hall : ∀ c ∈ stoneClauses G m, c.eval ρ = true
  · exfalso
    let rec hred (d : Nat) (i : Nat) (hd : G.N - i = d) (hi1 : 1 ≤ i) (hiN : i ≤ G.N) :
        ∃ j ∈ range1 m, ρ (StoneVar.p i j).toNat = true ∧ ρ (StoneVar.r j).toNat = true := by
      have hvc := hall (stoneVertexClause m i) (stoneVertexClause_mem hi1 hiN)
      obtain ⟨l, hl, hlt⟩ := Clause.eval_eq_true_iff.mp hvc
      dsimp only [stoneVertexClause] at hl
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
      obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
      have hp_true : ρ (StoneVar.p i j).toNat = true := by
        simpa [pLit, Lit.eval] using hlt
      by_cases hin : i ≤ G.n
      · obtain ⟨hgt1, hle1, hgt2, hle2, _⟩ := G.pred_spec i hi1 hin
        obtain ⟨j', hj', hp1, hr1⟩ :=
          hred (G.N - G.pred1 i) (G.pred1 i) rfl (by omega) hle1
        obtain ⟨j'', hj'', hp2, hr2⟩ :=
          hred (G.N - G.pred2 i) (G.pred2 i) rfl (by omega) hle2
        obtain ⟨hj'1, hj'm⟩ := mem_range1.mp hj'
        obtain ⟨hj''1, hj''m⟩ := mem_range1.mp hj''
        by_cases heq1 : j = j'
        · exact ⟨j, hj, hp_true, heq1 ▸ hr1⟩
        · by_cases heq2 : j = j''
          · exact ⟨j, hj, hp_true, heq2 ▸ hr2⟩
          · have hind := hall (stoneIndClause G i j' j'' j)
              (stoneIndClause_mem hi1 hin hj'1 hj'm hj''1 hj''m hj1 hjm heq1 heq2)
            obtain ⟨l', hl', hl't⟩ := Clause.eval_eq_true_iff.mp hind
            dsimp only [stoneIndClause] at hl'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
            rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl
            · simp [npLit, Lit.eval] at hl't; rw [hp1] at hl't; contradiction
            · simp [nrLit, Lit.eval] at hl't; rw [hr1] at hl't; contradiction
            · simp [npLit, Lit.eval] at hl't; rw [hp2] at hl't; contradiction
            · simp [nrLit, Lit.eval] at hl't; rw [hr2] at hl't; contradiction
            · simp [npLit, Lit.eval] at hl't; rw [hp_true] at hl't; contradiction
            · exact ⟨j, hj, hp_true, by simpa [rLit, Lit.eval] using hl't⟩
      · have hsc := hall (stoneSourceClause i j)
          (stoneSourceClause_mem (by omega) hiN hj1 hjm)
        obtain ⟨l', hl', hl't⟩ := Clause.eval_eq_true_iff.mp hsc
        dsimp only [stoneSourceClause] at hl'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl
        · simp [npLit, Lit.eval] at hl't; rw [hp_true] at hl't; contradiction
        · exact ⟨j, hj, hp_true, by simpa [rLit, Lit.eval] using hl't⟩
    termination_by d
    decreasing_by all_goals omega
    obtain ⟨j, hj, hp1, hr1⟩ := hred (G.N - 1) 1 rfl (Nat.le_refl 1) G.N_pos
    obtain ⟨hj1, hjm⟩ := mem_range1.mp hj
    have hsink := hall (stoneSinkClause j) (stoneSinkClause_mem hj1 hjm)
    obtain ⟨l', hl', hl't⟩ := Clause.eval_eq_true_iff.mp hsink
    dsimp only [stoneSinkClause] at hl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · simp [npLit, Lit.eval] at hl't; rw [hp1] at hl't; contradiction
    · simp [nrLit, Lit.eval] at hl't; rw [hr1] at hl't; contradiction
  · exact exists_false_of_not_all hall

/-! ## Section 3: Resolution Trees (`ResTree`), `regRTL`, `regWRTL`, `PoolRes`, and `regRTI` -/

/-- Three kinds of resolution inference rule (`Def. 1.3`). -/
inductive ResRule where
  | strict
  | wres
  | degen
  deriving DecidableEq, Repr

/-- Four tree-like resolution proof systems with postorder learned clauses (`Def. 1.7`, `Def. 1.9`). -/
inductive ProofMode where
  | regRTL
  | regWRTL
  | pool
  | regRTI
  deriving DecidableEq, Repr

/-- Underlying resolution inference rule for each proof mode. -/
def ProofMode.rule : ProofMode → ResRule
  | .regRTL => .strict
  | .regWRTL => .wres
  | .pool => .degen
  | .regRTI => .strict

/-- Binary resolution derivation tree with explicit axiom leaves, lemma leaves, and internal
resolution nodes labeled by pivot literal and conclusion clause. -/
inductive ResTree where
  | axiomLeaf (c : Clause)
  | lemmaLeaf (c : Clause)
  | node (pivot : Lit) (c : Clause) (left right : ResTree)
  deriving DecidableEq, Repr

/-- Clause labeling the root of a `ResTree`. -/
def ResTree.root : ResTree → Clause
  | .axiomLeaf c => c
  | .lemmaLeaf c => c
  | .node _ c _ _ => c

/-- Total number of nodes (leaves + internal nodes) in a `ResTree` (`Def. 1.4`). -/
def ResTree.size : ResTree → Nat
  | .axiomLeaf _ => 1
  | .lemmaLeaf _ => 1
  | .node _ _ l r => 1 + l.size + r.size

/-- Number of internal nodes in a `ResTree`. -/
def ResTree.internalCount : ResTree → Nat
  | .axiomLeaf _ => 0
  | .lemmaLeaf _ => 0
  | .node _ _ l r => 1 + l.internalCount + r.internalCount

/-- Number of leaves in a `ResTree`. -/
def ResTree.leafCount : ResTree → Nat
  | .axiomLeaf _ => 1
  | .lemmaLeaf _ => 1
  | .node _ _ l r => l.leafCount + r.leafCount

/-- Every `ResTree` satisfies `size = 2 * internalCount + 1`. -/
theorem ResTree.size_eq_two_mul_internal_add_one (t : ResTree) :
    t.size = 2 * t.internalCount + 1 := by
  induction t with
  | axiomLeaf _ => rfl
  | lemmaLeaf _ => rfl
  | node _ _ l r ihl ihr =>
    dsimp only [ResTree.size, ResTree.internalCount]
    omega

/-- Whether a `ResTree` is a leaf (axiom or lemma). -/
def ResTree.isLeaf : ResTree → Bool
  | .axiomLeaf _ => true
  | .lemmaLeaf _ => true
  | .node _ _ _ _ => false

/-- Whether a `ResTree` is an input subderivation (`Def. 1.9`): every internal inference has
at least one leaf child (axiom or lemma). -/
def ResTree.isInputDeriv : ResTree → Bool
  | .axiomLeaf _ => true
  | .lemmaLeaf _ => true
  | .node _ _ l r => (l.isLeaf && r.isInputDeriv) || (r.isLeaf && l.isInputDeriv)

/-- Any `1`-step tree whose both children are leaves is an input subderivation. -/
theorem ResTree.isInputDeriv_of_leaves {x : Lit} {c : Clause} {l r : ResTree}
    (hl : l.isLeaf = true) (hr : r.isLeaf = true) :
    (ResTree.node x c l r).isInputDeriv = true := by
  have hri : r.isInputDeriv = true := by
    cases r <;> simp_all [ResTree.isLeaf, ResTree.isInputDeriv]
  simp [ResTree.isInputDeriv, hl, hri]

/-- Raw resolvent list `(A \ {x}) ∪ (B \ {x.neg})`. -/
def resolventList (x : Lit) (A B : Clause) : Clause :=
  A.filter (fun u => decide (u ≠ x)) ++ B.filter (fun u => decide (u ≠ x.neg))

/-- Membership characterization for `resolventList`. -/
theorem mem_resolventList_iff {x l : Lit} {A B : Clause} :
    l ∈ resolventList x A B ↔ (l ∈ A ∧ l ≠ x) ∨ (l ∈ B ∧ l ≠ x.neg) := by
  dsimp only [resolventList]
  simp [List.mem_append, List.mem_filter]

/-- Degenerate resolution output clause (`Def. 1.3`). -/
def degenResClause (x : Lit) (A B : Clause) : Clause :=
  if A.contains x then
    if B.contains x.neg then resolventList x A B else B
  else A

/-- Membership characterization for `degenResClause` when `A' ⊆ A` and `B' ⊆ B`. -/
theorem degenResClause_subset_wres {x : Lit} {A A' B B' C : Clause}
    (hA : Clause.Subset A' A) (hB : Clause.Subset B' B)
    (hC : Clause.Eqv C (resolventList x A B)) :
    Clause.Subset (degenResClause x A' B') C := by
  intro l hl
  apply (hC l).mpr
  rw [mem_resolventList_iff]
  dsimp only [degenResClause] at hl
  by_cases hxa : A'.contains x = true
  · rw [ite_true_of hxa] at hl
    by_cases hxb : B'.contains x.neg = true
    · rw [ite_true_of hxb] at hl
      rw [mem_resolventList_iff] at hl
      rcases hl with ⟨hlA, hne⟩ | ⟨hlB, hne⟩
      · exact Or.inl ⟨hA l hlA, hne⟩
      · exact Or.inr ⟨hB l hlB, hne⟩
    · rw [ite_false_of hxb] at hl
      have hnb' : x.neg ∉ B' := by simpa [List.contains_eq_mem] using hxb
      exact Or.inr ⟨hB l hl, fun heq => hnb' (heq ▸ hl)⟩
  · rw [ite_false_of hxa] at hl
    have hna' : x ∉ A' := by simpa [List.contains_eq_mem] using hxa
    exact Or.inl ⟨hA l hl, fun heq => hna' (heq ▸ hl)⟩

/-- Resolution inference validity predicate for `ResRule` (`Def. 1.3`). -/
def ValidRule (rule : ResRule) (x : Lit) (A B C : Clause) : Prop :=
  x.neg ∉ A ∧ x ∉ B ∧
  match rule with
  | .strict => x ∈ A ∧ x.neg ∈ B ∧ Clause.Eqv C (resolventList x A B)
  | .wres => Clause.Eqv C (resolventList x A B)
  | .degen =>
    if x ∈ A then
      if x.neg ∈ B then Clause.Eqv C (resolventList x A B)
      else Clause.Eqv C B
    else if x.neg ∈ B then Clause.Eqv C A
    else Clause.Eqv C A ∨ Clause.Eqv C B

/-- Boolean checker for `ValidRule`. -/
def validRuleBool (rule : ResRule) (x : Lit) (A B C : Clause) : Bool :=
  !(A.contains x.neg) && !(B.contains x) &&
  match rule with
  | .strict => A.contains x && B.contains x.neg && C.eqvb (resolventList x A B)
  | .wres => C.eqvb (resolventList x A B)
  | .degen =>
    if A.contains x then
      if B.contains x.neg then C.eqvb (resolventList x A B) else C.eqvb B
    else if B.contains x.neg then C.eqvb A
    else C.eqvb A || C.eqvb B

/-- Equivalence between `validRuleBool` and `ValidRule`. -/
theorem validRuleBool_eq_true_iff {rule : ResRule} {x : Lit} {A B C : Clause} :
    validRuleBool rule x A B C = true ↔ ValidRule rule x A B C := by
  dsimp only [validRuleBool, ValidRule]
  cases rule with
  | strict =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, decide_eq_true_eq, Clause.eqvb_eq_true_iff, and_assoc]
  | wres =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, Clause.eqvb_eq_true_iff, and_assoc]
  | degen =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    by_cases ha : x ∈ A <;> by_cases hb : x.neg ∈ B <;>
      simp [ha, hb, Clause.eqvb_eq_true_iff, Bool.or_eq_true, and_assoc]

/-- Soundness of all three resolution rules (`strict`, `wres`, `degen`). -/
theorem ValidRule.sound {rule : ResRule} {x : Lit} {A B C : Clause} {ρ : Nat → Bool}
    (hv : ValidRule rule x A B C) (hA : A.eval ρ = true) (hB : B.eval ρ = true) :
    C.eval ρ = true := by
  have hres : (resolventList x A B).eval ρ = true := by
    cases hx : x.eval ρ
    · obtain ⟨l, hl, hlt⟩ := Clause.eval_eq_true_iff.mp hA
      have hne : l ≠ x := fun heq => by subst heq; rw [hx] at hlt; contradiction
      exact Clause.eval_eq_true_iff.mpr ⟨l, mem_resolventList_iff.mpr (Or.inl ⟨hl, hne⟩), hlt⟩
    · obtain ⟨l, hl, hlt⟩ := Clause.eval_eq_true_iff.mp hB
      have hxn : x.neg.eval ρ = false := by simp [hx]
      have hne : l ≠ x.neg := fun heq => by subst heq; rw [hxn] at hlt; contradiction
      exact Clause.eval_eq_true_iff.mpr ⟨l, mem_resolventList_iff.mpr (Or.inr ⟨hl, hne⟩), hlt⟩
  rcases hv with ⟨_, _, hm⟩
  cases rule with
  | strict =>
    obtain ⟨_, _, hC⟩ := hm
    exact (Clause.eval_of_eqv hC).trans hres
  | wres =>
    exact (Clause.eval_of_eqv hm).trans hres
  | degen =>
    dsimp only at hm
    split at hm
    · split at hm
      · exact (Clause.eval_of_eqv hm).trans hres
      · exact (Clause.eval_of_eqv hm).trans hB
    · split at hm
      · exact (Clause.eval_of_eqv hm).trans hA
      · rcases hm with hC | hC
        · exact (Clause.eval_of_eqv hC).trans hA
        · exact (Clause.eval_of_eqv hC).trans hB

/-- Any strict resolution step is also valid under `wres` and `degen`. -/
theorem ValidRule.of_strict {rule : ResRule} {x : Lit} {A B C : Clause}
    (hs : ValidRule .strict x A B C) : ValidRule rule x A B C := by
  obtain ⟨hna, hnb, ha, hb, hC⟩ := hs
  refine ⟨hna, hnb, ?_⟩
  cases rule with
  | strict => exact ⟨ha, hb, hC⟩
  | wres => exact hC
  | degen => simp [ha, hb, hC]

/-- Regularity along every root-to-leaf path, forbidding variables in `banned` (`Def. 1.5`). -/
def ResTree.IsRegularFrom (banned : List Nat) : ResTree → Prop
  | .axiomLeaf _ => True
  | .lemmaLeaf _ => True
  | .node piv _ l r =>
    piv.var ∉ banned ∧ l.IsRegularFrom (piv.var :: banned) ∧ r.IsRegularFrom (piv.var :: banned)

/-- Decidable Boolean check for `ResTree.IsRegularFrom`. -/
def ResTree.isRegularFromBool (banned : List Nat) : ResTree → Bool
  | .axiomLeaf _ => true
  | .lemmaLeaf _ => true
  | .node piv _ l r =>
    !(banned.contains piv.var) &&
      l.isRegularFromBool (piv.var :: banned) &&
      r.isRegularFromBool (piv.var :: banned)

/-- Equivalence between `isRegularFromBool` and `IsRegularFrom`. -/
theorem ResTree.isRegularFromBool_eq_true_iff (banned : List Nat) (t : ResTree) :
    t.isRegularFromBool banned = true ↔ t.IsRegularFrom banned := by
  induction t generalizing banned with
  | axiomLeaf _ => simp [ResTree.isRegularFromBool, ResTree.IsRegularFrom]
  | lemmaLeaf _ => simp [ResTree.isRegularFromBool, ResTree.IsRegularFrom]
  | node piv c l r ihl ihr =>
    dsimp only [ResTree.isRegularFromBool, ResTree.IsRegularFrom]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    rw [ihl, ihr, and_assoc]

/-- Monotonicity of regularity when shrinking `banned`. -/
theorem ResTree.IsRegularFrom.mono {b₁ b₂ : List Nat} {t : ResTree}
    (hsub : ∀ v, v ∈ b₁ → v ∈ b₂) (hreg : t.IsRegularFrom b₂) : t.IsRegularFrom b₁ := by
  induction t generalizing b₁ b₂ with
  | axiomLeaf _ => trivial
  | lemmaLeaf _ => trivial
  | node piv c l r ihl ihr =>
    obtain ⟨hpiv, hl, hr⟩ := hreg
    refine ⟨fun h => hpiv (hsub _ h), ?_, ?_⟩
    · exact ihl (fun v hv => by simp at hv ⊢; rcases hv with rfl | hv; exact Or.inl rfl; exact Or.inr (hsub _ hv)) hl
    · exact ihr (fun v hv => by simp at hv ⊢; rcases hv with rfl | hv; exact Or.inl rfl; exact Or.inr (hsub _ hv)) hr

/-- Regularity for a derivation of `t.root` (`Def. 1.5`): no variable in `t.root` is resolved
on in `t`, and no variable is resolved on twice along any path. -/
def ResTree.IsRegularDeriv (t : ResTree) : Prop :=
  t.IsRegularFrom t.root.vars

/-- List of all pivot variables occurring in a `ResTree`. -/
def ResTree.resolvedVars : ResTree → List Nat
  | .axiomLeaf _ => []
  | .lemmaLeaf _ => []
  | .node piv _ l r => piv.var :: (l.resolvedVars ++ r.resolvedVars)

/-- `IsRegularFrom banned` holds directly if `t.IsRegularFrom b₁` and every pivot variable
in `t.resolvedVars` that belongs to `b₂` also belongs to `b₁`. -/
theorem ResTree.isRegularFrom_of_resolvedVars {b₁ b₂ : List Nat} {t : ResTree}
    (hreg : t.IsRegularFrom b₁)
    (hsub : ∀ v ∈ t.resolvedVars, v ∈ b₂ → v ∈ b₁) :
    t.IsRegularFrom b₂ := by
  induction t generalizing b₁ b₂ with
  | axiomLeaf _ => trivial
  | lemmaLeaf _ => trivial
  | node piv c l r ihl ihr =>
    obtain ⟨hpiv, hl, hr⟩ := hreg
    refine ⟨fun h => hpiv (hsub piv.var (by simp [ResTree.resolvedVars]) h), ?_, ?_⟩
    · apply ihl hl
      intro v hv hmem
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (hsub v (by simp [ResTree.resolvedVars, hv]) hmem)
    · apply ihr hr
      intro v hv hmem
      simp only [List.mem_cons] at hmem ⊢
      rcases hmem with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (hsub v (by simp [ResTree.resolvedVars, hv]) hmem)

/-- If every pivot variable in `t` avoids `banned`, and `t.IsRegularFrom []` holds, then
`t.IsRegularFrom banned` holds. -/
theorem ResTree.isRegularFrom_of_disjoint {banned : List Nat} {t : ResTree}
    (hreg : t.IsRegularFrom [])
    (hdisj : ∀ v ∈ t.resolvedVars, v ∉ banned) :
    t.IsRegularFrom banned :=
  ResTree.isRegularFrom_of_resolvedVars hreg (fun v hv hmem => absurd hmem (hdisj v hv))

/-- Clauses learned strictly inside `t` in postorder (`Def. 1.10`): every derived clause for
`regRTL`/`regWRTL`/`pool`, and every input-subderived clause for `regRTI`. -/
def ResTree.learnedClauses (mode : ProofMode) (t : ResTree) : List Clause :=
  match t with
  | .axiomLeaf _ => []
  | .lemmaLeaf _ => []
  | .node _ c l r =>
    let rest := r.learnedClauses mode ++ l.learnedClauses mode
    match mode with
    | .regRTI => if t.isInputDeriv then c :: rest else rest
    | _ => c :: rest

/-- Prepending `t.learnedClauses mode` to `learnedIn` yields all clauses available after `t`. -/
def ResTree.postorderLearned (mode : ProofMode) (t : ResTree) (learnedIn : List Clause) :
    List Clause :=
  t.learnedClauses mode ++ learnedIn

/-- Every member of `learnedIn` remains in `t.postorderLearned mode learnedIn`. -/
theorem ResTree.mem_postorderLearned_of_mem {mode : ProofMode} {t : ResTree}
    {learnedIn : List Clause} {d : Clause} (hd : d ∈ learnedIn) :
    d ∈ t.postorderLearned mode learnedIn :=
  List.mem_append_right _ hd

/-- Every member of `t.learnedClauses mode` is in `t.postorderLearned mode learnedIn`. -/
theorem ResTree.mem_postorderLearned_of_learned {mode : ProofMode} {t : ResTree}
    {learnedIn : List Clause} {d : Clause} (hd : d ∈ t.learnedClauses mode) :
    d ∈ t.postorderLearned mode learnedIn :=
  List.mem_append_left _ hd

/-- Left-child learned clauses remain in a node's learned clauses. -/
theorem ResTree.mem_learnedClauses_left {mode : ProofMode} {p : Lit} {c : Clause}
    {l r : ResTree} {d : Clause} (hd : d ∈ l.learnedClauses mode) :
    d ∈ (ResTree.node p c l r).learnedClauses mode := by
  dsimp only [ResTree.learnedClauses]
  cases mode with
  | regRTI =>
    by_cases hi : (ResTree.node p c l r).isInputDeriv = true
    · simp only [hi, ite_true]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hd)
    · simp only [hi]
      exact List.mem_append_right _ hd
  | _ => exact List.mem_cons_of_mem _ (List.mem_append_right _ hd)

/-- Right-child learned clauses remain in a node's learned clauses. -/
theorem ResTree.mem_learnedClauses_right {mode : ProofMode} {p : Lit} {c : Clause}
    {l r : ResTree} {d : Clause} (hd : d ∈ r.learnedClauses mode) :
    d ∈ (ResTree.node p c l r).learnedClauses mode := by
  dsimp only [ResTree.learnedClauses]
  cases mode with
  | regRTI =>
    by_cases hi : (ResTree.node p c l r).isInputDeriv = true
    · simp only [hi, ite_true]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)
    · simp only [hi]
      exact List.mem_append_left _ hd
  | _ => exact List.mem_cons_of_mem _ (List.mem_append_left _ hd)

/-- Structural derivation validity with pre-existing postorder-learned clauses `learnedIn`. -/
def ResTree.ValidDeriv (mode : ProofMode) (Γ : List Clause) (learnedIn : List Clause) :
    ResTree → Prop
  | .axiomLeaf c => ∃ g ∈ Γ, Clause.Eqv c g
  | .lemmaLeaf c => (∃ g ∈ Γ, Clause.Eqv c g) ∨ (∃ d ∈ learnedIn, Clause.Eqv c d)
  | .node piv c l r =>
    l.ValidDeriv mode Γ learnedIn ∧
    r.ValidDeriv mode Γ (l.postorderLearned mode learnedIn) ∧
    ValidRule mode.rule piv l.root r.root c

/-- Decidable Boolean checker matching `ResTree.ValidDeriv`. -/
def ResTree.validDerivBool (mode : ProofMode) (Γ : List Clause) (learnedIn : List Clause) :
    ResTree → Bool
  | .axiomLeaf c => Γ.any (fun g => c.eqvb g)
  | .lemmaLeaf c => Γ.any (fun g => c.eqvb g) || learnedIn.any (fun d => c.eqvb d)
  | .node piv c l r =>
    l.validDerivBool mode Γ learnedIn &&
    r.validDerivBool mode Γ (l.postorderLearned mode learnedIn) &&
    validRuleBool mode.rule piv l.root r.root c

/-- Soundness and completeness of `validDerivBool` with respect to `ValidDeriv`. -/
theorem ResTree.validDerivBool_eq_true_iff (mode : ProofMode) (Γ learnedIn : List Clause)
    (t : ResTree) :
    t.validDerivBool mode Γ learnedIn = true ↔ t.ValidDeriv mode Γ learnedIn := by
  induction t generalizing learnedIn with
  | axiomLeaf c =>
    simp [ResTree.validDerivBool, ResTree.ValidDeriv, List.any_eq_true, Clause.eqvb_eq_true_iff]
  | lemmaLeaf c =>
    simp [ResTree.validDerivBool, ResTree.ValidDeriv, Bool.or_eq_true, List.any_eq_true,
      Clause.eqvb_eq_true_iff]
  | node piv c l r ihl ihr =>
    dsimp only [ResTree.validDerivBool, ResTree.ValidDeriv]
    simp only [Bool.and_eq_true, validRuleBool_eq_true_iff, and_assoc]
    rw [ihl, ihr]

/-- Monotonicity of `ValidDeriv` under clause-equivalent enlargement of `learnedIn`. -/
theorem ResTree.ValidDeriv.mono {mode : ProofMode} {Γ l₁ l₂ : List Clause} {t : ResTree}
    (hsub : ∀ d ∈ l₁, ∃ d' ∈ l₂, Clause.Eqv d d')
    (hv : t.ValidDeriv mode Γ l₁) : t.ValidDeriv mode Γ l₂ := by
  induction t generalizing l₁ l₂ with
  | axiomLeaf c => exact hv
  | lemmaLeaf c =>
    rcases hv with ⟨g, hg, hcg⟩ | ⟨d, hd, hcd⟩
    · exact Or.inl ⟨g, hg, hcg⟩
    · obtain ⟨d', hd', hdd'⟩ := hsub d hd
      exact Or.inr ⟨d', hd', Clause.eqv_trans hcd hdd'⟩
  | node piv c l r ihl ihr =>
    obtain ⟨hl, hr, hrule⟩ := hv
    refine ⟨ihl hsub hl, ihr ?_ hr, hrule⟩
    intro d hd
    dsimp only [ResTree.postorderLearned] at hd ⊢
    rcases List.mem_append.mp hd with hdl | hdl
    · exact ⟨d, List.mem_append_left _ hdl, Clause.eqv_refl d⟩
    · obtain ⟨d', hd', hdd'⟩ := hsub d hdl
      exact ⟨d', List.mem_append_right _ hd', hdd'⟩

/-- Full proof-system validity for deriving clause `C` in system `mode`:
valid derivation from `[]` learned clauses, regular from `C.vars`, and `t.root ≈ C`. -/
def IsProofOf (mode : ProofMode) (Γ : List Clause) (t : ResTree) (C : Clause) : Prop :=
  t.ValidDeriv mode Γ [] ∧ t.IsRegularFrom C.vars ∧ Clause.Eqv t.root C

/-- Complete computable Boolean verifier for `IsProofOf`. -/
def verifyProofBool (mode : ProofMode) (Γ : List Clause) (t : ResTree) (C : Clause) : Bool :=
  t.validDerivBool mode Γ [] && t.isRegularFromBool C.vars && t.root.eqvb C

/-- Equivalence between `verifyProofBool` and `IsProofOf`. -/
theorem verifyProofBool_eq_true_iff {mode : ProofMode} {Γ : List Clause} {t : ResTree}
    {C : Clause} :
    verifyProofBool mode Γ t C = true ↔ IsProofOf mode Γ t C := by
  dsimp only [verifyProofBool, IsProofOf]
  simp only [Bool.and_eq_true, ResTree.validDerivBool_eq_true_iff,
    ResTree.isRegularFromBool_eq_true_iff, Clause.eqvb_eq_true_iff, and_assoc]

/-- `regRTL` refutation / derivation predicate. -/
abbrev IsRegRTL (Γ : List Clause) (t : ResTree) (C : Clause) : Prop :=
  IsProofOf .regRTL Γ t C

/-- `regWRTL` refutation / derivation predicate. -/
abbrev IsRegWRTL (Γ : List Clause) (t : ResTree) (C : Clause) : Prop :=
  IsProofOf .regWRTL Γ t C

/-- Pool resolution refutation / derivation predicate (`Van Gelder 2005`). -/
abbrev IsPoolProof (Γ : List Clause) (t : ResTree) (C : Clause) : Prop :=
  IsProofOf .pool Γ t C

/-- `regRTI` (regular tree-like resolution with input lemmas) predicate (`BHJ08`). -/
abbrev IsRegRTI (Γ : List Clause) (t : ResTree) (C : Clause) : Prop :=
  IsProofOf .regRTI Γ t C

/-- Every clause in `t.learnedClauses mode` is semantically implied by `Γ` whenever `learnedIn`
and `t.ValidDeriv` are sound. -/
private theorem learned_and_root_sound (mode : ProofMode) (Γ : List Clause) (ρ : Nat → Bool)
    (hΓ : ∀ g ∈ Γ, g.eval ρ = true) (learnedIn : List Clause)
    (hL : ∀ d ∈ learnedIn, d.eval ρ = true) (t : ResTree)
    (hv : t.ValidDeriv mode Γ learnedIn) :
    t.root.eval ρ = true ∧ ∀ d ∈ t.learnedClauses mode, d.eval ρ = true := by
  induction t generalizing learnedIn with
  | axiomLeaf c =>
    obtain ⟨g, hg, hcg⟩ := hv
    exact ⟨(Clause.eval_of_eqv hcg).trans (hΓ g hg), by simp [ResTree.learnedClauses]⟩
  | lemmaLeaf c =>
    have hce : c.eval ρ = true := by
      rcases hv with ⟨g, hg, hcg⟩ | ⟨d, hd, hcd⟩
      · exact (Clause.eval_of_eqv hcg).trans (hΓ g hg)
      · exact (Clause.eval_of_eqv hcd).trans (hL d hd)
    exact ⟨hce, by simp [ResTree.learnedClauses]⟩
  | node piv c l r ihl ihr =>
    obtain ⟨hlv, hrv, hrule⟩ := hv
    obtain ⟨hl_eval, hl_learned⟩ := ihl learnedIn hL hlv
    have hL' : ∀ d ∈ l.postorderLearned mode learnedIn, d.eval ρ = true := by
      intro d hd
      rcases List.mem_append.mp hd with hdl | hdin
      · exact hl_learned d hdl
      · exact hL d hdin
    obtain ⟨hr_eval, hr_learned⟩ := ihr (l.postorderLearned mode learnedIn) hL' hrv
    have hc_eval : c.eval ρ = true := hrule.sound hl_eval hr_eval
    refine ⟨hc_eval, ?_⟩
    intro d hd
    dsimp only [ResTree.learnedClauses] at hd
    cases mode with
    | regRTI =>
      by_cases hi : (ResTree.node piv c l r).isInputDeriv = true
      · rw [ite_true_of hi] at hd
        simp only [List.mem_cons, List.mem_append] at hd
        rcases hd with rfl | hdr | hdl
        · exact hc_eval
        · exact hr_learned d hdr
        · exact hl_learned d hdl
      · rw [ite_false_of hi] at hd
        rcases List.mem_append.mp hd with hdr | hdl
        · exact hr_learned d hdr
        · exact hl_learned d hdl
    | _ =>
      simp only [List.mem_cons, List.mem_append] at hd
      rcases hd with rfl | hdr | hdl
      · exact hc_eval
      · exact hr_learned d hdr
      · exact hl_learned d hdl

/-- Soundness of all four resolution proof systems (`regRTL`, `regWRTL`, `pool`, `regRTI`). -/
theorem proof_sound {mode : ProofMode} {Γ : List Clause} {t : ResTree} {C : Clause}
    (hp : IsProofOf mode Γ t C) :
    ∀ ρ : Nat → Bool, (∀ g ∈ Γ, g.eval ρ = true) → C.eval ρ = true := by
  intro ρ hΓ
  obtain ⟨hv, _, hC⟩ := hp
  have hs := (learned_and_root_sound mode Γ ρ hΓ [] (by simp) t hv).1
  exact (Clause.eval_of_eqv (Clause.eqv_symm hC)).trans hs

/-- Any refutation in any of the four proof systems witnesses `(cnfToBForm Γ).neg.IsTautology`. -/
theorem refutation_implies_bForm_neg_taut {mode : ProofMode} {Γ : List Clause} {t : ResTree}
    (hp : IsProofOf mode Γ t []) :
    (cnfToBForm Γ).neg.IsTautology := by
  apply cnf_unsat_implies_bForm_neg_taut
  intro ρ
  by_cases hall : ∀ g ∈ Γ, g.eval ρ = true
  · have hbot := proof_sound hp ρ hall
    simp [Clause.eval] at hbot
  · exact exists_false_of_not_all hall

/-! ## Section 4: Constructive Proposition 1.8 (`regWRTL → PoolRes`) with Topology Preservation -/

/-- Lookup in `lemma_map` up to set-equivalence `Clause.Eqv`: returns the mapped subclause `c'`
if some `(orig, c') ∈ env` satisfies `Clause.Eqv orig c`. -/
def lookupLemmaMap (env : List (Clause × Clause)) (c : Clause) : Option Clause :=
  match env.find? (fun p => p.1.eqvb c) with
  | some p => some p.2
  | none => none

/-- Topology-preserving translator from `regWRTL` to `PoolRes` (`Proposition 1.8`, `[BK14-P2-1]`).
Every internal node keeps both children intact (using degenerate resolution without pruning
degenerate subtrees!) and records `(orig, new)` in `env` (`lemma_map`). -/
def regWRTLToPoolAux : ResTree → List (Clause × Clause) → ResTree × List (Clause × Clause)
  | .axiomLeaf c, env => (.axiomLeaf c, env)
  | .lemmaLeaf c, env =>
    match lookupLemmaMap env c with
    | some c' => (.lemmaLeaf c', env)
    | none => (.lemmaLeaf c, env)
  | .node piv c l r, env =>
    let (l', env₁) := regWRTLToPoolAux l env
    let (r', env₂) := regWRTLToPoolAux r env₁
    let c' := degenResClause piv l'.root r'.root
    (.node piv c' l' r', (c, c') :: env₂)

/-- Top-level translator `regWRTLToPool` (`Proposition 1.8`). -/
def regWRTLToPool (t : ResTree) : ResTree :=
  (regWRTLToPoolAux t []).1

/-- Exact size preservation (`size =`) by topology preservation in `regWRTLToPoolAux`. -/
theorem regWRTLToPoolAux_size (t : ResTree) (env : List (Clause × Clause)) :
    (regWRTLToPoolAux t env).1.size = t.size := by
  induction t generalizing env with
  | axiomLeaf _ => rfl
  | lemmaLeaf c =>
    dsimp only [regWRTLToPoolAux]
    cases lookupLemmaMap env c <;> rfl
  | node piv c l r ihl ihr =>
    dsimp only [regWRTLToPoolAux]
    have h1 := ihl env
    have h2 := ihr (regWRTLToPoolAux l env).2
    dsimp only [ResTree.size]
    omega

/-- Exact size preservation of `regWRTLToPool` (`Proposition 1.8`). -/
theorem regWRTLToPool_size (t : ResTree) : (regWRTLToPool t).size = t.size :=
  regWRTLToPoolAux_size t []

/-- Exact regularity preservation by `regWRTLToPoolAux`. -/
theorem regWRTLToPoolAux_regular (banned : List Nat) (t : ResTree)
    (env : List (Clause × Clause)) :
    t.IsRegularFrom banned → (regWRTLToPoolAux t env).1.IsRegularFrom banned := by
  intro hreg
  induction t generalizing banned env with
  | axiomLeaf _ => trivial
  | lemmaLeaf c =>
    dsimp only [regWRTLToPoolAux]
    cases lookupLemmaMap env c <;> trivial
  | node piv c l r ihl ihr =>
    obtain ⟨hpiv, hl, hr⟩ := hreg
    dsimp only [regWRTLToPoolAux, ResTree.IsRegularFrom]
    exact ⟨hpiv, ihl (piv.var :: banned) env hl, ihr (piv.var :: banned) _ hr⟩

private theorem lookupLemmaMap_spec {env : List (Clause × Clause)} {c c' : Clause}
    (h : lookupLemmaMap env c = some c') :
    ∃ p ∈ env, Clause.Eqv p.1 c ∧ p.2 = c' := by
  dsimp only [lookupLemmaMap] at h
  cases hf : env.find? (fun p => p.1.eqvb c) with
  | none => rw [hf] at h; contradiction
  | some p =>
    rw [hf] at h
    injection h with hp
    have hmem := List.mem_of_find?_eq_some hf
    have heqv := Clause.eqvb_eq_true_iff.mp
      (List.find?_some (p := fun p : Clause × Clause => p.1.eqvb c) hf)
    exact ⟨p, hmem, heqv, hp⟩

private theorem regWRTLToPoolAux_correct (Γ : List Clause) (t : ResTree)
    (learnedOrig learnedPool : List Clause) (env : List (Clause × Clause))
    (hmap_inv : ∀ p ∈ env, Clause.Subset p.2 p.1 ∧ p.2 ∈ learnedPool)
    (hcover : ∀ d ∈ learnedOrig, ∃ p ∈ env, Clause.Eqv p.1 d)
    (hv : t.ValidDeriv .regWRTL Γ learnedOrig) :
    let res := regWRTLToPoolAux t env
    res.1.ValidDeriv .pool Γ learnedPool ∧
    Clause.Subset res.1.root t.root ∧
    (∀ p ∈ res.2, Clause.Subset p.2 p.1 ∧ p.2 ∈ res.1.postorderLearned .pool learnedPool) ∧
    (∀ d ∈ t.postorderLearned .regWRTL learnedOrig, ∃ p ∈ res.2, Clause.Eqv p.1 d) := by
  induction t generalizing learnedOrig learnedPool env with
  | axiomLeaf c =>
    dsimp only [regWRTLToPoolAux, ResTree.root, ResTree.postorderLearned, ResTree.learnedClauses]
    refine ⟨hv, Clause.subset_refl c, ?_, ?_⟩
    · intro p hp; exact hmap_inv p hp
    · intro d hd; exact hcover d hd
  | lemmaLeaf c =>
    dsimp only [regWRTLToPoolAux]
    cases hlkp : lookupLemmaMap env c with
    | some c' =>
      obtain ⟨p, hpmem, hpeqv, rfl⟩ := lookupLemmaMap_spec hlkp
      obtain ⟨hpsub, hpin⟩ := hmap_inv p hpmem
      have hc'sub : Clause.Subset p.2 c :=
        fun l hl => (hpeqv l).mp (hpsub l hl)
      refine ⟨Or.inr ⟨p.2, hpin, Clause.eqv_refl p.2⟩, hc'sub, ?_, ?_⟩
      · intro q hq; exact hmap_inv q hq
      · intro d hd; exact hcover d hd
    | none =>
      rcases hv with ⟨g, hg, hcg⟩ | ⟨d, hd, hcd⟩
      · refine ⟨Or.inl ⟨g, hg, hcg⟩, Clause.subset_refl c, ?_, ?_⟩
        · intro q hq; exact hmap_inv q hq
        · intro q hq; exact hcover q hq
      · exfalso
        obtain ⟨p, hpmem, hpeqv⟩ := hcover d hd
        have hpc : Clause.Eqv p.1 c := Clause.eqv_trans hpeqv (Clause.eqv_symm hcd)
        have hfind : env.find? (fun q => q.1.eqvb c) ≠ none := by
          intro hnone
          have := List.find?_eq_none.mp hnone p hpmem
          rw [Clause.eqvb_eq_true_iff.mpr hpc] at this
          contradiction
        cases hf : env.find? (fun q => q.1.eqvb c) with
        | none => exact hfind hf
        | some q => dsimp only [lookupLemmaMap] at hlkp; rw [hf] at hlkp; contradiction
  | node piv c l r ihl ihr =>
    obtain ⟨hlv, hrv, hrule⟩ := hv
    dsimp only [ProofMode.rule, ValidRule] at hrule
    obtain ⟨hna, hnb, hc_eqv⟩ := hrule
    have recL := ihl learnedOrig learnedPool env hmap_inv hcover hlv
    obtain ⟨hlp, hlsub, hl_inv, hl_cov⟩ := recL
    let resL := regWRTLToPoolAux l env
    have recR := ihr (l.postorderLearned .regWRTL learnedOrig)
      (resL.1.postorderLearned .pool learnedPool) resL.2 hl_inv hl_cov hrv
    obtain ⟨hrp, hrsub, hr_inv, hr_cov⟩ := recR
    let resR := regWRTLToPoolAux r resL.2
    let c' := degenResClause piv resL.1.root resR.1.root
    have hsub_c : Clause.Subset c' c :=
      degenResClause_subset_wres hlsub hrsub hc_eqv
    have hna' : piv.neg ∉ resL.1.root := fun h => hna (hlsub _ h)
    have hnb' : piv ∉ resR.1.root := fun h => hnb (hrsub _ h)
    have hdegen : ValidRule .degen piv resL.1.root resR.1.root c' := by
      refine ⟨hna', hnb', ?_⟩
      dsimp only [c', degenResClause]
      by_cases hxa : resL.1.root.contains piv = true
      · have hxa' : piv ∈ resL.1.root := contains_true_iff_mem.mp hxa
        rw [ite_true_of hxa, ite_true_of hxa']
        by_cases hxb : resR.1.root.contains piv.neg = true
        · have hxb' : piv.neg ∈ resR.1.root := contains_true_iff_mem.mp hxb
          rw [ite_true_of hxb, ite_true_of hxb']; exact Clause.eqv_refl _
        · have hxb' : piv.neg ∉ resR.1.root := by simpa [contains_true_iff_mem] using hxb
          rw [ite_false_of hxb, ite_false_of hxb']; exact Clause.eqv_refl _
      · have hxa' : piv ∉ resL.1.root := by simpa [contains_true_iff_mem] using hxa
        rw [ite_false_of hxa, ite_false_of hxa']
        by_cases hxb : resR.1.root.contains piv.neg = true
        · have hxb' : piv.neg ∈ resR.1.root := contains_true_iff_mem.mp hxb
          rw [ite_true_of hxb']; exact Clause.eqv_refl _
        · have hxb' : piv.neg ∉ resR.1.root := by simpa [contains_true_iff_mem] using hxb
          rw [ite_false_of hxb']; exact Or.inl (Clause.eqv_refl _)
    dsimp only [regWRTLToPoolAux]
    refine ⟨⟨hlp, hrp, hdegen⟩, hsub_c, ?_, ?_⟩
    · intro p hp
      dsimp only [ResTree.postorderLearned, ResTree.learnedClauses] at hp ⊢
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hsub_c, List.mem_append_left _ (List.mem_cons_self ..)⟩
      · obtain ⟨hpsub, hpin⟩ := hr_inv p hp
        refine ⟨hpsub, ?_⟩
        dsimp only [ResTree.postorderLearned] at hpin
        rcases List.mem_append.mp hpin with hpr | hpl
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hpr))
        · rcases List.mem_append.mp hpl with hpl' | hpin'
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hpl'))
          · exact List.mem_append_right _ hpin'
    · intro d hd
      dsimp only [ResTree.postorderLearned, ResTree.learnedClauses] at hd
      simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with (rfl | hdr | hdl) | hdin
      · exact ⟨(d, c'), List.mem_cons_self .., Clause.eqv_refl _⟩
      · obtain ⟨p, hp, hpeqv⟩ := hr_cov d (List.mem_append_left _ hdr)
        exact ⟨p, List.mem_cons_of_mem _ hp, hpeqv⟩
      · obtain ⟨p, hp, hpeqv⟩ := hr_cov d (List.mem_append_right _ (List.mem_append_left _ hdl))
        exact ⟨p, List.mem_cons_of_mem _ hp, hpeqv⟩
      · obtain ⟨p, hp, hpeqv⟩ := hr_cov d (List.mem_append_right _ (List.mem_append_right _ hdin))
        exact ⟨p, List.mem_cons_of_mem _ hp, hpeqv⟩

/-- **Proposition 1.8 (`[BK14-P2-1]`):** Every `regWRTL` derivation of `C` translates to a
`PoolRes` derivation of a subclause `C' ⊆ C` with identical tree size (`= t.size`). -/
theorem prop18_regWRTL_to_pool {Γ : List Clause} {t : ResTree} {C : Clause}
    (hw : IsRegWRTL Γ t C) :
    IsPoolProof Γ (regWRTLToPool t) (regWRTLToPool t).root ∧
    Clause.Subset (regWRTLToPool t).root C ∧
    (regWRTLToPool t).size ≤ t.size := by
  obtain ⟨hv, hreg, hC⟩ := hw
  have haux := regWRTLToPoolAux_correct Γ t [] [] [] (by simp) (by simp) hv
  obtain ⟨hvp, hsub, _, _⟩ := haux
  have hsubC : Clause.Subset (regWRTLToPool t).root C :=
    fun l hl => (hC l).mp (hsub l hl)
  have hreg' : (regWRTLToPool t).IsRegularFrom (regWRTLToPool t).root.vars :=
    ResTree.IsRegularFrom.mono (fun v hv => by
      obtain ⟨l, hl, hlv⟩ := mem_vars_iff.mp hv
      exact hlv ▸ var_mem_vars (hsubC l hl))
      (regWRTLToPoolAux_regular C.vars t [] hreg)
  exact ⟨⟨hvp, hreg', Clause.eqv_refl _⟩, hsubC, Nat.le_of_eq (regWRTLToPool_size t)⟩

/-- Refutation specialization of Proposition 1.8 (`C = []`). -/
theorem prop18_regWRTL_to_pool_refut {Γ : List Clause} {t : ResTree}
    (hw : IsRegWRTL Γ t []) :
    IsPoolProof Γ (regWRTLToPool t) [] ∧ (regWRTLToPool t).size ≤ t.size := by
  obtain ⟨hp, hsub, hsz⟩ := prop18_regWRTL_to_pool hw
  have hnil : (regWRTLToPool t).root = [] := Clause.subset_nil_iff.mp hsub
  obtain ⟨hvp, hreg, _⟩ := hp
  refine ⟨⟨hvp, ?_, ?_⟩, hsz⟩
  · simpa [hnil] using hreg
  · simpa [hnil] using Clause.eqv_refl []

/-! ## Section 5: Generic Spine Combinator and `Theorems 2.2 & 2.3` -/

/-- A resolution step entry `(pivotLit, sideClause, rightTree)` for `resolveSpine`. -/
structure SpineStep where
  piv : Lit
  side : Clause
  tree : ResTree

/-- Left-associative binary resolution spine starting from `tLeft` (deriving `base ++ steps.map (·.piv)`)
and resolving sequentially with each `(piv, side, tree)` in `steps`. -/
def resolveSpine (base : Clause) (tLeft : ResTree) : List SpineStep → ResTree
  | [] => tLeft
  | st :: rest =>
    let concl := (base ++ st.side) ++ rest.map (·.piv)
    resolveSpine (base ++ st.side) (.node st.piv concl tLeft st.tree) rest

/-- Size of `resolveSpine` equals `tLeft.size + ∑ (st.tree.size + 1)`. -/
theorem resolveSpine_size (base : Clause) (tLeft : ResTree) (steps : List SpineStep) :
    (resolveSpine base tLeft steps).size =
      tLeft.size + (steps.map (fun s => s.tree.size + 1)).sum := by
  induction steps generalizing base tLeft with
  | nil => simp [resolveSpine]
  | cons st rest ih =>
    dsimp only [resolveSpine]
    rw [ih, List.map_cons, List.sum_cons]
    simp only [ResTree.size]
    omega

/-- Root clause of `resolveSpine`. -/
theorem resolveSpine_root (base : Clause) (tLeft : ResTree) (steps : List SpineStep)
    (hL : Clause.Eqv tLeft.root (base ++ steps.map (·.piv))) :
    Clause.Eqv (resolveSpine base tLeft steps).root
      (base ++ steps.flatMap (·.side)) := by
  induction steps generalizing base tLeft with
  | nil =>
    simpa [resolveSpine] using hL
  | cons st rest ih =>
    dsimp only [resolveSpine]
    have hnext := ih (base ++ st.side) (.node st.piv ((base ++ st.side) ++ rest.map (·.piv)) tLeft st.tree)
      (Clause.eqv_refl _)
    refine Clause.eqv_trans hnext ?_
    intro l
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons]
    constructor
    · rintro ((hlb | hls) | ⟨s, hs, hls⟩)
      · exact Or.inl hlb
      · exact Or.inr ⟨st, Or.inl rfl, hls⟩
      · exact Or.inr ⟨s, Or.inr hs, hls⟩
    · rintro (hlb | ⟨s, rfl | hs, hls⟩)
      · exact Or.inl (Or.inl hlb)
      · exact Or.inl (Or.inr hls)
      · exact Or.inr ⟨s, hs, hls⟩

/-- Pivot variables of `resolveSpine`. -/
theorem resolveSpine_resolvedVars (base : Clause) (tLeft : ResTree) (steps : List SpineStep) :
    ∀ v ∈ (resolveSpine base tLeft steps).resolvedVars,
      v ∈ tLeft.resolvedVars ∨
      (∃ st ∈ steps, v = st.piv.var ∨ v ∈ st.tree.resolvedVars) := by
  induction steps generalizing base tLeft with
  | nil =>
    intro v hv; exact Or.inl hv
  | cons st rest ih =>
    intro v hv
    dsimp only [resolveSpine] at hv
    rcases ih _ _ v hv with hnode | ⟨s, hs, hvs⟩
    · dsimp only [ResTree.resolvedVars] at hnode
      simp only [List.mem_cons, List.mem_append] at hnode
      rcases hnode with rfl | hlv | hrv
      · exact Or.inr ⟨st, List.mem_cons_self .., Or.inl rfl⟩
      · exact Or.inl hlv
      · exact Or.inr ⟨st, List.mem_cons_self .., Or.inr hrv⟩
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hvs⟩

/-- Input-derivation preservation for `resolveSpine` when `tLeft` is an input derivation and
every right-child `st.tree` is a leaf. -/
theorem resolveSpine_isInputDeriv (base : Clause) (tLeft : ResTree) (steps : List SpineStep)
    (hLin : tLeft.isInputDeriv = true)
    (hRleaf : ∀ st ∈ steps, st.tree.isLeaf = true) :
    (resolveSpine base tLeft steps).isInputDeriv = true := by
  induction steps generalizing base tLeft with
  | nil => exact hLin
  | cons st rest ih =>
    dsimp only [resolveSpine]
    apply ih
    · have hr : st.tree.isLeaf = true := hRleaf st (List.mem_cons_self ..)
      simp [ResTree.isInputDeriv, hLin, hr]
    · intro s hs; exact hRleaf s (List.mem_cons_of_mem _ hs)

/-- Validity, regularity, and postorder learned-clause preservation for `resolveSpine`. -/
theorem resolveSpine_valid_and_regular {mode : ProofMode} {Γ : List Clause}
    {base : Clause} {tLeft : ResTree} {steps : List SpineStep} {learnedIn : List Clause}
    {banned : List Nat}
    (hL_root : Clause.Eqv tLeft.root (base ++ steps.map (·.piv)))
    (hL_valid : tLeft.ValidDeriv mode Γ learnedIn)
    (hL_reg : tLeft.IsRegularFrom (banned ++ (steps.map (·.piv.var))))
    (hR_valid : ∀ st ∈ steps,
      st.tree.ValidDeriv mode Γ (tLeft.postorderLearned mode learnedIn) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]))
    (hR_reg : ∀ st ∈ steps,
      st.tree.IsRegularFrom (banned ++ st.piv.var ::
        ((steps.filter (fun s => s.piv.var != st.piv.var)).map (·.piv.var))))
    (hR_var_nodup : (steps.map (·.piv.var)).Nodup)
    (h_base_disj : ∀ st ∈ steps, st.piv.var ∉ base.vars)
    (h_side_disj : ∀ st ∈ steps, ∀ s' ∈ steps, st.piv.var ∉ s'.side.vars)
    (h_banned_disj : ∀ st ∈ steps, st.piv.var ∉ banned) :
    (resolveSpine base tLeft steps).ValidDeriv mode Γ learnedIn ∧
    (resolveSpine base tLeft steps).IsRegularFrom banned ∧
    (∀ st ∈ steps, ∀ d ∈ st.tree.learnedClauses mode,
      d ∈ (resolveSpine base tLeft steps).learnedClauses mode) := by
  induction steps generalizing base tLeft learnedIn banned with
  | nil =>
    refine ⟨hL_valid, ?_, by simp⟩
    simpa [resolveSpine] using hL_reg
  | cons st rest ih =>
    dsimp only [resolveSpine]
    have hnodup_rest : (rest.map (·.piv.var)).Nodup := (List.nodup_cons.mp hR_var_nodup).2
    have hst_not_rest : st.piv.var ∉ rest.map (·.piv.var) := (List.nodup_cons.mp hR_var_nodup).1
    have hRst := hR_valid st (List.mem_cons_self ..)
    have hst_neg_notin_left : st.piv.neg ∉ tLeft.root := by
      intro hm
      have h1 := (hL_root st.piv.neg).mp hm
      rw [List.mem_append] at h1
      rcases h1 with hb | hp
      · exact h_base_disj st (List.mem_cons_self ..) (Lit.var_neg st.piv ▸ var_mem_vars hb)
      · rw [List.mem_map] at hp
        obtain ⟨s, hs, hseq⟩ := hp
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact Lit.ne_neg _ hseq
        · have hv : s.piv.var = st.piv.var := by rw [hseq]; rfl
          exact hst_not_rest (List.mem_map.mpr ⟨s, hs, hv⟩)
    have hst_in_left : st.piv ∈ tLeft.root := by
      apply (hL_root st.piv).mpr
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hst_notin_right : st.piv ∉ st.tree.root := by
      intro hm
      have h1 := (hRst.2 st.piv).mp hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with hs | heq
      · exact h_side_disj st (List.mem_cons_self ..) st (List.mem_cons_self ..) (var_mem_vars hs)
      · exact Lit.ne_neg _ heq
    have hst_neg_in_right : st.piv.neg ∈ st.tree.root :=
      (hRst.2 st.piv.neg).mpr (by simp)
    have hconcl_eqv : Clause.Eqv ((base ++ st.side) ++ rest.map (·.piv))
        (resolventList st.piv tLeft.root st.tree.root) := by
      intro l
      rw [mem_resolventList_iff]
      constructor
      · intro hl
        simp only [List.mem_append, List.mem_map] at hl
        rcases hl with (hlb | hls) | ⟨s, hs, rfl⟩
        · refine Or.inl ⟨(hL_root l).mpr (List.mem_append_left _ hlb), ?_⟩
          intro heq; subst heq; exact h_base_disj st (List.mem_cons_self ..) (var_mem_vars hlb)
        · refine Or.inr ⟨(hRst.2 l).mpr (List.mem_append_left _ hls), ?_⟩
          intro heq
          have hvar : st.piv.var = l.var := by rw [heq]; rfl
          exact h_side_disj st (List.mem_cons_self ..) st (List.mem_cons_self ..)
            (hvar ▸ var_mem_vars hls)
        · refine Or.inl ⟨(hL_root s.piv).mpr (List.mem_append_right _ ?_), ?_⟩
          · rw [List.map_cons]
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
          · intro heq
            have : s.piv.var = st.piv.var := by rw [heq]
            exact hst_not_rest (List.mem_map.mpr ⟨s, hs, this⟩)
      · rintro (⟨hlL, hne⟩ | ⟨hlR, hne⟩)
        · have h1 := (hL_root l).mp hlL
          simp only [List.mem_append, List.map_cons, List.mem_cons, List.mem_map] at h1
          rcases h1 with hlb | heq | ⟨s, hs, rfl⟩
          · exact List.mem_append_left _ (List.mem_append_left _ hlb)
          · exact absurd heq hne
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
        · have h1 := (hRst.2 l).mp hlR
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with hls | heq
          · exact List.mem_append_left _ (List.mem_append_right _ hls)
          · exact absurd heq hne
    have hrule : ValidRule mode.rule st.piv tLeft.root st.tree.root
        ((base ++ st.side) ++ rest.map (·.piv)) := by
      refine ⟨hst_neg_notin_left, hst_notin_right, ?_⟩
      cases hr : mode.rule
      · exact ⟨hst_in_left, hst_neg_in_right, hconcl_eqv⟩
      · exact hconcl_eqv
      · dsimp only
        rw [ite_true_of hst_in_left, ite_true_of hst_neg_in_right]
        exact hconcl_eqv
    let nodeL := ResTree.node st.piv ((base ++ st.side) ++ rest.map (·.piv)) tLeft st.tree
    have hnodeL_valid : nodeL.ValidDeriv mode Γ learnedIn := ⟨hL_valid, hRst.1, hrule⟩
    have hpiv_ban : st.piv.var ∉ banned := h_banned_disj st (List.mem_cons_self ..)
    have hL_reg' : tLeft.IsRegularFrom (st.piv.var :: (banned ++ rest.map (·.piv.var))) :=
      ResTree.IsRegularFrom.mono (fun v hv => by
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hv ⊢
        rcases hv with hv_piv | hvb | ⟨s, hs, hseq⟩
        · exact Or.inr ⟨st, Or.inl rfl, hv_piv.symm⟩
        · exact Or.inl hvb
        · exact Or.inr ⟨s, Or.inr hs, hseq⟩) hL_reg
    have hst_reg' : st.tree.IsRegularFrom (st.piv.var :: (banned ++ rest.map (·.piv.var))) := by
      have horig := hR_reg st (List.mem_cons_self ..)
      refine ResTree.IsRegularFrom.mono (fun v hv => ?_) horig
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filter] at hv ⊢
      rcases hv with hv_piv | hvb | ⟨s, hs, hseq⟩
      · exact Or.inr (Or.inl hv_piv)
      · exact Or.inl hvb
      · by_cases hpeq : s.piv.var = st.piv.var
        · exact Or.inr (Or.inl (hseq.symm.trans hpeq))
        · exact Or.inr (Or.inr ⟨s, ⟨Or.inr hs, by simp [hpeq]⟩, hseq⟩)
    have hnodeL_reg : nodeL.IsRegularFrom (banned ++ rest.map (·.piv.var)) :=
      ⟨fun h => by
        rcases List.mem_append.mp h with hb | hr
        · exact hpiv_ban hb
        · exact hst_not_rest hr, hL_reg', hst_reg'⟩
    have hrec := ih (base := base ++ st.side) (tLeft := nodeL) (learnedIn := learnedIn) (banned := banned)
      (Clause.eqv_refl _) hnodeL_valid hnodeL_reg
      (fun s hs => by
        have hRs := hR_valid s (List.mem_cons_of_mem _ hs)
        refine ⟨ResTree.ValidDeriv.mono (fun d hd => ?_) hRs.1, hRs.2⟩
        dsimp only [nodeL, ResTree.postorderLearned, ResTree.learnedClauses]
        rcases List.mem_append.mp hd with hdl | hdin
        · refine ⟨d, ?_, Clause.eqv_refl d⟩
          apply List.mem_append_left
          cases mode <;> simp only []
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hdl)
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hdl)
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ hdl)
          · by_cases hi : nodeL.isInputDeriv = true
            · rw [ite_true_of hi]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ hdl)
            · rw [ite_false_of hi]
              exact List.mem_append_right _ hdl
        · exact ⟨d, List.mem_append_right _ hdin, Clause.eqv_refl d⟩)
      (fun s hs => by
        have hRs := hR_reg s (List.mem_cons_of_mem _ hs)
        refine ResTree.IsRegularFrom.mono (fun v hv => ?_) hRs
        simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter] at hv ⊢
        rcases hv with hvb | rfl | ⟨q, ⟨hq, hne⟩, rfl⟩
        · exact Or.inl hvb
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨q, ⟨Or.inr hq, hne⟩, rfl⟩))
      hnodup_rest
      (fun s hs => by
        intro hm
        simp only [Clause.vars, List.mem_map, List.mem_append] at hm
        obtain ⟨l, hlb | hls, hlv⟩ := hm
        · exact h_base_disj s (List.mem_cons_of_mem _ hs) (hlv ▸ var_mem_vars hlb)
        · exact h_side_disj s (List.mem_cons_of_mem _ hs) st (List.mem_cons_self ..) (hlv ▸ var_mem_vars hls))
      (fun s hs s' hs' => h_side_disj s (List.mem_cons_of_mem _ hs) s' (List.mem_cons_of_mem _ hs'))
      (fun s hs => h_banned_disj s (List.mem_cons_of_mem _ hs))
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    intro s hs d hd
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · have hnodeL_learned : d ∈ nodeL.learnedClauses mode :=
        ResTree.mem_learnedClauses_right hd
      have hmono : ∀ (b : Clause) (tl : ResTree) (ss : List SpineStep),
          d ∈ tl.learnedClauses mode → d ∈ (resolveSpine b tl ss).learnedClauses mode := by
        intro b tl ss
        induction ss generalizing b tl with
        | nil => exact id
        | cons s1 r1 ihr1 =>
          intro hdtl
          dsimp only [resolveSpine]
          exact ihr1 _ _ (ResTree.mem_learnedClauses_left hdtl)
      exact hmono _ nodeL rest hnodeL_learned
    · exact hrec.2.2 s hs d hd

/-- Notice also any clause learned inside `tLeft` stays in `(resolveSpine base tLeft steps).learnedClauses`. -/
theorem resolveSpine_left_learned_mem {mode : ProofMode} (base : Clause) (tLeft : ResTree)
    (steps : List SpineStep) {d : Clause} (hd : d ∈ tLeft.learnedClauses mode) :
    d ∈ (resolveSpine base tLeft steps).learnedClauses mode := by
  induction steps generalizing base tLeft with
  | nil => exact hd
  | cons st _ ih =>
    dsimp only [resolveSpine]
    exact ih _ _ (ResTree.mem_learnedClauses_left hd)

/-! ### Section 5a: `1`-Learned, `2`-Learned, `3`-Learned Clauses and `Theorem 2.2` & `Theorem 2.3` -/

/-- Target learned vertex clause `¬p_{i,j} ∨ r_j`. -/
def learnedVertexClause (i j : Nat) : Clause :=
  [npLit i j, rLit j]

/-- Step-1 (`(2.1)`) clause `¬p_{i',j'} ∨ ¬p_{i'',j''} ∨ ¬p_{i,j} ∨ r_j`. -/
def oneLearnClause (i' i'' j' j'' i j : Nat) : Clause :=
  [npLit i' j', npLit i'' j'', npLit i j, rLit j]

/-- Step-2 (`(2.2)`) clause `¬p_{i'',j''} ∨ ¬p_{i,j} ∨ r_j`. -/
def twoLearnClause (i'' j'' i j : Nat) : Clause :=
  [npLit i'' j'', npLit i j, rLit j]

/-- A list of learned clauses makes `¬p_{i,j} ∨ r_j` `3`-learned (`Def. 2.1`). -/
def IsClauseThreeLearned (Γ learned : List Clause) (i j : Nat) : Prop :=
  (∃ g ∈ Γ, Clause.Eqv (learnedVertexClause i j) g) ∨
  (∃ d ∈ learned, Clause.Eqv (learnedVertexClause i j) d)

/-- `IsClauseThreeLearned` is monotone in the learned-clause list. -/
theorem IsClauseThreeLearned.mono {Γ learned₁ learned₂ : List Clause} {i j : Nat}
    (hsub : ∀ d ∈ learned₁, d ∈ learned₂)
    (h : IsClauseThreeLearned Γ learned₁ i j) : IsClauseThreeLearned Γ learned₂ i j := by
  rcases h with ⟨g, hg, heqv⟩ | ⟨d, hd, heqv⟩
  · exact Or.inl ⟨g, hg, heqv⟩
  · exact Or.inr ⟨d, hsub d hd, heqv⟩

/-- Vertex `i` is `3`-learned for all `1 ≤ j ≤ m`. -/
def IsVertexThreeLearned (Γ learned : List Clause) (m i : Nat) : Prop :=
  ∀ j, 1 ≤ j → j ≤ m → IsClauseThreeLearned Γ learned i j

/-- A list of learned clauses makes `(i, j)` `2`-learned (`Def. 2.1`). -/
def IsClauseTwoLearned (m : Nat) (G : StoneDAG) (_Γ learned : List Clause) (i j : Nat) : Prop :=
  ∀ j'', 1 ≤ j'' → j'' ≤ m → j'' ≠ j →
    ∃ d ∈ learned, Clause.Eqv (twoLearnClause (G.pred2 i) j'' i j) d

/-- A list of learned clauses makes `(i, j)` `1`-learned (`Def. 2.1`). -/
def IsClauseOneLearned (m : Nat) (G : StoneDAG) (_Γ learned : List Clause) (i j : Nat) : Prop :=
  ∀ j' j'', 1 ≤ j' → j' ≤ m → j' ≠ j → 1 ≤ j'' → j'' ≤ m → j'' ≠ j →
    ∃ d ∈ learned, Clause.Eqv (oneLearnClause (G.pred1 i) (G.pred2 i) j' j'' i j) d

/-- Source vertices `n < i ≤ N` are automatically `3`-learned from `stoneClauses G m`. -/
theorem source_isThreeLearned {G : StoneDAG} {m i : Nat} (hin : G.n < i) (hiN : i ≤ G.N)
    (learned : List Clause) :
    IsVertexThreeLearned (stoneClauses G m) learned m i := by
  intro j hj1 hjm
  exact Or.inl ⟨stoneSourceClause i j, stoneSourceClause_mem hin hiN hj1 hjm, Clause.eqv_refl _⟩

/-- Every `3`-learned clause gives a valid `lemmaLeaf` (or `axiomLeaf` if in `Γ`). -/
def threeLearnedLeaf (i j : Nat) : ResTree :=
  .lemmaLeaf (learnedVertexClause i j)

/-- A `threeLearnedLeaf` is valid whenever `IsClauseThreeLearned Γ learned i j`. -/
theorem threeLearnedLeaf_valid {mode : ProofMode} {Γ learned : List Clause} {i j : Nat}
    (h : IsClauseThreeLearned Γ learned i j) :
    (threeLearnedLeaf i j).ValidDeriv mode Γ learned := h

/-- Step 1 of `Theorem 2.2` / `Theorem 2.3`: derive `sideRs.map nrLit ++ oneLearnClause i' i'' j' j'' i j`
from `stoneIndClause` and learned clauses `¬p_{i',j'}, r_{j'}` and `¬p_{i'',j''}, r_{j''}`
(omitting resolution on `r_{j'}` or `r_{j''}` when in `sideRs`). -/
def buildOneLearnStep (G : StoneDAG) (i j' j'' j : Nat) (sideRs : List Nat) : ResTree :=
  let baseInd := ResTree.axiomLeaf (stoneIndClause G i j' j'' j)
  let F := sideRs.map nrLit
  let i' := G.pred1 i
  let i'' := G.pred2 i
  if sideRs.contains j' then
    if sideRs.contains j'' then
      baseInd
    else if j'' == j' then
      baseInd
    else
      .node (nrLit j'') (F ++ oneLearnClause i' i'' j' j'' i j)
        baseInd (threeLearnedLeaf i'' j'')
  else if j' == j'' then
    .node (nrLit j') (F ++ oneLearnClause i' i'' j' j'' i j)
      baseInd (threeLearnedLeaf i' j')
  else if sideRs.contains j'' then
    .node (nrLit j') (F ++ oneLearnClause i' i'' j' j'' i j)
      baseInd (threeLearnedLeaf i' j')
  else
    let midClause := [npLit i' j', npLit i'' j'', nrLit j'', npLit i j, rLit j]
    let t1 := .node (nrLit j') midClause baseInd (threeLearnedLeaf i' j')
    .node (nrLit j'') (F ++ oneLearnClause i' i'' j' j'' i j)
      t1 (threeLearnedLeaf i'' j'')

/-- Size of `buildOneLearnStep` is at most `5`. -/
theorem buildOneLearnStep_size_le (G : StoneDAG) (i j' j'' j : Nat) (sideRs : List Nat) :
    (buildOneLearnStep G i j' j'' j sideRs).size ≤ 5 := by
  dsimp only [buildOneLearnStep]
  split <;> split <;> try split
  all_goals simp [ResTree.size, threeLearnedLeaf] <;> omega

/-- `buildOneLearnStep` is always an input subderivation (`Def. 1.9`). -/
theorem buildOneLearnStep_isInputDeriv (G : StoneDAG) (i j' j'' j : Nat) (sideRs : List Nat) :
    (buildOneLearnStep G i j' j'' j sideRs).isInputDeriv = true := by
  dsimp only [buildOneLearnStep]
  split
  · split
    · rfl
    · split
      · rfl
      · exact ResTree.isInputDeriv_of_leaves rfl rfl
  · split
    · exact ResTree.isInputDeriv_of_leaves rfl rfl
    · split
      · exact ResTree.isInputDeriv_of_leaves rfl rfl
      · simp [ResTree.isInputDeriv, ResTree.isLeaf, threeLearnedLeaf]

/-- Pivot variables of `buildOneLearnStep` are among `{r_k | k ∈ {j', j''} \ sideRs}`. -/
theorem buildOneLearnStep_resolvedVars (G : StoneDAG) (i j' j'' j : Nat) (sideRs : List Nat) :
    ∀ v ∈ (buildOneLearnStep G i j' j'' j sideRs).resolvedVars,
      ∃ k, (k = j' ∨ k = j'') ∧ k ∉ sideRs ∧ v = (StoneVar.r k).toNat := by
  intro v hv
  dsimp only [buildOneLearnStep] at hv
  by_cases hs1 : sideRs.contains j' = true
  · rw [ite_true_of hs1] at hv
    by_cases hs2 : sideRs.contains j'' = true
    · rw [ite_true_of hs2] at hv; simp [ResTree.resolvedVars] at hv
    · rw [ite_false_of hs2] at hv
      have hj''ns : j'' ∉ sideRs := by simpa [contains_true_iff_mem] using hs2
      by_cases heq : j'' = j'
      · rw [ite_true_of (by simp [heq])] at hv; simp [ResTree.resolvedVars] at hv
      · rw [ite_false_of (by simp [heq])] at hv
        simp only [ResTree.resolvedVars, threeLearnedLeaf, nrLit, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at hv
        subst hv
        exact ⟨j'', Or.inr rfl, hj''ns, rfl⟩
  · rw [ite_false_of hs1] at hv
    have hj'ns : j' ∉ sideRs := by simpa [contains_true_iff_mem] using hs1
    by_cases heq : j' = j''
    · rw [ite_true_of (by simp [heq])] at hv
      simp only [ResTree.resolvedVars, threeLearnedLeaf, nrLit, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hv
      subst hv
      exact ⟨j', Or.inl rfl, hj'ns, rfl⟩
    · rw [ite_false_of (by simp [heq])] at hv
      by_cases hs2 : sideRs.contains j'' = true
      · rw [ite_true_of hs2] at hv
        simp only [ResTree.resolvedVars, threeLearnedLeaf, nrLit, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at hv
        subst hv
        exact ⟨j', Or.inl rfl, hj'ns, rfl⟩
      · rw [ite_false_of hs2] at hv
        have hj''ns : j'' ∉ sideRs := by simpa [contains_true_iff_mem] using hs2
        simp only [ResTree.resolvedVars, threeLearnedLeaf, nrLit, List.mem_cons,
          List.mem_append, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨j'', Or.inr rfl, hj''ns, rfl⟩
        · exact ⟨j', Or.inl rfl, hj'ns, rfl⟩

/-- Regularity of `buildOneLearnStep` from any `banned` disjoint from `{r_k | k ∈ {j', j''} \ sideRs}`. -/
theorem buildOneLearnStep_regular (G : StoneDAG) (i j' j'' j : Nat) (sideRs : List Nat)
    (banned : List Nat)
    (h1 : j' ∉ sideRs → (StoneVar.r j').toNat ∉ banned)
    (h2 : j'' ∉ sideRs → (StoneVar.r j'').toNat ∉ banned) :
    (buildOneLearnStep G i j' j'' j sideRs).IsRegularFrom banned := by
  dsimp only [buildOneLearnStep]
  by_cases hs1 : sideRs.contains j' = true
  · rw [ite_true_of hs1]
    by_cases hs2 : sideRs.contains j'' = true
    · rw [ite_true_of hs2]; trivial
    · rw [ite_false_of hs2]
      have hj''ns : j'' ∉ sideRs := by simpa [contains_true_iff_mem] using hs2
      by_cases heq : j'' = j'
      · rw [ite_true_of (by simp [heq])]; trivial
      · rw [ite_false_of (by simp [heq])]
        exact ⟨h2 hj''ns, trivial, trivial⟩
  · rw [ite_false_of hs1]
    have hj'ns : j' ∉ sideRs := by simpa [contains_true_iff_mem] using hs1
    by_cases heq : j' = j''
    · rw [ite_true_of (by simp [heq])]
      exact ⟨h1 hj'ns, trivial, trivial⟩
    · rw [ite_false_of (by simp [heq])]
      by_cases hs2 : sideRs.contains j'' = true
      · rw [ite_true_of hs2]
        exact ⟨h1 hj'ns, trivial, trivial⟩
      · rw [ite_false_of hs2]
        have hj''ns : j'' ∉ sideRs := by simpa [contains_true_iff_mem] using hs2
        have hne : (StoneVar.r j').toNat ≠ (StoneVar.r j'').toNat := by
          intro h; have := StoneVar.toNat_inj h; cases this; exact heq rfl
        exact ⟨h2 hj''ns, ⟨fun hm => by
          simp only [List.mem_cons] at hm
          rcases hm with hm | hm
          · exact hne hm
          · exact h1 hj'ns hm, trivial, trivial⟩, trivial⟩

/-- Validity and root clause of `buildOneLearnStep`. -/
theorem buildOneLearnStep_valid {mode : ProofMode} {G : StoneDAG} {m i j' j'' j : Nat}
    {sideRs : List Nat} {learned : List Clause}
    (hi1 : 1 ≤ i) (hin : i ≤ G.n)
    (hj'1 : 1 ≤ j') (hj'm : j' ≤ m) (hj'ne : j' ≠ j)
    (hj''1 : 1 ≤ j'') (hj''m : j'' ≤ m) (hj''ne : j'' ≠ j)
    (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hside_sub : ∀ q ∈ sideRs, q = j' ∨ q = j'')
    (h3_1 : IsClauseThreeLearned (stoneClauses G m) learned (G.pred1 i) j')
    (h3_2 : IsClauseThreeLearned (stoneClauses G m) learned (G.pred2 i) j'') :
    (buildOneLearnStep G i j' j'' j sideRs).ValidDeriv mode (stoneClauses G m) learned ∧
    Clause.Eqv (buildOneLearnStep G i j' j'' j sideRs).root
      ((sideRs.map nrLit) ++ oneLearnClause (G.pred1 i) (G.pred2 i) j' j'' i j) := by
  have hax : (ResTree.axiomLeaf (stoneIndClause G i j' j'' j)).ValidDeriv mode (stoneClauses G m) learned :=
    ⟨stoneIndClause G i j' j'' j,
      stoneIndClause_mem hi1 hin hj'1 hj'm hj''1 hj''m hj1 hjm hj'ne.symm hj''ne.symm,
      Clause.eqv_refl _⟩
  dsimp only [buildOneLearnStep]
  have h12 : G.pred1 i ≠ G.pred2 i := (G.pred_spec i hi1 hin).2.2.2.2
  by_cases hs1 : sideRs.contains j' = true
  · have hj'mem : j' ∈ sideRs := contains_true_iff_mem.mp hs1
    rw [ite_true_of hs1]
    by_cases hs2 : sideRs.contains j'' = true
    · have hj''mem : j'' ∈ sideRs := contains_true_iff_mem.mp hs2
      rw [ite_true_of hs2]
      refine ⟨hax, ?_⟩
      intro l
      dsimp only [ResTree.root, stoneIndClause, oneLearnClause]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨j', hj'mem, rfl⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl ⟨j'', hj''mem, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rintro (⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl)
        · rcases hside_sub q hq with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rw [ite_false_of hs2]
      have hs2' : j'' ∉ sideRs := by simpa [contains_true_iff_mem] using hs2
      by_cases heq : j'' = j'
      · subst heq
        rw [ite_true_of (by simp)]
        refine ⟨hax, ?_⟩
        intro l
        dsimp only [ResTree.root, stoneIndClause, oneLearnClause]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨j'', hj'mem, rfl⟩
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl ⟨j'', hj'mem, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · rintro (⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl)
          · rcases hside_sub q hq with rfl | rfl <;> exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rw [ite_false_of (by simp [heq])]
        refine ⟨⟨hax, threeLearnedLeaf_valid h3_2, ?_⟩, Clause.eqv_refl _⟩
        dsimp only [ResTree.root, threeLearnedLeaf]
        refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [stoneIndClause, hj''ne]
        · simp [learnedVertexClause]
        · simp [stoneIndClause]
        · simp [learnedVertexClause]
        · intro l
          rw [mem_resolventList_iff]
          dsimp only [stoneIndClause, learnedVertexClause, oneLearnClause]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
          constructor
          · rintro (⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl)
            · rcases hside_sub q hq with rfl | rfl
              · exact Or.inl ⟨Or.inr (Or.inl rfl), by simp [Ne.symm heq]⟩
              · exact absurd hq hs2'
            · exact Or.inl ⟨Or.inl rfl, by simp⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
          · rintro (⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl ⟨j', hj'mem, rfl⟩
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd rfl hne
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd rfl hne
  · rw [ite_false_of hs1]
    have hs1' : j' ∉ sideRs := by simpa [contains_true_iff_mem] using hs1
    by_cases heq : j' = j''
    · subst heq
      rw [ite_true_of (by simp)]
      refine ⟨⟨hax, threeLearnedLeaf_valid h3_1, ?_⟩, Clause.eqv_refl _⟩
      dsimp only [ResTree.root, threeLearnedLeaf]
      refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [stoneIndClause, hj'ne]
      · simp [learnedVertexClause]
      · simp [stoneIndClause]
      · simp [learnedVertexClause]
      · intro l
        rw [mem_resolventList_iff]
        dsimp only [stoneIndClause, learnedVertexClause, oneLearnClause]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
        constructor
        · rintro (⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl)
          · rcases hside_sub q hq with rfl | rfl <;> exact absurd hq hs1'
          · exact Or.inl ⟨Or.inl rfl, by simp⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
          · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
        · rintro (⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd rfl hne
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne
    · rw [ite_false_of (by simp [heq])]
      by_cases hs2 : sideRs.contains j'' = true
      · have hj''mem : j'' ∈ sideRs := contains_true_iff_mem.mp hs2
        rw [ite_true_of hs2]
        refine ⟨⟨hax, threeLearnedLeaf_valid h3_1, ?_⟩, Clause.eqv_refl _⟩
        dsimp only [ResTree.root, threeLearnedLeaf]
        refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [stoneIndClause, hj'ne]
        · simp [learnedVertexClause]
        · simp [stoneIndClause]
        · simp [learnedVertexClause]
        · intro l
          rw [mem_resolventList_iff]
          dsimp only [stoneIndClause, learnedVertexClause, oneLearnClause]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
          constructor
          · rintro (⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl)
            · rcases hside_sub q hq with rfl | rfl
              · exact absurd hq hs1'
              · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [Ne.symm heq]⟩
            · exact Or.inl ⟨Or.inl rfl, by simp⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
            · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
          · rintro (⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
            · exact Or.inr (Or.inl rfl)
            · exact absurd rfl hne
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl ⟨j'', hj''mem, rfl⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            · exact Or.inr (Or.inl rfl)
            · exact absurd rfl hne
      · rw [ite_false_of hs2]
        have hs2' : j'' ∉ sideRs := by simpa [contains_true_iff_mem] using hs2
        have hmid : ValidRule mode.rule (nrLit j') (stoneIndClause G i j' j'' j)
            (learnedVertexClause (G.pred1 i) j')
            [npLit (G.pred1 i) j', npLit (G.pred2 i) j'', nrLit j'', npLit i j, rLit j] := by
          refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [stoneIndClause, hj'ne]
          · simp [learnedVertexClause]
          · simp [stoneIndClause]
          · simp [learnedVertexClause]
          · intro l
            rw [mem_resolventList_iff]
            dsimp only [stoneIndClause, learnedVertexClause]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (rfl | rfl | rfl | rfl | rfl)
              · exact Or.inl ⟨Or.inl rfl, by simp⟩
              · exact Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩
              · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp [Ne.symm heq]⟩
              · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by simp⟩
              · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by simp⟩
            · rintro (⟨rfl | rfl | rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
              · exact Or.inl rfl
              · exact absurd rfl hne
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · exact Or.inl rfl
              · exact absurd rfl hne
        have htop : ValidRule mode.rule (nrLit j'')
            [npLit (G.pred1 i) j', npLit (G.pred2 i) j'', nrLit j'', npLit i j, rLit j]
            (learnedVertexClause (G.pred2 i) j'')
            (sideRs.map nrLit ++ oneLearnClause (G.pred1 i) (G.pred2 i) j' j'' i j) := by
          refine ValidRule.of_strict ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp [hj''ne]
          · simp [learnedVertexClause]
          · simp
          · simp [learnedVertexClause]
          · intro l
            rw [mem_resolventList_iff]
            dsimp only [learnedVertexClause, oneLearnClause]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
            constructor
            · rintro (⟨q, hq, rfl⟩ | rfl | rfl | rfl | rfl)
              · rcases hside_sub q hq with rfl | rfl
                · exact absurd hq hs1'
                · exact absurd hq hs2'
              · exact Or.inl ⟨Or.inl rfl, by simp⟩
              · exact Or.inl ⟨Or.inr (Or.inl rfl), by simp⟩
              · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by simp⟩
              · exact Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by simp⟩
            · rintro (⟨rfl | rfl | rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact absurd rfl hne
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact absurd rfl hne
        exact ⟨⟨⟨hax, threeLearnedLeaf_valid h3_1, hmid⟩,
          threeLearnedLeaf_valid (h3_2.mono fun _ h => ResTree.mem_postorderLearned_of_mem h), htop⟩,
          Clause.eqv_refl _⟩

/-- Learning level parameter for `buildLearnClause`: `0` learns `(2.1)`, `1` uses `(2.1)` lemmas
to learn `(2.2)`, `2` uses `(2.2)` lemmas to learn `¬p_{i,j} ∨ r_j`. -/
inductive LearnLevel where
  | k0
  | k1
  | k2
  deriving DecidableEq, Repr

/-- Step list for `buildTwoLearnTree` (factored out for clean reuse across proofs). -/
def twoLearnSteps (G : StoneDAG) (m i j'' j : Nat) (sideRs : List Nat) (lvl : LearnLevel) :
    List SpineStep :=
  (range1 m).map fun j' =>
    if j' == j then
      { piv := pLit (G.pred1 i) j'
        side := [rLit j]
        tree := threeLearnedLeaf (G.pred1 i) j }
    else
      let activeSide := sideRs.filter (fun q => decide (q = j' ∨ q = j''))
      let tr := match lvl with
        | .k0 => buildOneLearnStep G i j' j'' j activeSide
        | _ => .lemmaLeaf (activeSide.map nrLit ++ oneLearnClause (G.pred1 i) (G.pred2 i) j' j'' i j)
      { piv := pLit (G.pred1 i) j'
        side := activeSide.map nrLit ++ [npLit (G.pred2 i) j'', npLit i j, rLit j]
        tree := tr }

/-- Build Step 2 (`twoLearnClause`) for fixed `i, j'', j` and side-variable list `sideRs`. -/
def buildTwoLearnTree (G : StoneDAG) (m i j'' j : Nat) (sideRs : List Nat) (lvl : LearnLevel) :
    ResTree :=
  resolveSpine [] (.axiomLeaf (stoneVertexClause m (G.pred1 i))) (twoLearnSteps G m i j'' j sideRs lvl)

/-- Size of `buildTwoLearnTree` is at most `6 * m + 1`. -/
theorem buildTwoLearnTree_size_le (G : StoneDAG) (m i j'' j : Nat) (sideRs : List Nat)
    (lvl : LearnLevel) :
    (buildTwoLearnTree G m i j'' j sideRs lvl).size ≤ 6 * m + 1 := by
  dsimp only [buildTwoLearnTree, twoLearnSteps]
  rw [resolveSpine_size]
  dsimp only [ResTree.size]
  let stepFn : Nat → SpineStep := fun j' =>
    if j' == j then
      { piv := pLit (G.pred1 i) j', side := [rLit j], tree := threeLearnedLeaf (G.pred1 i) j }
    else
      let activeSide := sideRs.filter (fun q => decide (q = j' ∨ q = j''))
      let tr := match lvl with
        | .k0 => buildOneLearnStep G i j' j'' j activeSide
        | _ => ResTree.lemmaLeaf (activeSide.map nrLit ++ oneLearnClause (G.pred1 i) (G.pred2 i) j' j'' i j)
      { piv := pLit (G.pred1 i) j',
        side := activeSide.map nrLit ++ [npLit (G.pred2 i) j'', npLit i j, rLit j],
        tree := tr }
  change 1 + (List.map (fun s => s.tree.size + 1) ((range1 m).map stepFn)).sum ≤ 6 * m + 1
  have hstep : ∀ a, (stepFn a).tree.size + 1 ≤ 6 := by
    intro a
    dsimp only [stepFn]
    split
    · simp [threeLearnedLeaf, ResTree.size]
    · cases lvl
      · dsimp only
        have hs := buildOneLearnStep_size_le G i a j'' j (sideRs.filter (fun q => decide (q = a ∨ q = j'')))
        omega
      · simp [ResTree.size]
      · simp [ResTree.size]
  have hsum : ∀ (l : List Nat),
      (List.map (fun s => s.tree.size + 1) (l.map stepFn)).sum ≤ 6 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ihas =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      have hs := hstep a
      omega
  have h1 := hsum (range1 m)
  rw [length_range1] at h1
  omega

/-- For `lvl ≠ .k0`, `buildTwoLearnTree` is an input subderivation (`Def. 1.9`). -/
theorem buildTwoLearnTree_isInputDeriv (G : StoneDAG) (m i j'' j : Nat) (sideRs : List Nat)
    (lvl : LearnLevel) (hlvl : lvl ≠ .k0) :
    (buildTwoLearnTree G m i j'' j sideRs lvl).isInputDeriv = true := by
  dsimp only [buildTwoLearnTree, twoLearnSteps]
  apply resolveSpine_isInputDeriv
  · rfl
  · intro st hst
    rw [List.mem_map] at hst
    obtain ⟨j', _, rfl⟩ := hst
    split
    · rfl
    · cases lvl
      · exact absurd rfl hlvl
      · rfl
      · rfl

/-- Pivot variables used in `buildTwoLearnTree` are strictly `p_{pred1 i, k}` (`1 ≤ k ≤ m`)
and `r_k` (`k ≠ j`, `k ∉ sideRs`, assuming `j'' ≠ j`). -/
theorem buildTwoLearnTree_resolvedVars (G : StoneDAG) (m i j'' j : Nat) (sideRs : List Nat)
    (lvl : LearnLevel) (hj''ne : j'' ≠ j) :
    ∀ v ∈ (buildTwoLearnTree G m i j'' j sideRs lvl).resolvedVars,
      (∃ k, 1 ≤ k ∧ k ≤ m ∧ v = (StoneVar.p (G.pred1 i) k).toNat) ∨
      (∃ k, k ≠ j ∧ k ∉ sideRs ∧ v = (StoneVar.r k).toNat) := by
  intro v hv
  dsimp only [buildTwoLearnTree, twoLearnSteps] at hv
  rcases resolveSpine_resolvedVars _ _ _ v hv with hax | ⟨st, hst, hvs⟩
  · simp [ResTree.resolvedVars] at hax
  · rw [List.mem_map] at hst
    obtain ⟨j', hj', rfl⟩ := hst
    obtain ⟨hj'1, hj'm⟩ := mem_range1.mp hj'
    by_cases heq : j' = j
    · rw [ite_true_of (by simp [heq])] at hvs
      rcases hvs with rfl | htr
      · exact Or.inl ⟨j', hj'1, hj'm, rfl⟩
      · simp [threeLearnedLeaf, ResTree.resolvedVars] at htr
    · rw [ite_false_of (by simp [heq])] at hvs
      rcases hvs with rfl | htr
      · exact Or.inl ⟨j', hj'1, hj'm, rfl⟩
      · cases lvl
        · dsimp only at htr
          obtain ⟨k, hkj, hkna, rfl⟩ := buildOneLearnStep_resolvedVars G i j' j'' j
            (sideRs.filter (fun q => decide (q = j' ∨ q = j''))) v htr
          have hkne : k ≠ j := by rcases hkj with rfl | rfl <;> assumption
          have hkns : k ∉ sideRs := by
            intro hmem
            apply hkna
            refine List.mem_filter.mpr ⟨hmem, decide_eq_true hkj⟩
          exact Or.inr ⟨k, hkne, hkns, rfl⟩
        · simp [ResTree.resolvedVars] at htr
        · simp [ResTree.resolvedVars] at htr

private theorem range1_nodup (m : Nat) : (range1 m).Nodup := by
  dsimp only [range1]
  refine nodup_map_of_inj (fun a b h => by omega) List.nodup_range

/-- Spine helper: non-empty `steps` makes `resolveSpine` a non-leaf internal node. -/
theorem resolveSpine_isNode_of_ne_nil (base : Clause) (tLeft : ResTree) (steps : List SpineStep)
    (hne : steps ≠ []) :
    (resolveSpine base tLeft steps).isLeaf = false := by
  induction steps generalizing base tLeft with
  | nil => exact absurd rfl hne
  | cons st rest ih =>
    dsimp only [resolveSpine]
    cases rest with
    | nil => rfl
    | cons _ _ => exact ih _ _ (by simp)

/-- Every non-leaf input subderivation places its root clause into `learnedClauses`. -/
theorem ResTree.root_mem_learnedClauses_of_input {mode : ProofMode} {t : ResTree}
    (hnl : t.isLeaf = false) (hin : t.isInputDeriv = true) :
    t.root ∈ t.learnedClauses mode := by
  cases t with
  | axiomLeaf _ => simp [ResTree.isLeaf] at hnl
  | lemmaLeaf _ => simp [ResTree.isLeaf] at hnl
  | node piv c l r =>
    cases mode <;> simp [ResTree.learnedClauses, ResTree.root, hin]

/-- For non-`regRTI` modes, every non-leaf tree places its root clause into `learnedClauses`. -/
theorem ResTree.root_mem_learnedClauses_of_nonRTI {mode : ProofMode} {t : ResTree}
    (hmode : mode ≠ .regRTI) (hnl : t.isLeaf = false) :
    t.root ∈ t.learnedClauses mode := by
  cases t with
  | axiomLeaf _ => simp [ResTree.isLeaf] at hnl
  | lemmaLeaf _ => simp [ResTree.isLeaf] at hnl
  | node piv c l r =>
    cases mode with
    | regRTI => exact absurd rfl hmode
    | regRTL => simp [ResTree.learnedClauses, ResTree.root]
    | regWRTL => simp [ResTree.learnedClauses, ResTree.root]
    | pool => simp [ResTree.learnedClauses, ResTree.root]

/-- Validity, root clause, and learned-clause guarantees for `buildTwoLearnTree`. -/
theorem buildTwoLearnTree_valid {mode : ProofMode} {G : StoneDAG} {m i j'' j : Nat}
    {sideRs : List Nat} {lvl : LearnLevel} {learned : List Clause}
    (hi1 : 1 ≤ i) (hin : i ≤ G.n) (hm : 2 ≤ m)
    (hj''1 : 1 ≤ j'') (hj''m : j'' ≤ m) (hj''ne : j'' ≠ j)
    (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hside : ∀ q ∈ sideRs, 1 ≤ q ∧ q ≤ m ∧ q ≠ j)
    (hlvl : lvl = .k0 ∨ (sideRs = [] ∧ IsClauseOneLearned m G (stoneClauses G m) learned i j))
    (h3_1 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred1 i))
    (h3_2 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred2 i)) :
    (buildTwoLearnTree G m i j'' j sideRs lvl).ValidDeriv mode (stoneClauses G m) learned ∧
    (buildTwoLearnTree G m i j'' j sideRs lvl).IsRegularFrom [] ∧
    Clause.Eqv (buildTwoLearnTree G m i j'' j sideRs lvl).root
      ((sideRs.map nrLit) ++ twoLearnClause (G.pred2 i) j'' i j) ∧
    (lvl = .k0 → sideRs = [] → ∀ j', 1 ≤ j' → j' ≤ m → j' ≠ j →
      ∃ d ∈ (buildTwoLearnTree G m i j'' j sideRs lvl).learnedClauses mode,
        Clause.Eqv (oneLearnClause (G.pred1 i) (G.pred2 i) j' j'' i j) d) := by
  have hlt1 : i < G.pred1 i := (G.pred_spec i hi1 hin).1
  have hi_le1 : G.pred1 i ≤ G.N := (G.pred_spec i hi1 hin).2.1
  have h12 : G.pred1 i ≠ G.pred2 i := (G.pred_spec i hi1 hin).2.2.2.2
  have hax : (ResTree.axiomLeaf (stoneVertexClause m (G.pred1 i))).ValidDeriv mode (stoneClauses G m) learned :=
    ⟨stoneVertexClause m (G.pred1 i), stoneVertexClause_mem (by omega) hi_le1, Clause.eqv_refl _⟩
  have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m (G.pred1 i))).root
      ([] ++ (twoLearnSteps G m i j'' j sideRs lvl).map (·.piv)) := by
    intro l
    dsimp only [ResTree.root, stoneVertexClause, twoLearnSteps]
    simp only [List.nil_append, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
      split <;> rfl
    · rintro ⟨st, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      split <;> rfl
  have hnodup : ((twoLearnSteps G m i j'' j sideRs lvl).map (·.piv.var)).Nodup := by
    have hmap : (twoLearnSteps G m i j'' j sideRs lvl).map (·.piv.var) =
        (range1 m).map (fun j' => (StoneVar.p (G.pred1 i) j').toNat) := by
      dsimp only [twoLearnSteps]
      rw [List.map_map]
      apply List.map_congr_left
      intro j' _
      dsimp only [Function.comp]
      split <;> rfl
    rw [hmap]
    refine nodup_map_of_inj (fun a b h => ?_) (range1_nodup m)
    have := StoneVar.toNat_inj h
    cases this; rfl
  have hR_valid : ∀ st ∈ twoLearnSteps G m i j'' j sideRs lvl,
      st.tree.ValidDeriv mode (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m (G.pred1 i))).postorderLearned mode learned) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]) := by
    intro st hst
    dsimp only [twoLearnSteps] at hst
    rw [List.mem_map] at hst
    obtain ⟨j', hj', rfl⟩ := hst
    obtain ⟨hj'1, hj'm⟩ := mem_range1.mp hj'
    dsimp only [ResTree.postorderLearned, ResTree.learnedClauses, List.nil_append]
    by_cases heq : j' = j
    · subst heq
      rw [ite_true_of (by simp)]
      refine ⟨threeLearnedLeaf_valid (h3_1 j' hj'1 hj'm), ?_⟩
      intro l
      dsimp only [threeLearnedLeaf, learnedVertexClause, ResTree.root]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro (rfl | rfl) <;> simp
    · rw [ite_false_of (by simp [heq])]
      let activeSide := sideRs.filter (fun q => decide (q = j' ∨ q = j''))
      have hact_sub : ∀ q ∈ activeSide, q = j' ∨ q = j'' := fun q hq => by
        have := (List.mem_filter.mp hq).2; simpa using this
      cases lvl with
      | k0 =>
        have hstep := buildOneLearnStep_valid (mode := mode) hi1 hin hj'1 hj'm heq hj''1 hj''m
          hj''ne hj1 hjm hact_sub (h3_1 j' hj'1 hj'm) (h3_2 j'' hj''1 hj''m)
        refine ⟨hstep.1, Clause.eqv_trans hstep.2 ?_⟩
        intro l
        dsimp only [oneLearnClause]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · rintro ((h | h | h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inl h)
      | k1 =>
        rcases hlvl with h | ⟨rfl, h1L⟩; cases h
        obtain ⟨d, hd, hdeqv⟩ := h1L j' j'' hj'1 hj'm heq hj''1 hj''m hj''ne
        have hact_nil : List.filter (fun q => decide (q = j' ∨ q = j'')) [] = [] := rfl
        rw [hact_nil]
        refine ⟨Or.inr ⟨d, hd, hdeqv⟩, ?_⟩
        intro l
        dsimp only [ResTree.root, oneLearnClause]
        simp only [List.nil_append, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr h))
        · rintro ((h | h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
      | k2 =>
        rcases hlvl with h | ⟨rfl, h1L⟩; cases h
        obtain ⟨d, hd, hdeqv⟩ := h1L j' j'' hj'1 hj'm heq hj''1 hj''m hj''ne
        have hact_nil : List.filter (fun q => decide (q = j' ∨ q = j'')) [] = [] := rfl
        rw [hact_nil]
        refine ⟨Or.inr ⟨d, hd, hdeqv⟩, ?_⟩
        intro l
        dsimp only [ResTree.root, oneLearnClause]
        simp only [List.nil_append, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr h))
        · rintro ((h | h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
  have hR_reg : ∀ st ∈ twoLearnSteps G m i j'' j sideRs lvl,
      st.tree.IsRegularFrom ([] ++ st.piv.var ::
        (((twoLearnSteps G m i j'' j sideRs lvl).filter
          (fun s => s.piv.var != st.piv.var)).map (·.piv.var))) := by
    intro st hst
    dsimp only [twoLearnSteps] at hst
    rw [List.mem_map] at hst
    obtain ⟨j', hj', rfl⟩ := hst
    by_cases heq : j' = j
    · rw [ite_true_of (by simp [heq])]; trivial
    · rw [ite_false_of (by simp [heq])]
      cases lvl with
      | k0 =>
        apply buildOneLearnStep_regular
        · intro _ hm
          simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, pLit] at hm
          rcases hm with hm | ⟨s, ⟨hs_in, _⟩, hs⟩
          · exact pLit_var_ne_rLit_var _ _ _ hm.symm
          · dsimp only [twoLearnSteps] at hs_in
            obtain ⟨js, _, rfl⟩ := List.mem_map.mp hs_in
            by_cases hjs : js = j <;>
              simp only [hjs, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, pLit] at hs <;>
              exact pLit_var_ne_rLit_var _ _ _ hs
        · intro _ hm
          simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, pLit] at hm
          rcases hm with hm | ⟨s, ⟨hs_in, _⟩, hs⟩
          · exact pLit_var_ne_rLit_var _ _ _ hm.symm
          · dsimp only [twoLearnSteps] at hs_in
            obtain ⟨js, _, rfl⟩ := List.mem_map.mp hs_in
            by_cases hjs : js = j <;>
              simp only [hjs, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, pLit] at hs <;>
              exact pLit_var_ne_rLit_var _ _ _ hs
      | k1 => trivial
      | k2 => trivial
  have hside_disj : ∀ st ∈ twoLearnSteps G m i j'' j sideRs lvl,
      ∀ s' ∈ twoLearnSteps G m i j'' j sideRs lvl, st.piv.var ∉ s'.side.vars := by
    intro st hst s' hs' hmem
    dsimp only [twoLearnSteps] at hst hs'
    rw [List.mem_map] at hst hs'
    obtain ⟨j', _, rfl⟩ := hst
    obtain ⟨k', _, rfl⟩ := hs'
    by_cases hjj : j' = j <;>
      simp only [hjj, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, pLit] at hmem
    all_goals
      by_cases hkk : k' = j
      · simp only [hkk, ite_true] at hmem
        rw [mem_vars_iff] at hmem
        obtain ⟨l, hl, hlv⟩ := hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl; exact pLit_var_ne_rLit_var _ _ _ hlv.symm
      · simp only [hkk, ite_false] at hmem
        rw [mem_vars_iff] at hmem
        obtain ⟨l, hl, hlv⟩ := hmem
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with ⟨q, _, rfl⟩ | rfl | rfl | rfl
        · exact pLit_var_ne_rLit_var _ _ _ hlv.symm
        · dsimp only [npLit] at hlv
          have hpeq := StoneVar.toNat_inj hlv.symm; injection hpeq with hp _; exact h12 hp
        · dsimp only [npLit] at hlv
          have hieq := StoneVar.toNat_inj hlv.symm; injection hieq with hi _; omega
        · exact pLit_var_ne_rLit_var _ _ _ hlv.symm
  have hsp := resolveSpine_valid_and_regular (mode := mode) (Γ := stoneClauses G m)
    (base := []) (tLeft := .axiomLeaf (stoneVertexClause m (G.pred1 i)))
    (steps := twoLearnSteps G m i j'' j sideRs lvl) (learnedIn := learned) (banned := [])
    hL_root hax trivial hR_valid hR_reg hnodup (by simp [Clause.vars]) hside_disj (by simp)
  refine ⟨hsp.1, hsp.2.1, ?_, ?_⟩
  · have hroot := resolveSpine_root [] (.axiomLeaf (stoneVertexClause m (G.pred1 i)))
      (twoLearnSteps G m i j'' j sideRs lvl) hL_root
    refine Clause.eqv_trans hroot ?_
    intro l
    dsimp only [twoLearnSteps, twoLearnClause]
    simp only [List.nil_append, List.mem_flatMap, List.mem_map, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨st, ⟨j', _, rfl⟩, hl⟩
      by_cases heq : j' = j
      · rw [ite_true_of (by simp [heq])] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        exact Or.inr (Or.inr (Or.inr hl))
      · rw [ite_false_of (by simp [heq])] at hl
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with ⟨q, hq, rfl⟩ | rfl | rfl | rfl
        · exact Or.inl ⟨q, (List.mem_filter.mp hq).1, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · obtain ⟨j₀, hj₀, hj₀ne⟩ : ∃ j₀ ∈ range1 m, j₀ ≠ j := by
        by_cases hj1eq : j = 1
        · exact ⟨2, mem_range1.mpr ⟨by omega, hm⟩, by omega⟩
        · exact ⟨1, mem_range1.mpr ⟨Nat.le_refl 1, by omega⟩, Ne.symm hj1eq⟩
      rintro (⟨q, hq, rfl⟩ | rfl | rfl | rfl)
      · obtain ⟨hq1, hqm, hqne⟩ := hside q hq
        refine ⟨_, ⟨q, mem_range1.mpr ⟨hq1, hqm⟩, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hqne])]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp⟩, rfl⟩)
      · refine ⟨_, ⟨j₀, hj₀, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hj₀ne])]
        exact List.mem_append_right _ (by simp)
      · refine ⟨_, ⟨j₀, hj₀, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hj₀ne])]
        exact List.mem_append_right _ (by simp)
      · refine ⟨_, ⟨j₀, hj₀, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hj₀ne])]
        exact List.mem_append_right _ (by simp)
  · intro hk0 hsnil j' hj'1 hj'm hj'ne
    subst hk0; subst hsnil
    let tr := buildOneLearnStep G i j' j'' j []
    have hst_in : { piv := pLit (G.pred1 i) j',
                    side := [npLit (G.pred2 i) j'', npLit i j, rLit j],
                    tree := tr } ∈ twoLearnSteps G m i j'' j [] .k0 := by
      dsimp only [twoLearnSteps]
      refine List.mem_map.mpr ⟨j', mem_range1.mpr ⟨hj'1, hj'm⟩, ?_⟩
      rw [ite_false_of (by simp [hj'ne])]
      rfl
    have h1 := buildOneLearnStep_valid (mode := mode) hi1 hin hj'1 hj'm hj'ne hj''1 hj''m
      hj''ne hj1 hjm (fun _ h => False.elim (List.not_mem_nil h)) (h3_1 j' hj'1 hj'm) (h3_2 j'' hj''1 hj''m)
    have hnl : tr.isLeaf = false := by
      by_cases h12' : j' = j'' <;> simp [tr, buildOneLearnStep, h12', ResTree.isLeaf]
    have hmem_tr : tr.root ∈ tr.learnedClauses mode :=
      ResTree.root_mem_learnedClauses_of_input hnl (buildOneLearnStep_isInputDeriv G i j' j'' j [])
    refine ⟨tr.root, hsp.2.2 _ hst_in _ hmem_tr, Clause.eqv_symm ?_⟩
    simpa using h1.2

/-- Step list for `buildLearnClauseSide`. -/
def learnClauseSteps (G : StoneDAG) (m i j : Nat) (sideRs : List Nat) (lvl : LearnLevel) :
    List SpineStep :=
  (range1 m).map fun j'' =>
    if j'' == j then
      { piv := pLit (G.pred2 i) j''
        side := [rLit j]
        tree := threeLearnedLeaf (G.pred2 i) j }
    else
      let tr := match lvl with
        | .k2 => .lemmaLeaf (sideRs.map nrLit ++ twoLearnClause (G.pred2 i) j'' i j)
        | _ => buildTwoLearnTree G m i j'' j sideRs lvl
      { piv := pLit (G.pred2 i) j''
        side := sideRs.map nrLit ++ [npLit i j, rLit j]
        tree := tr }

/-- Constructive `Theorem 2.2` & `Theorem 2.3`: regular tree-like derivation of
`sideRs.map nrLit ++ [npLit i j, rLit j]` from `stoneClauses G m` and `3`-learned predecessors
`i' = G.pred1 i`, `i'' = G.pred2 i`. -/
def buildLearnClauseSide (G : StoneDAG) (m i j : Nat) (sideRs : List Nat) (lvl : LearnLevel) :
    ResTree :=
  resolveSpine [] (.axiomLeaf (stoneVertexClause m (G.pred2 i)))
    (learnClauseSteps G m i j sideRs lvl)

/-- Standard `Theorem 2.2` specialization (`sideRs = []`). -/
def buildLearnClause (G : StoneDAG) (m i j : Nat) (lvl : LearnLevel) : ResTree :=
  buildLearnClauseSide G m i j [] lvl

/-- Size bound of `buildLearnClauseSide`: at most `6 * m^2 + 2 * m + 1`. -/
theorem buildLearnClauseSide_size_le (G : StoneDAG) (m i j : Nat) (sideRs : List Nat)
    (lvl : LearnLevel) :
    (buildLearnClauseSide G m i j sideRs lvl).size ≤ 6 * m * m + 2 * m + 1 := by
  dsimp only [buildLearnClauseSide, learnClauseSteps]
  rw [resolveSpine_size]
  dsimp only [ResTree.size]
  let stepFn : Nat → SpineStep := fun j'' =>
    if j'' == j then
      { piv := pLit (G.pred2 i) j'', side := [rLit j], tree := threeLearnedLeaf (G.pred2 i) j }
    else
      let tr := match lvl with
        | .k2 => ResTree.lemmaLeaf (sideRs.map nrLit ++ twoLearnClause (G.pred2 i) j'' i j)
        | _ => buildTwoLearnTree G m i j'' j sideRs lvl
      { piv := pLit (G.pred2 i) j'', side := sideRs.map nrLit ++ [npLit i j, rLit j], tree := tr }
  change 1 + (List.map (fun s => s.tree.size + 1) ((range1 m).map stepFn)).sum ≤ 6 * m * m + 2 * m + 1
  have hstep : ∀ a, (stepFn a).tree.size + 1 ≤ 6 * m + 2 := by
    intro a
    dsimp only [stepFn]
    split
    · simp [threeLearnedLeaf, ResTree.size]
    · cases lvl
      · dsimp only
        have hs := buildTwoLearnTree_size_le G m i a j sideRs .k0
        omega
      · dsimp only
        have hs := buildTwoLearnTree_size_le G m i a j sideRs .k1
        omega
      · simp [ResTree.size]
  have hsum : ∀ (l : List Nat),
      (List.map (fun s => s.tree.size + 1) (l.map stepFn)).sum ≤ (6 * m + 2) * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ihas =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      have hs := hstep a
      omega
  have h1 := hsum (range1 m)
  rw [length_range1] at h1
  have hmul : (6 * m + 2) * m = 6 * m * m + 2 * m := by
    simp [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Size bound of `buildLearnClause`. -/
theorem buildLearnClause_size_le (G : StoneDAG) (m i j : Nat) (lvl : LearnLevel) :
    (buildLearnClause G m i j lvl).size ≤ 6 * m * m + 2 * m + 1 :=
  buildLearnClauseSide_size_le G m i j [] lvl

/-- At level `k2`, `buildLearnClauseSide` is an input subderivation (`Def. 1.9`). -/
theorem buildLearnClauseSide_k2_isInputDeriv (G : StoneDAG) (m i j : Nat) (sideRs : List Nat) :
    (buildLearnClauseSide G m i j sideRs .k2).isInputDeriv = true := by
  dsimp only [buildLearnClauseSide, learnClauseSteps]
  apply resolveSpine_isInputDeriv
  · rfl
  · intro st hst
    rw [List.mem_map] at hst
    obtain ⟨j'', _, rfl⟩ := hst
    split <;> rfl

/-- Pivot variables of `buildLearnClauseSide` are strictly `p_{pred1 i, k}`, `p_{pred2 i, k}`
(`1 ≤ k ≤ m`), and `r_k` (`k ≠ j`, `k ∉ sideRs`). -/
theorem buildLearnClauseSide_resolvedVars (G : StoneDAG) (m i j : Nat) (sideRs : List Nat)
    (lvl : LearnLevel) :
    ∀ v ∈ (buildLearnClauseSide G m i j sideRs lvl).resolvedVars,
      (∃ k, 1 ≤ k ∧ k ≤ m ∧
        (v = (StoneVar.p (G.pred1 i) k).toNat ∨ v = (StoneVar.p (G.pred2 i) k).toNat)) ∨
      (∃ k, k ≠ j ∧ k ∉ sideRs ∧ v = (StoneVar.r k).toNat) := by
  intro v hv
  dsimp only [buildLearnClauseSide, learnClauseSteps] at hv
  rcases resolveSpine_resolvedVars _ _ _ v hv with hax | ⟨st, hst, hvs⟩
  · simp [ResTree.resolvedVars] at hax
  · rw [List.mem_map] at hst
    obtain ⟨j'', hj'', rfl⟩ := hst
    obtain ⟨hj''1, hj''m⟩ := mem_range1.mp hj''
    by_cases heq : j'' = j
    · rw [ite_true_of (by simp [heq])] at hvs
      rcases hvs with rfl | htr
      · exact Or.inl ⟨j'', hj''1, hj''m, Or.inr rfl⟩
      · simp [threeLearnedLeaf, ResTree.resolvedVars] at htr
    · rw [ite_false_of (by simp [heq])] at hvs
      rcases hvs with rfl | htr
      · exact Or.inl ⟨j'', hj''1, hj''m, Or.inr rfl⟩
      · cases lvl
        · dsimp only at htr
          rcases buildTwoLearnTree_resolvedVars G m i j'' j sideRs .k0 heq v htr with
            ⟨k, hk1, hkm, rfl⟩ | ⟨k, hkne, hkns, rfl⟩
          · exact Or.inl ⟨k, hk1, hkm, Or.inl rfl⟩
          · exact Or.inr ⟨k, hkne, hkns, rfl⟩
        · dsimp only at htr
          rcases buildTwoLearnTree_resolvedVars G m i j'' j sideRs .k1 heq v htr with
            ⟨k, hk1, hkm, rfl⟩ | ⟨k, hkne, hkns, rfl⟩
          · exact Or.inl ⟨k, hk1, hkm, Or.inl rfl⟩
          · exact Or.inr ⟨k, hkne, hkns, rfl⟩
        · simp [ResTree.resolvedVars] at htr

/-- Validity, regularity, root clause, and learning advancement for `buildLearnClauseSide`
(`Theorem 2.2` and `Theorem 2.3`). -/
theorem buildLearnClauseSide_valid {mode : ProofMode} {G : StoneDAG} {m i j : Nat}
    {sideRs : List Nat} {lvl : LearnLevel} {learned : List Clause}
    (hi1 : 1 ≤ i) (hin : i ≤ G.n) (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hside : ∀ q ∈ sideRs, 1 ≤ q ∧ q ≤ m ∧ q ≠ j)
    (hlvl : lvl = .k0 ∨
      (lvl = .k1 ∧ sideRs = [] ∧ IsClauseOneLearned m G (stoneClauses G m) learned i j) ∨
      (lvl = .k2 ∧ sideRs = [] ∧ IsClauseTwoLearned m G (stoneClauses G m) learned i j))
    (h3_1 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred1 i))
    (h3_2 : IsVertexThreeLearned (stoneClauses G m) learned m (G.pred2 i)) :
    (buildLearnClauseSide G m i j sideRs lvl).ValidDeriv mode (stoneClauses G m) learned ∧
    (buildLearnClauseSide G m i j sideRs lvl).IsRegularFrom [] ∧
    Clause.Eqv (buildLearnClauseSide G m i j sideRs lvl).root
      (sideRs.map nrLit ++ learnedVertexClause i j) ∧
    (sideRs = [] →
      (lvl = .k0 → IsClauseOneLearned m G (stoneClauses G m)
        ((buildLearnClauseSide G m i j sideRs lvl).postorderLearned mode learned) i j) ∧
      (lvl = .k1 → IsClauseTwoLearned m G (stoneClauses G m)
        ((buildLearnClauseSide G m i j sideRs lvl).postorderLearned mode learned) i j) ∧
      (lvl = .k2 → IsClauseThreeLearned (stoneClauses G m)
        ((buildLearnClauseSide G m i j sideRs lvl).postorderLearned mode learned) i j) ∧
      (mode ≠ .regRTI → IsClauseThreeLearned (stoneClauses G m)
        ((buildLearnClauseSide G m i j sideRs lvl).postorderLearned mode learned) i j)) := by
  have hi_lt2 : i < G.pred2 i := (G.pred_spec i hi1 hin).2.2.1
  have hi_le2 : G.pred2 i ≤ G.N := (G.pred_spec i hi1 hin).2.2.2.1
  have h12 : G.pred1 i ≠ G.pred2 i := (G.pred_spec i hi1 hin).2.2.2.2
  have hax : (ResTree.axiomLeaf (stoneVertexClause m (G.pred2 i))).ValidDeriv mode (stoneClauses G m) learned :=
    ⟨stoneVertexClause m (G.pred2 i), stoneVertexClause_mem (by omega) hi_le2, Clause.eqv_refl _⟩
  have hL_root : Clause.Eqv (ResTree.axiomLeaf (stoneVertexClause m (G.pred2 i))).root
      ([] ++ (learnClauseSteps G m i j sideRs lvl).map (·.piv)) := by
    intro l
    dsimp only [ResTree.root, stoneVertexClause, learnClauseSteps]
    simp only [List.nil_append, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
      split <;> rfl
    · rintro ⟨st, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      split <;> rfl
  have hnodup : ((learnClauseSteps G m i j sideRs lvl).map (·.piv.var)).Nodup := by
    have hmap : (learnClauseSteps G m i j sideRs lvl).map (·.piv.var) =
        (range1 m).map (fun j'' => (StoneVar.p (G.pred2 i) j'').toNat) := by
      dsimp only [learnClauseSteps]
      rw [List.map_map]
      apply List.map_congr_left
      intro j'' _
      dsimp only [Function.comp]
      split <;> rfl
    rw [hmap]
    refine nodup_map_of_inj (fun a b h => ?_) (range1_nodup m)
    have := StoneVar.toNat_inj h
    cases this; rfl
  have hlvl_two : ∀ {j''}, 1 ≤ j'' → j'' ≤ m → j'' ≠ j →
      lvl = .k0 ∨ lvl = .k1 →
      lvl = .k0 ∨ (sideRs = [] ∧ IsClauseOneLearned m G (stoneClauses G m) learned i j) := by
    intro j'' _ _ _ h01
    rcases hlvl with rfl | ⟨rfl, rfl, h1⟩ | ⟨rfl, _, _⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, h1⟩
    · rcases h01 with h | h <;> cases h
  have hR_valid : ∀ st ∈ learnClauseSteps G m i j sideRs lvl,
      st.tree.ValidDeriv mode (stoneClauses G m)
        ((ResTree.axiomLeaf (stoneVertexClause m (G.pred2 i))).postorderLearned mode learned) ∧
      Clause.Eqv st.tree.root (st.side ++ [st.piv.neg]) := by
    intro st hst
    dsimp only [learnClauseSteps] at hst
    rw [List.mem_map] at hst
    obtain ⟨j'', hj'', rfl⟩ := hst
    obtain ⟨hj''1, hj''m⟩ := mem_range1.mp hj''
    dsimp only [ResTree.postorderLearned, ResTree.learnedClauses, List.nil_append]
    by_cases heq : j'' = j
    · subst heq
      rw [ite_true_of (by simp)]
      refine ⟨threeLearnedLeaf_valid (h3_2 j'' hj''1 hj''m), ?_⟩
      intro l
      dsimp only [threeLearnedLeaf, learnedVertexClause, ResTree.root]
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro (rfl | rfl) <;> simp
    · rw [ite_false_of (by simp [heq])]
      cases lvl with
      | k0 =>
        have htwo := buildTwoLearnTree_valid (mode := mode) (lvl := .k0) hi1 hin hm hj''1 hj''m
          heq hj1 hjm hside (Or.inl rfl) h3_1 h3_2
        refine ⟨htwo.1, Clause.eqv_trans htwo.2.2.1 ?_⟩
        intro l
        dsimp only [twoLearnClause]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr h))
        · rintro ((h | h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h)
      | k1 =>
        have htwo := buildTwoLearnTree_valid (mode := mode) (lvl := .k1) hi1 hin hm hj''1 hj''m
          heq hj1 hjm hside (hlvl_two hj''1 hj''m heq (Or.inr rfl)) h3_1 h3_2
        refine ⟨htwo.1, Clause.eqv_trans htwo.2.2.1 ?_⟩
        intro l
        dsimp only [twoLearnClause]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inl (Or.inr (Or.inr h))
        · rintro ((h | h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h)
      | k2 =>
        rcases hlvl with h | ⟨h, _, _⟩ | ⟨_, rfl, h2L⟩
        · cases h
        · cases h
        obtain ⟨d, hd, hdeqv⟩ := h2L j'' hj''1 hj''m heq
        refine ⟨Or.inr ⟨d, hd, hdeqv⟩, ?_⟩
        intro l
        dsimp only [ResTree.root, twoLearnClause]
        simp only [List.nil_append, List.map_nil, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | h)
          · exact Or.inr h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
  have hR_reg : ∀ st ∈ learnClauseSteps G m i j sideRs lvl,
      st.tree.IsRegularFrom ([] ++ st.piv.var ::
        (((learnClauseSteps G m i j sideRs lvl).filter
          (fun s => s.piv.var != st.piv.var)).map (·.piv.var))) := by
    intro st hst
    dsimp only [learnClauseSteps] at hst
    rw [List.mem_map] at hst
    obtain ⟨j'', hj'', rfl⟩ := hst
    by_cases heq : j'' = j
    · rw [ite_true_of (by simp [heq])]; trivial
    · rw [ite_false_of (by simp [heq])]
      cases lvl with
      | k2 => trivial
      | k0 =>
        obtain ⟨hj''1, hj''m⟩ := mem_range1.mp hj''
        have htwo := buildTwoLearnTree_valid (mode := mode) (lvl := .k0) hi1 hin hm hj''1 hj''m
          heq hj1 hjm hside (Or.inl rfl) h3_1 h3_2
        refine ResTree.isRegularFrom_of_resolvedVars htwo.2.1 ?_
        intro v hv hmem
        exfalso
        rcases buildTwoLearnTree_resolvedVars G m i j'' j sideRs .k0 heq v hv with
          ⟨k, _, _, rfl⟩ | ⟨k, _, _, rfl⟩
        · simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, pLit] at hmem
          rcases hmem with h | ⟨s, ⟨hs_in, _⟩, hs⟩
          · have hpeq := StoneVar.toNat_inj h
            injection hpeq with hp _
            exact h12 hp
          · dsimp only [learnClauseSteps] at hs_in
            obtain ⟨js, _, rfl⟩ := List.mem_map.mp hs_in
            by_cases hjs : js = j <;>
              simp only [hjs, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, pLit] at hs
            · have hpeq := StoneVar.toNat_inj hs
              injection hpeq with hp _
              exact h12 hp.symm
            · have hpeq := StoneVar.toNat_inj hs
              injection hpeq with hp _
              exact h12 hp.symm
        · simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, pLit] at hmem
          rcases hmem with h | ⟨s, ⟨hs_in, _⟩, hs⟩
          · exact pLit_var_ne_rLit_var _ _ _ h.symm
          · dsimp only [learnClauseSteps] at hs_in
            obtain ⟨js, _, rfl⟩ := List.mem_map.mp hs_in
            by_cases hjs : js = j <;>
              simp only [hjs, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, pLit] at hs
            · exact pLit_var_ne_rLit_var _ _ _ hs
            · exact pLit_var_ne_rLit_var _ _ _ hs
      | k1 =>
        obtain ⟨hj''1, hj''m⟩ := mem_range1.mp hj''
        have htwo := buildTwoLearnTree_valid (mode := mode) (lvl := .k1) hi1 hin hm hj''1 hj''m
          heq hj1 hjm hside (hlvl_two hj''1 hj''m heq (Or.inr rfl)) h3_1 h3_2
        refine ResTree.isRegularFrom_of_resolvedVars htwo.2.1 ?_
        intro v hv hmem
        exfalso
        rcases buildTwoLearnTree_resolvedVars G m i j'' j sideRs .k1 heq v hv with
          ⟨k, _, _, rfl⟩ | ⟨k, _, _, rfl⟩
        · simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, pLit] at hmem
          rcases hmem with h | ⟨s, ⟨hs_in, _⟩, hs⟩
          · have hpeq := StoneVar.toNat_inj h
            injection hpeq with hp _
            exact h12 hp
          · dsimp only [learnClauseSteps] at hs_in
            obtain ⟨js, _, rfl⟩ := List.mem_map.mp hs_in
            by_cases hjs : js = j <;>
              simp only [hjs, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, pLit] at hs
            · have hpeq := StoneVar.toNat_inj hs
              injection hpeq with hp _
              exact h12 hp.symm
            · have hpeq := StoneVar.toNat_inj hs
              injection hpeq with hp _
              exact h12 hp.symm
        · simp only [List.nil_append, List.mem_cons, List.mem_map, List.mem_filter, pLit] at hmem
          rcases hmem with h | ⟨s, ⟨hs_in, _⟩, hs⟩
          · exact pLit_var_ne_rLit_var _ _ _ h.symm
          · dsimp only [learnClauseSteps] at hs_in
            obtain ⟨js, _, rfl⟩ := List.mem_map.mp hs_in
            by_cases hjs : js = j <;>
              simp only [hjs, beq_self_eq_true, beq_iff_eq, ite_true, ite_false, pLit] at hs
            · exact pLit_var_ne_rLit_var _ _ _ hs
            · exact pLit_var_ne_rLit_var _ _ _ hs
  have hside_disj : ∀ st ∈ learnClauseSteps G m i j sideRs lvl,
      ∀ s' ∈ learnClauseSteps G m i j sideRs lvl, st.piv.var ∉ s'.side.vars := by
    intro st hst s' hs' hm
    dsimp only [learnClauseSteps] at hst hs'
    rw [List.mem_map] at hst hs'
    obtain ⟨j'', _, rfl⟩ := hst
    obtain ⟨k'', _, rfl⟩ := hs'
    by_cases h1 : j'' = j <;> by_cases h2 : k'' = j <;>
      simp only [h1, h2, beq_self_eq_true, beq_iff_eq, ite_true, ite_false] at hm <;>
      (rw [mem_vars_iff] at hm; obtain ⟨l, hl, hlv⟩ := hm;
       simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl)
    · subst hl; exact pLit_var_ne_rLit_var _ _ _ hlv.symm
    · rcases hl with ⟨q, _, rfl⟩ | rfl | rfl
      · exact pLit_var_ne_rLit_var _ _ _ hlv.symm
      · dsimp only [pLit, npLit] at hlv
        have hpi := StoneVar.toNat_inj hlv.symm
        injection hpi with hi_eq _
        omega
      · exact pLit_var_ne_rLit_var _ _ _ hlv.symm
    · subst hl; exact pLit_var_ne_rLit_var _ _ _ hlv.symm
    · rcases hl with ⟨q, _, rfl⟩ | rfl | rfl
      · exact pLit_var_ne_rLit_var _ _ _ hlv.symm
      · dsimp only [pLit, npLit] at hlv
        have hpi := StoneVar.toNat_inj hlv.symm
        injection hpi with hi_eq _
        omega
      · exact pLit_var_ne_rLit_var _ _ _ hlv.symm
  have hsp := resolveSpine_valid_and_regular (mode := mode) (Γ := stoneClauses G m)
    (base := []) (tLeft := .axiomLeaf (stoneVertexClause m (G.pred2 i)))
    (steps := learnClauseSteps G m i j sideRs lvl) (learnedIn := learned) (banned := [])
    hL_root hax trivial hR_valid hR_reg hnodup (by simp [Clause.vars]) hside_disj (by simp)
  have hroot_eqv : Clause.Eqv (buildLearnClauseSide G m i j sideRs lvl).root
      (sideRs.map nrLit ++ learnedVertexClause i j) := by
    have hroot := resolveSpine_root [] (.axiomLeaf (stoneVertexClause m (G.pred2 i)))
      (learnClauseSteps G m i j sideRs lvl) hL_root
    refine Clause.eqv_trans hroot ?_
    intro l
    dsimp only [learnClauseSteps, learnedVertexClause]
    simp only [List.nil_append, List.mem_flatMap, List.mem_map, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨st, ⟨j'', _, rfl⟩, hl⟩
      by_cases heq : j'' = j
      · rw [ite_true_of (by simp [heq])] at hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        exact Or.inr (Or.inr hl)
      · rw [ite_false_of (by simp [heq])] at hl
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with ⟨q, hq, rfl⟩ | rfl | rfl
        · exact Or.inl ⟨q, hq, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · rintro (⟨q, hq, rfl⟩ | rfl | rfl)
      · obtain ⟨j₀, hj₀, hj₀ne⟩ : ∃ j₀ ∈ range1 m, j₀ ≠ j := by
          by_cases hj1eq : j = 1
          · exact ⟨2, mem_range1.mpr ⟨by omega, hm⟩, by omega⟩
          · exact ⟨1, mem_range1.mpr ⟨Nat.le_refl 1, by omega⟩, Ne.symm hj1eq⟩
        refine ⟨_, ⟨j₀, hj₀, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hj₀ne])]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      · obtain ⟨j₀, hj₀, hj₀ne⟩ : ∃ j₀ ∈ range1 m, j₀ ≠ j := by
          by_cases hj1eq : j = 1
          · exact ⟨2, mem_range1.mpr ⟨by omega, hm⟩, by omega⟩
          · exact ⟨1, mem_range1.mpr ⟨Nat.le_refl 1, by omega⟩, Ne.symm hj1eq⟩
        refine ⟨_, ⟨j₀, hj₀, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hj₀ne])]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      · obtain ⟨j₀, hj₀, hj₀ne⟩ : ∃ j₀ ∈ range1 m, j₀ ≠ j := by
          by_cases hj1eq : j = 1
          · exact ⟨2, mem_range1.mpr ⟨by omega, hm⟩, by omega⟩
          · exact ⟨1, mem_range1.mpr ⟨Nat.le_refl 1, by omega⟩, Ne.symm hj1eq⟩
        refine ⟨_, ⟨j₀, hj₀, rfl⟩, ?_⟩
        rw [ite_false_of (by simp [hj₀ne])]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine ⟨hsp.1, hsp.2.1, hroot_eqv, ?_⟩
  intro hsnil
  subst hsnil
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hk0 j' j'' hj'1 hj'm hj'ne hj''1 hj''m hj''ne
    subst hk0
    have htwo := buildTwoLearnTree_valid (mode := mode) hi1 hin hm hj''1 hj''m hj''ne hj1 hjm
      (fun _ h => False.elim (List.not_mem_nil h)) (Or.inl rfl) h3_1 h3_2
    obtain ⟨d, hd, hdeqv⟩ := htwo.2.2.2 rfl rfl j' hj'1 hj'm hj'ne
    have hst_in : { piv := pLit (G.pred2 i) j'',
                    side := [npLit i j, rLit j],
                    tree := buildTwoLearnTree G m i j'' j [] .k0 } ∈
        learnClauseSteps G m i j [] .k0 := by
      dsimp only [learnClauseSteps]
      refine List.mem_map.mpr ⟨j'', mem_range1.mpr ⟨hj''1, hj''m⟩, ?_⟩
      rw [ite_false_of (by simp [hj''ne])]
      rfl
    exact ⟨d, ResTree.mem_postorderLearned_of_learned (hsp.2.2 _ hst_in _ hd), hdeqv⟩
  · intro hk1 j'' hj''1 hj''m hj''ne
    subst hk1
    have htwo := buildTwoLearnTree_valid (mode := mode) hi1 hin hm hj''1 hj''m hj''ne hj1 hjm
      (by simp) (hlvl_two hj''1 hj''m hj''ne (Or.inr rfl)) h3_1 h3_2
    have hnl : (buildTwoLearnTree G m i j'' j [] .k1).isLeaf = false := by
      dsimp only [buildTwoLearnTree]
      apply resolveSpine_isNode_of_ne_nil
      intro hnil
      have := congrArg List.length hnil
      simp [twoLearnSteps, length_range1] at this
      omega
    have hmem_tr : (buildTwoLearnTree G m i j'' j [] .k1).root ∈
        (buildTwoLearnTree G m i j'' j [] .k1).learnedClauses mode :=
      ResTree.root_mem_learnedClauses_of_input hnl
        (buildTwoLearnTree_isInputDeriv G m i j'' j [] .k1 (by simp))
    have hst_in : { piv := pLit (G.pred2 i) j'',
                    side := [npLit i j, rLit j],
                    tree := buildTwoLearnTree G m i j'' j [] .k1 } ∈
        learnClauseSteps G m i j [] .k1 := by
      dsimp only [learnClauseSteps]
      refine List.mem_map.mpr ⟨j'', mem_range1.mpr ⟨hj''1, hj''m⟩, ?_⟩
      rw [ite_false_of (by simp [hj''ne])]
      rfl
    exact ⟨(buildTwoLearnTree G m i j'' j [] .k1).root,
      ResTree.mem_postorderLearned_of_learned (hsp.2.2 _ hst_in _ hmem_tr),
      Clause.eqv_symm (by simpa using htwo.2.2.1)⟩
  · intro hk2
    subst hk2
    have hnl : (buildLearnClauseSide G m i j [] .k2).isLeaf = false := by
      dsimp only [buildLearnClauseSide]
      apply resolveSpine_isNode_of_ne_nil
      intro hnil
      have := congrArg List.length hnil
      simp [learnClauseSteps, length_range1] at this
      omega
    have hmem : (buildLearnClauseSide G m i j [] .k2).root ∈
        (buildLearnClauseSide G m i j [] .k2).learnedClauses mode :=
      ResTree.root_mem_learnedClauses_of_input hnl (buildLearnClauseSide_k2_isInputDeriv G m i j [])
    exact Or.inr ⟨(buildLearnClauseSide G m i j [] .k2).root,
      ResTree.mem_postorderLearned_of_learned hmem, Clause.eqv_symm (by simpa using hroot_eqv)⟩
  · intro hmode
    have hnl : (buildLearnClauseSide G m i j [] lvl).isLeaf = false := by
      dsimp only [buildLearnClauseSide]
      apply resolveSpine_isNode_of_ne_nil
      intro hnil
      have := congrArg List.length hnil
      simp [learnClauseSteps, length_range1] at this
      omega
    have hmem : (buildLearnClauseSide G m i j [] lvl).root ∈
        (buildLearnClauseSide G m i j [] lvl).learnedClauses mode :=
      ResTree.root_mem_learnedClauses_of_nonRTI hmode hnl
    exact Or.inr ⟨(buildLearnClauseSide G m i j [] lvl).root,
      ResTree.mem_postorderLearned_of_learned hmem, Clause.eqv_symm (by simpa using hroot_eqv)⟩

/-- Left-associative `w-resolution` spine that preserves a fixed clause `C` across every step
`(piv, tr)`. -/
def keepClauseSpine (C : Clause) (tLeft : ResTree) : List (Lit × ResTree) → ResTree
  | [] => tLeft
  | step :: rest => keepClauseSpine C (.node step.1 C tLeft step.2) rest

/-- Size of `keepClauseSpine`. -/
theorem keepClauseSpine_size (C : Clause) (tLeft : ResTree) (steps : List (Lit × ResTree)) :
    (keepClauseSpine C tLeft steps).size =
      tLeft.size + (steps.map (fun s => s.2.size + 1)).sum := by
  induction steps generalizing tLeft with
  | nil => simp [keepClauseSpine]
  | cons st rest ih =>
    dsimp only [keepClauseSpine]
    rw [ih, List.map_cons, List.sum_cons]
    simp only [ResTree.size]
    omega

/-- Root clause equivalence of `keepClauseSpine`. -/
theorem keepClauseSpine_root_eqv (C : Clause) (tLeft : ResTree) (steps : List (Lit × ResTree))
    (hL : Clause.Eqv tLeft.root C) :
    Clause.Eqv (keepClauseSpine C tLeft steps).root C := by
  induction steps generalizing tLeft with
  | nil => exact hL
  | cons st rest ih =>
    dsimp only [keepClauseSpine]
    exact ih (.node st.1 C tLeft st.2) (Clause.eqv_refl C)

/-- Pivot variables occurring in `keepClauseSpine`. -/
theorem keepClauseSpine_resolvedVars (C : Clause) (tLeft : ResTree) (steps : List (Lit × ResTree)) :
    ∀ v ∈ (keepClauseSpine C tLeft steps).resolvedVars,
      v ∈ tLeft.resolvedVars ∨
      (∃ s ∈ steps, v = s.1.var ∨ v ∈ s.2.resolvedVars) := by
  induction steps generalizing tLeft with
  | nil =>
    intro v hv
    exact Or.inl hv
  | cons st rest ih =>
    intro v hv
    dsimp only [keepClauseSpine] at hv
    rcases ih (.node st.1 C tLeft st.2) v hv with hnode | ⟨s, hs, hvs⟩
    · dsimp only [ResTree.resolvedVars] at hnode
      simp only [List.mem_cons, List.mem_append] at hnode
      rcases hnode with rfl | hlv | hrv
      · exact Or.inr ⟨st, List.mem_cons_self .., Or.inl rfl⟩
      · exact Or.inl hlv
      · exact Or.inr ⟨st, List.mem_cons_self .., Or.inr hrv⟩
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hvs⟩

/-- Learned clauses from `tLeft` remain in `(keepClauseSpine C tLeft steps).learnedClauses`. -/
theorem keepClauseSpine_left_learned_mem {mode : ProofMode} (C : Clause) (tLeft : ResTree)
    (steps : List (Lit × ResTree)) {d : Clause} (hd : d ∈ tLeft.learnedClauses mode) :
    d ∈ (keepClauseSpine C tLeft steps).learnedClauses mode := by
  induction steps generalizing tLeft with
  | nil => exact hd
  | cons st _ ih =>
    dsimp only [keepClauseSpine]
    exact ih (.node st.1 C tLeft st.2) (ResTree.mem_learnedClauses_left hd)

/-- Validity, regularity, and postorder learned-clause preservation for `keepClauseSpine`
in `regWRTL`. -/
theorem keepClauseSpine_valid_and_regular {Γ : List Clause}
    {C : Clause} {tLeft : ResTree} {steps : List (Lit × ResTree)}
    {learnedIn baseLearned : List Clause} {banned : List Nat}
    (hL_root : Clause.Eqv tLeft.root C)
    (hL_valid : tLeft.ValidDeriv .regWRTL Γ learnedIn)
    (hL_reg : tLeft.IsRegularFrom (banned ++ steps.map (·.1.var)))
    (hL_base : ∀ d ∈ baseLearned, d ∈ tLeft.postorderLearned .regWRTL learnedIn)
    (hR_valid : ∀ s ∈ steps, s.2.ValidDeriv .regWRTL Γ baseLearned)
    (hR_rule : ∀ s ∈ steps,
      s.1.neg ∉ C ∧ s.1 ∉ C ∧ s.1 ∉ s.2.root ∧ (∀ l ∈ s.2.root, l = s.1.neg ∨ l ∈ C))
    (hR_reg : ∀ s ∈ steps, s.2.IsRegularFrom (banned ++ steps.map (·.1.var)))
    (h_var_nodup : (steps.map (·.1.var)).Nodup)
    (h_banned_disj : ∀ s ∈ steps, s.1.var ∉ banned) :
    (keepClauseSpine C tLeft steps).ValidDeriv .regWRTL Γ learnedIn ∧
    (keepClauseSpine C tLeft steps).IsRegularFrom banned ∧
    (∀ s ∈ steps, ∀ d ∈ s.2.learnedClauses .regWRTL,
      d ∈ (keepClauseSpine C tLeft steps).learnedClauses .regWRTL) := by
  induction steps generalizing tLeft with
  | nil =>
    refine ⟨hL_valid, ?_, by simp⟩
    simpa [keepClauseSpine] using hL_reg
  | cons st rest ih =>
    dsimp only [keepClauseSpine]
    have hnodup_rest : (rest.map (·.1.var)).Nodup := (List.nodup_cons.mp h_var_nodup).2
    have hst_not_rest : st.1.var ∉ rest.map (·.1.var) := (List.nodup_cons.mp h_var_nodup).1
    have hst_rule := hR_rule st (List.mem_cons_self ..)
    obtain ⟨hnaC, haC, hnbR, hsubR⟩ := hst_rule
    have hst_neg_left : st.1.neg ∉ tLeft.root := fun hm => hnaC ((hL_root st.1.neg).mp hm)
    have hres_eqv : Clause.Eqv C (resolventList st.1 tLeft.root st.2.root) := by
      intro l
      rw [mem_resolventList_iff]
      constructor
      · intro hl
        have hne : l ≠ st.1 := fun heq => haC (heq ▸ hl)
        exact Or.inl ⟨(hL_root l).mpr hl, hne⟩
      · rintro (⟨hlL, _⟩ | ⟨hlR, hne⟩)
        · exact (hL_root l).mp hlL
        · rcases hsubR l hlR with rfl | hlC
          · exact absurd rfl hne
          · exact hlC
    have hst_valid_mono : st.2.ValidDeriv .regWRTL Γ (tLeft.postorderLearned .regWRTL learnedIn) :=
      ResTree.ValidDeriv.mono
        (fun d hd => ⟨d, hL_base d hd, Clause.eqv_refl d⟩)
        (hR_valid st (List.mem_cons_self ..))
    let nodeL : ResTree := .node st.1 C tLeft st.2
    have hnodeL_valid : nodeL.ValidDeriv .regWRTL Γ learnedIn :=
      ⟨hL_valid, hst_valid_mono, ⟨hst_neg_left, hnbR, hres_eqv⟩⟩
    have hnodeL_reg : nodeL.IsRegularFrom (banned ++ rest.map (·.1.var)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hbm | hrm
        · exact h_banned_disj st (List.mem_cons_self ..) hbm
        · exact hst_not_rest hrm
      · refine ResTree.IsRegularFrom.mono (fun v hv => ?_) hL_reg
        simp only [List.mem_append, List.mem_cons, List.map_cons] at hv ⊢
        rcases hv with rfl | hbm | hrm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hbm
        · exact Or.inr (Or.inr hrm)
      · refine ResTree.IsRegularFrom.mono (fun v hv => ?_) (hR_reg st (List.mem_cons_self ..))
        simp only [List.mem_append, List.mem_cons, List.map_cons] at hv ⊢
        rcases hv with rfl | hbm | hrm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hbm
        · exact Or.inr (Or.inr hrm)
    have hnodeL_base : ∀ d ∈ baseLearned, d ∈ nodeL.postorderLearned .regWRTL learnedIn := by
      intro d hd
      have h1 := hL_base d hd
      dsimp only [ResTree.postorderLearned] at h1 ⊢
      rcases List.mem_append.mp h1 with hl | hi
      · exact List.mem_append_left _ (ResTree.mem_learnedClauses_left hl)
      · exact List.mem_append_right _ hi
    have hrec := ih (tLeft := nodeL) (Clause.eqv_refl C) hnodeL_valid hnodeL_reg hnodeL_base
      (fun s hs => hR_valid s (List.mem_cons_of_mem _ hs))
      (fun s hs => hR_rule s (List.mem_cons_of_mem _ hs))
      (fun s hs => by
        refine ResTree.IsRegularFrom.mono (fun v hv => ?_) (hR_reg s (List.mem_cons_of_mem _ hs))
        simp only [List.mem_append, List.map_cons, List.mem_cons] at hv ⊢
        rcases hv with hbm | hrm
        · exact Or.inl hbm
        · exact Or.inr (Or.inr hrm))
      hnodup_rest
      (fun s hs => h_banned_disj s (List.mem_cons_of_mem _ hs))
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    intro s hs d hd
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact keepClauseSpine_left_learned_mem C nodeL rest (ResTree.mem_learnedClauses_right hd)
    · exact hrec.2.2 s hs d hd

/-- Left-associative `w-resolution` spine that removes each `st.piv` from `base ++ steps.map (·.piv)`
using right subtrees whose roots equal `base`. -/
def shrinkSpine (base : Clause) (tLeft : ResTree) : List SpineStep → ResTree
  | [] => tLeft
  | st :: rest =>
    let concl := base ++ rest.map (·.piv)
    shrinkSpine base (.node st.piv concl tLeft st.tree) rest

/-- Size of `shrinkSpine`. -/
theorem shrinkSpine_size (base : Clause) (tLeft : ResTree) (steps : List SpineStep) :
    (shrinkSpine base tLeft steps).size =
      tLeft.size + (steps.map (fun s => s.tree.size + 1)).sum := by
  induction steps generalizing tLeft with
  | nil => simp [shrinkSpine]
  | cons st rest ih =>
    dsimp only [shrinkSpine]
    rw [ih, List.map_cons, List.sum_cons]
    simp only [ResTree.size]
    omega

/-- Root clause of `shrinkSpine`. -/
theorem shrinkSpine_root (base : Clause) (tLeft : ResTree) (steps : List SpineStep)
    (hL : Clause.Eqv tLeft.root (base ++ steps.map (·.piv))) :
    Clause.Eqv (shrinkSpine base tLeft steps).root base := by
  induction steps generalizing tLeft with
  | nil =>
    simpa [shrinkSpine] using hL
  | cons st rest ih =>
    dsimp only [shrinkSpine]
    exact ih (.node st.piv (base ++ rest.map (·.piv)) tLeft st.tree) (Clause.eqv_refl _)

/-- Pivot variables of `shrinkSpine`. -/
theorem shrinkSpine_resolvedVars (base : Clause) (tLeft : ResTree) (steps : List SpineStep) :
    ∀ v ∈ (shrinkSpine base tLeft steps).resolvedVars,
      v ∈ tLeft.resolvedVars ∨
      (∃ st ∈ steps, v = st.piv.var ∨ v ∈ st.tree.resolvedVars) := by
  induction steps generalizing tLeft with
  | nil =>
    intro v hv
    exact Or.inl hv
  | cons st rest ih =>
    intro v hv
    dsimp only [shrinkSpine] at hv
    rcases ih (.node st.piv (base ++ rest.map (·.piv)) tLeft st.tree) v hv with hnode | ⟨s, hs, hvs⟩
    · dsimp only [ResTree.resolvedVars] at hnode
      simp only [List.mem_cons, List.mem_append] at hnode
      rcases hnode with rfl | hlv | hrv
      · exact Or.inr ⟨st, List.mem_cons_self .., Or.inl rfl⟩
      · exact Or.inl hlv
      · exact Or.inr ⟨st, List.mem_cons_self .., Or.inr hrv⟩
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hvs⟩

/-- Learned clauses from `tLeft` remain in `(shrinkSpine base tLeft steps).learnedClauses`. -/
theorem shrinkSpine_left_learned_mem {mode : ProofMode} (base : Clause) (tLeft : ResTree)
    (steps : List SpineStep) {d : Clause} (hd : d ∈ tLeft.learnedClauses mode) :
    d ∈ (shrinkSpine base tLeft steps).learnedClauses mode := by
  induction steps generalizing tLeft with
  | nil => exact hd
  | cons st rest ih =>
    dsimp only [shrinkSpine]
    exact ih (.node st.piv (base ++ rest.map (·.piv)) tLeft st.tree)
      (ResTree.mem_learnedClauses_left hd)

/-- Validity and regularity of `shrinkSpine` in `regWRTL`. -/
theorem shrinkSpine_valid_and_regular {Γ : List Clause}
    {base : Clause} {tLeft : ResTree} {steps : List SpineStep}
    {learnedIn baseLearned : List Clause} {banned : List Nat}
    (hL_root : Clause.Eqv tLeft.root (base ++ steps.map (·.piv)))
    (hL_valid : tLeft.ValidDeriv .regWRTL Γ learnedIn)
    (hL_reg : tLeft.IsRegularFrom (banned ++ steps.map (·.piv.var)))
    (hL_base : ∀ d ∈ baseLearned, d ∈ tLeft.postorderLearned .regWRTL learnedIn)
    (hR_valid : ∀ st ∈ steps,
      st.tree.ValidDeriv .regWRTL Γ baseLearned ∧ Clause.Eqv st.tree.root base)
    (hR_reg : ∀ st ∈ steps, st.tree.IsRegularFrom (banned ++ steps.map (·.piv.var)))
    (h_var_nodup : (steps.map (·.piv.var)).Nodup)
    (h_base_disj : ∀ st ∈ steps, st.piv.var ∉ base.vars)
    (h_banned_disj : ∀ st ∈ steps, st.piv.var ∉ banned) :
    (shrinkSpine base tLeft steps).ValidDeriv .regWRTL Γ learnedIn ∧
    (shrinkSpine base tLeft steps).IsRegularFrom banned := by
  induction steps generalizing tLeft with
  | nil =>
    refine ⟨hL_valid, ?_⟩
    simpa [shrinkSpine] using hL_reg
  | cons st rest ih =>
    dsimp only [shrinkSpine]
    have hnodup_rest : (rest.map (·.piv.var)).Nodup := (List.nodup_cons.mp h_var_nodup).2
    have hst_not_rest : st.piv.var ∉ rest.map (·.piv.var) := (List.nodup_cons.mp h_var_nodup).1
    obtain ⟨hst_valid, hst_root⟩ := hR_valid st (List.mem_cons_self ..)
    have hst_neg_left : st.piv.neg ∉ tLeft.root := by
      intro hm
      have h1 := (hL_root st.piv.neg).mp hm
      rcases List.mem_append.mp h1 with hb | hp
      · exact h_base_disj st (List.mem_cons_self ..) (Lit.var_neg st.piv ▸ var_mem_vars hb)
      · rw [List.mem_map] at hp
        obtain ⟨s, hs, hseq⟩ := hp
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact Lit.ne_neg _ hseq
        · exact hst_not_rest (List.mem_map.mpr ⟨s, hs, by rw [hseq]; rfl⟩)
    have hst_notin_right : st.piv ∉ st.tree.root := by
      intro hm
      exact h_base_disj st (List.mem_cons_self ..) (var_mem_vars ((hst_root st.piv).mp hm))
    have hconcl_eqv : Clause.Eqv (base ++ rest.map (·.piv))
        (resolventList st.piv tLeft.root st.tree.root) := by
      intro l
      rw [mem_resolventList_iff]
      constructor
      · intro hl
        rcases List.mem_append.mp hl with hlb | hlr
        · refine Or.inl ⟨(hL_root l).mpr (List.mem_append_left _ hlb), ?_⟩
          intro heq; subst heq; exact h_base_disj st (List.mem_cons_self ..) (var_mem_vars hlb)
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hlr
          refine Or.inl ⟨(hL_root s.piv).mpr ?_, ?_⟩
          · rw [List.map_cons]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
          · intro heq; exact hst_not_rest (List.mem_map.mpr ⟨s, hs, by rw [heq]⟩)
      · rintro (⟨hlL, hne⟩ | ⟨hlR, _⟩)
        · have h1 := (hL_root l).mp hlL
          simp only [List.mem_append, List.map_cons, List.mem_cons, List.mem_map] at h1
          rcases h1 with hlb | heq | ⟨s, hs, rfl⟩
          · exact List.mem_append_left _ hlb
          · exact absurd heq hne
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
        · exact List.mem_append_left _ ((hst_root l).mp hlR)
    have hst_valid_mono : st.tree.ValidDeriv .regWRTL Γ (tLeft.postorderLearned .regWRTL learnedIn) :=
      ResTree.ValidDeriv.mono (fun d hd => ⟨d, hL_base d hd, Clause.eqv_refl d⟩) hst_valid
    let nodeL : ResTree := .node st.piv (base ++ rest.map (·.piv)) tLeft st.tree
    have hnodeL_valid : nodeL.ValidDeriv .regWRTL Γ learnedIn :=
      ⟨hL_valid, hst_valid_mono, ⟨hst_neg_left, hst_notin_right, hconcl_eqv⟩⟩
    have hnodeL_reg : nodeL.IsRegularFrom (banned ++ rest.map (·.piv.var)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hbm | hrm
        · exact h_banned_disj st (List.mem_cons_self ..) hbm
        · exact hst_not_rest hrm
      · refine ResTree.IsRegularFrom.mono (fun v hv => ?_) hL_reg
        simp only [List.mem_append, List.mem_cons, List.map_cons] at hv ⊢
        rcases hv with rfl | hbm | hrm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hbm
        · exact Or.inr (Or.inr hrm)
      · refine ResTree.IsRegularFrom.mono (fun v hv => ?_) (hR_reg st (List.mem_cons_self ..))
        simp only [List.mem_append, List.mem_cons, List.map_cons] at hv ⊢
        rcases hv with rfl | hbm | hrm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hbm
        · exact Or.inr (Or.inr hrm)
    have hnodeL_base : ∀ d ∈ baseLearned, d ∈ nodeL.postorderLearned .regWRTL learnedIn := by
      intro d hd
      have h1 := hL_base d hd
      dsimp only [ResTree.postorderLearned] at h1 ⊢
      rcases List.mem_append.mp h1 with hl | hi
      · exact List.mem_append_left _ (ResTree.mem_learnedClauses_left hl)
      · exact List.mem_append_right _ hi
    exact ih (tLeft := nodeL) (Clause.eqv_refl _) hnodeL_valid hnodeL_reg hnodeL_base
      (fun s hs => hR_valid s (List.mem_cons_of_mem _ hs))
      (fun s hs => by
        refine ResTree.IsRegularFrom.mono (fun v hv => ?_) (hR_reg s (List.mem_cons_of_mem _ hs))
        simp only [List.mem_append, List.map_cons, List.mem_cons] at hv ⊢
        rcases hv with hbm | hrm
        · exact Or.inl hbm
        · exact Or.inr (Or.inr hrm))
      hnodup_rest
      (fun s hs => h_base_disj s (List.mem_cons_of_mem _ hs))
      (fun s hs => h_banned_disj s (List.mem_cons_of_mem _ hs))

end PNP.BussK14


