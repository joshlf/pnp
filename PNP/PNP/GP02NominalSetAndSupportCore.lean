/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Image

/-!
# Nominal Sets, Finite Support, Freshness, and Some–Any Equivalence (Gabbay & Pitts 2002)

This module formalizes the permutation-action and finite-support foundations of Murdoch J. Gabbay
and Andrew M. Pitts's landmark paper *"A New Approach to Abstract Syntax with Variable Binding"*,
*Formal Aspects of Computing* **13**(3–5):341–363 (July 2002), `doi:10.1007/s001650200016`
(extended journal version of LICS 1999).

## Contents

1. **Countable Atoms & Computable Fresh-Atom Selection (`Atom`, `freshAtom`):**
   - `Atom := ℕ`, equipped with a computable fresh-atom generator `freshAtom S := S.sup id + 1`
     strictly exceeding every member of a finite atom set `S : Finset Atom`.
2. **Finite-Support Atom Permutations (`AtomPerm`, `swap`, `ofSwapList`):**
   - Extensional, computable group `AtomPerm` of finite-support bijections on `Atom`, with
     transpositions `swap a b`, conjugation (`swap_conj`), triple-swap identities, and a
     constructive decomposition theorem (`atomPerm_eq_ofSwapList_avoiding`) proving that every
     finite-support permutation fixing a finite set `S` is a finite product of transpositions
     `(a b)` with `a, b ∉ S`.
3. **Permutation Sets, Equivariance, and Nominal Sets (`PermSet`, `Supports`, `NominalSet`):**
   - Left group actions (`PermSet`, scoped action notation `π •ₐ x`), equivariant
     maps/predicates/relations, finite support (`Supports S x`), equivalence between
     permutation-fixing and swap-fixing support (`supports_iff_swap`), and standard nominal set
     instances (`Atom`, `Discrete α`, `Unit`, `Bool`, products, sums, `Option`, `List`,
     `Finset Atom`, `Prop`, and conjugation actions on functions and sets).
4. **Freshness (`Fresh`), Smallest Finite Support (`supp`), and Some–Any Equivalence (`NewQuant`):**
   - Freshness relation `Fresh a x` (`a #ₐ x`), Gabbay–Pitts finite-support intersection
     (`supports_inter`), cofinite-swap characterization (`fresh_iff_cofinite_swap`), unique smallest
     finite support `supp x` (`isLeast_supp`, `supp_act`), the Gabbay–Pitts `И` freshness
     quantifier (`NewQuant`), self-duality on finitely supported predicates
     (`newQuant_not_iff_of_supports`), and the **Some–Any Equivalence Theorem**
     (`some_any_equiv_of_equivRel`, `some_any_newQuant_equiv_of_equivRel`,
     `some_any_equiv_of_supports`, `some_any_equiv_of_equivPred`).

## Prior Art

Nominal sets (Fraenkel–Mostowski permutation models applied to abstract syntax with binders) were
introduced by M. J. Gabbay and A. M. Pitts (LICS 1999; FAC 2002) and developed extensively by
A. M. Pitts (*Nominal Logic*, Inf. Comput. 2003; *Nominal Sets: Names and Symmetry in Computer
Science*, Cambridge University Press 2013), C. Urban and C. Tasson (*Nominal Techniques in
Isabelle/HOL*, CADE 2005), B. Aydemir et al. (Coq), and subsequent Agda, Coq, Isabelle, and Lean
mechanizations of nominal abstract syntax.
-/

namespace PNP.GP02NominalSetAndSupportCore

/-! ## 1. Countable Atoms and Fresh-Atom Selection -/

/-- The countably infinite set of variable names (atoms), represented by `ℕ`. -/
abbrev Atom : Type := ℕ

/-- A computable atom strictly greater than every element of a finite atom set `S`. -/
def freshAtom (S : Finset Atom) : Atom := S.sup id + 1

/-- Every atom in `S` is strictly smaller than `freshAtom S`. -/
theorem lt_freshAtom_of_mem {S : Finset Atom} {a : Atom} (ha : a ∈ S) : a < freshAtom S := by
  unfold freshAtom
  have hle : a ≤ S.sup id := Finset.le_sup (f := id) ha
  exact Nat.lt_succ_of_le hle

/-- Any atom at least `freshAtom S` lies outside `S`. -/
theorem not_mem_of_ge_freshAtom {S : Finset Atom} {a : Atom} (ha : freshAtom S ≤ a) : a ∉ S := by
  intro hmem
  exact Nat.not_lt.mpr ha (lt_freshAtom_of_mem hmem)

/-- `freshAtom S` is always outside `S`. -/
theorem freshAtom_not_mem (S : Finset Atom) : freshAtom S ∉ S :=
  not_mem_of_ge_freshAtom (le_refl _)

/-- Every finite set of atoms admits an atom outside it. -/
theorem exists_atom_not_mem (S : Finset Atom) : ∃ a : Atom, a ∉ S :=
  ⟨freshAtom S, freshAtom_not_mem S⟩

/-- Every pair of finite atom sets admits a simultaneously fresh atom. -/
theorem exists_atom_not_mem_pair (S T : Finset Atom) : ∃ a : Atom, a ∉ S ∧ a ∉ T := by
  refine ⟨freshAtom (S ∪ T), ?_, ?_⟩
  · intro h; exact freshAtom_not_mem (S ∪ T) (Finset.mem_union_left T h)
  · intro h; exact freshAtom_not_mem (S ∪ T) (Finset.mem_union_right S h)

/-! ## 2. Finite-Support Atom Permutations (`AtomPerm`) -/

/-- Finite-support bijections on `Atom`: the symmetry group `Perm(𝔸)` of nominal sets. -/
structure AtomPerm where
  -- Forward bijection on atoms.
  toFun : Atom → Atom
  -- Inverse bijection on atoms.
  invFun : Atom → Atom
  -- Left inverse witness.
  left_inv : Function.LeftInverse invFun toFun
  -- Right inverse witness.
  right_inv : Function.RightInverse invFun toFun
  -- Finite support: `toFun` fixes all atoms outside some finite set `S`.
  fin_supp : ∃ S : Finset Atom, ∀ a : Atom, a ∉ S → toFun a = a

namespace AtomPerm

instance : CoeFun AtomPerm (fun _ => Atom → Atom) := ⟨AtomPerm.toFun⟩

/-- Two finite-support atom permutations are equal iff they agree pointwise on all atoms. -/
@[ext] theorem ext {π₁ π₂ : AtomPerm} (h : ∀ a : Atom, π₁ a = π₂ a) : π₁ = π₂ := by
  cases π₁ with
  | mk f₁ g₁ hl₁ hr₁ hs₁ =>
    cases π₂ with
    | mk f₂ g₂ hl₂ hr₂ hs₂ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      have hg : g₁ = g₂ := by
        funext a
        have h2 : f₁ (g₂ a) = a := hr₂ a
        have := congrArg g₁ h2
        rw [hl₁] at this
        exact this.symm
      subst hg
      rfl

/-- Identity atom permutation. -/
def one : AtomPerm where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  fin_supp := ⟨∅, fun _ _ => rfl⟩

/-- Composition of finite-support atom permutations (`(π₁ * π₂) a = π₁ (π₂ a)`). -/
def mul (π₁ π₂ : AtomPerm) : AtomPerm where
  toFun := fun a => π₁ (π₂ a)
  invFun := fun a => π₂.invFun (π₁.invFun a)
  left_inv := fun a => by dsimp; rw [π₁.left_inv, π₂.left_inv]
  right_inv := fun a => by dsimp; rw [π₂.right_inv, π₁.right_inv]
  fin_supp := by
    classical
    rcases π₁.fin_supp with ⟨S₁, h₁⟩
    rcases π₂.fin_supp with ⟨S₂, h₂⟩
    refine ⟨S₁ ∪ S₂, fun a ha => ?_⟩
    have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_union_left S₂ h)
    have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_union_right S₁ h)
    change π₁ (π₂ a) = a
    rw [h₂ a ha₂, h₁ a ha₁]

/-- Inverse of a finite-support atom permutation. -/
def inv (π : AtomPerm) : AtomPerm where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv
  fin_supp := by
    rcases π.fin_supp with ⟨S, hS⟩
    refine ⟨S, fun a ha => ?_⟩
    have hfix : π a = a := hS a ha
    have := congrArg π.invFun hfix
    rw [π.left_inv] at this
    exact this.symm

instance : One AtomPerm := ⟨AtomPerm.one⟩
instance : Mul AtomPerm := ⟨AtomPerm.mul⟩
instance : Inv AtomPerm := ⟨AtomPerm.inv⟩

/-- Pointwise evaluation of the identity permutation. -/
@[simp] theorem one_apply (a : Atom) : (1 : AtomPerm) a = a := rfl

/-- Pointwise evaluation of permutation composition. -/
@[simp] theorem mul_apply (π₁ π₂ : AtomPerm) (a : Atom) : (π₁ * π₂) a = π₁ (π₂ a) := rfl

/-- Pointwise evaluation of inverse permutation cancels forward application. -/
@[simp] theorem inv_apply_self (π : AtomPerm) (a : Atom) : π⁻¹ (π a) = a := π.left_inv a

/-- Forward application cancels inverse permutation. -/
@[simp] theorem apply_inv_self (π : AtomPerm) (a : Atom) : π (π⁻¹ a) = a := π.right_inv a

instance : Group AtomPerm where
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := fun _ _ _ => AtomPerm.ext fun _ => rfl
  one_mul := fun _ => AtomPerm.ext fun _ => rfl
  mul_one := fun _ => AtomPerm.ext fun _ => rfl
  inv_mul_cancel := fun π => AtomPerm.ext fun a => π.left_inv a

/-- Every finite-support atom permutation is injective. -/
theorem injective (π : AtomPerm) : Function.Injective π := by
  intro a b h
  have := congrArg (fun x => π⁻¹ x) h
  simpa using this

/-- Pointwise equality under an atom permutation is equivalent to equality of arguments. -/
@[simp] theorem apply_eq_iff (π : AtomPerm) (a b : Atom) : π a = π b ↔ a = b :=
  ⟨fun h => π.injective h, fun h => h ▸ rfl⟩

/-- Moving a permutation across an equality via its inverse. -/
theorem apply_eq_iff_eq_inv_apply (π : AtomPerm) (a b : Atom) : π a = b ↔ a = π⁻¹ b := by
  constructor
  · intro h; subst h; simp
  · intro h; subst h; simp

/-- A permutation fixes `a` iff its inverse fixes `a`. -/
theorem fix_iff_inv_fix (π : AtomPerm) (a : Atom) : π a = a ↔ π⁻¹ a = a := by
  constructor
  · intro h; exact ((apply_eq_iff_eq_inv_apply π a a).mp h).symm
  · intro h; exact (apply_eq_iff_eq_inv_apply π a a).mpr h.symm

/-- Raw computable transposition function swapping atoms `a` and `b`. -/
def swapFun (a b c : Atom) : Atom :=
  if c = a then b else if c = b then a else c

/-- `swapFun a b` is an involution. -/
theorem swapFun_invol (a b c : Atom) : swapFun a b (swapFun a b c) = c := by
  unfold swapFun
  split_ifs <;> simp_all

/-- The transposition `(a b) ∈ AtomPerm` exchanging atoms `a` and `b` and fixing all others. -/
def swap (a b : Atom) : AtomPerm where
  toFun := swapFun a b
  invFun := swapFun a b
  left_inv := swapFun_invol a b
  right_inv := swapFun_invol a b
  fin_supp := by
    refine ⟨{a, b}, fun c hc => ?_⟩
    have hca : c ≠ a := fun h => hc (by simp [h])
    have hcb : c ≠ b := fun h => hc (by simp [h])
    simp [swapFun, hca, hcb]

/-- Applying `swap a b` to `a` yields `b`. -/
@[simp] theorem swap_apply_left (a b : Atom) : swap a b a = b := by
  simp [swap, swapFun]

/-- Applying `swap a b` to `b` yields `a`. -/
@[simp] theorem swap_apply_right (a b : Atom) : swap a b b = a := by
  simp [swap, swapFun]

/-- `swap a b` fixes every atom distinct from `a` and `b`. -/
@[simp] theorem swap_apply_of_ne {a b c : Atom} (hca : c ≠ a) (hcb : c ≠ b) :
    swap a b c = c := by
  simp [swap, swapFun, hca, hcb]

/-- Swapping an atom with itself is the identity permutation. -/
@[simp] theorem swap_self (a : Atom) : swap a a = 1 := by
  ext c
  by_cases h : c = a
  · subst h; simp
  · simp [h]

/-- Transpositions are symmetric: `(a b) = (b a)`. -/
theorem swap_comm (a b : Atom) : swap a b = swap b a := by
  ext c
  by_cases hca : c = a
  · subst hca; simp
  · by_cases hcb : c = b
    · subst hcb; simp
    · simp [hca, hcb]

/-- Every transposition is self-inverse: `(a b) * (a b) = 1`. -/
@[simp] theorem swap_mul_self (a b : Atom) : swap a b * swap a b = 1 := by
  ext c
  exact swapFun_invol a b c

/-- The inverse of a transposition is itself: `(a b)⁻¹ = (a b)`. -/
@[simp] theorem swap_inv (a b : Atom) : (swap a b)⁻¹ = swap a b := by
  ext c; rfl

/-- Conjugation law for transpositions: `π * (a b) * π⁻¹ = (π a, π b)`. -/
theorem swap_conj (π : AtomPerm) (a b : Atom) :
    π * swap a b * π⁻¹ = swap (π a) (π b) := by
  ext c
  by_cases h1 : c = π a
  · subst h1; simp
  · by_cases h2 : c = π b
    · subst h2; simp
    · have h1' : π⁻¹ c ≠ a := fun h => h1 (by rw [← h, apply_inv_self])
      have h2' : π⁻¹ c ≠ b := fun h => h2 (by rw [← h, apply_inv_self])
      simp [h1, h2, h1', h2']

/-- Commuting a permutation past a transposition: `π * (a b) = (π a, π b) * π`. -/
theorem mul_swap_eq (π : AtomPerm) (a b : Atom) :
    π * swap a b = swap (π a) (π b) * π := by
  have h := swap_conj π a b
  calc
    π * swap a b = (π * swap a b * π⁻¹) * π := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = swap (π a) (π b) * π := by rw [h]

/-- Triple-swap identity for `a ≠ b` and `a ≠ c`: `(b c) * (a c) * (b c) = (a b)`. -/
theorem swap_triple_conj {a b c : Atom} (hab : a ≠ b) (hac : a ≠ c) :
    swap b c * swap a c * swap b c = swap a b := by
  have h := swap_conj (swap b c) a c
  rw [swap_inv] at h
  rw [swap_apply_of_ne hab hac, swap_apply_right] at h
  exact h

/-- Disjoint transpositions commute: `(a b) * (c d) = (c d) * (a b)`. -/
theorem swap_disjoint_comm {a b c d : Atom}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swap a b * swap c d = swap c d * swap a b := by
  rw [mul_swap_eq, swap_apply_of_ne hac.symm hbc.symm, swap_apply_of_ne had.symm hbd.symm]

/-- Finite product of transpositions represented as a list of atom pairs. -/
def ofSwapList : List (Atom × Atom) → AtomPerm
  | [] => 1
  | (a, b) :: l => swap a b * ofSwapList l

/-- Evaluating `ofSwapList` on the empty list gives the identity permutation. -/
@[simp] theorem ofSwapList_nil : ofSwapList [] = 1 := rfl

/-- Evaluating `ofSwapList` on a cons pair prepends the corresponding transposition. -/
@[simp] theorem ofSwapList_cons (a b : Atom) (l : List (Atom × Atom)) :
    ofSwapList ((a, b) :: l) = swap a b * ofSwapList l := rfl

/-- Evaluating `ofSwapList` distributes over list append. -/
theorem ofSwapList_append (l₁ l₂ : List (Atom × Atom)) :
    ofSwapList (l₁ ++ l₂) = ofSwapList l₁ * ofSwapList l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l₁ ih =>
    rcases p with ⟨a, b⟩
    simp [ih, mul_assoc]

/-- Auxiliary strong induction decomposing any permutation supported by `T` and fixing `S` into
transpositions avoiding `S`. -/
private theorem exists_ofSwapList_avoiding_aux (S T : Finset Atom) :
    ∀ k : ℕ, ∀ π : AtomPerm,
      (∀ a, a ∉ T → π a = a) →
      (∀ a ∈ S, π a = a) →
      (T.filter (fun a => π a ≠ a)).card ≤ k →
      ∃ l : List (Atom × Atom), π = ofSwapList l ∧ ∀ p ∈ l, p.1 ∉ S ∧ p.2 ∉ S := by
  intro k
  induction k with
  | zero =>
    intro π hT _ hcard
    have hempty : T.filter (fun a => π a ≠ a) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨[], ?_, fun _ hp => nomatch hp⟩
    ext a
    simp only [ofSwapList_nil, one_apply]
    by_cases ha : a ∈ T
    · by_contra hne
      have hmem : a ∈ T.filter (fun x => π x ≠ x) := Finset.mem_filter.mpr ⟨ha, hne⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty a hmem
    · exact hT a ha
  | succ k ih =>
    intro π hT hS hcard
    by_cases hempty : (T.filter (fun a => π a ≠ a)).Nonempty
    · rcases hempty with ⟨a, ha_mem⟩
      rcases Finset.mem_filter.mp ha_mem with ⟨haT, ha_ne⟩
      let b : Atom := π a
      have hab : b ≠ a := ha_ne
      have haS : a ∉ S := fun h => ha_ne (hS a h)
      have hbS : b ∉ S := fun h => by
        have hfix : π b = b := hS b h
        have heq : b = a := π.injective hfix
        exact hab heq
      let π' : AtomPerm := swap a b * π
      have hπ'_fix_of_fix : ∀ x, π x = x → π' x = x := by
        intro x hx
        have hxa : x ≠ a := fun h => ha_ne (h ▸ hx)
        have hxb : x ≠ b := fun h => by
          have : π b = b := h ▸ hx
          exact hab (π.injective this)
        show swap a b (π x) = x
        rw [hx, swap_apply_of_ne hxa hxb]
      have hπ'_a : π' a = a := by
        show swap a b (π a) = a
        exact swap_apply_right a b
      have hT' : ∀ x, x ∉ T → π' x = x := fun x hx => hπ'_fix_of_fix x (hT x hx)
      have hS' : ∀ x ∈ S, π' x = x := fun x hx => hπ'_fix_of_fix x (hS x hx)
      have hsub : T.filter (fun x => π' x ≠ x) ⊆ (T.filter (fun x => π x ≠ x)).erase a := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxT, hx_ne⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hxT, ?_⟩⟩
        · intro hxa; subst hxa; exact hx_ne hπ'_a
        · intro hfix; exact hx_ne (hπ'_fix_of_fix x hfix)
      have hcard' : (T.filter (fun x => π' x ≠ x)).card ≤ k := by
        have h1 : (T.filter (fun x => π' x ≠ x)).card ≤
            ((T.filter (fun x => π x ≠ x)).erase a).card :=
          Finset.card_le_card hsub
        have h2 : ((T.filter (fun x => π x ≠ x)).erase a).card + 1 =
            (T.filter (fun x => π x ≠ x)).card :=
          Finset.card_erase_add_one ha_mem
        omega
      rcases ih π' hT' hS' hcard' with ⟨l, hπ'_eq, hl⟩
      refine ⟨(a, b) :: l, ?_, ?_⟩
      · simp only [ofSwapList_cons, ← hπ'_eq, π', ← mul_assoc, swap_mul_self, one_mul]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨haS, hbS⟩
        · exact hl p hmem
    · refine ⟨[], ?_, fun _ hp => nomatch hp⟩
      ext a
      simp only [ofSwapList_nil, one_apply]
      by_cases ha : a ∈ T
      · by_contra hne
        exact hempty ⟨a, Finset.mem_filter.mpr ⟨ha, hne⟩⟩
      · exact hT a ha

/-- **Transposition Decomposition Avoiding `S`:** Every finite-support atom permutation fixing all
atoms in a finite set `S` is a finite product of transpositions `(a b)` with `a, b ∉ S`. -/
theorem atomPerm_eq_ofSwapList_avoiding (π : AtomPerm) (S : Finset Atom)
    (hS : ∀ a ∈ S, π a = a) :
    ∃ l : List (Atom × Atom), π = ofSwapList l ∧ ∀ p ∈ l, p.1 ∉ S ∧ p.2 ∉ S := by
  rcases π.fin_supp with ⟨T, hT⟩
  exact exists_ofSwapList_avoiding_aux S T (T.filter (fun a => π a ≠ a)).card π hT hS (le_refl _)

/-- Every finite-support atom permutation is a finite product of transpositions. -/
theorem atomPerm_eq_ofSwapList (π : AtomPerm) : ∃ l : List (Atom × Atom), π = ofSwapList l := by
  rcases atomPerm_eq_ofSwapList_avoiding π ∅ (fun _ h => nomatch h) with ⟨l, hl, _⟩
  exact ⟨l, hl⟩

end AtomPerm

open AtomPerm

/-! ## 3. Permutation Sets, Equivariance, and Nominal Sets -/

/-- A set equipped with a left group action of `AtomPerm`. Dedicated action operation avoids
instance diamonds with Mathlib's pointwise `Pi.instSMul` on function spaces. -/
class PermSet (X : Type*) where
  -- Left permutation action `π •ₐ x`.
  act : AtomPerm → X → X
  -- Identity permutation acts trivially.
  one_act : ∀ x : X, act 1 x = x
  -- Action respects permutation composition.
  mul_act : ∀ (π₁ π₂ : AtomPerm) (x : X), act (π₁ * π₂) x = act π₁ (act π₂ x)

-- Scoped infix notation `π •ₐ x` for the `AtomPerm` action on a `PermSet`.
scoped infixr:73 " •ₐ " => PermSet.act

/-- Identity action simplification lemma. -/
@[simp] theorem one_act {X : Type*} [PermSet X] (x : X) : (1 : AtomPerm) •ₐ x = x :=
  PermSet.one_act x

/-- Composition action simplification lemma. -/
theorem mul_act {X : Type*} [PermSet X] (π₁ π₂ : AtomPerm) (x : X) :
    (π₁ * π₂) •ₐ x = π₁ •ₐ (π₂ •ₐ x) :=
  PermSet.mul_act π₁ π₂ x

/-- Left inverse action cancellation: `π⁻¹ •ₐ (π •ₐ x) = x`. -/
@[simp] theorem inv_act_act {X : Type*} [PermSet X] (π : AtomPerm) (x : X) :
    π⁻¹ •ₐ (π •ₐ x) = x := by
  rw [← mul_act, inv_mul_cancel, one_act]

/-- Right inverse action cancellation: `π •ₐ (π⁻¹ •ₐ x) = x`. -/
@[simp] theorem act_inv_act {X : Type*} [PermSet X] (π : AtomPerm) (x : X) :
    π •ₐ (π⁻¹ •ₐ x) = x := by
  rw [← mul_act, mul_inv_cancel, one_act]

/-- Swapping twice with the same pair `(a b)` acts as the identity. -/
@[simp] theorem swap_act_swap_act {X : Type*} [PermSet X] (a b : Atom) (x : X) :
    swap a b •ₐ (swap a b •ₐ x) = x := by
  rw [← mul_act, swap_mul_self, one_act]

/-- Swapping an atom with itself acts as the identity. -/
@[simp] theorem swap_self_act {X : Type*} [PermSet X] (a : Atom) (x : X) :
    swap a a •ₐ x = x := by
  rw [swap_self, one_act]

/-- Every permutation action is injective on elements. -/
theorem act_left_injective {X : Type*} [PermSet X] (π : AtomPerm) :
    Function.Injective (fun x : X => π •ₐ x) := by
  intro x y h
  have := congrArg (fun z => π⁻¹ •ₐ z) h
  simpa using this

/-- Action equality `π •ₐ x = π •ₐ y` holds iff `x = y`. -/
@[simp] theorem act_eq_act_iff {X : Type*} [PermSet X] (π : AtomPerm) (x y : X) :
    π •ₐ x = π •ₐ y ↔ x = y :=
  ⟨fun h => act_left_injective π h, fun h => h ▸ rfl⟩

/-- Moving a permutation across an equality in a `PermSet`. -/
theorem act_eq_iff_eq_inv_act {X : Type*} [PermSet X] (π : AtomPerm) (x y : X) :
    π •ₐ x = y ↔ x = π⁻¹ •ₐ y := by
  constructor
  · intro h; subst h; simp
  · intro h; subst h; simp

/-- Conjugation law for transpositions acting on a `PermSet`. -/
theorem act_swap_act {X : Type*} [PermSet X] (π : AtomPerm) (a b : Atom) (x : X) :
    π •ₐ (swap a b •ₐ x) = swap (π a) (π b) •ₐ (π •ₐ x) := by
  rw [← mul_act, mul_swap_eq, mul_act]

/-- A finite atom set `S` *supports* `x` iff every permutation fixing `S` pointwise fixes `x`. -/
def Supports {X : Type*} [PermSet X] (S : Finset Atom) (x : X) : Prop :=
  ∀ π : AtomPerm, (∀ a ∈ S, π a = a) → π •ₐ x = x

/-- Monotonicity of finite support: any superset of a support is also a support. -/
theorem Supports.mono {X : Type*} [PermSet X] {S T : Finset Atom} {x : X}
    (hS : Supports S x) (hST : S ⊆ T) : Supports T x :=
  fun π hπ => hS π (fun a ha => hπ a (hST ha))

/-- Auxiliary lemma: if all swaps outside `S` fix `x`, then any product of swaps outside `S`
fixes `x`. -/
private theorem ofSwapList_act_eq_of_swap {X : Type*} [PermSet X] {S : Finset Atom} {x : X}
    (hswap : ∀ a b : Atom, a ∉ S → b ∉ S → swap a b •ₐ x = x) :
    ∀ l : List (Atom × Atom), (∀ p ∈ l, p.1 ∉ S ∧ p.2 ∉ S) → ofSwapList l •ₐ x = x := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons p l ih =>
    intro hl
    rcases p with ⟨a, b⟩
    have hab : a ∉ S ∧ b ∉ S := hl (a, b) (by simp)
    have hl' : ∀ q ∈ l, q.1 ∉ S ∧ q.2 ∉ S := fun q hq => hl q (by simp [hq])
    rw [ofSwapList_cons, mul_act, ih hl', hswap a b hab.1 hab.2]

/-- **Swap Characterization of Support (Gabbay & Pitts 2002):** A finite set `S` supports `x`
iff every transposition `(a b)` with `a, b ∉ S` fixes `x`. -/
theorem supports_iff_swap {X : Type*} [PermSet X] {S : Finset Atom} {x : X} :
    Supports S x ↔ ∀ a b : Atom, a ∉ S → b ∉ S → swap a b •ₐ x = x := by
  constructor
  · intro hS a b ha hb
    apply hS
    intro c hc
    exact swap_apply_of_ne (fun h => ha (h ▸ hc)) (fun h => hb (h ▸ hc))
  · intro hswap π hπ
    rcases atomPerm_eq_ofSwapList_avoiding π S hπ with ⟨l, rfl, hl⟩
    exact ofSwapList_act_eq_of_swap hswap l hl

/-- An element `x` is *finitely supported* iff some finite atom set `S` supports `x`. -/
def HasFinSupp {X : Type*} [PermSet X] (x : X) : Prop :=
  ∃ S : Finset Atom, Supports S x

/-- A **Nominal Set** (Gabbay & Pitts 2002): a permutation set in which every element has
finite support. -/
class NominalSet (X : Type*) extends PermSet X where
  -- Every element has a finite supporting set of atoms.
  fin_supp : ∀ x : X, HasFinSupp x

/-- Equivariance of a function between permutation sets: `f (π •ₐ x) = π •ₐ f x`. -/
def EquivariantFun {X Y : Type*} [PermSet X] [PermSet Y] (f : X → Y) : Prop :=
  ∀ (π : AtomPerm) (x : X), f (π •ₐ x) = π •ₐ f x

/-- Equivariance of a binary function between permutation sets. -/
def EquivariantFun₂ {X Y Z : Type*} [PermSet X] [PermSet Y] [PermSet Z] (f : X → Y → Z) : Prop :=
  ∀ (π : AtomPerm) (x : X) (y : Y), f (π •ₐ x) (π •ₐ y) = π •ₐ f x y

/-- Equivariance of a unary predicate on a permutation set. -/
def EquivariantPred {X : Type*} [PermSet X] (P : X → Prop) : Prop :=
  ∀ (π : AtomPerm) (x : X), P (π •ₐ x) ↔ P x

/-- Equivariance of a binary relation between permutation sets. -/
def EquivariantRel {X Y : Type*} [PermSet X] [PermSet Y] (R : X → Y → Prop) : Prop :=
  ∀ (π : AtomPerm) (x : X) (y : Y), R (π •ₐ x) (π •ₐ y) ↔ R x y

/-- Every equivariant map preserves finite supports. -/
theorem Supports.map_equivariant {X Y : Type*} [PermSet X] [PermSet Y]
    {f : X → Y} (hf : EquivariantFun f) {S : Finset Atom} {x : X}
    (hS : Supports S x) : Supports S (f x) := by
  intro π hπ
  rw [← hf π x, hS π hπ]

/-- Every equivariant binary map combines finite supports via union. -/
theorem Supports.map₂_equivariant {X Y Z : Type*} [PermSet X] [PermSet Y] [PermSet Z]
    {f : X → Y → Z} (hf : EquivariantFun₂ f) {S T : Finset Atom} {x : X} {y : Y}
    (hS : Supports S x) (hT : Supports T y) : Supports (S ∪ T) (f x y) := by
  intro π hπ
  rw [← hf π x y, hS π (fun a ha => hπ a (Finset.mem_union_left T ha)),
    hT π (fun a ha => hπ a (Finset.mem_union_right S ha))]

/-- Equivariant predicates are equivalently characterized by one-way implication. -/
theorem equivariantPred_iff_imp {X : Type*} [PermSet X] {P : X → Prop} :
    EquivariantPred P ↔ ∀ (π : AtomPerm) (x : X), P x → P (π •ₐ x) := by
  constructor
  · intro h π x hx; exact (h π x).mpr hx
  · intro h π x
    constructor
    · intro hπx
      have := h π⁻¹ (π •ₐ x) hπx
      simpa using this
    · exact h π x

/-- Equivariant relations are equivalently characterized by one-way implication. -/
theorem equivariantRel_iff_imp {X Y : Type*} [PermSet X] [PermSet Y] {R : X → Y → Prop} :
    EquivariantRel R ↔ ∀ (π : AtomPerm) (x : X) (y : Y), R x y → R (π •ₐ x) (π •ₐ y) := by
  constructor
  · intro h π x y hxy; exact (h π x y).mpr hxy
  · intro h π x y
    constructor
    · intro hπxy
      have := h π⁻¹ (π •ₐ x) (π •ₐ y) hπxy
      simpa using this
    · exact h π x y

/-! ### Standard `PermSet` and `NominalSet` Instances -/

/-- Tautological permutation action on atoms: `π •ₐ a = π a`. -/
instance instPermSetAtom : PermSet Atom where
  act π a := π a
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- Reduction rule for the permutation action on atoms. -/
@[simp] theorem atom_act_def (π : AtomPerm) (a : Atom) : π •ₐ a = π a := rfl

/-- Every atom `a` is supported by the singleton `{a}`. -/
theorem supports_atom_singleton (a : Atom) : Supports {a} a := by
  intro π hπ
  exact hπ a (Finset.mem_singleton_self a)

/-- `Atom` is a nominal set. -/
instance instNominalSetAtom : NominalSet Atom where
  fin_supp a := ⟨{a}, supports_atom_singleton a⟩

/-- Wrapper equipping any type `α` with the trivial (discrete) permutation action. -/
structure Discrete (α : Type*) where
  -- Underlying value in `α`.
  val : α
  deriving DecidableEq, Repr

/-- Discrete permutation action: every permutation acts trivially. -/
instance instPermSetDiscrete (α : Type*) : PermSet (Discrete α) where
  act _ x := x
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- Reduction rule for the discrete permutation action. -/
@[simp] theorem discrete_act_def {α : Type*} (π : AtomPerm) (x : Discrete α) :
    π •ₐ x = x := rfl

/-- Every discrete value is supported by `∅`. -/
instance instNominalSetDiscrete (α : Type*) : NominalSet (Discrete α) where
  fin_supp _ := ⟨∅, fun _ _ => rfl⟩

/-- Trivial permutation action on `Unit`. -/
instance instPermSetUnit : PermSet Unit where
  act _ u := u
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- `Unit` is a nominal set with empty support. -/
instance instNominalSetUnit : NominalSet Unit where
  fin_supp _ := ⟨∅, fun _ _ => rfl⟩

/-- Trivial permutation action on `Bool`. -/
instance instPermSetBool : PermSet Bool where
  act _ b := b
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- `Bool` is a nominal set with empty support. -/
instance instNominalSetBool : NominalSet Bool where
  fin_supp _ := ⟨∅, fun _ _ => rfl⟩

/-- Trivial permutation action on `Prop`. -/
instance instPermSetProp : PermSet Prop where
  act _ P := P
  one_act _ := rfl
  mul_act _ _ _ := rfl

/-- Reduction rule for the permutation action on `Prop`. -/
@[simp] theorem prop_act_def (π : AtomPerm) (P : Prop) : π •ₐ P = P := rfl

/-- `Prop` is a nominal set with empty support. -/
instance instNominalSetProp : NominalSet Prop where
  fin_supp _ := ⟨∅, fun _ _ => rfl⟩

/-- Componentwise permutation action on products `X × Y`. -/
instance instPermSetProd {X Y : Type*} [PermSet X] [PermSet Y] : PermSet (X × Y) where
  act π p := (π •ₐ p.1, π •ₐ p.2)
  one_act p := by cases p; simp
  mul_act π₁ π₂ p := by cases p; simp [mul_act]

/-- Reduction rule for the product permutation action. -/
@[simp] theorem prod_act_def {X Y : Type*} [PermSet X] [PermSet Y]
    (π : AtomPerm) (x : X) (y : Y) : π •ₐ (x, y) = (π •ₐ x, π •ₐ y) := rfl

/-- Componentwise finite support for pairs. -/
theorem supports_prod {X Y : Type*} [PermSet X] [PermSet Y]
    {S T : Finset Atom} {x : X} {y : Y} (hS : Supports S x) (hT : Supports T y) :
    Supports (S ∪ T) (x, y) := by
  intro π hπ
  simp [hS π (fun a ha => hπ a (Finset.mem_union_left T ha)),
    hT π (fun a ha => hπ a (Finset.mem_union_right S ha))]

/-- Products of nominal sets are nominal sets. -/
instance instNominalSetProd {X Y : Type*} [NominalSet X] [NominalSet Y] :
    NominalSet (X × Y) where
  fin_supp p := by
    rcases NominalSet.fin_supp p.1 with ⟨S, hS⟩
    rcases NominalSet.fin_supp p.2 with ⟨T, hT⟩
    exact ⟨S ∪ T, supports_prod hS hT⟩

/-- Disjoint-union permutation action on sums `X ⊕ Y`. -/
instance instPermSetSum {X Y : Type*} [PermSet X] [PermSet Y] : PermSet (X ⊕ Y) where
  act π s := Sum.map (π •ₐ ·) (π •ₐ ·) s
  one_act s := by
    cases s with
    | inl x => exact congrArg Sum.inl (one_act x)
    | inr y => exact congrArg Sum.inr (one_act y)
  mul_act π₁ π₂ s := by
    cases s with
    | inl x => exact congrArg Sum.inl (mul_act π₁ π₂ x)
    | inr y => exact congrArg Sum.inr (mul_act π₁ π₂ y)

/-- Sums of nominal sets are nominal sets. -/
instance instNominalSetSum {X Y : Type*} [NominalSet X] [NominalSet Y] :
    NominalSet (X ⊕ Y) where
  fin_supp s := by
    cases s with
    | inl x =>
      rcases NominalSet.fin_supp x with ⟨S, hS⟩
      exact ⟨S, fun π hπ => congrArg Sum.inl (hS π hπ)⟩
    | inr y =>
      rcases NominalSet.fin_supp y with ⟨T, hT⟩
      exact ⟨T, fun π hπ => congrArg Sum.inr (hT π hπ)⟩

/-- Option permutation action on `Option X`. -/
instance instPermSetOption {X : Type*} [PermSet X] : PermSet (Option X) where
  act π o := o.map (π •ₐ ·)
  one_act o := by
    cases o with
    | none => rfl
    | some x => exact congrArg some (one_act x)
  mul_act π₁ π₂ o := by
    cases o with
    | none => rfl
    | some x => exact congrArg some (mul_act π₁ π₂ x)

/-- `Option X` of a nominal set is a nominal set. -/
instance instNominalSetOption {X : Type*} [NominalSet X] : NominalSet (Option X) where
  fin_supp o := by
    cases o with
    | none => exact ⟨∅, fun _ _ => rfl⟩
    | some x =>
      rcases NominalSet.fin_supp x with ⟨S, hS⟩
      exact ⟨S, fun π hπ => congrArg some (hS π hπ)⟩

/-- Elementwise permutation action on lists `List X`. -/
instance instPermSetList {X : Type*} [PermSet X] : PermSet (List X) where
  act π l := l.map (π •ₐ ·)
  one_act l := by
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg₂ List.cons (one_act x) ih
  mul_act π₁ π₂ l := by
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg₂ List.cons (mul_act π₁ π₂ x) ih

/-- Reduction rule for `List` permutation action on `nil`. -/
@[simp] theorem list_act_nil {X : Type*} [PermSet X] (π : AtomPerm) :
    π •ₐ ([] : List X) = [] := rfl

/-- Reduction rule for `List` permutation action on `cons`. -/
@[simp] theorem list_act_cons {X : Type*} [PermSet X] (π : AtomPerm) (x : X) (xs : List X) :
    π •ₐ (x :: xs) = (π •ₐ x) :: (π •ₐ xs) := rfl

/-- `List X` of a nominal set is a nominal set. -/
instance instNominalSetList {X : Type*} [NominalSet X] : NominalSet (List X) where
  fin_supp l := by
    induction l with
    | nil => exact ⟨∅, fun _ _ => rfl⟩
    | cons x xs ih =>
      rcases NominalSet.fin_supp x with ⟨S, hS⟩
      rcases ih with ⟨T, hT⟩
      refine ⟨S ∪ T, fun π hπ => ?_⟩
      simp [hS π (fun a ha => hπ a (Finset.mem_union_left T ha)),
        hT π (fun a ha => hπ a (Finset.mem_union_right S ha))]

/-- Image permutation action on finite sets of atoms `Finset Atom`. -/
instance instPermSetFinsetAtom : PermSet (Finset Atom) where
  act π S := S.image π
  one_act S := by
    ext a
    simp
  mul_act π₁ π₂ S := by
    ext a
    simp [Finset.mem_image]

/-- Reduction rule for `Finset Atom` permutation action. -/
@[simp] theorem finsetAtom_act_def (π : AtomPerm) (S : Finset Atom) :
    π •ₐ S = S.image π := rfl

/-- Membership in a permuted finite atom set: `a ∈ π •ₐ S ↔ π⁻¹ a ∈ S`. -/
@[simp] theorem mem_act_finsetAtom (π : AtomPerm) (S : Finset Atom) (a : Atom) :
    a ∈ π •ₐ S ↔ π⁻¹ a ∈ S := by
  simp only [finsetAtom_act_def, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa using hb
  · intro h; exact ⟨π⁻¹ a, h, by simp⟩

/-- Membership equivariance for finite atom sets: `π a ∈ π •ₐ S ↔ a ∈ S`. -/
@[simp] theorem act_mem_act_finsetAtom (π : AtomPerm) (S : Finset Atom) (a : Atom) :
    π a ∈ π •ₐ S ↔ a ∈ S := by
  simp

/-- Every finite atom set `S` is supported by itself. -/
theorem supports_finsetAtom_self (S : Finset Atom) : Supports S S := by
  intro π hπ
  ext a
  simp only [finsetAtom_act_def, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [hπ b hb]
    exact hb
  · intro ha
    exact ⟨a, ha, hπ a ha⟩

/-- `Finset Atom` is a nominal set. -/
instance instNominalSetFinsetAtom : NominalSet (Finset Atom) where
  fin_supp S := ⟨S, supports_finsetAtom_self S⟩

/-- Conjugation permutation action on function spaces `X → Y`: `(π •ₐ f) x = π •ₐ f (π⁻¹ •ₐ x)`.
Note: function spaces on infinite `X` are `PermSet`s, not in general `NominalSet`s. -/
instance instPermSetFun {X Y : Type*} [PermSet X] [PermSet Y] : PermSet (X → Y) where
  act π f := fun x => π •ₐ f (π⁻¹ •ₐ x)
  one_act f := by funext x; simp
  mul_act π₁ π₂ f := by
    funext x
    show (π₁ * π₂) •ₐ f ((π₁ * π₂)⁻¹ •ₐ x) = π₁ •ₐ (π₂ •ₐ f (π₂⁻¹ •ₐ (π₁⁻¹ •ₐ x)))
    rw [mul_inv_rev, mul_act, mul_act]

/-- Reduction rule for the conjugation action on functions. -/
@[simp] theorem fun_act_apply {X Y : Type*} [PermSet X] [PermSet Y]
    (π : AtomPerm) (f : X → Y) (x : X) :
    (π •ₐ f) x = π •ₐ f (π⁻¹ •ₐ x) := rfl

/-- Applying a permuted function to a permuted input commutes with the action. -/
theorem fun_act_apply_act {X Y : Type*} [PermSet X] [PermSet Y]
    (π : AtomPerm) (f : X → Y) (x : X) :
    (π •ₐ f) (π •ₐ x) = π •ₐ f x := by
  simp

/-- A function `f : X → Y` is equivariant iff it is supported by `∅` (fixed by all permutations). -/
theorem equivariantFun_iff_supports_empty {X Y : Type*} [PermSet X] [PermSet Y] (f : X → Y) :
    EquivariantFun f ↔ Supports ∅ f := by
  constructor
  · intro hf π _
    funext x
    change π •ₐ f (π⁻¹ •ₐ x) = f x
    rw [← hf π (π⁻¹ •ₐ x), act_inv_act]
  · intro hS π x
    have hfix : π •ₐ f = f := hS π (fun _ h => nomatch h)
    have hx := congrFun hfix (π •ₐ x)
    simp only [fun_act_apply, inv_act_act] at hx
    exact hx.symm

/-- Direct-image permutation action on subsets `Set X`: `π •ₐ A = {y | π⁻¹ •ₐ y ∈ A}`.
Note: `Set Atom` is a `PermSet` that fails finite support (proved sharp in Module 3). -/
instance instPermSetSet {X : Type*} [PermSet X] : PermSet (Set X) where
  act π A := { y | π⁻¹ •ₐ y ∈ A }
  one_act A := by ext x; change (1 : AtomPerm)⁻¹ •ₐ x ∈ A ↔ x ∈ A; simp
  mul_act π₁ π₂ A := by
    ext x
    show (π₁ * π₂)⁻¹ •ₐ x ∈ A ↔ π₂⁻¹ •ₐ (π₁⁻¹ •ₐ x) ∈ A
    rw [mul_inv_rev, mul_act]

/-- Membership in a permuted subset: `x ∈ π •ₐ A ↔ π⁻¹ •ₐ x ∈ A`. -/
@[simp] theorem mem_act_set {X : Type*} [PermSet X] (π : AtomPerm) (A : Set X) (x : X) :
    x ∈ π •ₐ A ↔ π⁻¹ •ₐ x ∈ A := Iff.rfl

/-- Membership equivariance for subsets: `π •ₐ x ∈ π •ₐ A ↔ x ∈ A`. -/
@[simp] theorem act_mem_act_set {X : Type*} [PermSet X] (π : AtomPerm) (A : Set X) (x : X) :
    π •ₐ x ∈ π •ₐ A ↔ x ∈ A := by
  simp

/-- Equivariance of support: if `S` supports `x`, then `π •ₐ S` supports `π •ₐ x`. -/
theorem Supports.act {X : Type*} [PermSet X] {S : Finset Atom} {x : X}
    (hS : Supports S x) (π : AtomPerm) : Supports (π •ₐ S) (π •ₐ x) := by
  intro σ hσ
  have hconj : (π⁻¹ * σ * π) •ₐ x = x := by
    apply hS
    intro a ha
    have hfix : σ (π a) = π a := hσ (π a) (by simp [ha])
    simp [hfix]
  calc
    σ •ₐ (π •ₐ x) = (π * (π⁻¹ * σ * π)) •ₐ x := by
      rw [← mul_act]
      congr 1
      ext a
      simp
    _ = π •ₐ ((π⁻¹ * σ * π) •ₐ x) := mul_act _ _ _
    _ = π •ₐ x := by rw [hconj]

/-! ## 4. Support Intersection, Freshness, Smallest Support, and Some–Any Equivalence -/

/-- **Finite Support Intersection Theorem (Gabbay & Pitts 2002 / Pitts 2013 Prop. 2.3):**
If both `S₁` and `S₂` are finite supports of `x`, then their intersection `S₁ ∩ S₂` is also a
finite support of `x`. -/
theorem supports_inter {X : Type*} [PermSet X] {S₁ S₂ : Finset Atom} {x : X}
    (h₁ : Supports S₁ x) (h₂ : Supports S₂ x) : Supports (S₁ ∩ S₂) x := by
  rw [supports_iff_swap] at h₁ h₂ ⊢
  intro a b ha hb
  by_cases hab : a = b
  · subst hab; simp
  · have ha' : a ∉ S₁ ∨ a ∉ S₂ := by
      by_cases h : a ∈ S₁
      · exact Or.inr (fun h2 => ha (Finset.mem_inter.mpr ⟨h, h2⟩))
      · exact Or.inl h
    have hb' : b ∉ S₁ ∨ b ∉ S₂ := by
      by_cases h : b ∈ S₁
      · exact Or.inr (fun h2 => hb (Finset.mem_inter.mpr ⟨h, h2⟩))
      · exact Or.inl h
    let c : Atom := freshAtom (S₁ ∪ S₂ ∪ {a, b})
    have hc_not : c ∉ S₁ ∪ S₂ ∪ {a, b} := freshAtom_not_mem _
    have hc₁ : c ∉ S₁ := fun h => hc_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hc₂ : c ∉ S₂ := fun h => hc_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hca : a ≠ c := fun h => hc_not (Finset.mem_union_right _ (by simp [h]))
    have hcb : b ≠ c := fun h => hc_not (Finset.mem_union_right _ (by simp [h]))
    rcases ha' with ha₁ | ha₂ <;> rcases hb' with hb₁ | hb₂
    · exact h₁ a b ha₁ hb₁
    · rw [← swap_triple_conj hab hca, mul_act, mul_act,
        h₂ b c hb₂ hc₂, h₁ a c ha₁ hc₁, h₂ b c hb₂ hc₂]
    · rw [swap_comm a b, ← swap_triple_conj (Ne.symm hab) hcb, mul_act, mul_act,
        h₂ a c ha₂ hc₂, h₁ b c hb₁ hc₁, h₂ a c ha₂ hc₂]
    · exact h₂ a b ha₂ hb₂

/-- **Gabbay–Pitts Freshness Relation:** atom `a` is *fresh* for `x` (`a #ₐ x`) iff `x` has
some finite support `S` not containing `a`. -/
def Fresh {X : Type*} [PermSet X] (a : Atom) (x : X) : Prop :=
  ∃ S : Finset Atom, Supports S x ∧ a ∉ S

-- Scoped infix notation `a #ₐ x` for Gabbay–Pitts freshness `Fresh a x`.
scoped infix:50 " #ₐ " => Fresh

/-- Freshness is equivariant: `a #ₐ x ↔ π a #ₐ π •ₐ x`. -/
theorem fresh_act_iff {X : Type*} [PermSet X] (π : AtomPerm) (a : Atom) (x : X) :
    (π a) #ₐ (π •ₐ x) ↔ a #ₐ x := by
  constructor
  · rintro ⟨S, hS, ha⟩
    refine ⟨π⁻¹ •ₐ S, ?_, ?_⟩
    · have := hS.act π⁻¹
      simpa using this
    · simp only [mem_act_finsetAtom, inv_inv]
      exact ha
  · rintro ⟨S, hS, ha⟩
    exact ⟨π •ₐ S, hS.act π, by simpa using ha⟩

/-- One-way equivariance of freshness. -/
theorem Fresh.act {X : Type*} [PermSet X] {a : Atom} {x : X} (h : a #ₐ x) (π : AtomPerm) :
    (π a) #ₐ (π •ₐ x) :=
  (fresh_act_iff π a x).mpr h

/-- Equivariant maps preserve freshness: `a #ₐ x → a #ₐ f x`. -/
theorem Fresh.map_equivariant {X Y : Type*} [PermSet X] [PermSet Y]
    {f : X → Y} (hf : EquivariantFun f) {a : Atom} {x : X} (h : a #ₐ x) :
    a #ₐ f x := by
  rcases h with ⟨S, hS, ha⟩
  exact ⟨S, hS.map_equivariant hf, ha⟩

/-- Equivariant binary maps preserve simultaneous freshness. -/
theorem Fresh.map₂_equivariant {X Y Z : Type*} [PermSet X] [PermSet Y] [PermSet Z]
    {f : X → Y → Z} (hf : EquivariantFun₂ f) {a : Atom} {x : X} {y : Y}
    (hx : a #ₐ x) (hy : a #ₐ y) : a #ₐ f x y := by
  rcases hx with ⟨S, hS, haS⟩
  rcases hy with ⟨T, hT, haT⟩
  refine ⟨S ∪ T, hS.map₂_equivariant hf hT, ?_⟩
  intro hmem
  rcases Finset.mem_union.mp hmem with h1 | h2
  · exact haS h1
  · exact haT h2

/-- Freshness of two atoms implies their transposition fixes `x`: `a #ₐ x → b #ₐ x → (a b) •ₐ x = x`. -/
theorem swap_act_eq_of_fresh {X : Type*} [PermSet X] {a b : Atom} {x : X}
    (ha : a #ₐ x) (hb : b #ₐ x) : swap a b •ₐ x = x := by
  rcases ha with ⟨S₁, hS₁, ha₁⟩
  rcases hb with ⟨S₂, hS₂, hb₂⟩
  have hI : Supports (S₁ ∩ S₂) x := supports_inter hS₁ hS₂
  exact (supports_iff_swap.mp hI) a b
    (fun h => ha₁ (Finset.mem_inter.mp h).1)
    (fun h => hb₂ (Finset.mem_inter.mp h).2)

/-- Freshness on atoms is atom inequality: `a #ₐ b ↔ a ≠ b`. -/
theorem fresh_atom_iff (a b : Atom) : a #ₐ b ↔ a ≠ b := by
  constructor
  · rintro ⟨S, hS, ha⟩ rfl
    let c : Atom := freshAtom (S ∪ {a})
    have hcS : c ∉ S := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
    have hca : c ≠ a := fun h =>
      freshAtom_not_mem (S ∪ {a}) (Finset.mem_union_right S (Finset.mem_singleton.mpr h))
    have hfix : swap a c a = a := (supports_iff_swap.mp hS) a c ha hcS
    rw [swap_apply_left] at hfix
    exact hca hfix
  · intro hne
    exact ⟨{b}, supports_atom_singleton b, by simp [hne]⟩

/-- Freshness on a pair is equivalent to freshness on both components. -/
theorem fresh_prod_iff {X Y : Type*} [PermSet X] [PermSet Y]
    (a : Atom) (x : X) (y : Y) : a #ₐ (x, y) ↔ a #ₐ x ∧ a #ₐ y := by
  constructor
  · rintro ⟨S, hS, ha⟩
    refine ⟨⟨S, fun π hπ => ?_, ha⟩, ⟨S, fun π hπ => ?_, ha⟩⟩
    · exact congrArg Prod.fst (hS π hπ)
    · exact congrArg Prod.snd (hS π hπ)
  · rintro ⟨⟨S, hS, haS⟩, ⟨T, hT, haT⟩⟩
    refine ⟨S ∪ T, supports_prod hS hT, ?_⟩
    simp [haS, haT]

/-- Freshness on a finite atom set is non-membership: `a #ₐ S ↔ a ∉ S`. -/
theorem fresh_finsetAtom_iff (a : Atom) (S : Finset Atom) : a #ₐ S ↔ a ∉ S := by
  constructor
  · rintro ⟨T, hT, haT⟩ haS
    let c : Atom := freshAtom (S ∪ T)
    have hcS : c ∉ S := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
    have hcT : c ∉ T := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
    have hfix : swap a c •ₐ S = S := (supports_iff_swap.mp hT) a c haT hcT
    have hmem : c ∈ swap a c •ₐ S := by
      rw [mem_act_finsetAtom, swap_inv, swap_apply_right]
      exact haS
    rw [hfix] at hmem
    exact hcS hmem
  · intro haS
    exact ⟨S, supports_finsetAtom_self S, haS⟩

/-- Every element of a nominal set admits a fresh atom. -/
theorem exists_fresh {X : Type*} [NominalSet X] (x : X) : ∃ a : Atom, a #ₐ x := by
  rcases NominalSet.fin_supp x with ⟨S, hS⟩
  exact ⟨freshAtom S, S, hS, freshAtom_not_mem S⟩

/-- Every element of a nominal set admits an atom fresh for `x` and avoiding any finite set `T`. -/
theorem exists_fresh_avoiding {X : Type*} [NominalSet X] (x : X) (T : Finset Atom) :
    ∃ a : Atom, a ∉ T ∧ a #ₐ x := by
  rcases NominalSet.fin_supp x with ⟨S, hS⟩
  refine ⟨freshAtom (S ∪ T), ?_, S, hS, ?_⟩
  · intro h; exact freshAtom_not_mem (S ∪ T) (Finset.mem_union_right S h)
  · intro h; exact freshAtom_not_mem (S ∪ T) (Finset.mem_union_left T h)

/-- **Smallest Finite Support (`supp`):** For any element `x` of a nominal set `X`, `supp x` is
the unique least finite set of atoms supporting `x`, characterized by `a ∈ supp x ↔ ¬ (a #ₐ x)`. -/
noncomputable def supp {X : Type*} [NominalSet X] (x : X) : Finset Atom := by
  classical
  exact (Classical.choose (NominalSet.fin_supp x)).filter (fun a => ¬ (a #ₐ x))

/-- Membership in `supp x` is equivalent to non-freshness: `a ∈ supp x ↔ ¬ (a #ₐ x)`. -/
theorem mem_supp_iff {X : Type*} [NominalSet X] (a : Atom) (x : X) :
    a ∈ supp x ↔ ¬ (a #ₐ x) := by
  classical
  unfold supp
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hnf
    refine ⟨?_, hnf⟩
    by_contra hnot
    exact hnf ⟨Classical.choose (NominalSet.fin_supp x),
      Classical.choose_spec (NominalSet.fin_supp x), hnot⟩

/-- Freshness is equivalent to non-membership in the smallest support: `a #ₐ x ↔ a ∉ supp x`. -/
theorem fresh_iff_not_mem_supp {X : Type*} [NominalSet X] (a : Atom) (x : X) :
    a #ₐ x ↔ a ∉ supp x := by
  rw [mem_supp_iff, Classical.not_not]

/-- Auxiliary lemma: intersecting a finite family of supports avoiding a finite set `U` yields a
support disjoint from `U`. -/
private theorem exists_support_disjoint_of_fresh {X : Type*} [PermSet X]
    {S₀ : Finset Atom} {x : X} (hS₀ : Supports S₀ x) :
    ∀ U : Finset Atom, (∀ a ∈ U, a #ₐ x) →
      ∃ I : Finset Atom, Supports I x ∧ I ⊆ S₀ ∧ ∀ a ∈ U, a ∉ I := by
  classical
  intro U
  induction U using Finset.induction with
  | empty =>
    intro _
    exact ⟨S₀, hS₀, Finset.Subset.refl _, fun _ h => nomatch h⟩
  | @insert a U haU ih =>
    intro hfresh
    rcases ih (fun b hb => hfresh b (Finset.mem_insert_of_mem hb)) with ⟨I, hI, hIS₀, hIU⟩
    rcases hfresh a (Finset.mem_insert_self a U) with ⟨Sa, hSa, haSa⟩
    refine ⟨I ∩ Sa, supports_inter hI hSa, ?_, ?_⟩
    · intro b hb
      exact hIS₀ (Finset.mem_inter.mp hb).1
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbU
      · intro hmem; exact haSa (Finset.mem_inter.mp hmem).2
      · intro hmem; exact hIU b hbU (Finset.mem_inter.mp hmem).1

/-- `supp x` is indeed a finite support of `x`. -/
theorem supports_supp {X : Type*} [NominalSet X] (x : X) : Supports (supp x) x := by
  classical
  let S₀ : Finset Atom := Classical.choose (NominalSet.fin_supp x)
  have hS₀ : Supports S₀ x := Classical.choose_spec (NominalSet.fin_supp x)
  let U : Finset Atom := S₀ \ supp x
  have hU : ∀ a ∈ U, a #ₐ x := by
    intro a ha
    have hnot : a ∉ supp x := (Finset.mem_sdiff.mp ha).2
    exact (fresh_iff_not_mem_supp a x).mpr hnot
  rcases exists_support_disjoint_of_fresh hS₀ U hU with ⟨I, hI, hIS₀, hIU⟩
  refine hI.mono ?_
  intro b hbI
  by_contra hb_not
  have hbU : b ∈ U := Finset.mem_sdiff.mpr ⟨hIS₀ hbI, hb_not⟩
  exact hIU b hbU hbI

/-- Minimality of `supp x`: every finite support `S` of `x` contains `supp x`. -/
theorem supp_subset_of_supports {X : Type*} [NominalSet X] {S : Finset Atom} {x : X}
    (hS : Supports S x) : supp x ⊆ S := by
  intro a ha
  by_contra haS
  exact (mem_supp_iff a x).mp ha ⟨S, hS, haS⟩

/-- **Existence & Uniqueness of Least Finite Support (Gabbay & Pitts 2002, Prop. 3.4):**
`supp x` is the least element of `{ S : Finset Atom | Supports S x }`. -/
theorem isLeast_supp {X : Type*} [NominalSet X] (x : X) :
    IsLeast { S : Finset Atom | Supports S x } (supp x) :=
  ⟨supports_supp x, fun _ hS => supp_subset_of_supports hS⟩

/-- Uniqueness of minimal finite support: any support contained in all supports equals `supp x`. -/
theorem eq_supp_of_supports_of_subset {X : Type*} [NominalSet X] {S : Finset Atom} {x : X}
    (hS : Supports S x) (hmin : ∀ T : Finset Atom, Supports T x → S ⊆ T) : S = supp x :=
  Finset.Subset.antisymm (hmin (supp x) (supports_supp x)) (supp_subset_of_supports hS)

/-- Equivariance of smallest support: `supp (π •ₐ x) = π •ₐ supp x`. -/
theorem supp_act {X : Type*} [NominalSet X] (π : AtomPerm) (x : X) :
    supp (π •ₐ x) = π •ₐ supp x := by
  ext a
  rw [mem_supp_iff, mem_act_finsetAtom, mem_supp_iff]
  have h := fresh_act_iff π (π⁻¹ a) x
  simpa using not_congr h

/-- Equivariant maps shrink smallest support: `supp (f x) ⊆ supp x`. -/
theorem supp_map_equivariant_subset {X Y : Type*} [NominalSet X] [NominalSet Y]
    {f : X → Y} (hf : EquivariantFun f) (x : X) : supp (f x) ⊆ supp x :=
  supp_subset_of_supports ((supports_supp x).map_equivariant hf)

/-- Smallest support of an atom `a` is `{a}`. -/
@[simp] theorem supp_atom (a : Atom) : supp a = {a} := by
  ext b
  rw [mem_supp_iff, fresh_atom_iff, Finset.mem_singleton]
  simp

/-- Smallest support of a pair is the union of smallest supports. -/
@[simp] theorem supp_prod {X Y : Type*} [NominalSet X] [NominalSet Y] (x : X) (y : Y) :
    supp (x, y) = supp x ∪ supp y := by
  ext a
  rw [mem_supp_iff, fresh_prod_iff, Finset.mem_union, mem_supp_iff, mem_supp_iff]
  tauto

/-- Smallest support of a finite atom set is itself. -/
@[simp] theorem supp_finsetAtom (S : Finset Atom) : supp S = S := by
  ext a
  rw [mem_supp_iff, fresh_finsetAtom_iff]
  exact Classical.not_not

/-- **Cofinite-Swap Characterization of Freshness (Gabbay & Pitts 2002, Prop. 4.8):**
In any nominal set `X`, `a #ₐ x` holds iff `(a b) •ₐ x = x` for cofinitely many atoms `b`. -/
theorem fresh_iff_cofinite_swap {X : Type*} [NominalSet X] (a : Atom) (x : X) :
    a #ₐ x ↔ ∃ T : Finset Atom, ∀ b : Atom, b ∉ T → swap a b •ₐ x = x := by
  constructor
  · intro ha
    refine ⟨supp x, fun b hb => ?_⟩
    exact swap_act_eq_of_fresh ha ((fresh_iff_not_mem_supp b x).mpr hb)
  · rintro ⟨T, hT⟩
    let b : Atom := freshAtom (T ∪ supp x)
    have hbT : b ∉ T := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
    have hbS : b ∉ supp x := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
    have hbf : b #ₐ x := (fresh_iff_not_mem_supp b x).mpr hbS
    have hswap : swap a b •ₐ x = x := hT b hbT
    have hstep : (swap a b b) #ₐ (swap a b •ₐ x) := hbf.act (swap a b)
    simpa [hswap] using hstep

/-- **Gabbay–Pitts `И` ("New" / Cofinite Freshness) Quantifier:**
`NewQuant P` holds iff `P a` holds for all atoms `a` outside some finite set `S`. -/
def NewQuant (P : Atom → Prop) : Prop :=
  ∃ S : Finset Atom, ∀ a : Atom, a ∉ S → P a

/-- `NewQuant` is satisfied by the constantly true predicate. -/
theorem newQuant_true : NewQuant (fun _ => True) :=
  ⟨∅, fun _ _ => trivial⟩

/-- `NewQuant` is monotonic under pointwise implication. -/
theorem newQuant_mono {P Q : Atom → Prop} (h : ∀ a, P a → Q a) (hP : NewQuant P) :
    NewQuant Q := by
  rcases hP with ⟨S, hS⟩
  exact ⟨S, fun a ha => h a (hS a ha)⟩

/-- `NewQuant` distributes over conjunction. -/
theorem newQuant_and_iff {P Q : Atom → Prop} :
    NewQuant (fun a => P a ∧ Q a) ↔ NewQuant P ∧ NewQuant Q := by
  constructor
  · intro h
    exact ⟨newQuant_mono (fun _ p => p.1) h, newQuant_mono (fun _ p => p.2) h⟩
  · rintro ⟨⟨S, hS⟩, ⟨T, hT⟩⟩
    refine ⟨S ∪ T, fun a ha => ⟨hS a ?_, hT a ?_⟩⟩
    · intro h; exact ha (Finset.mem_union_left T h)
    · intro h; exact ha (Finset.mem_union_right S h)

/-- Any cofinitely true predicate holds for some atom avoiding any given finite set `T`. -/
theorem newQuant_exists_not_mem {P : Atom → Prop} (hP : NewQuant P) (T : Finset Atom) :
    ∃ a : Atom, a ∉ T ∧ P a := by
  rcases hP with ⟨S, hS⟩
  refine ⟨freshAtom (S ∪ T), ?_, hS _ ?_⟩
  · intro h; exact freshAtom_not_mem (S ∪ T) (Finset.mem_union_right S h)
  · intro h; exact freshAtom_not_mem (S ∪ T) (Finset.mem_union_left T h)

/-- Any cofinitely true predicate is inhabited. -/
theorem newQuant_exists {P : Atom → Prop} (hP : NewQuant P) : ∃ a : Atom, P a := by
  rcases newQuant_exists_not_mem hP ∅ with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- **Some–Any Equivalence for Finitely Supported Predicates (Gabbay & Pitts 2002):**
If `P : Atom → Prop` has finite support `S` (under the conjugation action on `Atom → Prop`),
then `P` holds for *some* atom outside `S` iff `P` holds for *all* atoms outside `S`, iff
`NewQuant P` holds. -/
theorem some_any_equiv_of_supports {P : Atom → Prop} {S : Finset Atom}
    (hS : Supports S P) :
    ((∃ a : Atom, a ∉ S ∧ P a) ↔ (∀ a : Atom, a ∉ S → P a)) ∧
    ((∀ a : Atom, a ∉ S → P a) ↔ NewQuant P) := by
  have hstep : ∀ a b : Atom, a ∉ S → b ∉ S → P a → P b := by
    intro a b ha hb hPa
    have hfix : swap a b •ₐ P = P := (supports_iff_swap.mp hS) a b ha hb
    have hb_eq : P a = P b := by
      have := congrFun hfix b
      simpa [fun_act_apply] using this
    exact hb_eq ▸ hPa
  constructor
  · constructor
    · rintro ⟨a, ha, hPa⟩ b hb
      exact hstep a b ha hb hPa
    · intro hall
      exact ⟨freshAtom S, freshAtom_not_mem S, hall _ (freshAtom_not_mem S)⟩
  · constructor
    · intro hall
      exact ⟨S, hall⟩
    · rintro ⟨T, hT⟩ b hb
      let a : Atom := freshAtom (S ∪ T)
      have haS : a ∉ S := fun h => freshAtom_not_mem _ (Finset.mem_union_left _ h)
      have haT : a ∉ T := fun h => freshAtom_not_mem _ (Finset.mem_union_right _ h)
      exact hstep a b haS hb (hT a haT)

/-- **Self-Duality of the `И` Freshness Quantifier on Finitely Supported Predicates
(Gabbay & Pitts 2002, Prop. 4.10):** If `P : Atom → Prop` is finitely supported, then
`И a. ¬ P a ↔ ¬ (И a. P a)`. -/
theorem newQuant_not_iff_of_supports {P : Atom → Prop} {S : Finset Atom}
    (hS : Supports S P) :
    NewQuant (fun a => ¬ P a) ↔ ¬ NewQuant P := by
  have hS_not : Supports S (fun a => ¬ P a) := by
    intro π hπ
    have hfix : π •ₐ P = P := hS π hπ
    funext a
    have ha : P (π⁻¹ a) = P a := by
      have := congrFun hfix a
      simpa [fun_act_apply] using this
    show (¬ P (π⁻¹ a)) = ¬ P a
    rw [ha]
  rcases some_any_equiv_of_supports hS with ⟨_, hNew_P⟩
  rcases some_any_equiv_of_supports hS_not with ⟨hSA_notP, hNew_notP⟩
  constructor
  · intro hnotP hP
    rcases newQuant_exists (newQuant_and_iff.mpr ⟨hP, hnotP⟩) with ⟨a, hPa, hnPa⟩
    exact hnPa hPa
  · intro hnotNew
    rw [← hNew_notP, ← hSA_notP]
    by_contra hnone
    push Not at hnone
    exact hnotNew (hNew_P.mp hnone)

/-- Disjunction distribution of `И` on finitely supported predicates. -/
theorem newQuant_or_iff_of_supports {P Q : Atom → Prop} {S T : Finset Atom}
    (hS : Supports S P) (hT : Supports T Q) :
    NewQuant (fun a => P a ∨ Q a) ↔ NewQuant P ∨ NewQuant Q := by
  have hST_P : Supports (S ∪ T) P := hS.mono Finset.subset_union_left
  have hST_Q : Supports (S ∪ T) Q := hT.mono Finset.subset_union_right
  constructor
  · intro hPQ
    rcases newQuant_exists_not_mem hPQ (S ∪ T) with ⟨a, ha, hPa | hQa⟩
    · exact Or.inl ((some_any_equiv_of_supports hST_P).2.mp
        ((some_any_equiv_of_supports hST_P).1.mp ⟨a, ha, hPa⟩))
    · exact Or.inr ((some_any_equiv_of_supports hST_Q).2.mp
        ((some_any_equiv_of_supports hST_Q).1.mp ⟨a, ha, hQa⟩))
  · rintro (hP | hQ)
    · exact newQuant_mono (fun _ h => Or.inl h) hP
    · exact newQuant_mono (fun _ h => Or.inr h) hQ

/-- **Some–Any Equivalence Theorem (Relational Form — Gabbay & Pitts 2002, Prop. 4.10):**
For any nominal set `X`, equivariant relation `R : Atom → X → Prop`, and `x : X`:
`(∃ a, a #ₐ x ∧ R a x) ↔ (∀ a, a #ₐ x → R a x)`. -/
theorem some_any_equiv_of_equivRel {X : Type*} [NominalSet X]
    {R : Atom → X → Prop} (hR : EquivariantRel R) (x : X) :
    (∃ a : Atom, a #ₐ x ∧ R a x) ↔ (∀ a : Atom, a #ₐ x → R a x) := by
  constructor
  · rintro ⟨a, ha, hRax⟩ b hb
    have hfix : swap a b •ₐ x = x := swap_act_eq_of_fresh ha hb
    have hstep := (hR (swap a b) a x).mpr hRax
    simpa [hfix] using hstep
  · intro hall
    rcases exists_fresh x with ⟨a, ha⟩
    exact ⟨a, ha, hall a ha⟩

/-- **Three-Way Some–Any–New Equivalence Theorem (Gabbay & Pitts 2002):**
For any nominal set `X`, equivariant relation `R : Atom → X → Prop`, and `x : X`,
"some fresh `a` satisfies `R a x`", "every fresh `a` satisfies `R a x`", and "`И a. R a x`" are
all equivalent. -/
theorem some_any_newQuant_equiv_of_equivRel {X : Type*} [NominalSet X]
    {R : Atom → X → Prop} (hR : EquivariantRel R) (x : X) :
    ((∃ a : Atom, a #ₐ x ∧ R a x) ↔ (∀ a : Atom, a #ₐ x → R a x)) ∧
    ((∀ a : Atom, a #ₐ x → R a x) ↔ NewQuant (fun a => R a x)) := by
  refine ⟨some_any_equiv_of_equivRel hR x, ?_⟩
  constructor
  · intro hall
    exact ⟨supp x, fun a ha => hall a ((fresh_iff_not_mem_supp a x).mpr ha)⟩
  · intro hnew
    rw [← some_any_equiv_of_equivRel hR x]
    rcases newQuant_exists_not_mem hnew (supp x) with ⟨a, ha, hRax⟩
    exact ⟨a, (fresh_iff_not_mem_supp a x).mpr ha, hRax⟩

/-- **Some–Any Equivalence Theorem (Unary Equivariant Predicate Form):**
For any equivariant predicate `P : Atom → Prop` and element `x` of a nominal set `X`,
`(∃ a, a #ₐ x ∧ P a) ↔ (∀ a, a #ₐ x → P a)`. -/
theorem some_any_equiv_of_equivPred {X : Type*} [NominalSet X]
    {P : Atom → Prop} (hP : EquivariantPred P) (x : X) :
    (∃ a : Atom, a #ₐ x ∧ P a) ↔ (∀ a : Atom, a #ₐ x → P a) := by
  have hR : EquivariantRel (fun (a : Atom) (_ : X) => P a) := fun π a _ => hP π a
  exact some_any_equiv_of_equivRel hR x

/-- **Freshness–Support Characterization of `NewQuant` for Equivariant Relations:**
`NewQuant (fun a => R a x)` is also self-dual under negation. -/
theorem newQuant_equivRel_not_iff {X : Type*} [NominalSet X]
    {R : Atom → X → Prop} (hR : EquivariantRel R) (x : X) :
    NewQuant (fun a => ¬ R a x) ↔ ¬ NewQuant (fun a => R a x) := by
  have hS : Supports (supp x) (fun a => R a x) := by
    intro π hπ
    have hfix : π •ₐ x = x := supports_supp x π hπ
    funext a
    show R (π⁻¹ a) x = R a x
    apply propext
    have h1 := hR π (π⁻¹ a) x
    simpa [hfix] using h1.symm
  exact newQuant_not_iff_of_supports hS

end PNP.GP02NominalSetAndSupportCore
