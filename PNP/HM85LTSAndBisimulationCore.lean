/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.FixedPoints

/-!
# Labeled Transition Systems, Strong Bisimulation, and Partition Refinement

This module develops the semantic foundation for Matthew Hennessy and Robin Milner,
*Algebraic laws for nondeterminism and concurrency* (*Journal of the ACM* 32(1):137–161, 1985,
`doi:10.1145/2455.2460`), building on Milner's Calculus of Communicating Systems (1980, 1989)
and Park's coinductive characterization of strong bisimulation (1981). Prior formalizations of
bisimulation and modal equivalence exist across Coq, Isabelle/HOL, Agda, and Lean (including
Kripke-model bisimulation in `FormalizedFormalLogic/Foundation` at
`Foundation/ProvabilityLogic/Kripke/Bisimulation.lean` and labeled-transition-system work in
`leanprover/cslib`).

## Main Definitions and Results

1. **Labeled Transition Systems (`LTS S Act`)**:
   Action-labeled transition relations with `ImageFinite` (every state has finitely many
   `a`-successors for each action `a`) and `Deterministic` predicates.
2. **Strong Bisimulation (`IsBisim`, `Bisim`, `F_bisim`)**:
   Strong bisimilarity `Bisim L` defined as the union of all strong bisimulations, proved to be
   an equivalence relation (`bisim_equivalence`), itself a bisimulation (`bisim_isBisim`), and
   identical to the Tarski–Knaster greatest fixed point `(F_bisim L).gfp` of the monotone
   bisimulation functional on `S × S → Prop` (`bisim_iff_gfp`).
3. **Finite-Depth Stratification (`BisimN`)**:
   Inductive `n`-step bisimulation approximations `BisimN L n` (`BisimN L 0 := True`,
   `BisimN L (n + 1) := BisimStep L (BisimN L n)`), proving `Bisim L s t → ∀ n, BisimN L n s t`
   for arbitrary LTSs and coinductive closure at `ω` (`imageFinite_bisim_iff_forall_bisimN`:
   `Bisim L s t ↔ ∀ n, BisimN L n s t`) for every image-finite LTS.
4. **Computable Finite-State Partition-Refinement Decider (`FinLTS`, `decideBisim`)**:
   Memoized, early-exiting partition refinement over `Fin m` states and `Fin k` actions, proved
   sound and complete (`decideBisim_eq_true_iff_bisim : decideBisim L s t = true ↔ Bisim L.toLTS s t`).
-/

namespace PNP.HM85LTSAndBisimulationCore

/-! ## Section 1: Labeled Transition Systems -/

/-- A labeled transition system over state type `S` and action alphabet `Act`. -/
structure LTS (S : Type*) (Act : Type*) where
  -- Transition relation: `step s a t` means state `s` can perform action `a` to reach `t`.
  step : S → Act → S → Prop

/-- An LTS is image-finite if every state has finitely many successors for every action. -/
def ImageFinite {S Act : Type*} (L : LTS S Act) : Prop :=
  ∀ s a, Set.Finite { t | L.step s a t }

/-- An LTS is deterministic if each state has at most one successor for each action. -/
def Deterministic {S Act : Type*} (L : LTS S Act) : Prop :=
  ∀ s a t₁ t₂, L.step s a t₁ → L.step s a t₂ → t₁ = t₂

/-- Every deterministic LTS is image-finite, since each successor set is a subsingleton. -/
theorem deterministic_imageFinite {S Act : Type*} {L : LTS S Act} (hdet : Deterministic L) :
    ImageFinite L := by
  intro s a
  apply Set.Subsingleton.finite
  intro t₁ ht₁ t₂ ht₂
  exact hdet s a t₁ t₂ ht₁ ht₂

/-- Every LTS on a finite state type is image-finite. -/
theorem finite_imageFinite {S Act : Type*} [Finite S] (L : LTS S Act) : ImageFinite L :=
  fun _ _ => Set.toFinite _

/-! ## Section 2: Strong Bisimulation and Tarski–Knaster Greatest Fixed Point -/

/-- One step of the strong bisimulation functional on binary state relations. -/
def BisimStep {S Act : Type*} (L : LTS S Act) (R : S → S → Prop) (s t : S) : Prop :=
  (∀ a s', L.step s a s' → ∃ t', L.step t a t' ∧ R s' t') ∧
  (∀ a t', L.step t a t' → ∃ s', L.step s a s' ∧ R s' t')

/-- Monotonicity of `BisimStep` in the relation argument. -/
theorem bisimStep_mono {S Act : Type*} {L : LTS S Act} {R₁ R₂ : S → S → Prop}
    (h : ∀ s t, R₁ s t → R₂ s t) {s t : S} (hs : BisimStep L R₁ s t) :
    BisimStep L R₂ s t := by
  refine ⟨fun a s' hstep => ?_, fun a t' hstep => ?_⟩
  · obtain ⟨t', ht', hr⟩ := hs.1 a s' hstep
    exact ⟨t', ht', h s' t' hr⟩
  · obtain ⟨s', hs', hr⟩ := hs.2 a t' hstep
    exact ⟨s', hs', h s' t' hr⟩

/-- A binary relation `R` is a strong bisimulation if `R ⊆ BisimStep L R`. -/
def IsBisim {S Act : Type*} (L : LTS S Act) (R : S → S → Prop) : Prop :=
  ∀ s t, R s t → BisimStep L R s t

/-- Strong bisimilarity defined coinductively as the union of all strong bisimulations. -/
def Bisim {S Act : Type*} (L : LTS S Act) (s t : S) : Prop :=
  ∃ R : S → S → Prop, IsBisim L R ∧ R s t

/-- The monotone bisimulation functional on `S × S → Prop`, for Tarski–Knaster `gfp`. -/
def F_bisim {S Act : Type*} (L : LTS S Act) : (S × S → Prop) →o (S × S → Prop) where
  toFun P p := BisimStep L (fun s t => P (s, t)) p.1 p.2
  monotone' _ _ hle _ hp := bisimStep_mono (fun s t h => hle (s, t) h) hp

/-- A relation `R` is a strong bisimulation iff its uncurried form is a post-fixed point
of `F_bisim L`. -/
theorem isBisim_iff_le_F_bisim {S Act : Type*} (L : LTS S Act) (R : S → S → Prop) :
    IsBisim L R ↔ (fun p : S × S => R p.1 p.2) ≤ F_bisim L (fun p : S × S => R p.1 p.2) := by
  constructor
  · intro hR ⟨s, t⟩ hst
    exact hR s t hst
  · intro hle s t hst
    exact hle (s, t) hst

/-- Strong bisimilarity equals the Tarski–Knaster greatest fixed point of `F_bisim L`. -/
theorem bisim_iff_gfp {S Act : Type*} (L : LTS S Act) (s t : S) :
    Bisim L s t ↔ (F_bisim L).gfp (s, t) := by
  constructor
  · rintro ⟨R, hR, hst⟩
    have hle : (fun p : S × S => R p.1 p.2) ≤ (F_bisim L).gfp :=
      OrderHom.le_gfp (F_bisim L) ((isBisim_iff_le_F_bisim L R).mp hR)
    exact hle (s, t) hst
  · intro hgfp
    refine ⟨fun x y => (F_bisim L).gfp (x, y), ?_, hgfp⟩
    rw [isBisim_iff_le_F_bisim]
    exact (OrderHom.map_gfp (F_bisim L)).ge

/-- Coinduction principle: every strong bisimulation is contained in `Bisim L`. -/
theorem bisim_coind {S Act : Type*} {L : LTS S Act} {R : S → S → Prop}
    (hR : IsBisim L R) {s t : S} (hst : R s t) : Bisim L s t :=
  ⟨R, hR, hst⟩

/-- Strong bisimilarity is itself a strong bisimulation. -/
theorem bisim_isBisim {S Act : Type*} (L : LTS S Act) : IsBisim L (Bisim L) := by
  rintro s t ⟨R, hR, hst⟩
  exact bisimStep_mono (fun _ _ h => ⟨R, hR, h⟩) (hR s t hst)

/-- Strong bisimilarity is a fixed point of `BisimStep L`. -/
theorem bisim_fixed_point {S Act : Type*} (L : LTS S Act) (s t : S) :
    Bisim L s t ↔ BisimStep L (Bisim L) s t := by
  constructor
  · exact bisim_isBisim L s t
  · intro hstep
    refine ⟨fun x y => (x = s ∧ y = t) ∨ Bisim L x y, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rintro x y (⟨rfl, rfl⟩ | hxy)
    · exact bisimStep_mono (fun _ _ h => Or.inr h) hstep
    · exact bisimStep_mono (fun _ _ h => Or.inr h) (bisim_isBisim L x y hxy)

/-- Reflexivity of strong bisimilarity. -/
theorem bisim_refl {S Act : Type*} (L : LTS S Act) (s : S) : Bisim L s s := by
  refine ⟨Eq, ?_, rfl⟩
  rintro x y rfl
  exact ⟨fun a s' hs => ⟨s', hs, rfl⟩, fun a t' ht => ⟨t', ht, rfl⟩⟩

/-- Symmetry of strong bisimilarity. -/
theorem bisim_symm {S Act : Type*} {L : LTS S Act} {s t : S} (h : Bisim L s t) :
    Bisim L t s := by
  obtain ⟨R, hR, hst⟩ := h
  refine ⟨fun x y => R y x, ?_, hst⟩
  intro x y hxy
  obtain ⟨h1, h2⟩ := hR y x hxy
  exact ⟨h2, h1⟩

/-- Transitivity of strong bisimilarity. -/
theorem bisim_trans {S Act : Type*} {L : LTS S Act} {s t u : S}
    (h1 : Bisim L s t) (h2 : Bisim L t u) : Bisim L s u := by
  obtain ⟨R₁, hR₁, hst⟩ := h1
  obtain ⟨R₂, hR₂, htu⟩ := h2
  refine ⟨fun x z => ∃ y, R₁ x y ∧ R₂ y z, ?_, ⟨t, hst, htu⟩⟩
  rintro x z ⟨y, hxy, hyz⟩
  refine ⟨fun a x' hx' => ?_, fun a z' hz' => ?_⟩
  · obtain ⟨y', hy', hr1⟩ := (hR₁ x y hxy).1 a x' hx'
    obtain ⟨z', hz', hr2⟩ := (hR₂ y z hyz).1 a y' hy'
    exact ⟨z', hz', ⟨y', hr1, hr2⟩⟩
  · obtain ⟨y', hy', hr2⟩ := (hR₂ y z hyz).2 a z' hz'
    obtain ⟨x', hx', hr1⟩ := (hR₁ x y hxy).2 a y' hy'
    exact ⟨x', hx', ⟨y', hr1, hr2⟩⟩

/-- Strong bisimilarity is an equivalence relation on states. -/
theorem bisim_equivalence {S Act : Type*} (L : LTS S Act) : Equivalence (Bisim L) :=
  ⟨bisim_refl L, fun h => bisim_symm h, fun h1 h2 => bisim_trans h1 h2⟩

/-! ## Section 3: Finite-Depth Stratification (`BisimN`) and Closure at `ω` -/

/-- `n`-step strong bisimulation approximation: `BisimN L 0` is the universal relation, and
`BisimN L (n + 1)` applies one step of `BisimStep L` to `BisimN L n`. -/
def BisimN {S Act : Type*} (L : LTS S Act) : ℕ → S → S → Prop
  | 0, _, _ => True
  | n + 1, s, t => BisimStep L (BisimN L n) s t

/-- Reflexivity of `BisimN L n`. -/
theorem bisimN_refl {S Act : Type*} (L : LTS S Act) : ∀ n (s : S), BisimN L n s s
  | 0, _ => trivial
  | n + 1, _ =>
      ⟨fun _ s' hs => ⟨s', hs, bisimN_refl L n s'⟩,
       fun _ t' ht => ⟨t', ht, bisimN_refl L n t'⟩⟩

/-- Symmetry of `BisimN L n`. -/
theorem bisimN_symm {S Act : Type*} {L : LTS S Act} :
    ∀ {n} {s t : S}, BisimN L n s t → BisimN L n t s
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨h1, h2⟩ =>
      ⟨fun a t' ht => let ⟨s', hs', hr⟩ := h2 a t' ht; ⟨s', hs', bisimN_symm hr⟩,
       fun a s' hs => let ⟨t', ht', hr⟩ := h1 a s' hs; ⟨t', ht', bisimN_symm hr⟩⟩

/-- Transitivity of `BisimN L n`. -/
theorem bisimN_trans {S Act : Type*} {L : LTS S Act} :
    ∀ {n} {s t u : S}, BisimN L n s t → BisimN L n t u → BisimN L n s u
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨h1l, h1r⟩, ⟨h2l, h2r⟩ =>
      ⟨fun a s' hs =>
        let ⟨t', ht', hst'⟩ := h1l a s' hs
        let ⟨u', hu', htu'⟩ := h2l a t' ht'
        ⟨u', hu', bisimN_trans hst' htu'⟩,
       fun a u' hu =>
        let ⟨t', ht', htu'⟩ := h2r a u' hu
        let ⟨s', hs', hst'⟩ := h1r a t' ht'
        ⟨s', hs', bisimN_trans hst' htu'⟩⟩

/-- `BisimN L` is antitone in the step index `n`. -/
theorem bisimN_anti {S Act : Type*} {L : LTS S Act} :
    ∀ {m n : ℕ} {s t : S}, m ≤ n → BisimN L n s t → BisimN L m s t
  | 0, _, _, _, _, _ => trivial
  | _ + 1, 0, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, _, hle, hst =>
      bisimStep_mono (fun _ _ h => bisimN_anti (Nat.le_of_succ_le_succ hle) h) hst

/-- Strong bisimilarity implies `n`-step bisimilarity for every `n : ℕ`. -/
theorem bisim_imp_bisimN {S Act : Type*} {L : LTS S Act} {s t : S} (h : Bisim L s t) :
    ∀ n : ℕ, BisimN L n s t
  | 0 => trivial
  | n + 1 =>
      bisimStep_mono (fun _ _ h' => bisim_imp_bisimN h' n) (bisim_isBisim L s t h)

/-- The `ω`-limit approximation: states that are `n`-bisimilar for all `n : ℕ`. -/
def BisimOmega {S Act : Type*} (L : LTS S Act) (s t : S) : Prop :=
  ∀ n : ℕ, BisimN L n s t

/-- Helper: maximum value of `f` over a finite list of elements. -/
private def listMax {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => max (f x) (listMax f xs)

/-- Helper: every element of a list has `f x ≤ listMax f l`. -/
private theorem le_listMax_of_mem {α : Type*} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ listMax f l
  | [], _, hx => nomatch hx
  | _ :: xs, _, hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_listMax_of_mem f hmem) (Nat.le_max_right _ _)

/-- Helper: on an image-finite LTS, a single left-to-right transition from a `BisimOmega`-related
pair can be matched by a `BisimOmega`-related successor. -/
private theorem bisimOmega_step_left {S Act : Type*} {L : LTS S Act} (hfin : ImageFinite L)
    {s t s' : S} {a : Act} (hω : BisimOmega L s t) (hstep : L.step s a s') :
    ∃ t', L.step t a t' ∧ BisimOmega L s' t' := by
  classical
  by_contra hno
  push Not at hno
  have hbad : ∀ t' : S, L.step t a t' → ∃ k : ℕ, ¬ BisimN L k s' t' := by
    intro t' ht'
    have hnot : ¬ ∀ k : ℕ, BisimN L k s' t' := hno t' ht'
    push Not at hnot
    exact hnot
  let T : Finset S := (hfin t a).toFinset
  let badDepth : S → ℕ := fun t' =>
    if h : L.step t a t' then Classical.choose (hbad t' h) else 0
  let N : ℕ := listMax badDepth T.toList
  obtain ⟨t', ht', hbn⟩ := (hω (N + 1)).1 a s' hstep
  have ht'_mem : t' ∈ T.toList :=
    Finset.mem_toList.mpr ((Set.Finite.mem_toFinset (hfin t a)).mpr ht')
  have hle : badDepth t' ≤ N := le_listMax_of_mem badDepth ht'_mem
  have hspec : ¬ BisimN L (badDepth t') s' t' := by
    have hbd : badDepth t' = Classical.choose (hbad t' ht') := by
      simp [badDepth, ht']
    rw [hbd]
    exact Classical.choose_spec (hbad t' ht')
  exact hspec (bisimN_anti hle hbn)

/-- Under image-finiteness, `BisimOmega L` is itself a strong bisimulation. -/
theorem imageFinite_bisimOmega_isBisim {S Act : Type*} {L : LTS S Act} (hfin : ImageFinite L) :
    IsBisim L (BisimOmega L) := by
  intro s t hω
  refine ⟨fun a s' hs' => bisimOmega_step_left hfin hω hs', fun a t' ht' => ?_⟩
  have hω' : BisimOmega L t s := fun n => bisimN_symm (hω n)
  obtain ⟨s', hs', hmatch⟩ := bisimOmega_step_left hfin hω' ht'
  exact ⟨s', hs', fun n => bisimN_symm (hmatch n)⟩

/-- **Coinductive Closure at `ω` (Hennessy–Milner 1985):**
On every image-finite LTS, strong bisimilarity coincides with the intersection of all
finite-depth approximations `BisimN L n`. -/
theorem imageFinite_bisim_iff_forall_bisimN {S Act : Type*} {L : LTS S Act}
    (hfin : ImageFinite L) (s t : S) :
    Bisim L s t ↔ ∀ n : ℕ, BisimN L n s t := by
  constructor
  · exact bisim_imp_bisimN
  · exact bisim_coind (imageFinite_bisimOmega_isBisim hfin)

/-! ## Section 4: Computable Finite-State Partition-Refinement Decider -/

/-- A concrete finite-state labeled transition system with `m` states (`Fin m`) and `k` actions
(`Fin k`), specified by a decidable Boolean transition table. -/
structure FinLTS (m k : ℕ) where
  -- Boolean transition predicate: `step s a t = true` iff `s --a--> t`.
  step : Fin m → Fin k → Fin m → Bool

/-- Views a concrete finite LTS as a propositional `LTS (Fin m) (Fin k)`. -/
def FinLTS.toLTS {m k : ℕ} (L : FinLTS m k) : LTS (Fin m) (Fin k) where
  step s a t := L.step s a t = true

/-- Every finite LTS is image-finite. -/
theorem finLTS_imageFinite {m k : ℕ} (L : FinLTS m k) : ImageFinite L.toLTS :=
  finite_imageFinite L.toLTS

/-- One computable refinement step of a Boolean relation `R` on `Fin m`. -/
def refineStep {m k : ℕ} (L : FinLTS m k) (R : Fin m → Fin m → Bool) (s t : Fin m) : Bool :=
  (List.finRange k).all fun a =>
    ((List.finRange m).all fun s' =>
      !L.step s a s' || (List.finRange m).any fun t' => L.step t a t' && R s' t') &&
    ((List.finRange m).all fun t' =>
      !L.step t a t' || (List.finRange m).any fun s' => L.step s a s' && R s' t')

/-- `refineStep L R s t = true` iff `BisimStep L.toLTS (fun x y => R x y = true) s t`. -/
theorem refineStep_eq_true_iff {m k : ℕ} (L : FinLTS m k) (R : Fin m → Fin m → Bool)
    (s t : Fin m) :
    refineStep L R s t = true ↔ BisimStep L.toLTS (fun x y => R x y = true) s t := by
  simp only [refineStep, BisimStep, FinLTS.toLTS, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.mem_finRange, true_implies, true_and]
  constructor
  · intro h
    refine ⟨fun a s' hs' => ?_, fun a t' ht' => ?_⟩
    · rcases (h a).1 s' with hfalse | hmatch
      · exact absurd hs' (by simp [hfalse])
      · exact hmatch
    · rcases (h a).2 t' with hfalse | hmatch
      · exact absurd ht' (by simp [hfalse])
      · exact hmatch
  · intro ⟨h1, h2⟩ a
    refine ⟨fun s' => ?_, fun t' => ?_⟩
    · cases hs : L.step s a s'
      · exact Or.inl rfl
      · exact Or.inr (h1 a s' hs)
    · cases ht : L.step t a t'
      · exact Or.inl rfl
      · exact Or.inr (h2 a t' ht)

/-- Looks up entry `(s, t)` in a flat row-major `m × m` Boolean table. -/
def tableLookup {m : ℕ} (tbl : List Bool) (s t : Fin m) : Bool :=
  tbl.getD (s.val * m + t.val) false

/-- Materializes a Boolean relation `Fin m → Fin m → Bool` into a flat row-major `List Bool`
of length `m * m` so partition refinement memoizes every iteration cleanly. -/
def tabulateRel (m : ℕ) (f : Fin m → Fin m → Bool) : List Bool :=
  (List.finRange m).flatMap fun s => (List.finRange m).map fun t => f s t

/-- Helper: indexing into a flat-map of uniform-length rows of length `m`. -/
private theorem flatMap_uniform_getElem?_eq {α β : Type*} (l : List α) (g : α → List β)
    (m : ℕ) (hlen : ∀ a ∈ l, (g a).length = m) (i j : ℕ) (hi : i < l.length) (hj : j < m) :
    (l.flatMap g)[i * m + j]? = (g l[i])[j]? := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
      have hx : (g x).length = m := hlen x (List.mem_cons_self ..)
      cases i with
      | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem?_append_left (by omega)]
      | succ i' =>
          have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
          have hxs : ∀ a ∈ xs, (g a).length = m := fun a ha => hlen a (List.mem_cons_of_mem x ha)
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hge : (g x).length ≤ (i' + 1) * m + j := by
            rw [hx, Nat.succ_mul]
            omega
          rw [List.getElem?_append_right hge]
          have hidx : (i' + 1) * m + j - (g x).length = i' * m + j := by
            rw [hx, Nat.succ_mul]
            omega
          rw [hidx]
          exact ih hxs i' hi'

/-- `tableLookup` reads back the exact entry stored by `tabulateRel`. -/
theorem tableLookup_tabulateRel {m : ℕ} (f : Fin m → Fin m → Bool) (s t : Fin m) :
    tableLookup (tabulateRel m f) s t = f s t := by
  unfold tableLookup tabulateRel
  rw [List.getD_eq_getElem?_getD]
  have hlen : ∀ a ∈ List.finRange m, ((List.finRange m).map fun t => f a t).length = m := by
    intro a _
    simp
  have hlookup := flatMap_uniform_getElem?_eq (List.finRange m)
    (fun s => (List.finRange m).map fun t => f s t) m hlen s.val t.val
    (by simp [s.isLt]) t.isLt
  rw [hlookup]
  simp

/-- Initial universal table (`m * m` copies of `true`) representing `BisimN L 0`. -/
def initTable (m : ℕ) : List Bool :=
  List.replicate (m * m) true

/-- Every entry of `initTable m` is `true`. -/
theorem tableLookup_initTable {m : ℕ} (s t : Fin m) :
    tableLookup (initTable m) s t = true := by
  unfold tableLookup initTable
  rw [List.getD_eq_getElem?_getD]
  have hlt : s.val * m + t.val < m * m := by
    calc
      s.val * m + t.val < s.val * m + m := Nat.add_lt_add_left t.isLt _
      _ = (s.val + 1) * m := by rw [Nat.succ_mul]
      _ ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt s.isLt)
  rw [List.getElem?_replicate]
  simp [hlt]

/-- One memoized refinement pass over a flat Boolean table. -/
def refineTable {m k : ℕ} (L : FinLTS m k) (tbl : List Bool) : List Bool :=
  tabulateRel m (refineStep L (tableLookup tbl))

/-- Unbounded-early-exit partition refinement: stops as soon as `refineTable L tbl == tbl`,
within at most `fuel` iterations. -/
def refineLoop {m k : ℕ} (L : FinLTS m k) : ℕ → List Bool → List Bool
  | 0, tbl => tbl
  | fuel + 1, tbl =>
      let next := refineTable L tbl
      if next == tbl then tbl else refineLoop L fuel next

/-- Pure (non-early-exiting) `n`-fold iteration of `refineTable`, used to relate `refineLoop`
cleanly to `BisimN`. -/
def iterTable {m k : ℕ} (L : FinLTS m k) : ℕ → List Bool → List Bool
  | 0, tbl => tbl
  | n + 1, tbl => iterTable L n (refineTable L tbl)

/-- A fixed point of `refineTable` is invariant under arbitrary further iterations. -/
private theorem iterTable_fixed {m k : ℕ} (L : FinLTS m k) {tbl : List Bool}
    (hfix : refineTable L tbl = tbl) : ∀ n, iterTable L n tbl = tbl
  | 0 => rfl
  | n + 1 => by
      simp only [iterTable, hfix]
      exact iterTable_fixed L hfix n

/-- `refineLoop` produces the exact same table as `iterTable`, while short-circuiting on
convergence. -/
theorem refineLoop_eq_iterTable {m k : ℕ} (L : FinLTS m k) :
    ∀ fuel tbl, refineLoop L fuel tbl = iterTable L fuel tbl
  | 0, _ => rfl
  | fuel + 1, tbl => by
      simp only [refineLoop, iterTable]
      by_cases h : (refineTable L tbl == tbl) = true
      · have heq : refineTable L tbl = tbl := beq_iff_eq.mp h
        simp only [heq, beq_self_eq_true, ↓reduceIte]
        exact (iterTable_fixed L heq fuel).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact refineLoop_eq_iterTable L fuel (refineTable L tbl)

/-- Soundness and completeness of `iterTable` against `BisimN` at any depth `d + n`. -/
private theorem tableLookup_iterTable_iff {m k : ℕ} (L : FinLTS m k) :
    ∀ (n d : ℕ) (tbl : List Bool),
      (∀ s t, tableLookup tbl s t = true ↔ BisimN L.toLTS d s t) →
      ∀ s t, tableLookup (iterTable L n tbl) s t = true ↔ BisimN L.toLTS (d + n) s t
  | 0, d, tbl, htbl, s, t => htbl s t
  | n + 1, d, tbl, htbl, s, t => by
      have hnext : ∀ x y, tableLookup (refineTable L tbl) x y = true ↔
          BisimN L.toLTS (d + 1) x y := by
        intro x y
        rw [refineTable, tableLookup_tabulateRel, refineStep_eq_true_iff]
        change BisimStep L.toLTS (fun u v => tableLookup tbl u v = true) x y ↔
          BisimStep L.toLTS (BisimN L.toLTS d) x y
        constructor
        · exact bisimStep_mono (fun u v h => (htbl u v).mp h)
        · exact bisimStep_mono (fun u v h => (htbl u v).mpr h)
      have hrec := tableLookup_iterTable_iff L n (d + 1) (refineTable L tbl) hnext s t
      have hidx : d + 1 + n = d + (n + 1) := by omega
      rw [hidx] at hrec
      exact hrec

-- Number of pairs related by `BisimN L.toLTS n` in a finite state space `Fin m`.
private noncomputable def bisimNCard {m k : ℕ} (L : FinLTS m k) (n : ℕ) : ℕ :=
  letI := Classical.decPred (fun p : Fin m × Fin m => BisimN L.toLTS n p.1 p.2)
  (Finset.univ.filter fun p : Fin m × Fin m => BisimN L.toLTS n p.1 p.2).card

/-- `bisimNCard L n` is at most `m * m`. -/
private theorem bisimNCard_le {m k : ℕ} (L : FinLTS m k) (n : ℕ) :
    bisimNCard L n ≤ m * m := by
  classical
  calc
    bisimNCard L n ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
    _ = m * m := by simp [Fintype.card_prod]

/-- Every state is `BisimN`-related to itself, so `bisimNCard L n ≥ m`. -/
private theorem le_bisimNCard {m k : ℕ} (L : FinLTS m k) (n : ℕ) :
    m ≤ bisimNCard L n := by
  classical
  let diag : Finset (Fin m × Fin m) := Finset.univ.image fun s : Fin m => (s, s)
  have hsub : diag ⊆ Finset.univ.filter (fun p : Fin m × Fin m => BisimN L.toLTS n p.1 p.2) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨s, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, bisimN_refl L.toLTS n s⟩
  have hcard : diag.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    simp
  calc
    m = diag.card := hcard.symm
    _ ≤ bisimNCard L n := Finset.card_le_card hsub

/-- If `BisimN L.toLTS (n + 1)` strictly refines `BisimN L.toLTS n`, then `bisimNCard`
strictly decreases. -/
private theorem bisimNCard_lt_of_strict {m k : ℕ} (L : FinLTS m k) (n : ℕ)
    (hne : ∃ s t, BisimN L.toLTS n s t ∧ ¬ BisimN L.toLTS (n + 1) s t) :
    bisimNCard L (n + 1) < bisimNCard L n := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, bisimN_anti (Nat.le_succ n) hp.2⟩
  · obtain ⟨s, t, hn, hn1⟩ := hne
    intro heq
    have hmem : (s, t) ∈ Finset.univ.filter (fun p : Fin m × Fin m => BisimN L.toLTS n p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact hn1 hmem.2

/-- If `BisimN L.toLTS n` equals `BisimN L.toLTS (n + 1)`, then `BisimN L.toLTS n` is already a
strong bisimulation and coincides with `Bisim L.toLTS`. -/
private theorem bisimN_eq_bisim_of_stable {S Act : Type*} {L : LTS S Act} {n : ℕ}
    (hstab : ∀ s t, BisimN L n s t → BisimN L (n + 1) s t) :
    ∀ s t, BisimN L n s t ↔ Bisim L s t := by
  have his : IsBisim L (BisimN L n) := fun s t h => hstab s t h
  intro s t
  exact ⟨bisim_coind his, fun h => bisim_imp_bisimN h n⟩

/-- Either `BisimN L.toLTS` stabilizes at some step `j < n`, or `bisimNCard L n + n ≤ m * m`. -/
private theorem bisimN_stabilizes_or_card_drop {m k : ℕ} (L : FinLTS m k) :
    ∀ n : ℕ, (∃ j < n, ∀ s t, BisimN L.toLTS j s t → BisimN L.toLTS (j + 1) s t) ∨
      bisimNCard L n + n ≤ m * m
  | 0 => Or.inr (by simpa using bisimNCard_le L 0)
  | n + 1 => by
      rcases bisimN_stabilizes_or_card_drop L n with ⟨j, hj, hstab⟩ | hdrop
      · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hstab⟩
      · by_cases hstep : ∀ s t, BisimN L.toLTS n s t → BisimN L.toLTS (n + 1) s t
        · exact Or.inl ⟨n, Nat.lt_succ_self n, hstep⟩
        · push Not at hstep
          have hlt := bisimNCard_lt_of_strict L n hstep
          exact Or.inr (by omega)

/-- On an `m`-state `FinLTS`, `BisimN L.toLTS (m * m)` already equals strong bisimilarity. -/
theorem finLTS_bisimN_sq_iff_bisim {m k : ℕ} (L : FinLTS m k) (s t : Fin m) :
    BisimN L.toLTS (m * m) s t ↔ Bisim L.toLTS s t := by
  constructor
  · intro hn
    rcases bisimN_stabilizes_or_card_drop L (m * m) with ⟨j, hj, hstab⟩ | hdrop
    · exact (bisimN_eq_bisim_of_stable hstab s t).mp (bisimN_anti (Nat.le_of_lt hj) hn)
    · have hge := le_bisimNCard L (m * m)
      have hm0 : m = 0 := by omega
      subst hm0
      exact Fin.elim0 s
  · intro hb
    exact bisim_imp_bisimN hb (m * m)

/-- **Computable Finite-State Partition-Refinement Decider (`decideBisim`):**
Runs memoized early-exiting partition refinement on `L : FinLTS m k` for at most `m * m` steps. -/
def decideBisim {m k : ℕ} (L : FinLTS m k) (s t : Fin m) : Bool :=
  tableLookup (refineLoop L (m * m) (initTable m)) s t

/-- **Soundness and Completeness of `decideBisim`:**
For every finite-state LTS `L : FinLTS m k` and states `s, t : Fin m`,
`decideBisim L s t = true` if and only if `Bisim L.toLTS s t`. -/
theorem decideBisim_eq_true_iff_bisim {m k : ℕ} (L : FinLTS m k) (s t : Fin m) :
    decideBisim L s t = true ↔ Bisim L.toLTS s t := by
  unfold decideBisim
  rw [refineLoop_eq_iterTable]
  have h0 : ∀ x y, tableLookup (initTable m) x y = true ↔ BisimN L.toLTS 0 x y := by
    intro x y
    simp [tableLookup_initTable, BisimN]
  have hiter := tableLookup_iterTable_iff L (m * m) 0 (initTable m) h0 s t
  simp only [Nat.zero_add] at hiter
  exact hiter.trans (finLTS_bisimN_sq_iff_bisim L s t)

end PNP.HM85LTSAndBisimulationCore
