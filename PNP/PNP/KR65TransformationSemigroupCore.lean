/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

/-!
# Transformation Semigroups, Cascade Products, and Group Divisors (Krohn–Rhodes 1965 Core)

Algebraic foundations for the Krohn–Rhodes Prime Decomposition Theorem (Kenneth Krohn and John
Rhodes, *"Algebraic theory of machines. I. Prime decomposition theorem for finite semigroups and
machines"*, *Trans. Amer. Math. Soc.* 116:450–464, 1965,
`doi:10.1090/s0002-9947-1965-0188316-1`):

1. **Finite Transformation Monoids & State Machines (`TransMap`, `TransMonoid`, `KRMach`):**
   Right-acting state transformations `TransMap Q` in automaton diagram order
   `(f * g).toFun q = g.toFun (f.toFun q)`, faithful transformation monoids `TransMonoid Q`,
   right-regular representations `TransMonoid.rightRegular M`, reset closures `withResets T`,
   and finite deterministic state machines `KRMach Q Σ` with generated transition monoids
   `KRMach.transMonoid M`.
2. **Covering / Division (`Divides T₁ T₂`) & Abstract Monoid Division (`MonoidDivides M N`):**
   Partial-surjection covering of transformation monoids (equivalent to being a homomorphic image
   of a sub-transformation-monoid), proved reflexive and transitive (`Divides.refl`,
   `Divides.trans`), generator-compatible (`divides_of_generators`), and linked to abstract monoid
   division (`Divides.toMonoidDivides`, `monoidDivides_iff_divides_rightRegular`).
3. **Cascade / Wreath Product (`Cascade T₁ T₂`):**
   Loop-free serial composition `(q₁, q₂) ↦ (f q₁, g q₁ q₂)` on `Q₁ × Q₂`, proved monotonic with
   respect to division (`cascade_mono_divides`), associative up to mutual division
   (`cascade_assoc_left`, `cascade_assoc_right`), and compatible with reset closures
   (`withResets_cascade`).
4. **Flip-Flop Reset Monoids (`U_2`, `U_1`) & Iterated `U_2` Cascades:**
   Concrete two-state reset monoids `U2 = {id, const false, const true}` and
   `U1 = {id, const false}`, proving `U1 ≺ U2`, `withResets U2 = U2`, and that every finite
   reset monoid `resetTM Q` (and identity monoid `idTM Q`) divides an iterated `U2` cascade.
5. **Local Subgroups, Group Divisors, Aperiodicity, Solvability & Benchmarks:**
   Equivalence between abstract monoid division by a finite group `G` and surjection from a local
   subgroup (`exists_localSubgroup_surj_of_monoidDivides`), characterization of aperiodicity
   (`isAperiodic_iff_no_simple_group_divides`, `isAperiodic_iff_exists_pow_eq_succ`), solvable
   group-divisor predicates, and concrete benchmarks (`cyclicTM p`, `S3TM`, `A5TM`).
-/

namespace PNP.KR65TransformationSemigroupCore

/-! ## Section 1: Transformations and Finite Transformation Monoids -/

/-- A self-map on a state set `Q`, composed in left-to-right automaton diagram order
`(f * g).toFun q = g.toFun (f.toFun q)`. -/
@[ext]
structure TransMap (Q : Type) where
  -- The underlying state transition function `Q → Q`.
  toFun : Q → Q

instance (Q : Type) [DecidableEq Q] [Fintype Q] : DecidableEq (TransMap Q) :=
  fun f g => decidable_of_iff (f.toFun = g.toFun) ⟨fun h => TransMap.ext h, fun h => congrArg TransMap.toFun h⟩

instance (Q : Type) [Fintype Q] [DecidableEq Q] : Fintype (TransMap Q) :=
  Fintype.ofEquiv (Q → Q)
    { toFun := TransMap.mk
      invFun := TransMap.toFun
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (Q : Type) : Monoid (TransMap Q) where
  one := ⟨id⟩
  mul f g := ⟨fun q => g.toFun (f.toFun q)⟩
  one_mul f := by ext q; rfl
  mul_one f := by ext q; rfl
  mul_assoc f g h := by ext q; rfl

/-- Applying the identity transformation leaves every state fixed. -/
@[simp] theorem TransMap.one_toFun {Q : Type} (q : Q) :
    (1 : TransMap Q).toFun q = q := rfl

/-- Multiplying two transformations applies the left factor first and the right factor second. -/
@[simp] theorem TransMap.mul_toFun {Q : Type} (f g : TransMap Q) (q : Q) :
    (f * g).toFun q = g.toFun (f.toFun q) := rfl

/-- The constant reset transformation sending every state to `c`. -/
def TransMap.const {Q : Type} (c : Q) : TransMap Q := ⟨fun _ => c⟩

/-- Evaluating `TransMap.const c` at any state yields `c`. -/
@[simp] theorem TransMap.const_toFun {Q : Type} (c q : Q) :
    (TransMap.const c).toFun q = c := rfl

/-- Composing any transformation before a constant reset yields that same constant reset. -/
@[simp] theorem TransMap.mul_const {Q : Type} (f : TransMap Q) (c : Q) :
    f * TransMap.const c = TransMap.const c := by
  ext q; rfl

/-- Composing a constant reset before `f` yields the constant reset to `f.toFun c`. -/
@[simp] theorem TransMap.const_mul {Q : Type} (c : Q) (f : TransMap Q) :
    TransMap.const c * f = TransMap.const (f.toFun c) := by
  ext q; rfl

/-- A faithful transformation monoid on state space `Q`: a submonoid of `TransMap Q`. -/
structure TransMonoid (Q : Type) where
  -- The submonoid of admissible state transformations on `Q`.
  carrier : Submonoid (TransMap Q)

/-- The underlying element type of a transformation monoid `T`. -/
abbrev TransMonoid.Elem {Q : Type} (T : TransMonoid Q) : Type := T.carrier

/-- Right action of a transformation-monoid element on a state. -/
def TransMonoid.act {Q : Type} (T : TransMonoid Q) (q : Q) (m : T.Elem) : Q :=
  m.1.toFun q

/-- The identity element acts trivially on every state. -/
@[simp] theorem TransMonoid.act_one {Q : Type} (T : TransMonoid Q) (q : Q) :
    T.act q 1 = q := rfl

/-- Action of a product applies the left factor first and the right factor second. -/
@[simp] theorem TransMonoid.act_mul {Q : Type} (T : TransMonoid Q) (q : Q) (m₁ m₂ : T.Elem) :
    T.act q (m₁ * m₂) = T.act (T.act q m₁) m₂ := rfl

/-- Two elements of a transformation monoid are equal iff they act identically on all states. -/
theorem TransMonoid.ext_act {Q : Type} (T : TransMonoid Q) {m₁ m₂ : T.Elem}
    (h : ∀ q : Q, T.act q m₁ = T.act q m₂) : m₁ = m₂ :=
  Subtype.ext (TransMap.ext (funext h))

/-- The transformation monoid generated by a set of transformations on `Q`. -/
def TransMonoid.ofGenerators {Q : Type} (S : Set (TransMap Q)) : TransMonoid Q :=
  ⟨Submonoid.closure S⟩

/-- The trivial (identity-only) transformation monoid on `Q`. -/
def TransMonoid.idTM (Q : Type) : TransMonoid Q := ⟨⊥⟩

/-- The reset transformation monoid `{id} ∪ {const c | c : Q}` on `Q`. -/
def TransMonoid.resetTM (Q : Type) : TransMonoid Q where
  carrier :=
    { carrier := { m | m = 1 ∨ ∃ c : Q, m = TransMap.const c }
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro f g (rfl | ⟨c, rfl⟩) (rfl | ⟨d, rfl⟩)
        · exact Or.inl (one_mul 1)
        · exact Or.inr ⟨d, one_mul _⟩
        · exact Or.inr ⟨c, mul_one _⟩
        · exact Or.inr ⟨d, TransMap.mul_const _ _⟩ }

/-- Adjoining all constant reset maps to a transformation monoid `T` preserves submonoid closure. -/
def TransMonoid.withResets {Q : Type} (T : TransMonoid Q) : TransMonoid Q where
  carrier :=
    { carrier := { m | m ∈ T.carrier ∨ ∃ c : Q, m = TransMap.const c }
      one_mem' := Or.inl T.carrier.one_mem
      mul_mem' := by
        rintro f g (hf | ⟨c, rfl⟩) (hg | ⟨d, rfl⟩)
        · exact Or.inl (T.carrier.mul_mem hf hg)
        · exact Or.inr ⟨d, TransMap.mul_const f d⟩
        · exact Or.inr ⟨g.toFun c, TransMap.const_mul c g⟩
        · exact Or.inr ⟨d, TransMap.mul_const _ d⟩ }

/-- Right-multiplication map `q ↦ q * m` on a monoid `M`. -/
def TransMap.rightMul {M : Type} [Monoid M] (m : M) : TransMap M :=
  ⟨fun q => q * m⟩

/-- Right-multiplication by `1` is the identity transformation. -/
@[simp] theorem TransMap.rightMul_one {M : Type} [Monoid M] :
    TransMap.rightMul (1 : M) = 1 := by
  ext q; exact mul_one q

/-- Right-multiplication is a monoid homomorphism into `TransMap M`. -/
@[simp] theorem TransMap.rightMul_mul {M : Type} [Monoid M] (m₁ m₂ : M) :
    TransMap.rightMul (m₁ * m₂) = TransMap.rightMul m₁ * TransMap.rightMul m₂ := by
  ext q; exact (mul_assoc q m₁ m₂).symm

/-- The right-regular transformation monoid of an abstract monoid `M` acting on itself. -/
def TransMonoid.rightRegular (M : Type) [Monoid M] : TransMonoid M where
  carrier :=
    { carrier := Set.range (TransMap.rightMul (M := M))
      one_mem' := ⟨1, TransMap.rightMul_one⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, TransMap.rightMul_mul a b⟩ }

/-- Canonical monoid isomorphism between an abstract monoid `M` and `(rightRegular M).Elem`. -/
def TransMonoid.rightRegularEquiv (M : Type) [Monoid M] :
    M ≃* (TransMonoid.rightRegular M).Elem where
  toFun m := ⟨TransMap.rightMul m, ⟨m, rfl⟩⟩
  invFun f := f.1.toFun 1
  left_inv m := one_mul m
  right_inv f := by
    rcases f with ⟨_, ⟨m, rfl⟩⟩
    apply Subtype.ext
    ext q
    change q * (1 * m) = q * m
    rw [one_mul]
  map_mul' a b := by
    apply Subtype.ext
    exact TransMap.rightMul_mul a b

/-! ## Section 2: Finite State Machines (`KRMach`) and Transition Monoids -/

/-- A deterministic finite-state transition system (automaton / semiautomaton) on state set `Q`
and input alphabet `Alph`. -/
structure KRMach (Q Alph : Type) where
  -- Single-symbol state transition function.
  step : Q → Alph → Q

/-- Multi-step transition function running an input word `w : List Alph` from state `q`. -/
def KRMach.run {Q Alph : Type} (M : KRMach Q Alph) : Q → List Alph → Q
  | q, [] => q
  | q, a :: w => M.run (M.step q a) w

/-- Running the empty input word leaves the state unchanged. -/
@[simp] theorem KRMach.run_nil {Q Alph : Type} (M : KRMach Q Alph) (q : Q) :
    M.run q [] = q := rfl

/-- Running a single input symbol followed by `w` steps once and then runs `w`. -/
@[simp] theorem KRMach.run_cons {Q Alph : Type} (M : KRMach Q Alph) (q : Q) (a : Alph)
    (w : List Alph) :
    M.run q (a :: w) = M.run (M.step q a) w := rfl

/-- Running a concatenated word `w₁ ++ w₂` runs `w₁` and then `w₂`. -/
theorem KRMach.run_append {Q Alph : Type} (M : KRMach Q Alph) (q : Q) (w₁ w₂ : List Alph) :
    M.run q (w₁ ++ w₂) = M.run (M.run q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons a ws ih => exact ih (M.step q a)

/-- The single-letter state transformation induced by input symbol `a`. -/
def KRMach.stepMap {Q Alph : Type} (M : KRMach Q Alph) (a : Alph) : TransMap Q :=
  ⟨fun q => M.step q a⟩

/-- The transition transformation monoid generated by all single-letter transitions of `M`. -/
def KRMach.transMonoid {Q Alph : Type} (M : KRMach Q Alph) : TransMonoid Q :=
  TransMonoid.ofGenerators (Set.range M.stepMap)

/-- Every word transformation `q ↦ M.run q w` belongs to `M.transMonoid`. -/
theorem KRMach.runMap_mem_transMonoid {Q Alph : Type} (M : KRMach Q Alph) (w : List Alph) :
    (⟨fun q => M.run q w⟩ : TransMap Q) ∈ M.transMonoid.carrier := by
  induction w with
  | nil => exact M.transMonoid.carrier.one_mem
  | cons a ws ih =>
      have hstep : M.stepMap a ∈ M.transMonoid.carrier :=
        Submonoid.subset_closure ⟨a, rfl⟩
      have hmul : M.stepMap a * ⟨fun q => M.run q ws⟩ ∈ M.transMonoid.carrier :=
        M.transMonoid.carrier.mul_mem hstep ih
      have heq : (⟨fun q => M.run q (a :: ws)⟩ : TransMap Q) =
          M.stepMap a * ⟨fun q => M.run q ws⟩ := by
        ext q; rfl
      exact heq ▸ hmul

/-! ## Section 3: Covering / Division (`Divides`) and Monoid Division -/

/-- A covering witness (`T₁ ≺ T₂`) exhibiting `T₁` as a homomorphic image of a
sub-transformation-monoid of `T₂` via a surjective partial state decoding `proj : dom → Q₁`. -/
structure Covering {Q₁ Q₂ : Type} (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂) where
  -- The invariant subset of states in `Q₂` used to represent states of `Q₁`.
  dom : Set Q₂
  -- The surjective decoding map from `dom` onto `Q₁`.
  proj : dom → Q₁
  -- Every state of `Q₁` has at least one lifted representative in `dom`.
  surj : Function.Surjective proj
  -- Every transformation in `T₁` is simulated by some transformation in `T₂` preserving `dom`.
  cover : ∀ m₁ ∈ T₁.carrier, ∃ m₂ ∈ T₂.carrier,
    ∃ hinv : ∀ q ∈ dom, m₂.toFun q ∈ dom,
      ∀ q (hq : q ∈ dom), proj ⟨m₂.toFun q, hinv q hq⟩ = m₁.toFun (proj ⟨q, hq⟩)

/-- Transformation-monoid division (`T₁ ≺ T₂`): `T₁` is covered by `T₂`. -/
def Divides {Q₁ Q₂ : Type} (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂) : Prop :=
  Nonempty (Covering T₁ T₂)

/-- Machine covering (`M₁ ≺ M₂`): the transition monoid of `M₁` divides that of `M₂`. -/
def CoversMachine {Q₁ Q₂ Alph₁ Alph₂ : Type} (M₁ : KRMach Q₁ Alph₁) (M₂ : KRMach Q₂ Alph₂) : Prop :=
  Divides M₁.transMonoid M₂.transMonoid

/-- Division of transformation monoids is reflexive. -/
theorem Divides.refl {Q : Type} (T : TransMonoid Q) : Divides T T :=
  ⟨{ dom := Set.univ
     proj := Subtype.val
     surj := fun q => ⟨⟨q, trivial⟩, rfl⟩
     cover := fun m₁ hm₁ => ⟨m₁, hm₁, fun _ _ => trivial, fun _ _ => rfl⟩ }⟩

/-- Division of transformation monoids is transitive. -/
theorem Divides.trans {Q₁ Q₂ Q₃ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    {T₃ : TransMonoid Q₃} (h₁₂ : Divides T₁ T₂) (h₂₃ : Divides T₂ T₃) : Divides T₁ T₃ := by
  rcases h₁₂ with ⟨c₁₂⟩
  rcases h₂₃ with ⟨c₂₃⟩
  let dom : Set Q₃ := { q₃ | ∃ h : q₃ ∈ c₂₃.dom, c₂₃.proj ⟨q₃, h⟩ ∈ c₁₂.dom }
  let proj : dom → Q₁ := fun ⟨q₃, h⟩ => c₁₂.proj ⟨c₂₃.proj ⟨q₃, h.1⟩, h.2⟩
  refine ⟨{ dom := dom, proj := proj, surj := ?_, cover := ?_ }⟩
  · intro q₁
    obtain ⟨⟨q₂, hq₂⟩, hq₂_eq⟩ := c₁₂.surj q₁
    obtain ⟨⟨q₃, hq₃⟩, hq₃_eq⟩ := c₂₃.surj q₂
    refine ⟨⟨q₃, ⟨hq₃, by simpa [hq₃_eq] using hq₂⟩⟩, ?_⟩
    dsimp only [proj]
    have : (⟨c₂₃.proj ⟨q₃, hq₃⟩, by simpa [hq₃_eq] using hq₂⟩ : c₁₂.dom) = ⟨q₂, hq₂⟩ :=
      Subtype.ext hq₃_eq
    rw [this, hq₂_eq]
  · intro m₁ hm₁
    obtain ⟨m₂, hm₂, hinv₂, hcomm₂⟩ := c₁₂.cover m₁ hm₁
    obtain ⟨m₃, hm₃, hinv₃, hcomm₃⟩ := c₂₃.cover m₂ hm₂
    refine ⟨m₃, hm₃, ?_, ?_⟩
    · intro q₃ ⟨hq₃, hq₂⟩
      refine ⟨hinv₃ q₃ hq₃, ?_⟩
      rw [hcomm₃ q₃ hq₃]
      exact hinv₂ _ hq₂
    · intro q₃ ⟨hq₃, hq₂⟩
      dsimp only [proj]
      have hsub : (⟨c₂₃.proj ⟨m₃.toFun q₃, hinv₃ q₃ hq₃⟩, by
          rw [hcomm₃ q₃ hq₃]; exact hinv₂ _ hq₂⟩ : c₁₂.dom) =
          ⟨m₂.toFun (c₂₃.proj ⟨q₃, hq₃⟩), hinv₂ _ hq₂⟩ :=
        Subtype.ext (hcomm₃ q₃ hq₃)
      rw [hsub, hcomm₂]

/-- Any sub-transformation-monoid on the same state set divides the ambient monoid. -/
theorem Divides.of_le {Q : Type} {T₁ T₂ : TransMonoid Q} (hle : T₁.carrier ≤ T₂.carrier) :
    Divides T₁ T₂ :=
  ⟨{ dom := Set.univ
     proj := Subtype.val
     surj := fun q => ⟨⟨q, trivial⟩, rfl⟩
     cover := fun m₁ hm₁ => ⟨m₁, hle hm₁, fun _ _ => trivial, fun _ _ => rfl⟩ }⟩

/-- To prove `TransMonoid.ofGenerators S ≺ T₂`, it suffices to cover every generator in `S`. -/
theorem divides_of_generators {Q₁ Q₂ : Type} {S : Set (TransMap Q₁)} {T₂ : TransMonoid Q₂}
    (dom : Set Q₂) (proj : dom → Q₁) (hsurj : Function.Surjective proj)
    (hgen : ∀ s ∈ S, ∃ m₂ ∈ T₂.carrier,
      ∃ hinv : ∀ q ∈ dom, m₂.toFun q ∈ dom,
        ∀ q (hq : q ∈ dom), proj ⟨m₂.toFun q, hinv q hq⟩ = s.toFun (proj ⟨q, hq⟩)) :
    Divides (TransMonoid.ofGenerators S) T₂ := by
  let covered : Submonoid (TransMap Q₁) :=
    { carrier := { m₁ | ∃ m₂ ∈ T₂.carrier, ∃ hinv : ∀ q ∈ dom, m₂.toFun q ∈ dom,
        ∀ q (hq : q ∈ dom), proj ⟨m₂.toFun q, hinv q hq⟩ = m₁.toFun (proj ⟨q, hq⟩) }
      one_mem' := ⟨1, T₂.carrier.one_mem, fun _ hq => hq, fun _ _ => rfl⟩
      mul_mem' := by
        rintro f g ⟨f₂, hf₂, hinvf, hcf⟩ ⟨g₂, hg₂, hinvg, hcg⟩
        refine ⟨f₂ * g₂, T₂.carrier.mul_mem hf₂ hg₂,
          fun q hq => hinvg _ (hinvf q hq), fun q hq => ?_⟩
        change proj ⟨g₂.toFun (f₂.toFun q), hinvg _ (hinvf q hq)⟩ =
          g.toFun (f.toFun (proj ⟨q, hq⟩))
        rw [hcg (f₂.toFun q) (hinvf q hq), hcf q hq] }
  have hle : (TransMonoid.ofGenerators S).carrier ≤ covered :=
    Submonoid.closure_le.mpr (fun s hs => hgen s hs)
  exact ⟨{ dom := dom, proj := proj, surj := hsurj, cover := fun m₁ hm₁ => hle hm₁ }⟩

/-- Relabeling states along a bijection preserves transformation-monoid division. -/
theorem Divides.of_equiv {Q₁ Q₂ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    (e : Q₂ ≃ Q₁)
    (hcov : ∀ m₁ ∈ T₁.carrier, ∃ m₂ ∈ T₂.carrier, ∀ q : Q₂, e (m₂.toFun q) = m₁.toFun (e q)) :
    Divides T₁ T₂ :=
  ⟨{ dom := Set.univ
     proj := fun q => e q.1
     surj := fun q₁ => ⟨⟨e.symm q₁, trivial⟩, e.apply_symm_apply q₁⟩
     cover := fun m₁ hm₁ =>
       let ⟨m₂, hm₂, heq⟩ := hcov m₁ hm₁
       ⟨m₂, hm₂, fun _ _ => trivial, fun q _ => heq q⟩ }⟩

/-- Every transformation monoid on a subsingleton state space divides any nonempty-state
transformation monoid. -/
theorem divides_of_subsingleton {Q₁ Q₂ : Type} [Subsingleton Q₁] [Nonempty Q₂]
    (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂) : Divides T₁ T₂ := by
  by_cases hne : Nonempty Q₁
  · obtain ⟨q₁⟩ := hne
    exact ⟨{ dom := Set.univ
             proj := fun _ => q₁
             surj := fun x => ⟨⟨Classical.arbitrary Q₂, trivial⟩, Subsingleton.elim q₁ x⟩
             cover := fun _ _ => ⟨1, T₂.carrier.one_mem, fun _ _ => trivial,
               fun _ _ => Subsingleton.elim _ _⟩ }⟩
  · exact ⟨{ dom := ∅
             proj := fun q => False.elim q.2
             surj := fun q₁ => False.elim (hne ⟨q₁⟩)
             cover := fun _ _ => ⟨1, T₂.carrier.one_mem, fun _ hq => hq,
               fun _ hq => False.elim hq⟩ }⟩

/-- Abstract monoid division (`M ≺ N`): `M` is a homomorphic image of a submonoid of `N`. -/
def MonoidDivides (M N : Type) [Monoid M] [Monoid N] : Prop :=
  ∃ (S : Submonoid N) (φ : S →* M), Function.Surjective φ

/-- Abstract monoid division is reflexive. -/
theorem MonoidDivides.refl (M : Type) [Monoid M] : MonoidDivides M M :=
  ⟨⊤, Submonoid.topEquiv.toMonoidHom, Submonoid.topEquiv.surjective⟩

/-- Abstract monoid division is transitive. -/
theorem MonoidDivides.trans {M N K : Type} [Monoid M] [Monoid N] [Monoid K]
    (h₁ : MonoidDivides M N) (h₂ : MonoidDivides N K) : MonoidDivides M K := by
  rcases h₁ with ⟨S₁, φ₁, hφ₁⟩
  rcases h₂ with ⟨S₂, φ₂, hφ₂⟩
  let T : Submonoid K :=
    { carrier := { k | ∃ hk : k ∈ S₂, φ₂ ⟨k, hk⟩ ∈ S₁ }
      one_mem' := ⟨S₂.one_mem, by
        have h1 : (⟨(1 : K), S₂.one_mem⟩ : S₂) = 1 := rfl
        rw [h1, map_one]; exact S₁.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, hφa⟩ ⟨hb, hφb⟩
        refine ⟨S₂.mul_mem ha hb, ?_⟩
        have hmul : (⟨a * b, S₂.mul_mem ha hb⟩ : S₂) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [hmul, map_mul]
        exact S₁.mul_mem hφa hφb }
  let lift : T →* S₁ :=
    { toFun := fun x => ⟨φ₂ ⟨x.1, x.2.1⟩, x.2.2⟩
      map_one' := by
        apply Subtype.ext
        exact map_one φ₂
      map_mul' := fun x y => by
        apply Subtype.ext
        exact map_mul φ₂ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ }
  refine ⟨T, φ₁.comp lift, fun m => ?_⟩
  obtain ⟨⟨n, hn⟩, rfl⟩ := hφ₁ m
  obtain ⟨⟨k, hk⟩, hkn⟩ := hφ₂ n
  refine ⟨⟨k, ⟨hk, by rwa [hkn]⟩⟩, ?_⟩
  change φ₁ ⟨φ₂ ⟨k, hk⟩, _⟩ = φ₁ ⟨n, hn⟩
  congr 1
  exact Subtype.ext hkn

/-- A monoid isomorphism implies abstract monoid division. -/
theorem MonoidDivides.ofMulEquiv {M N : Type} [Monoid M] [Monoid N] (e : M ≃* N) :
    MonoidDivides M N :=
  ⟨⊤, e.symm.toMonoidHom.comp Submonoid.topEquiv.toMonoidHom,
    e.symm.surjective.comp Submonoid.topEquiv.surjective⟩

/-- Every submonoid divides its ambient monoid. -/
theorem MonoidDivides.ofSubmonoid {N : Type} [Monoid N] (S : Submonoid N) :
    MonoidDivides S N :=
  ⟨S, MonoidHom.id S, Function.surjective_id⟩

/-- Every homomorphic image of `N` divides `N`. -/
theorem MonoidDivides.ofSurjective {M N : Type} [Monoid M] [Monoid N]
    (φ : N →* M) (hφ : Function.Surjective φ) : MonoidDivides M N :=
  ⟨⊤, φ.comp Submonoid.topEquiv.toMonoidHom, hφ.comp Submonoid.topEquiv.surjective⟩

/-- Every transformation-monoid division `T₁ ≺ T₂` induces an abstract monoid division
`T₁.Elem ≺ T₂.Elem`. -/
theorem Divides.toMonoidDivides {Q₁ Q₂ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    (h : Divides T₁ T₂) : MonoidDivides T₁.Elem T₂.Elem := by
  classical
  rcases h with ⟨c⟩
  let S : Submonoid T₂.Elem :=
    { carrier := { m₂ | ∃ hinv : (∀ q ∈ c.dom, m₂.1.toFun q ∈ c.dom),
        ∃ m₁ : T₁.Elem, ∀ q (hq : q ∈ c.dom),
          c.proj ⟨m₂.1.toFun q, hinv q hq⟩ = m₁.1.toFun (c.proj ⟨q, hq⟩) }
      one_mem' := ⟨fun _ hq => hq, 1, fun _ _ => rfl⟩
      mul_mem' := by
        rintro a b ⟨hinv_a, ma, hca⟩ ⟨hinv_b, mb, hcb⟩
        refine ⟨fun q hq => hinv_b _ (hinv_a q hq), ma * mb, fun q hq => ?_⟩
        change c.proj ⟨b.1.toFun (a.1.toFun q), hinv_b _ (hinv_a q hq)⟩ =
          mb.1.toFun (ma.1.toFun (c.proj ⟨q, hq⟩))
        rw [hcb (a.1.toFun q) (hinv_a q hq), hca q hq] }
  have huniq : ∀ (x : S) (m₁ m₁' : T₁.Elem),
      (∀ q (hq : q ∈ c.dom),
        c.proj ⟨x.1.1.toFun q, x.2.choose q hq⟩ = m₁.1.toFun (c.proj ⟨q, hq⟩)) →
      (∀ q (hq : q ∈ c.dom),
        c.proj ⟨x.1.1.toFun q, x.2.choose q hq⟩ = m₁'.1.toFun (c.proj ⟨q, hq⟩)) →
      m₁ = m₁' := by
    intro x m₁ m₁' h1 h2
    apply T₁.ext_act
    intro q₁
    obtain ⟨⟨q₂, hq₂⟩, rfl⟩ := c.surj q₁
    exact (h1 q₂ hq₂).symm.trans (h2 q₂ hq₂)
  let φFun : S → T₁.Elem := fun x => Classical.choose x.2.choose_spec
  have hφSpec : ∀ (x : S) (q : Q₂) (hq : q ∈ c.dom),
      c.proj ⟨x.1.1.toFun q, x.2.choose q hq⟩ = (φFun x).1.toFun (c.proj ⟨q, hq⟩) :=
    fun x => Classical.choose_spec x.2.choose_spec
  let φ : S →* T₁.Elem :=
    { toFun := φFun
      map_one' := huniq 1 (φFun 1) 1 (hφSpec 1) (fun _ _ => rfl)
      map_mul' := fun x y => by
        apply huniq (x * y) (φFun (x * y)) (φFun x * φFun y) (hφSpec (x * y))
        intro q hq
        change c.proj ⟨y.1.1.toFun (x.1.1.toFun q), _⟩ =
          (φFun y).1.toFun ((φFun x).1.toFun (c.proj ⟨q, hq⟩))
        rw [hφSpec y (x.1.1.toFun q) (x.2.choose q hq), hφSpec x q hq] }
  refine ⟨S, φ, fun m₁ => ?_⟩
  obtain ⟨m₂, hm₂, hinv, hcomm⟩ := c.cover m₁.1 m₁.2
  let x : S := ⟨⟨m₂, hm₂⟩, ⟨hinv, m₁, hcomm⟩⟩
  exact ⟨x, huniq x (φFun x) m₁ (hφSpec x) hcomm⟩

/-- Abstract monoid division `M ≺ N` is equivalent to transformation-monoid division of their
right-regular representations `rightRegular M ≺ rightRegular N`. -/
theorem monoidDivides_iff_divides_rightRegular (M N : Type) [Monoid M] [Monoid N] :
    MonoidDivides M N ↔ Divides (TransMonoid.rightRegular M) (TransMonoid.rightRegular N) := by
  constructor
  · rintro ⟨S, φ, hφ⟩
    refine ⟨{ dom := (S : Set N)
              proj := φ
              surj := hφ
              cover := ?_ }⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨s, rfl⟩ := hφ m
    refine ⟨TransMap.rightMul s.1, ⟨s.1, rfl⟩, fun q hq => S.mul_mem hq s.2, fun q hq => ?_⟩
    exact map_mul φ ⟨q, hq⟩ s
  · intro h
    exact (MonoidDivides.ofMulEquiv (TransMonoid.rightRegularEquiv M)).trans
      (h.toMonoidDivides.trans
        (MonoidDivides.ofMulEquiv (TransMonoid.rightRegularEquiv N).symm))

/-! ## Section 4: Cascade / Wreath Product (`Cascade T₁ T₂`) -/

/-- A single cascade transformation `(q₁, q₂) ↦ (f q₁, (g q₁) q₂)` on `Q₁ × Q₂`. -/
def cascadeMap {Q₁ Q₂ : Type} (f : TransMap Q₁) (g : Q₁ → TransMap Q₂) : TransMap (Q₁ × Q₂) :=
  ⟨fun p => (f.toFun p.1, (g p.1).toFun p.2)⟩

/-- Evaluating `cascadeMap f g` on `(q₁, q₂)`. -/
@[simp] theorem cascadeMap_toFun {Q₁ Q₂ : Type} (f : TransMap Q₁) (g : Q₁ → TransMap Q₂)
    (q₁ : Q₁) (q₂ : Q₂) :
    (cascadeMap f g).toFun (q₁, q₂) = (f.toFun q₁, (g q₁).toFun q₂) := rfl

/-- Composition law for cascade transformations: the front coordinates compose directly and the
back coordinates compose along the front transition. -/
theorem cascadeMap_mul {Q₁ Q₂ : Type} (f₁ f₂ : TransMap Q₁) (g₁ g₂ : Q₁ → TransMap Q₂) :
    cascadeMap f₁ g₁ * cascadeMap f₂ g₂ =
      cascadeMap (f₁ * f₂) (fun q₁ => g₁ q₁ * g₂ (f₁.toFun q₁)) := by
  ext ⟨q₁, q₂⟩ <;> rfl

/-- The cascade (wreath) product `T₁ ∘ T₂` of two transformation monoids on `Q₁ × Q₂`, where
`T₁` updates the first coordinate independently and `T₂` updates the second coordinate depending
on the first state. -/
def Cascade {Q₁ Q₂ : Type} (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂) :
    TransMonoid (Q₁ × Q₂) where
  carrier :=
    { carrier := { m | ∃ f ∈ T₁.carrier, ∃ g : Q₁ → T₂.Elem,
        m = cascadeMap f (fun q₁ => (g q₁).1) }
      one_mem' := ⟨1, T₁.carrier.one_mem, fun _ => 1, by ext ⟨q₁, q₂⟩ <;> rfl⟩
      mul_mem' := by
        rintro _ _ ⟨f₁, hf₁, g₁, rfl⟩ ⟨f₂, hf₂, g₂, rfl⟩
        exact ⟨f₁ * f₂, T₁.carrier.mul_mem hf₁ hf₂,
          fun q₁ => g₁ q₁ * g₂ (f₁.toFun q₁), cascadeMap_mul _ _ _ _⟩ }

/-- Any `f ∈ T₁` and `g : Q₁ → T₂.Elem` form a valid element of `Cascade T₁ T₂`. -/
theorem cascadeMap_mem_cascade {Q₁ Q₂ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    {f : TransMap Q₁} (hf : f ∈ T₁.carrier) (g : Q₁ → T₂.Elem) :
    cascadeMap f (fun q₁ => (g q₁).1) ∈ (Cascade T₁ T₂).carrier :=
  ⟨f, hf, g, rfl⟩

/-- Monotonicity of cascade product under division (`T₁ ≺ S₁` and `T₂ ≺ S₂` implies
`Cascade T₁ T₂ ≺ Cascade S₁ S₂`). -/
theorem cascade_mono_divides {Q₁ Q₂ R₁ R₂ : Type}
    {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    {S₁ : TransMonoid R₁} {S₂ : TransMonoid R₂}
    (h₁ : Divides T₁ S₁) (h₂ : Divides T₂ S₂) :
    Divides (Cascade T₁ T₂) (Cascade S₁ S₂) := by
  classical
  rcases h₁ with ⟨c₁⟩
  rcases h₂ with ⟨c₂⟩
  let dom : Set (R₁ × R₂) := c₁.dom ×ˢ c₂.dom
  let proj : dom → Q₁ × Q₂ := fun ⟨⟨r₁, r₂⟩, h⟩ => (c₁.proj ⟨r₁, h.1⟩, c₂.proj ⟨r₂, h.2⟩)
  refine ⟨{ dom := dom, proj := proj, surj := ?_, cover := ?_ }⟩
  · rintro ⟨q₁, q₂⟩
    obtain ⟨⟨r₁, hr₁⟩, h₁eq⟩ := c₁.surj q₁
    obtain ⟨⟨r₂, hr₂⟩, h₂eq⟩ := c₂.surj q₂
    exact ⟨⟨(r₁, r₂), ⟨hr₁, hr₂⟩⟩, Prod.ext h₁eq h₂eq⟩
  · rintro _ ⟨f, hf, g, rfl⟩
    obtain ⟨f', hf', hinv₁, hcomm₁⟩ := c₁.cover f hf
    have hgcov : ∀ q₁ : Q₁, ∃ m₂ : S₂.Elem,
        ∃ hinv : ∀ r₂ ∈ c₂.dom, m₂.1.toFun r₂ ∈ c₂.dom,
          ∀ r₂ (hr₂ : r₂ ∈ c₂.dom),
            c₂.proj ⟨m₂.1.toFun r₂, hinv r₂ hr₂⟩ = (g q₁).1.toFun (c₂.proj ⟨r₂, hr₂⟩) := by
      intro q₁
      obtain ⟨m₂, hm₂, hinv, hcomm⟩ := c₂.cover (g q₁).1 (g q₁).2
      exact ⟨⟨m₂, hm₂⟩, hinv, hcomm⟩
    let g' : R₁ → S₂.Elem := fun r₁ =>
      if hr₁ : r₁ ∈ c₁.dom then Classical.choose (hgcov (c₁.proj ⟨r₁, hr₁⟩)) else 1
    refine ⟨cascadeMap f' (fun r₁ => (g' r₁).1), cascadeMap_mem_cascade hf' g', ?_, ?_⟩
    · rintro ⟨r₁, r₂⟩ ⟨hr₁, hr₂⟩
      refine ⟨hinv₁ r₁ hr₁, ?_⟩
      change (g' r₁).1.toFun r₂ ∈ c₂.dom
      simp only [g', hr₁, ↓reduceDIte]
      exact (Classical.choose_spec (hgcov (c₁.proj ⟨r₁, hr₁⟩))).1 r₂ hr₂
    · rintro ⟨r₁, r₂⟩ ⟨hr₁, hr₂⟩
      apply Prod.ext
      · exact hcomm₁ r₁ hr₁
      · change c₂.proj ⟨(g' r₁).1.toFun r₂, _⟩ =
          (g (c₁.proj ⟨r₁, hr₁⟩)).1.toFun (c₂.proj ⟨r₂, hr₂⟩)
        have hspec := (Classical.choose_spec (hgcov (c₁.proj ⟨r₁, hr₁⟩))).2 r₂ hr₂
        have hg'eq : (g' r₁).1.toFun r₂ =
            (Classical.choose (hgcov (c₁.proj ⟨r₁, hr₁⟩))).1.toFun r₂ := by
          simp only [g', hr₁, ↓reduceDIte]
        have hsub : (⟨(g' r₁).1.toFun r₂, by
            simp only [g', hr₁, ↓reduceDIte]
            exact (Classical.choose_spec (hgcov (c₁.proj ⟨r₁, hr₁⟩))).1 r₂ hr₂⟩ : c₂.dom) =
            ⟨(Classical.choose (hgcov (c₁.proj ⟨r₁, hr₁⟩))).1.toFun r₂,
              (Classical.choose_spec (hgcov (c₁.proj ⟨r₁, hr₁⟩))).1 r₂ hr₂⟩ :=
          Subtype.ext hg'eq
        rw [hsub, hspec]

/-- Left-to-right associativity of cascade product up to division. -/
theorem cascade_assoc_left {Q₁ Q₂ Q₃ : Type}
    (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂) (T₃ : TransMonoid Q₃) :
    Divides (Cascade (Cascade T₁ T₂) T₃) (Cascade T₁ (Cascade T₂ T₃)) := by
  refine Divides.of_equiv (Equiv.prodAssoc Q₁ Q₂ Q₃).symm ?_
  rintro _ ⟨_, ⟨f₁, hf₁, g₁, rfl⟩, g₂, rfl⟩
  refine ⟨cascadeMap f₁ (fun q₁ => cascadeMap (g₁ q₁).1 (fun q₂ => (g₂ (q₁, q₂)).1)),
    ⟨f₁, hf₁, fun q₁ => ⟨cascadeMap (g₁ q₁).1 (fun q₂ => (g₂ (q₁, q₂)).1),
      ⟨(g₁ q₁).1, (g₁ q₁).2, fun q₂ => g₂ (q₁, q₂), rfl⟩⟩, rfl⟩, ?_⟩
  rintro ⟨q₁, q₂, q₃⟩
  rfl

/-- Right-to-left associativity of cascade product up to division. -/
theorem cascade_assoc_right {Q₁ Q₂ Q₃ : Type}
    (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂) (T₃ : TransMonoid Q₃) :
    Divides (Cascade T₁ (Cascade T₂ T₃)) (Cascade (Cascade T₁ T₂) T₃) := by
  classical
  refine Divides.of_equiv (Equiv.prodAssoc Q₁ Q₂ Q₃) ?_
  rintro _ ⟨f₁, hf₁, g, rfl⟩
  let g₁ : Q₁ → T₂.Elem := fun q₁ =>
    ⟨Classical.choose (g q₁).2, (Classical.choose_spec (g q₁).2).1⟩
  let g₂ : Q₁ × Q₂ → T₃.Elem := fun p =>
    Classical.choose (Classical.choose_spec (g p.1).2).2 p.2
  have hg_eq : ∀ q₁ : Q₁,
      (g q₁).1 = cascadeMap (g₁ q₁).1 (fun q₂ => (g₂ (q₁, q₂)).1) := fun q₁ =>
    Classical.choose_spec (Classical.choose_spec (g q₁).2).2
  refine ⟨cascadeMap (cascadeMap f₁ (fun q₁ => (g₁ q₁).1)) (fun p => (g₂ p).1),
    ⟨cascadeMap f₁ (fun q₁ => (g₁ q₁).1), ⟨f₁, hf₁, g₁, rfl⟩, g₂, rfl⟩, ?_⟩
  rintro ⟨⟨q₁, q₂⟩, q₃⟩
  change (f₁.toFun q₁, ((g₁ q₁).1.toFun q₂, (g₂ (q₁, q₂)).1.toFun q₃)) =
    (f₁.toFun q₁, (g q₁).1.toFun (q₂, q₃))
  rw [hg_eq q₁]
  rfl

/-- Adding a trivial `Unit` front component to a cascade preserves division. -/
theorem divides_cascade_unit_left {Q : Type} (T : TransMonoid Q) :
    Divides T (Cascade (TransMonoid.idTM Unit) T) := by
  refine Divides.of_equiv (Equiv.punitProd Q) ?_
  intro m hm
  exact ⟨cascadeMap 1 (fun _ => m), ⟨1, Submonoid.one_mem _, fun _ => ⟨m, hm⟩, rfl⟩,
    fun ⟨_, _⟩ => rfl⟩

/-- Dropping a trivial `Unit` front component from a cascade preserves division. -/
theorem cascade_unit_left_divides {Q : Type} (T : TransMonoid Q) :
    Divides (Cascade (TransMonoid.idTM Unit) T) T := by
  refine Divides.of_equiv (Equiv.punitProd Q).symm ?_
  rintro _ ⟨f, hf, g, rfl⟩
  have hf1 : f = 1 := hf
  subst hf1
  refine ⟨(g ()).1, (g ()).2, fun q => rfl⟩

/-- Adding a trivial `Unit` back component to a cascade preserves division. -/
theorem divides_cascade_unit_right {Q : Type} (T : TransMonoid Q) :
    Divides T (Cascade T (TransMonoid.idTM Unit)) := by
  refine Divides.of_equiv (Equiv.prodPUnit Q) ?_
  intro m hm
  exact ⟨cascadeMap m (fun _ => 1), ⟨m, hm, fun _ => 1, rfl⟩, fun ⟨_, _⟩ => rfl⟩

/-- Any transformation monoid `(Q, T)` divides `Cascade (idTM Q) (rightRegular T.Elem)` via
evaluating `(q₀, m) ↦ T.act q₀ m`. -/
theorem TransMonoid.divides_id_cascade_rightRegular {Q : Type} (T : TransMonoid Q) :
    Divides T (Cascade (TransMonoid.idTM Q) (TransMonoid.rightRegular T.Elem)) := by
  refine ⟨{ dom := Set.univ
            proj := fun p => T.act p.1.1 p.1.2
            surj := fun q => ⟨⟨(q, 1), trivial⟩, rfl⟩
            cover := ?_ }⟩
  intro m hm
  refine ⟨cascadeMap 1 (fun _ => TransMap.rightMul (⟨m, hm⟩ : T.Elem)),
    ⟨1, Submonoid.one_mem _, fun _ => ⟨TransMap.rightMul ⟨m, hm⟩, ⟨⟨m, hm⟩, rfl⟩⟩, rfl⟩,
    fun _ _ => trivial, fun ⟨q₀, m₀⟩ _ => rfl⟩

/-- Adjoining constant resets is monotone under division (`T₁ ≺ T₂ → withResets T₁ ≺ withResets T₂`). -/
theorem withResets_mono_divides {Q₁ Q₂ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    (h : Divides T₁ T₂) : Divides (TransMonoid.withResets T₁) (TransMonoid.withResets T₂) := by
  rcases h with ⟨c⟩
  refine ⟨{ dom := c.dom, proj := c.proj, surj := c.surj, cover := ?_ }⟩
  rintro m₁ (hm₁ | ⟨y, rfl⟩)
  · obtain ⟨m₂, hm₂, hinv, hcomm⟩ := c.cover m₁ hm₁
    exact ⟨m₂, Or.inl hm₂, hinv, hcomm⟩
  · obtain ⟨⟨p, hp⟩, hpy⟩ := c.surj y
    refine ⟨TransMap.const p, Or.inr ⟨p, rfl⟩, fun _ _ => hp, fun q hq => ?_⟩
    exact hpy

/-- Constant resets on a cascade product are already contained in the cascade of reset closures. -/
theorem withResets_cascade {Q₁ Q₂ : Type} (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂) :
    Divides (TransMonoid.withResets (Cascade T₁ T₂))
      (Cascade (TransMonoid.withResets T₁) (TransMonoid.withResets T₂)) := by
  apply Divides.of_le
  rintro m (⟨f, hf, g, rfl⟩ | ⟨⟨c₁, c₂⟩, rfl⟩)
  · exact ⟨f, Or.inl hf, fun q₁ => ⟨(g q₁).1, Or.inl (g q₁).2⟩, rfl⟩
  · refine ⟨TransMap.const c₁, Or.inr ⟨c₁, rfl⟩,
      fun _ => ⟨TransMap.const c₂, Or.inr ⟨c₂, rfl⟩⟩, ?_⟩
    ext ⟨q₁, q₂⟩ <;> rfl

/-! ## Section 5: Flip-Flop Reset Monoids (`U_2`, `U_1`) and Iterated `U_2` Cascades -/

/-- The three-element flip-flop reset transformation monoid `U₂ = {id, const false, const true}`
on `Bool`. -/
def U2 : TransMonoid Bool := TransMonoid.resetTM Bool

/-- The two-element single-reset monoid `U₁ = {id, const false}` on `Bool`. -/
def U1 : TransMonoid Bool where
  carrier :=
    { carrier := { m | m = 1 ∨ m = TransMap.const false }
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro f g (rfl | rfl) (rfl | rfl)
        · exact Or.inl (one_mul 1)
        · exact Or.inr (one_mul _)
        · exact Or.inr (mul_one _)
        · exact Or.inr (TransMap.mul_const _ false) }

/-- `U₁` is a sub-transformation-monoid of `U₂`, hence `U₁ ≺ U₂`. -/
theorem u1_divides_u2 : Divides U1 U2 :=
  Divides.of_le (by rintro m (rfl | rfl); exact Or.inl rfl; exact Or.inr ⟨false, rfl⟩)

/-- Adjoining constant resets to `U₂` leaves `U₂` unchanged. -/
theorem withResets_u2 : TransMonoid.withResets U2 = U2 := by
  dsimp only [TransMonoid.withResets, U2, TransMonoid.resetTM]
  congr 1
  ext m
  constructor
  · rintro (hm | ⟨c, rfl⟩)
    · exact hm
    · exact Or.inr ⟨c, rfl⟩
  · exact Or.inl

/-- The identity transformation monoid on `Q` divides the reset monoid on `Q`. -/
theorem idTM_divides_resetTM (Q : Type) :
    Divides (TransMonoid.idTM Q) (TransMonoid.resetTM Q) :=
  Divides.of_le (by rintro m rfl; exact Or.inl rfl)

/-- A reset monoid on `Q₁ × Q₂` divides the cascade of the reset monoids on `Q₁` and `Q₂`. -/
theorem resetTM_prod_divides_cascade (Q₁ Q₂ : Type) :
    Divides (TransMonoid.resetTM (Q₁ × Q₂))
      (Cascade (TransMonoid.resetTM Q₁) (TransMonoid.resetTM Q₂)) := by
  apply Divides.of_le
  rintro m (rfl | ⟨⟨c₁, c₂⟩, rfl⟩)
  · exact Submonoid.one_mem _
  · refine ⟨TransMap.const c₁, Or.inr ⟨c₁, rfl⟩,
      fun _ => ⟨TransMap.const c₂, Or.inr ⟨c₂, rfl⟩⟩, ?_⟩
    ext ⟨q₁, q₂⟩ <;> rfl

/-- If `Q₁` injects into `Q₂`, then `resetTM Q₁` divides `resetTM Q₂`. -/
theorem resetTM_divides_of_injective {Q₁ Q₂ : Type} (f : Q₁ → Q₂) (hf : Function.Injective f) :
    Divides (TransMonoid.resetTM Q₁) (TransMonoid.resetTM Q₂) := by
  classical
  let dom : Set Q₂ := Set.range f
  let proj : dom → Q₁ := fun x => Classical.choose x.2
  have hproj : ∀ q : Q₁, proj ⟨f q, ⟨q, rfl⟩⟩ = q := fun q =>
    hf (Classical.choose_spec (⟨q, rfl⟩ : f q ∈ dom))
  refine ⟨{ dom := dom, proj := proj, surj := fun q => ⟨⟨f q, ⟨q, rfl⟩⟩, hproj q⟩, cover := ?_ }⟩
  rintro m₁ (rfl | ⟨c, rfl⟩)
  · exact ⟨1, Or.inl rfl, fun _ hq => hq, fun _ _ => rfl⟩
  · refine ⟨TransMap.const (f c), Or.inr ⟨f c, rfl⟩, fun _ _ => ⟨c, rfl⟩, fun q hq => ?_⟩
    exact hproj c

/-- State space of the `k`-fold iterated `U₂` cascade (`Unit` at `k = 0`, `Bool × ...` at `k + 1`). -/
def U2CascadeState : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × U2CascadeState k

/-- The `k`-fold iterated cascade of copies of `U₂`. -/
def u2CascadeTM : (k : Nat) → TransMonoid (U2CascadeState k)
  | 0 => TransMonoid.idTM Unit
  | k + 1 => Cascade U2 (u2CascadeTM k)

/-- `resetTM (U2CascadeState k)` divides `u2CascadeTM k` for every `k`. -/
theorem resetTM_u2CascadeState_divides (k : Nat) :
    Divides (TransMonoid.resetTM (U2CascadeState k)) (u2CascadeTM k) := by
  induction k with
  | zero =>
      apply Divides.of_le
      rintro m (rfl | ⟨⟨⟩, rfl⟩)
      · exact Submonoid.one_mem _
      · change TransMap.const () = 1
        ext ⟨⟩
  | succ k ih =>
      exact (resetTM_prod_divides_cascade Bool (U2CascadeState k)).trans
        (cascade_mono_divides (Divides.refl U2) ih)

/-- The state space of the `k`-fold `U₂` cascade is equivalent to `Fin (2 ^ k)`. -/
theorem nonempty_equiv_u2CascadeState (k : Nat) :
    Nonempty (U2CascadeState k ≃ Fin (2 ^ k)) := by
  induction k with
  | zero =>
      exact ⟨{ toFun := fun _ => ⟨0, by decide⟩
               invFun := fun _ => ()
               left_inv := fun ⟨⟩ => rfl
               right_inv := fun ⟨v, hv⟩ => Fin.ext (by omega) }⟩
  | succ k ih =>
      obtain ⟨e⟩ := ih
      let boolFin2 : Bool ≃ Fin 2 :=
        { toFun := fun b => if b then 1 else 0
          invFun := fun i => i.val == 1
          left_inv := fun b => by cases b <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      let eProd : Bool × U2CascadeState k ≃ Fin 2 × Fin (2 ^ k) :=
        Equiv.prodCongr boolFin2 e
      let eFin : Fin 2 × Fin (2 ^ k) ≃ Fin (2 * 2 ^ k) := finProdFinEquiv
      let ePow : Fin (2 * 2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
        finCongr (by rw [Nat.pow_succ, Nat.mul_comm])
      exact ⟨(eProd.trans eFin).trans ePow⟩

/-- Every finite reset monoid `resetTM Q` divides an iterated `U₂` cascade of length `|Q|`. -/
theorem resetTM_divides_u2Cascade (Q : Type) [Fintype Q] :
    ∃ k : Nat, Divides (TransMonoid.resetTM Q) (u2CascadeTM k) := by
  let k := Fintype.card Q
  obtain ⟨e⟩ := nonempty_equiv_u2CascadeState k
  have hlt : Fintype.card Q < 2 ^ k := Nat.lt_two_pow_self
  let emb : Q → U2CascadeState k := fun q =>
    e.symm ⟨(Fintype.equivFin Q q).val, lt_trans (Fintype.equivFin Q q).isLt hlt⟩
  have hinj : Function.Injective emb := by
    intro q₁ q₂ h
    have h1 := e.symm.injective h
    have h2 : (Fintype.equivFin Q q₁).val = (Fintype.equivFin Q q₂).val :=
      congrArg (Fin.val (n := 2 ^ k)) h1
    exact (Fintype.equivFin Q).injective (Fin.ext h2)
  exact ⟨k, (resetTM_divides_of_injective emb hinj).trans (resetTM_u2CascadeState_divides k)⟩

/-- Every finite identity transformation monoid `idTM Q` divides an iterated `U₂` cascade. -/
theorem idTM_divides_u2Cascade (Q : Type) [Fintype Q] :
    ∃ k : Nat, Divides (TransMonoid.idTM Q) (u2CascadeTM k) := by
  obtain ⟨k, hk⟩ := resetTM_divides_u2Cascade Q
  exact ⟨k, (idTM_divides_resetTM Q).trans hk⟩

/-! ## Section 6: Local Subgroups, Group Divisors, Aperiodicity, and Solvability -/

/-- A local subgroup inside a monoid `M`: a subsemigroup that forms a group under `M`'s
multiplication with an idempotent identity element `idElem` (not necessarily `1 : M`). -/
structure LocalSubgroup (M : Type) [Monoid M] where
  -- Underlying carrier set of the local subgroup.
  carrier : Set M
  -- The identity element of the local subgroup (an idempotent of `M`).
  idElem : M
  -- The identity element lies in the carrier.
  id_mem : idElem ∈ carrier
  -- Closure under ambient multiplication.
  mul_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  -- Left identity law on the carrier.
  id_mul : ∀ {a}, a ∈ carrier → idElem * a = a
  -- Right identity law on the carrier.
  mul_id : ∀ {a}, a ∈ carrier → a * idElem = a
  -- Every element has a two-sided inverse inside the carrier.
  exists_inv : ∀ {a}, a ∈ carrier → ∃ b ∈ carrier, a * b = idElem ∧ b * a = idElem

/-- Underlying element type of a local subgroup. -/
abbrev LocalSubgroup.Elem {M : Type} [Monoid M] (H : LocalSubgroup M) : Type := H.carrier

-- Every local subgroup inherits a `Group` instance from ambient multiplication in `M`.
noncomputable instance LocalSubgroup.instGroup {M : Type} [Monoid M] (H : LocalSubgroup M) :
    Group H.Elem where
  mul a b := ⟨a.1 * b.1, H.mul_mem a.2 b.2⟩
  one := ⟨H.idElem, H.id_mem⟩
  inv a := ⟨Classical.choose (H.exists_inv a.2), (Classical.choose_spec (H.exists_inv a.2)).1⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (H.id_mul a.2)
  mul_one a := Subtype.ext (H.mul_id a.2)
  inv_mul_cancel a := Subtype.ext (Classical.choose_spec (H.exists_inv a.2)).2.2

/-- Every group that is a homomorphic image of a local subgroup of `M` divides `M` as a monoid. -/
theorem LocalSubgroup.monoidDivides_of_surjective {M G : Type} [Monoid M] [Group G]
    (H : LocalSubgroup M) (φ : H.Elem →* G) (hφ : Function.Surjective φ) :
    MonoidDivides G M := by
  classical
  let S : Submonoid M :=
    { carrier := H.carrier ∪ {1}
      one_mem' := Or.inr rfl
      mul_mem' := by
        rintro a b (ha | rfl) (hb | rfl)
        · exact Or.inl (H.mul_mem ha hb)
        · rw [mul_one]; exact Or.inl ha
        · rw [one_mul]; exact Or.inl hb
        · rw [one_mul]; exact Or.inr rfl }
  have h1_mem : ∀ h : (1 : M) ∈ H.carrier, (⟨1, h⟩ : H.Elem) = 1 := by
    intro h
    apply Subtype.ext
    change (1 : M) = H.idElem
    simpa [one_mul] using (H.mul_id h).symm
  let ψFun : S → G := fun x =>
    if hx : x.1 ∈ H.carrier then φ ⟨x.1, hx⟩ else 1
  have hψ_one : ψFun 1 = 1 := by
    change (if hx : (1 : M) ∈ H.carrier then φ ⟨1, hx⟩ else 1) = 1
    split_ifs with hx
    · rw [h1_mem hx, map_one]
    · rfl
  have hψ_mul : ∀ x y : S, ψFun (x * y) = ψFun x * ψFun y := by
    rintro ⟨a, ha | rfl⟩ ⟨b, hb | rfl⟩
    · change (if h : a * b ∈ H.carrier then φ ⟨a * b, h⟩ else 1) =
        (if h : a ∈ H.carrier then φ ⟨a, h⟩ else 1) *
        (if h : b ∈ H.carrier then φ ⟨b, h⟩ else 1)
      simp only [H.mul_mem ha hb, ha, hb, ↓reduceDIte]
      exact map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
    · have h1 : (⟨a, Or.inl ha⟩ : S) * 1 = ⟨a, Or.inl ha⟩ := mul_one _
      change ψFun (⟨a, Or.inl ha⟩ * 1) = ψFun ⟨a, Or.inl ha⟩ * ψFun 1
      rw [h1, hψ_one, mul_one]
    · have h1 : (1 : S) * ⟨b, Or.inl hb⟩ = ⟨b, Or.inl hb⟩ := one_mul _
      change ψFun (1 * ⟨b, Or.inl hb⟩) = ψFun 1 * ψFun ⟨b, Or.inl hb⟩
      rw [h1, hψ_one, one_mul]
    · have h1 : (1 : S) * 1 = 1 := one_mul _
      change ψFun (1 * 1) = ψFun 1 * ψFun 1
      rw [h1, hψ_one, one_mul]
  let ψ : S →* G := ⟨⟨ψFun, hψ_one⟩, hψ_mul⟩
  refine ⟨S, ψ, fun g => ?_⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := hφ g
  exact ⟨⟨a, Or.inl ha⟩, by simp only [ψ, ψFun, MonoidHom.coe_mk, OneHom.coe_mk, ha, ↓reduceDIte]⟩

/-- Every local subgroup divides its ambient monoid as a monoid. -/
theorem LocalSubgroup.monoidDivides {M : Type} [Monoid M] (H : LocalSubgroup M) :
    MonoidDivides H.Elem M :=
  H.monoidDivides_of_surjective (MonoidHom.id H.Elem) Function.surjective_id

/-- In any finite monoid, every element has a positive power that is idempotent. -/
theorem exists_idempotent_pow {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ k : Nat, 0 < k ∧ x ^ k * x ^ k = x ^ k := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : Nat => x ^ (n + 1))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let r := i + 1
  let d := j - i
  have hr : 0 < r := Nat.succ_pos i
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hper : x ^ (r + d) = x ^ r := by
    have : r + d = j + 1 := by omega
    rw [this]; exact heq.symm
  have hshift : ∀ m : Nat, r ≤ m → x ^ (m + d) = x ^ m := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    calc x ^ (r + t + d) = x ^ (r + d + t) := by ring_nf
      _ = x ^ (r + d) * x ^ t := pow_add x (r + d) t
      _ = x ^ r * x ^ t := by rw [hper]
      _ = x ^ (r + t) := (pow_add x r t).symm
  have hmul_d : ∀ (t m : Nat), r ≤ m → x ^ (m + t * d) = x ^ m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
        intro m hm
        have h1 : m + (t + 1) * d = (m + t * d) + d := by ring
        rw [h1, hshift (m + t * d) (le_trans hm (Nat.le_add_right m _)), ih m hm]
  refine ⟨r * d, Nat.mul_pos hr hd, ?_⟩
  rw [← pow_add]
  have hle : r ≤ r * d := Nat.le_mul_of_pos_right r hd
  exact hmul_d r (r * d) hle

/-- If a finite group `G` divides a finite monoid `M`, then `G` is a homomorphic image of some
local subgroup of `M`. -/
theorem exists_localSubgroup_surj_of_monoidDivides {M G : Type} [Monoid M] [Fintype M]
    [Group G] [Fintype G] (h : MonoidDivides G M) :
    ∃ (H : LocalSubgroup M) (φ : H.Elem →* G), Function.Surjective φ := by
  classical
  rcases h with ⟨S, φ, hφ⟩
  let Good (K : Finset S) : Prop :=
    K.Nonempty ∧ (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) ∧ ∀ g : G, ∃ k ∈ K, φ k = g
  have hGood_univ : Good Finset.univ :=
    ⟨⟨1, Finset.mem_univ 1⟩, fun _ _ _ _ => Finset.mem_univ _, fun g =>
      let ⟨k, hk⟩ := hφ g; ⟨k, Finset.mem_univ k, hk⟩⟩
  let sizes : Set Nat := { n | ∃ K : Finset S, Good K ∧ K.card = n }
  have hne : sizes.Nonempty := ⟨Finset.univ.card, Finset.univ, hGood_univ, rfl⟩
  let m := Nat.find hne
  obtain ⟨K, ⟨hKne, hKmul, hKsurj⟩, hKcard⟩ := Nat.find_spec hne
  have hKmin : ∀ K' : Finset S, Good K' → K.card ≤ K'.card := by
    intro K' hK'
    rw [hKcard]
    exact Nat.find_min' hne ⟨K', hK', rfl⟩
  have hpow_mem : ∀ {x : S}, x ∈ K → ∀ n : Nat, 0 < n → x ^ n ∈ K := by
    intro x hx n hn
    cases n with
    | zero => omega
    | succ n =>
        induction n with
        | zero => simpa using hx
        | succ n ih =>
            rw [pow_succ]
            exact hKmul _ (ih (Nat.succ_pos n)) _ hx
  have hidem_unit : ∀ {e : S}, e ∈ K → e * e = e →
      (∀ x ∈ K, e * x = x ∧ x * e = x) := by
    intro e he he2
    have hφe : φ e = 1 := by
      have h1 : φ e * φ e = 1 * φ e := by rw [← map_mul, he2, one_mul]
      exact mul_right_cancel h1
    let K' : Finset S := K.image (fun x => e * x * e)
    have hK'sub : K' ⊆ K := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hKmul _ (hKmul _ he _ hx) _ he
    have hK'good : Good K' := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hKne
        exact ⟨e * x * e, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      · intro a ha b hb
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        refine Finset.mem_image.mpr ⟨x * e * y, hKmul _ (hKmul _ hx _ he) _ hy, ?_⟩
        calc e * (x * e * y) * e
            = e * x * (e * e) * y * e := by simp only [he2, mul_assoc]
          _ = e * x * e * (e * y * e) := by simp only [mul_assoc]
      · intro g
        obtain ⟨x, hx, hφx⟩ := hKsurj g
        refine ⟨e * x * e, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
        simp [map_mul, hφe, hφx]
    have hK'eq : K' = K :=
      Finset.eq_of_subset_of_card_le hK'sub (hKmin K' hK'good)
    intro x hx
    rw [← hK'eq] at hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    constructor
    · simp only [← mul_assoc, he2]
    · simp only [mul_assoc, he2]
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨k₀, hk₀pos, hk₀idem⟩ := exists_idempotent_pow x₀
  let e : S := x₀ ^ k₀
  have he_mem : e ∈ K := hpow_mem hx₀ k₀ hk₀pos
  have he_unit := hidem_unit he_mem hk₀idem
  let H : LocalSubgroup M :=
    { carrier := { m | ∃ s ∈ K, s.1 = m }
      idElem := e.1
      id_mem := ⟨e, he_mem, rfl⟩
      mul_mem := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, hKmul _ ha _ hb, rfl⟩
      id_mul := by
        rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (he_unit a ha).1
      mul_id := by
        rintro _ ⟨a, ha, rfl⟩
        exact congrArg Subtype.val (he_unit a ha).2
      exists_inv := by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨k, hkpos, hkidem⟩ := exists_idempotent_pow a
        have hak_mem : a ^ k ∈ K := hpow_mem ha k hkpos
        have hak_eq_e : a ^ k = e := by
          have h1 : (a ^ k) * e = a ^ k := (he_unit (a ^ k) hak_mem).2
          have h2 : (a ^ k) * e = e := (hidem_unit hak_mem hkidem e he_mem).1
          exact h1.symm.trans h2
        have h2k : 0 < 2 * k - 1 := by omega
        let b : S := a ^ (2 * k - 1)
        have hb_mem : b ∈ K := hpow_mem ha (2 * k - 1) h2k
        have hab : a * b = e := by
          have hpow : a * a ^ (2 * k - 1) = a ^ (2 * k) := by
            rw [← pow_succ']
            congr 1; omega
          rw [show a * b = a ^ (2 * k) from hpow, show 2 * k = k + k by omega,
            pow_add, hak_eq_e]
          exact hk₀idem
        have hba : b * a = e := by
          have hpow : a ^ (2 * k - 1) * a = a ^ (2 * k) := by
            rw [← pow_succ]
            congr 1; omega
          rw [show b * a = a ^ (2 * k) from hpow, show 2 * k = k + k by omega,
            pow_add, hak_eq_e]
          exact hk₀idem
        exact ⟨b.1, ⟨b, hb_mem, rfl⟩, congrArg Subtype.val hab, congrArg Subtype.val hba⟩ }
  let _ : Group H.Elem := LocalSubgroup.instGroup H
  let lift : H.Elem → S := fun x => Classical.choose x.2
  have hlift_spec : ∀ x : H.Elem, lift x ∈ K ∧ (lift x).1 = x.1 := fun x =>
    Classical.choose_spec x.2
  have hlift_eq : ∀ (x : H.Elem) (s : S), s.1 = x.1 → lift x = s := fun x s hs =>
    Subtype.ext ((hlift_spec x).2.trans hs.symm)
  let ψ : H.Elem →* G :=
    { toFun := fun x => φ (lift x)
      map_one' := by
        have hl : lift 1 = e := hlift_eq 1 e rfl
        rw [hl]
        have h1 : φ e * φ e = 1 * φ e := by rw [← map_mul, hk₀idem, one_mul]
        exact mul_right_cancel h1
      map_mul' := fun x y => by
        have hl : lift (x * y) = lift x * lift y :=
          hlift_eq (x * y) (lift x * lift y) (by
            change (lift x).1 * (lift y).1 = x.1 * y.1
            rw [(hlift_spec x).2, (hlift_spec y).2])
        rw [hl, map_mul] }
  refine ⟨H, ψ, fun g => ?_⟩
  obtain ⟨s, hsK, hφs⟩ := hKsurj g
  refine ⟨⟨s.1, ⟨s, hsK, rfl⟩⟩, ?_⟩
  change φ (lift ⟨s.1, ⟨s, hsK, rfl⟩⟩) = g
  rw [hlift_eq ⟨s.1, ⟨s, hsK, rfl⟩⟩ s rfl, hφs]

/-- A group `G` divides a transformation monoid `T` iff `G` divides `T.Elem` as a monoid. -/
def GroupDivides (G : Type) [Group G] {Q : Type} (T : TransMonoid Q) : Prop :=
  MonoidDivides G T.Elem

/-- A simple group divisor of `T`: `G` is a simple group dividing `T`. -/
def SimpleGroupDivisor (G : Type) [Group G] {Q : Type} (T : TransMonoid Q) : Prop :=
  IsSimpleGroup G ∧ GroupDivides G T

/-- Group divisibility is monotonic under transformation-monoid division. -/
theorem GroupDivides.of_divides {G : Type} [Group G] {Q₁ Q₂ : Type}
    {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    (hG : GroupDivides G T₁) (hdiv : Divides T₁ T₂) : GroupDivides G T₂ :=
  hG.trans hdiv.toMonoidDivides

/-- A transformation monoid `T` is aperiodic (group-free) iff every local subgroup of `T.Elem`
is trivial. -/
def IsAperiodic {Q : Type} (T : TransMonoid Q) : Prop :=
  ∀ H : LocalSubgroup T.Elem, Subsingleton H.Elem

/-- Every nontrivial finite group has a finite simple quotient group. -/
theorem exists_simple_quotient_of_nontrivial {G : Type} [Group G] [Fintype G] [Nontrivial G] :
    ∃ (S : Type) (_ : Group S) (_ : Fintype S), IsSimpleGroup S ∧ MonoidDivides S G := by
  classical
  have hgen : ∀ n : Nat, ∀ (H : Type) [Group H] [Fintype H] [Nontrivial H],
      Fintype.card H ≤ n →
      ∃ (S : Type) (_ : Group S) (_ : Fintype S), IsSimpleGroup S ∧ MonoidDivides S H := by
    intro n
    induction n with
    | zero =>
        intro H _ _ _ hle
        have hpos := Fintype.card_pos (α := H)
        omega
    | succ n ih =>
        intro H _ _ _ hle
        by_cases hsimp : IsSimpleGroup H
        · exact ⟨H, inferInstance, inferInstance, hsimp, MonoidDivides.refl H⟩
        · have hnot : ¬ ∀ N : Subgroup H, N.Normal → N = ⊥ ∨ N = ⊤ := by
            intro hall
            exact hsimp ⟨hall⟩
          push Not at hnot
          obtain ⟨N, hNnorm, hNneBot, hNneTop⟩ := hnot
          have : N.Normal := hNnorm
          have hcardN : 1 < Fintype.card N := by
            have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNneBot
            exact Fintype.one_lt_card
          have hmul : Fintype.card N * N.index = Fintype.card H := by
            simpa [Nat.card_eq_fintype_card] using Subgroup.card_mul_index N
          have hqcard : Fintype.card (H ⧸ N) = N.index := Nat.card_eq_fintype_card.symm
          have hidx_pos : 0 < N.index := Nat.pos_of_ne_zero (by
            intro h0; rw [h0, mul_zero] at hmul; exact (Fintype.card_pos (α := H)).ne' hmul.symm)
          have hq_lt : Fintype.card (H ⧸ N) < Fintype.card H := by
            rw [hqcard, ← hmul]
            exact lt_mul_of_one_lt_left hidx_pos hcardN
          have hq_nt : Nontrivial (H ⧸ N) := by
            rw [← Fintype.one_lt_card_iff_nontrivial, hqcard]
            have hcard_lt : Fintype.card N < Fintype.card H := by
              by_contra hge
              have heq : Fintype.card N = Fintype.card H :=
                le_antisymm (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
                  (not_lt.mp hge)
              apply hNneTop
              rw [eq_top_iff]
              intro x _
              have hbij := (Fintype.bijective_iff_injective_and_card (Subtype.val : N → H)).mpr
                ⟨Subtype.val_injective, heq⟩
              obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
              exact hyx ▸ hy
            by_contra hle1
            have hidx1 : N.index = 1 := by omega
            rw [hidx1, mul_one] at hmul
            omega
          obtain ⟨S, _, _, hSsimp, hSdiv⟩ := ih (H ⧸ N) (by omega)
          exact ⟨S, inferInstance, inferInstance, hSsimp,
            hSdiv.trans (MonoidDivides.ofSurjective (QuotientGroup.mk' N)
              (QuotientGroup.mk'_surjective N))⟩
  exact hgen (Fintype.card G) G le_rfl

/-- A finite transformation monoid is aperiodic iff no nontrivial finite group divides it. -/
theorem isAperiodic_iff_no_nontrivial_group_divides {Q : Type} [Fintype Q]
    (T : TransMonoid Q) :
    IsAperiodic T ↔
      ∀ (G : Type) [Group G] [Fintype G], GroupDivides G T → Subsingleton G := by
  classical
  constructor
  · intro hap G _ _ hG
    obtain ⟨H, φ, hφ⟩ := exists_localSubgroup_surj_of_monoidDivides hG
    have : Subsingleton H.Elem := hap H
    exact ⟨fun a b => by
      obtain ⟨x, rfl⟩ := hφ a
      obtain ⟨y, rfl⟩ := hφ b
      rw [Subsingleton.elim x y]⟩
  · intro hno H
    exact hno H.Elem H.monoidDivides

/-- A finite transformation monoid is aperiodic iff no finite simple group divides it. -/
theorem isAperiodic_iff_no_simple_group_divides {Q : Type} [Fintype Q]
    (T : TransMonoid Q) :
    IsAperiodic T ↔
      ∀ (G : Type) [Group G] [Fintype G], ¬ SimpleGroupDivisor G T := by
  classical
  rw [isAperiodic_iff_no_nontrivial_group_divides]
  constructor
  · intro h G _ _ ⟨hsimp, hdiv⟩
    have : Subsingleton G := h G hdiv
    exact not_nontrivial G inferInstance
  · intro h G _ _ hdiv
    by_contra hnot
    have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hnot
    obtain ⟨S, _, _, hSsimp, hSdiv⟩ := exists_simple_quotient_of_nontrivial (G := G)
    exact h S ⟨hSsimp, hSdiv.trans hdiv⟩

/-- Aperiodicity is preserved downward under transformation-monoid division. -/
theorem isAperiodic_of_divides {Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂]
    {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    (hdiv : Divides T₁ T₂) (hap : IsAperiodic T₂) : IsAperiodic T₁ := by
  rw [isAperiodic_iff_no_nontrivial_group_divides] at hap ⊢
  intro G _ _ hG
  exact hap G (hG.of_divides hdiv)

/-- Classical characterization: a finite transformation monoid `T` is aperiodic iff there exists
`n` such that `m ^ (n + 1) = m ^ n` for every `m : T.Elem`. -/
theorem isAperiodic_iff_exists_pow_eq_succ {Q : Type} [Fintype Q] (T : TransMonoid Q) :
    IsAperiodic T ↔ ∃ n : Nat, ∀ m : T.Elem, m ^ (n + 1) = m ^ n := by
  classical
  constructor
  · intro hap
    have hper : ∀ m : T.Elem, ∃ k : Nat, m ^ (k + 1) = m ^ k := by
      intro m
      obtain ⟨k, hkpos, hkidem⟩ := exists_idempotent_pow m
      let e := m ^ k
      have hcomm : e * m = m * e := by
        simp only [e, ← pow_succ, ← pow_succ']
      let H : LocalSubgroup T.Elem :=
        { carrier := { x | ∃ t : Nat, x = e * m ^ t }
          idElem := e
          id_mem := ⟨0, by simp⟩
          mul_mem := by
            rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
            refine ⟨t₁ + t₂, ?_⟩
            have hc : m ^ t₁ * e = e * m ^ t₁ := by
              simp only [e, ← pow_add, add_comm]
            calc (e * m ^ t₁) * (e * m ^ t₂)
                = e * (m ^ t₁ * e) * m ^ t₂ := by simp only [mul_assoc]
              _ = (e * e) * (m ^ t₁ * m ^ t₂) := by rw [hc]; simp only [mul_assoc]
              _ = e * m ^ (t₁ + t₂) := by rw [hkidem, pow_add]
          id_mul := by
            rintro _ ⟨t, rfl⟩
            rw [← mul_assoc, hkidem]
          mul_id := by
            rintro _ ⟨t, rfl⟩
            have hc : m ^ t * e = e * m ^ t := by simp only [e, ← pow_add, add_comm]
            rw [mul_assoc, hc, ← mul_assoc, hkidem]
          exists_inv := by
            rintro _ ⟨t, rfl⟩
            let q := t / k + 1
            let s := q * k - t
            have hs_eq : t + s = q * k := by
              have : t < q * k := by
                have h1 : t < (t / k + 1) * k := by
                  have hmod := Nat.div_add_mod t k
                  have hlt := Nat.mod_lt t hkpos
                  nlinarith
                exact h1
              omega
            refine ⟨e * m ^ s, ⟨s, rfl⟩, ?_, ?_⟩
            · have hc : m ^ t * e = e * m ^ t := by simp only [e, ← pow_add, add_comm]
              calc (e * m ^ t) * (e * m ^ s)
                  = e * (m ^ t * e) * m ^ s := by simp only [mul_assoc]
                _ = (e * e) * (m ^ t * m ^ s) := by rw [hc]; simp only [mul_assoc]
                _ = e * m ^ (q * k) := by rw [hkidem, ← pow_add, hs_eq]
                _ = e := by
                    have hqk : m ^ (q * k) = e ^ q := by rw [Nat.mul_comm, pow_mul]
                    rw [hqk]
                    clear hqk hs_eq hc
                    induction q with
                    | zero => simp
                    | succ q ih =>
                        rw [pow_succ, ← mul_assoc, ih, hkidem]
            · have hc : m ^ s * e = e * m ^ s := by simp only [e, ← pow_add, add_comm]
              calc (e * m ^ s) * (e * m ^ t)
                  = e * (m ^ s * e) * m ^ t := by simp only [mul_assoc]
                _ = (e * e) * (m ^ s * m ^ t) := by rw [hc]; simp only [mul_assoc]
                _ = e * m ^ (q * k) := by rw [hkidem, ← pow_add, add_comm s t, hs_eq]
                _ = e := by
                    have hqk : m ^ (q * k) = e ^ q := by rw [Nat.mul_comm, pow_mul]
                    rw [hqk]
                    clear hqk hs_eq hc
                    induction q with
                    | zero => simp
                    | succ q ih =>
                        rw [pow_succ, ← mul_assoc, ih, hkidem] }
      have : Subsingleton H.Elem := hap H
      have heq : (⟨e * m ^ 1, ⟨1, rfl⟩⟩ : H.Elem) = ⟨e, H.id_mem⟩ := Subsingleton.elim _ _
      have heq' : e * m = e := by simpa using congrArg Subtype.val heq
      exact ⟨k, by simpa [e, pow_succ] using heq'⟩
    let n := Finset.univ.sup (fun m : T.Elem => Classical.choose (hper m))
    refine ⟨n, fun m => ?_⟩
    have hm_le : Classical.choose (hper m) ≤ n :=
      Finset.le_sup (f := fun m : T.Elem => Classical.choose (hper m)) (Finset.mem_univ m)
    have hbase := Classical.choose_spec (hper m)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm_le
    rw [ht]
    clear ht hm_le
    induction t with
    | zero => simpa using hbase
    | succ t ih =>
        calc m ^ (Classical.choose (hper m) + (t + 1) + 1)
            = m ^ (Classical.choose (hper m) + t + 1) * m := by
                rw [show Classical.choose (hper m) + (t + 1) + 1 =
                  (Classical.choose (hper m) + t + 1) + 1 by omega, pow_succ]
          _ = m ^ (Classical.choose (hper m) + t) * m := by rw [ih]
          _ = m ^ (Classical.choose (hper m) + (t + 1)) := by
                rw [show Classical.choose (hper m) + (t + 1) =
                  (Classical.choose (hper m) + t) + 1 by omega, pow_succ]
  · rintro ⟨n, hn⟩ H
    refine ⟨fun a b => ?_⟩
    have hpow : ∀ (x : H.Elem) (k : Nat), (x ^ k).1 = if k = 0 then H.idElem else x.1 ^ k := by
      intro x k
      induction k with
      | zero => rfl
      | succ k ih =>
          cases k with
          | zero => simp
          | succ k =>
              rw [pow_succ, pow_succ]
              change (x ^ (k + 1)).1 * x.1 = x.1 ^ (k + 1) * x.1
              rw [ih]
              simp
    have htriv : ∀ x : H.Elem, x = 1 := by
      intro x
      have hx := hn x.1
      have h1 : (x ^ (n + 1)).1 = x.1 ^ (n + 1) := by rw [hpow]; simp
      have h2 : (x ^ (n + 2)).1 = x.1 ^ (n + 2) := by rw [hpow]; simp
      have hx2 : x.1 ^ (n + 2) = x.1 ^ (n + 1) := by
        calc x.1 ^ (n + 2) = x.1 ^ (n + 1) * x.1 := pow_succ x.1 (n + 1)
          _ = x.1 ^ n * x.1 := by rw [hx]
          _ = x.1 ^ (n + 1) := (pow_succ x.1 n).symm
      have hxeq : x ^ (n + 2) = x ^ (n + 1) := Subtype.ext (h2.trans (hx2.trans h1.symm))
      rw [pow_succ] at hxeq
      exact mul_left_cancel (a := x ^ (n + 1)) (by simpa [mul_one] using hxeq)
    rw [htriv a, htriv b]

/-- `U₂` is aperiodic (every element satisfies `m ^ 2 = m`). -/
theorem isAperiodic_u2 : IsAperiodic U2 := by
  rw [isAperiodic_iff_exists_pow_eq_succ]
  refine ⟨1, fun ⟨m, hm⟩ => ?_⟩
  apply Subtype.ext
  rcases hm with rfl | ⟨c, rfl⟩
  · simp
  · change TransMap.const c * TransMap.const c = TransMap.const c
    exact TransMap.mul_const _ _

/-- `U₁` is aperiodic. -/
theorem isAperiodic_u1 : IsAperiodic U1 :=
  isAperiodic_of_divides u1_divides_u2 isAperiodic_u2

/-- Predicate asserting that every finite group dividing `T` is solvable. -/
def AllGroupsSolvable {Q : Type} (T : TransMonoid Q) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], GroupDivides G T → Group.IsSolvable G

/-- Solvability of all group divisors is preserved downward under division. -/
theorem allGroupsSolvable_of_divides {Q₁ Q₂ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    (hdiv : Divides T₁ T₂) (hsol : AllGroupsSolvable T₂) : AllGroupsSolvable T₁ :=
  fun G _ _ hG => hsol G (hG.of_divides hdiv)

/-- Every aperiodic transformation monoid trivially has all group divisors solvable. -/
theorem allGroupsSolvable_of_isAperiodic {Q : Type} [Fintype Q] {T : TransMonoid Q}
    (hap : IsAperiodic T) : AllGroupsSolvable T := by
  intro G _ _ hG
  have : Subsingleton G := (isAperiodic_iff_no_nontrivial_group_divides T).mp hap G hG
  exact Group.isSolvable_of_comm (fun _ _ => Subsingleton.elim _ _)

/-! ## Section 7: Concrete Small Finite Transformation Monoids (`ℤ/pℤ`, `S₃`, `A₅`) -/

/-- The right-regular cyclic transformation monoid of order `p` (`Multiplicative (ZMod p)`). -/
def cyclicTM (p : Nat) : TransMonoid (Multiplicative (ZMod p)) :=
  TransMonoid.rightRegular (Multiplicative (ZMod p))

/-- The right-regular transformation monoid of the symmetric group `S₃`. -/
def S3TM : TransMonoid (Equiv.Perm (Fin 3)) :=
  TransMonoid.rightRegular (Equiv.Perm (Fin 3))

/-- The alternating group `A₅` on 5 elements. -/
abbrev A5Group : Type := alternatingGroup (Fin 5)

/-- The right-regular transformation monoid of the alternating group `A₅`. -/
def A5TM : TransMonoid A5Group :=
  TransMonoid.rightRegular A5Group

/-- `A₅` is a finite simple group (via Mathlib's `alternatingGroup.isSimpleGroup`). -/
theorem a5_isSimpleGroup : IsSimpleGroup A5Group :=
  alternatingGroup.isSimpleGroup (by simp)

/-- `A₅` is non-abelian, witnessed by two non-commuting 3-cycles `(0 1 2)` and `(2 3 4)`. -/
theorem a5_not_comm : ∃ x y : A5Group, x * y ≠ y * x := by
  let s₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  let s₂ : Equiv.Perm (Fin 5) := Equiv.swap 2 3 * Equiv.swap 3 4
  have hs₁ : s₁ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    rfl
  have hs₂ : s₂ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    rfl
  refine ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, ?_⟩
  intro h
  have hval : (s₁ * s₂) 2 = (s₂ * s₁) 2 := congrArg (fun g : A5Group => g.1 2) h
  have hne : (s₁ * s₂) 2 ≠ (s₂ * s₁) 2 := by decide
  exact hne hval

/-- Every solvable finite simple group is commutative. -/
theorem isMulCommutative_of_isSimple_isSolvable {G : Type} [Group G]
    [IsSimpleGroup G] [Group.IsSolvable G] : ∀ x y : G, x * y = y * x :=
  IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance

/-- `A₅` is not solvable (as a non-abelian finite simple group). -/
theorem a5_not_solvable : ¬ Group.IsSolvable A5Group := by
  intro hsol
  have : IsSimpleGroup A5Group := a5_isSimpleGroup
  obtain ⟨x, y, hne⟩ := a5_not_comm
  exact hne (isMulCommutative_of_isSimple_isSolvable x y)

/-- `A₅` divides `A5TM`, witnessing a concrete non-solvable simple group divisor. -/
theorem a5_simpleGroupDivisor_a5TM : SimpleGroupDivisor A5Group A5TM :=
  ⟨a5_isSimpleGroup, MonoidDivides.ofMulEquiv (TransMonoid.rightRegularEquiv A5Group)⟩

end PNP.KR65TransformationSemigroupCore
