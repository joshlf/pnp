/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KR65TransformationSemigroupCore
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finset.Max

/-!
# Inductive Decomposition: Group Composition Series, Zeiger Covers, and Left-Ideal Splitting

Constructive inductive machinery for the Krohn–Rhodes Prime Decomposition Theorem (Kenneth Krohn
and John Rhodes, *"Algebraic theory of machines. I. Prime decomposition theorem for finite
semigroups and machines"*, *Trans. Amer. Math. Soc.* 116:450–464, 1965,
`doi:10.1090/s0002-9947-1965-0188316-1`):

1. **Prime Components & Finite Cascades (`PrimeComp`, `CascadeState`, `cascadeOfList`):**
   Finite serial cascades of prime components (either the flip-flop reset monoid `U₂` or the
   right-regular transformation monoid of a finite simple group `G`), proved closed under
   division, concatenation (`cascade_append`), finite reset monoids (`HasPrimeDecomp.resetTM`),
   and reset adjunction (`HasPrimeDecomp.withResets`).
2. **Base Cases (`|Q| ≤ 1` and `|Q| = 2`, `kr65_two_state_divides_u2_or_z2`):**
   Every two-state transformation monoid divides either `U₂`, `ℤ/2ℤ`, or the two-stage cascade
   `ℤ/2ℤ ∘ U₂` (with `ℤ/2ℤ` used only when `ℤ/2ℤ` divides the monoid).
3. **Case 1 — Finite Group Composition Series (`kr65_group_cascade_simple_factors`):**
   Kaloujnine–Krasner embedding (`kr65_normal_subgroup_cascade`) decomposes any finite group `G`
   via normal subgroups `N ◁ G` into a cascade of finite simple group quotients dividing `G`.
4. **Case 2 — Zeiger Permutation-Reset Cover & Krohn–Rhodes Left-Ideal Induction:**
   - **Zeiger maximal-proper-subset cover (`kr65_zeiger_perm_reset_cover`):** On `|Q| ≥ 2`,
     partitioning into permutations `Π` and rank-reducing maps `R` induces a permutation-reset
     action on `{Q \ {x} | x : Q}` dividing `Cascade (rightRegular Π) (resetTM Q)`.
   - **Krohn–Rhodes Left-Ideal Splitting (`kr65_left_ideal_cascade`):** Whenever `M = T ∪ V` with
     submonoid `T ≤ M` and left ideal `V`, `rightRegular M ≺ Cascade (withResets (rightRegular T))
     (rightRegular (V ∪ {1}))`.
   - **Monogenic & Left-Simple Base Reductions (`kr65_monogenic_cascade`,
     `kr65_left_simple_ideal_cascade`):** Decompose cyclic monoids via saturating `U₂`-counters
     plus local cyclic groups, and left-simple non-unit ideals `I ≃ L₀ × G` via `U₂`, resets,
     and a local subgroup `G` of `M`.
   - **Full Inductive Step (`kr65_inductive_step`, `kr65_monoid_prime_decomp`,
     `kr65_transMonoid_prime_decomp`):** Unconditional prime decomposition for every finite monoid
     and every finite transformation monoid.
-/

namespace PNP.KR65ZeigerHolonomyDecompCore

open PNP.KR65TransformationSemigroupCore

/-! ## Section 1: Prime Components, Finite Cascades, and Reset Closure -/

/-- A prime building block in a Krohn–Rhodes cascade: either the flip-flop reset monoid `U₂`
or the right-regular transformation monoid of a finite simple group `G`. -/
inductive PrimeComp : Type 1 where
  -- The two-state three-element flip-flop reset monoid `U₂`.
  | u2 : PrimeComp
  -- A finite simple group `G` acting by right multiplication on itself.
  | simpleGroup (G : Type) (instGroup : Group G) (instFintype : Fintype G)
      (instSimple : IsSimpleGroup G) : PrimeComp

/-- Convenience constructor packaging a finite simple group `G` using typeclass instances. -/
abbrev PrimeComp.ofSimple (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] : PrimeComp :=
  .simpleGroup G inferInstance inferInstance inferInstance

/-- Underlying state space of a single prime component (lives in `Type 0`). -/
def PrimeComp.State : PrimeComp → Type
  | .u2 => Bool
  | .simpleGroup G _ _ _ => G

/-- The concrete transformation monoid associated to a prime component. -/
def PrimeComp.toTM : (c : PrimeComp) → TransMonoid c.State
  | .u2 => U2
  | .simpleGroup G instG _ _ => @TransMonoid.rightRegular G instG.toMonoid

/-- Fintype instance on the state space of any prime component. -/
instance PrimeComp.stateFintype : (c : PrimeComp) → Fintype c.State
  | .u2 => inferInstanceAs (Fintype Bool)
  | .simpleGroup _ _ instF _ => instF

/-- Nonempty instance on the state space of any prime component. -/
instance PrimeComp.stateNonempty : (c : PrimeComp) → Nonempty c.State
  | .u2 => ⟨false⟩
  | .simpleGroup _ instG _ _ => ⟨@One.one _ instG.toOne⟩

/-- State space of a finite list of prime components combined in serial cascade. -/
def CascadeState : List PrimeComp → Type
  | [] => Unit
  | c :: rest => c.State × CascadeState rest

/-- Fintype instance on the state space of any finite prime cascade. -/
instance cascadeStateFintype : (L : List PrimeComp) → Fintype (CascadeState L)
  | [] => inferInstanceAs (Fintype Unit)
  | c :: rest =>
      letI := PrimeComp.stateFintype c
      letI := cascadeStateFintype rest
      inferInstanceAs (Fintype (c.State × CascadeState rest))

/-- Nonempty instance on the state space of any finite prime cascade. -/
instance cascadeStateNonempty : (L : List PrimeComp) → Nonempty (CascadeState L)
  | [] => ⟨()⟩
  | c :: rest =>
      letI := PrimeComp.stateNonempty c
      letI := cascadeStateNonempty rest
      ⟨(Classical.arbitrary c.State, Classical.arbitrary (CascadeState rest))⟩

/-- The serial cascade transformation monoid `c₁ ∘ c₂ ∘ ... ∘ cₖ` of a list of prime
components. -/
def cascadeOfList : (L : List PrimeComp) → TransMonoid (CascadeState L)
  | [] => TransMonoid.idTM Unit
  | c :: rest => Cascade c.toTM (cascadeOfList rest)

/-- Side condition asserting that every simple-group factor in a prime component divides `M`. -/
def PrimeComp.ValidForMonoid (M : Type) [Monoid M] : PrimeComp → Prop
  | .u2 => True
  | .simpleGroup G instG _ _ => @MonoidDivides G M instG.toMonoid _

/-- Side condition asserting that every simple-group factor divides transformation monoid `T`. -/
def PrimeComp.ValidForTM {Q : Type} (T : TransMonoid Q) : PrimeComp → Prop
  | .u2 => True
  | .simpleGroup G instG _ _ => @GroupDivides G instG Q T

/-- Side condition allowing only `U₂` components (no simple groups). -/
def PrimeComp.IsU2Only : PrimeComp → Prop
  | .u2 => True
  | .simpleGroup _ _ _ _ => False

/-- Side condition allowing only simple groups dividing `G` (no `U₂` components). -/
def PrimeComp.IsSimpleGroupDividing (G : Type) [Monoid G] : PrimeComp → Prop
  | .u2 => False
  | .simpleGroup S instS _ _ => @MonoidDivides S G instS.toMonoid _

/-- Side condition allowing `U₂` and solvable finite simple groups. -/
def PrimeComp.IsSolvablePrime : PrimeComp → Prop
  | .u2 => True
  | .simpleGroup G instG _ _ => @Group.IsSolvable G instG

/-- A transformation monoid `T` admits a prime cascade decomposition with factors satisfying `P`. -/
def HasPrimeDecomp {Q : Type} (T : TransMonoid Q) (P : PrimeComp → Prop) : Prop :=
  ∃ L : List PrimeComp, (∀ c ∈ L, P c) ∧ Divides T (cascadeOfList L)

/-- Concatenating two cascades divides the cascade of the appended component list. -/
theorem cascade_append (L₁ L₂ : List PrimeComp) :
    Divides (Cascade (cascadeOfList L₁) (cascadeOfList L₂)) (cascadeOfList (L₁ ++ L₂)) := by
  induction L₁ with
  | nil =>
      exact cascade_unit_left_divides (cascadeOfList L₂)
  | cons c rest ih =>
      exact (cascade_assoc_left c.toTM (cascadeOfList rest) (cascadeOfList L₂)).trans
        (cascade_mono_divides (Divides.refl c.toTM) ih)

/-- Downward closure of `HasPrimeDecomp` under transformation-monoid division. -/
theorem HasPrimeDecomp.of_divides {Q₁ Q₂ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    {P : PrimeComp → Prop} (hdiv : Divides T₁ T₂) (h : HasPrimeDecomp T₂ P) :
    HasPrimeDecomp T₁ P := by
  rcases h with ⟨L, hL, hcov⟩
  exact ⟨L, hL, hdiv.trans hcov⟩

/-- Monotonicity of `HasPrimeDecomp` in the factor predicate `P`. -/
theorem HasPrimeDecomp.mono {Q : Type} {T : TransMonoid Q} {P P' : PrimeComp → Prop}
    (himp : ∀ c, P c → P' c) (h : HasPrimeDecomp T P) : HasPrimeDecomp T P' := by
  rcases h with ⟨L, hL, hcov⟩
  exact ⟨L, fun c hc => himp c (hL c hc), hcov⟩

/-- Every subsingleton transformation monoid admits the empty prime decomposition. -/
theorem HasPrimeDecomp.of_subsingleton {Q : Type} [Subsingleton Q] (T : TransMonoid Q)
    (P : PrimeComp → Prop) : HasPrimeDecomp T P :=
  ⟨[], fun _ h => False.elim (List.not_mem_nil h),
    divides_of_subsingleton T (cascadeOfList [])⟩

/-- The single factor `U₂` admits a length-1 prime decomposition whenever `P .u2` holds. -/
theorem HasPrimeDecomp.u2 {P : PrimeComp → Prop} (hu2 : P .u2) : HasPrimeDecomp U2 P := by
  refine ⟨[.u2], fun c hc => ?_, divides_cascade_unit_right U2⟩
  rcases List.mem_singleton.mp hc with rfl
  exact hu2

/-- A finite simple group `G` admits a length-1 prime decomposition whenever `P (.ofSimple G)`
holds. -/
theorem HasPrimeDecomp.simpleGroup (G : Type) [Group G] [Fintype G] [IsSimpleGroup G]
    {P : PrimeComp → Prop} (hG : P (PrimeComp.ofSimple G)) :
    HasPrimeDecomp (TransMonoid.rightRegular G) P := by
  refine ⟨[PrimeComp.ofSimple G], fun c hc => ?_,
    divides_cascade_unit_right (TransMonoid.rightRegular G)⟩
  rcases List.mem_singleton.mp hc with rfl
  exact hG

/-- Closure of `HasPrimeDecomp` under binary cascade product. -/
theorem HasPrimeDecomp.cascade {Q₁ Q₂ : Type} {T₁ : TransMonoid Q₁} {T₂ : TransMonoid Q₂}
    {P : PrimeComp → Prop} (h₁ : HasPrimeDecomp T₁ P) (h₂ : HasPrimeDecomp T₂ P) :
    HasPrimeDecomp (Cascade T₁ T₂) P := by
  rcases h₁ with ⟨L₁, hL₁, hcov₁⟩
  rcases h₂ with ⟨L₂, hL₂, hcov₂⟩
  refine ⟨L₁ ++ L₂, ?_, (cascade_mono_divides hcov₁ hcov₂).trans (cascade_append L₁ L₂)⟩
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact hL₁ c h
  · exact hL₂ c h

/-- The `k`-fold `U₂` cascade divides `cascadeOfList (List.replicate k .u2)`. -/
theorem u2CascadeTM_divides_replicate (k : Nat) :
    Divides (u2CascadeTM k) (cascadeOfList (List.replicate k .u2)) := by
  induction k with
  | zero => exact Divides.refl (TransMonoid.idTM Unit)
  | succ k ih =>
      exact cascade_mono_divides (Divides.refl U2) ih

/-- Every finite reset monoid `resetTM Q` admits a pure `U₂`-cascade decomposition. -/
theorem HasPrimeDecomp.resetTM (Q : Type) [Fintype Q] {P : PrimeComp → Prop} (hu2 : P .u2) :
    HasPrimeDecomp (TransMonoid.resetTM Q) P := by
  obtain ⟨k, hk⟩ := resetTM_divides_u2Cascade Q
  refine ⟨List.replicate k .u2, ?_, hk.trans (u2CascadeTM_divides_replicate k)⟩
  intro c hc
  rw [List.mem_replicate] at hc
  exact hc.2 ▸ hu2

/-- Every finite identity monoid `idTM Q` admits a pure `U₂`-cascade decomposition. -/
theorem HasPrimeDecomp.idTM (Q : Type) [Fintype Q] {P : PrimeComp → Prop} (hu2 : P .u2) :
    HasPrimeDecomp (TransMonoid.idTM Q) P :=
  (HasPrimeDecomp.resetTM Q hu2).of_divides (idTM_divides_resetTM Q)

/-- For any group `G`, adjoining constant resets to `rightRegular G` divides
`Cascade (rightRegular G) (resetTM G)` via `(g, q) ↦ q * g`. -/
theorem withResets_rightRegular_group (G : Type) [Group G] :
    Divides (TransMonoid.withResets (TransMonoid.rightRegular G))
      (Cascade (TransMonoid.rightRegular G) (TransMonoid.resetTM G)) := by
  refine ⟨{ dom := Set.univ
            proj := fun p => p.1.2 * p.1.1
            surj := fun x => ⟨⟨(1, x), trivial⟩, mul_one x⟩
            cover := ?_ }⟩
  rintro m (⟨a, rfl⟩ | ⟨c, rfl⟩)
  · refine ⟨cascadeMap (TransMap.rightMul a) (fun _ => 1),
      ⟨TransMap.rightMul a, ⟨a, rfl⟩, fun _ => 1, rfl⟩,
      fun _ _ => trivial, fun ⟨g, q⟩ _ => ?_⟩
    change q * (g * a) = (q * g) * a
    exact (mul_assoc q g a).symm
  · refine ⟨cascadeMap 1 (fun g => TransMap.const (c * g⁻¹)),
      ⟨1, ⟨1, TransMap.rightMul_one⟩,
        fun g => ⟨TransMap.const (c * g⁻¹), Or.inr ⟨c * g⁻¹, rfl⟩⟩, rfl⟩,
      fun _ _ => trivial, fun ⟨g, q⟩ _ => ?_⟩
    change (c * g⁻¹) * g = c
    exact inv_mul_cancel_right c g

/-- Adjoining constant resets to any transformation monoid with a prime cascade decomposition
preserves prime decomposability without introducing any new simple-group factors. -/
theorem HasPrimeDecomp.withResets {Q : Type} {T : TransMonoid Q} {P : PrimeComp → Prop}
    (hu2 : P .u2) (h : HasPrimeDecomp T P) :
    HasPrimeDecomp (TransMonoid.withResets T) P := by
  have hlist : ∀ L : List PrimeComp, (∀ c ∈ L, P c) →
      HasPrimeDecomp (TransMonoid.withResets (cascadeOfList L)) P := by
    intro L
    induction L with
    | nil =>
        intro _
        have : Subsingleton (CascadeState []) := inferInstanceAs (Subsingleton Unit)
        exact HasPrimeDecomp.of_subsingleton _ P
    | cons c rest ih =>
        intro hL
        have hc : P c := hL c List.mem_cons_self
        have hrest : HasPrimeDecomp (TransMonoid.withResets (cascadeOfList rest)) P :=
          ih (fun x hx => hL x (List.mem_cons_of_mem c hx))
        have hhead : HasPrimeDecomp (TransMonoid.withResets c.toTM) P := by
          cases c with
          | u2 =>
              change HasPrimeDecomp (TransMonoid.withResets U2) P
              rw [withResets_u2]
              exact HasPrimeDecomp.u2 hu2
          | simpleGroup G instG instF instS =>
              let _ := instG
              let _ := instF
              have := instS
              change HasPrimeDecomp (TransMonoid.withResets (TransMonoid.rightRegular G)) P
              exact (HasPrimeDecomp.cascade (HasPrimeDecomp.simpleGroup G hc)
                (HasPrimeDecomp.resetTM G hu2)).of_divides (withResets_rightRegular_group G)
        exact (HasPrimeDecomp.cascade hhead hrest).of_divides
          (withResets_cascade c.toTM (cascadeOfList rest))
  rcases h with ⟨L, hL, hcov⟩
  exact (hlist L hL).of_divides (withResets_mono_divides hcov)

/-! ## Section 2: Two-State Base Case (`|Q| = 2`, `U₂` and `ℤ/2ℤ`) -/

/-- The full transformation monoid on `Bool` (all 4 functions `Bool → Bool`). -/
def fullTransBool : TransMonoid Bool := ⟨⊤⟩

/-- Boolean negation transformation `b ↦ !b`. -/
def boolNotMap : TransMap Bool := ⟨fun b => !b⟩

/-- The cyclic group `ℤ/2ℤ` is a simple group. -/
theorem zmod2_isSimpleGroup : IsSimpleGroup (Multiplicative (ZMod 2)) := by
  classical
  have hnt : Nontrivial (Multiplicative (ZMod 2)) := by
    refine ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, ?_⟩
    intro h
    have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h
    exact zero_ne_one h01
  refine ⟨fun H _ => ?_⟩
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    change Fintype.card (ZMod 2) = 2
    exact ZMod.card 2
  have hdvd : Fintype.card H ∣ 2 := by
    have h1 : Fintype.card H ∣ Fintype.card (Multiplicative (ZMod 2)) := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
    rwa [hcard] at h1
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · left
    rw [eq_bot_iff]
    intro x hx
    have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hxeq : (⟨x, hx⟩ : H) = 1 := Subsingleton.elim _ _
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hxeq)
  · right
    rw [eq_top_iff]
    intro x _
    have hbij := (Fintype.bijective_iff_injective_and_card
      (Subtype.val : H → Multiplicative (ZMod 2))).mpr
      ⟨Subtype.val_injective, h2.trans hcard.symm⟩
    obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
    exact hyx ▸ hy

/-- Every function `Bool → Bool` is one of `id`, `const false`, `const true`, or `not`. -/
theorem transMap_bool_cases (m : TransMap Bool) :
    m = 1 ∨ m = TransMap.const false ∨ m = TransMap.const true ∨ m = boolNotMap := by
  cases hf : m.toFun false <;> cases ht : m.toFun true
  · right; left; ext b; cases b <;> assumption
  · left; ext b; cases b <;> assumption
  · right; right; right; ext b; cases b <;> assumption
  · right; right; left; ext b; cases b <;> assumption

/-- Every element of `Multiplicative (ZMod 2)` has underlying residue `0` or `1`. -/
theorem zmod2_toAdd_cases (z : Multiplicative (ZMod 2)) :
    Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
  generalize hx : Multiplicative.toAdd z = x
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The full 4-element transformation monoid on `Bool` divides `Cascade (cyclicTM 2) U2`
via `(z, u) ↦ xor (z = 1) u`. -/
theorem fullTransBool_divides_z2_cascade_u2 :
    Divides fullTransBool (Cascade (cyclicTM 2) U2) := by
  let proj : ↥(Set.univ : Set (Multiplicative (ZMod 2) × Bool)) → Bool := fun p =>
    xor (decide (Multiplicative.toAdd p.1.1 = 1)) p.1.2
  refine ⟨{ dom := Set.univ
            proj := proj
            surj := fun b => ⟨⟨(1, b), trivial⟩, by
              change xor (decide ((0 : ZMod 2) = 1)) b = b
              simp⟩
            cover := ?_ }⟩
  intro m _
  rcases transMap_bool_cases m with rfl | rfl | rfl | rfl
  · exact ⟨1, Submonoid.one_mem _, fun _ _ => trivial, fun _ _ => rfl⟩
  · refine ⟨cascadeMap 1 (fun z => TransMap.const (decide (Multiplicative.toAdd z = 1))),
      ⟨1, Submonoid.one_mem _,
        fun z => ⟨TransMap.const (decide (Multiplicative.toAdd z = 1)), Or.inr ⟨_, rfl⟩⟩, rfl⟩,
      fun _ _ => trivial, fun ⟨z, u⟩ _ => ?_⟩
    change xor (decide (Multiplicative.toAdd z = 1)) (decide (Multiplicative.toAdd z = 1)) = false
    exact Bool.xor_self _
  · refine ⟨cascadeMap 1 (fun z => TransMap.const (!decide (Multiplicative.toAdd z = 1))),
      ⟨1, Submonoid.one_mem _,
        fun z => ⟨TransMap.const (!decide (Multiplicative.toAdd z = 1)), Or.inr ⟨_, rfl⟩⟩, rfl⟩,
      fun _ _ => trivial, fun ⟨z, u⟩ _ => ?_⟩
    change xor (decide (Multiplicative.toAdd z = 1)) (!decide (Multiplicative.toAdd z = 1)) = true
    cases decide (Multiplicative.toAdd z = 1) <;> rfl
  · let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    refine ⟨cascadeMap (TransMap.rightMul g1) (fun _ => 1),
      ⟨TransMap.rightMul g1, ⟨g1, rfl⟩, fun _ => 1, rfl⟩,
      fun _ _ => trivial, fun ⟨z, u⟩ _ => ?_⟩
    change xor (decide (Multiplicative.toAdd (z * g1) = 1)) u =
      !(xor (decide (Multiplicative.toAdd z = 1)) u)
    rcases zmod2_toAdd_cases z with h0 | h1
    · have hadd : Multiplicative.toAdd (z * g1) = 1 := by
        change Multiplicative.toAdd z + (1 : ZMod 2) = 1
        rw [h0, zero_add]
      rw [h0, hadd]
      cases u <;> rfl
    · have hadd : Multiplicative.toAdd (z * g1) = 0 := by
        change Multiplicative.toAdd z + (1 : ZMod 2) = 0
        rw [h1]; decide
      rw [h1, hadd]
      cases u <;> rfl

/-- The two-element flip subgroup `{1, boolNotMap}` on `Bool` divides `cyclicTM 2`. -/
theorem boolFlip_divides_z2 (T : TransMonoid Bool)
    (hsub : ∀ m ∈ T.carrier, m = 1 ∨ m = boolNotMap) :
    Divides T (cyclicTM 2) := by
  let proj : ↥(Set.univ : Set (Multiplicative (ZMod 2))) → Bool := fun p =>
    decide (Multiplicative.toAdd p.1 = 1)
  refine ⟨{ dom := Set.univ
            proj := proj
            surj := fun b => by
              cases b
              · exact ⟨⟨Multiplicative.ofAdd 0, trivial⟩, by
                  change decide ((0 : ZMod 2) = 1) = false; decide⟩
              · exact ⟨⟨Multiplicative.ofAdd 1, trivial⟩, by
                  change decide ((1 : ZMod 2) = 1) = true; decide⟩
            cover := ?_ }⟩
  intro m hm
  rcases hsub m hm with rfl | rfl
  · exact ⟨1, Submonoid.one_mem _, fun _ _ => trivial, fun _ _ => rfl⟩
  · let g1 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    refine ⟨TransMap.rightMul g1, ⟨g1, rfl⟩, fun _ _ => trivial, fun z _ => ?_⟩
    change decide (Multiplicative.toAdd (z * g1) = 1) = !decide (Multiplicative.toAdd z = 1)
    rcases zmod2_toAdd_cases z with h0 | h1
    · have hadd : Multiplicative.toAdd (z * g1) = 1 := by
        change Multiplicative.toAdd z + (1 : ZMod 2) = 1
        rw [h0, zero_add]
      rw [h0, hadd]; rfl
    · have hadd : Multiplicative.toAdd (z * g1) = 0 := by
        change Multiplicative.toAdd z + (1 : ZMod 2) = 0
        rw [h1]; decide
      rw [h1, hadd]; rfl

/-- If `boolNotMap` belongs to a transformation monoid `T` on `Bool`, then `ℤ/2ℤ` divides `T`. -/
theorem zmod2_groupDivides_of_boolNot {T : TransMonoid Bool} (hnot : boolNotMap ∈ T.carrier) :
    GroupDivides (Multiplicative (ZMod 2)) T := by
  let S : Submonoid T.Elem :=
    { carrier := { m | m.1 = 1 ∨ m.1 = boolNotMap }
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro ⟨a, _⟩ ⟨b, _⟩ (ha | ha) (hb | hb)
        · left; change a * b = 1; change a = 1 at ha; change b = 1 at hb; rw [ha, hb, one_mul]
        · right; change a * b = boolNotMap; change a = 1 at ha; change b = boolNotMap at hb
          rw [ha, hb, one_mul]
        · right; change a * b = boolNotMap; change a = boolNotMap at ha; change b = 1 at hb
          rw [ha, hb, mul_one]
        · left; change a * b = 1; change a = boolNotMap at ha; change b = boolNotMap at hb
          rw [ha, hb]; ext x; cases x <;> rfl }
  classical
  let φFun : S → Multiplicative (ZMod 2) := fun m =>
    if m.1.1 = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  have h1ne : (1 : TransMap Bool) ≠ boolNotMap := by
    intro h
    have hf := congrArg (fun f : TransMap Bool => f.toFun false) h
    exact Bool.false_ne_true hf
  have hφ_one : φFun 1 = 1 := by
    change (if (1 : TransMap Bool) = 1 then Multiplicative.ofAdd (0 : ZMod 2)
      else Multiplicative.ofAdd 1) = 1
    simp
  have hφ_mul : ∀ x y : S, φFun (x * y) = φFun x * φFun y := by
    rintro ⟨⟨a, _⟩, ha | ha⟩ ⟨⟨b, _⟩, hb | hb⟩
    · change a = 1 at ha; change b = 1 at hb
      change (if a * b = 1 then _ else _) = (if a = 1 then _ else _) * (if b = 1 then _ else _)
      simp [ha, hb]
    · change a = 1 at ha; change b = boolNotMap at hb
      change (if a * b = 1 then _ else _) = (if a = 1 then _ else _) * (if b = 1 then _ else _)
      simp [ha, hb, h1ne.symm]
    · change a = boolNotMap at ha; change b = 1 at hb
      change (if a * b = 1 then _ else _) = (if a = 1 then _ else _) * (if b = 1 then _ else _)
      simp [ha, hb, h1ne.symm]
    · change a = boolNotMap at ha; change b = boolNotMap at hb
      have hab : a * b = 1 := by rw [ha, hb]; ext x; cases x <;> rfl
      change (if a * b = 1 then _ else _) = (if a = 1 then _ else _) * (if b = 1 then _ else _)
      rw [hab, ha, hb]
      simp only [↓reduceIte, h1ne.symm]
      rw [← ofAdd_add]
      congr 1
  refine ⟨S, ⟨⟨φFun, hφ_one⟩, hφ_mul⟩, fun z => ?_⟩
  rcases zmod2_toAdd_cases z with h0 | h1
  · refine ⟨1, ?_⟩
    change φFun 1 = z
    rw [hφ_one]
    exact Multiplicative.toAdd.injective h0.symm
  · refine ⟨⟨⟨boolNotMap, hnot⟩, Or.inr rfl⟩, ?_⟩
    change (if boolNotMap = 1 then Multiplicative.ofAdd (0 : ZMod 2)
      else Multiplicative.ofAdd 1) = z
    simp only [h1ne.symm, ↓reduceIte]
    exact Multiplicative.toAdd.injective h1.symm

/-- **Base Case (`|Q| = 2`, Krohn–Rhodes):** Every 2-state transformation monoid `T` either
divides `U₂`, or has `ℤ/2ℤ` as a group divisor and divides `ℤ/2ℤ` (if no constant reset is
present) or `Cascade ℤ/2ℤ U₂` (if full). In every case `T` admits a prime decomposition over
`U₂` and simple group divisors of `T`. -/
theorem kr65_two_state_divides_u2_or_z2 {Q : Type} [Fintype Q] (T : TransMonoid Q)
    (hcard : Fintype.card Q = 2) :
    Divides T U2 ∨
      (GroupDivides (Multiplicative (ZMod 2)) T ∧
        (Divides T (cyclicTM 2) ∨ Divides T (Cascade (cyclicTM 2) U2))) := by
  classical
  let e : Q ≃ Bool :=
    (Fintype.equivFinOfCardEq hcard).trans
      { toFun := fun i => i.val == 1
        invFun := fun b => if b then 1 else 0
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun b => by cases b <;> rfl }
  let T' : TransMonoid Bool :=
    { carrier :=
        { carrier := { m' | ∃ m ∈ T.carrier, ∀ b : Bool, m'.toFun b = e (m.toFun (e.symm b)) }
          one_mem' := ⟨1, T.carrier.one_mem, fun b => e.apply_symm_apply b |>.symm⟩
          mul_mem' := by
            rintro f' g' ⟨f, hf, hfeq⟩ ⟨g, hg, hgeq⟩
            refine ⟨f * g, T.carrier.mul_mem hf hg, fun b => ?_⟩
            change g'.toFun (f'.toFun b) = e (g.toFun (f.toFun (e.symm b)))
            rw [hfeq b, hgeq (e (f.toFun (e.symm b))), e.symm_apply_apply] } }
  have hTT' : Divides T T' :=
    Divides.of_equiv e.symm (fun m hm =>
      ⟨⟨fun b => e (m.toFun (e.symm b))⟩, ⟨m, hm, fun _ => rfl⟩,
        fun b => e.symm_apply_apply _⟩)
  have hT'T : Divides T' T :=
    Divides.of_equiv e (by
      rintro m' ⟨m, hm, hmeq⟩
      exact ⟨m, hm, fun q => by rw [hmeq (e q), e.symm_apply_apply]⟩)
  by_cases hnot : boolNotMap ∈ T'.carrier
  · right
    have hz2 : GroupDivides (Multiplicative (ZMod 2)) T :=
      (zmod2_groupDivides_of_boolNot hnot).of_divides hT'T
    refine ⟨hz2, ?_⟩
    by_cases hconst : TransMap.const false ∈ T'.carrier ∨ TransMap.const true ∈ T'.carrier
    · right
      exact hTT'.trans ((Divides.of_le (T₂ := fullTransBool) (fun _ _ => trivial)).trans
        fullTransBool_divides_z2_cascade_u2)
    · left
      have hsub : ∀ m ∈ T'.carrier, m = 1 ∨ m = boolNotMap := by
        intro m hm
        rcases transMap_bool_cases m with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hconst (Or.inl hm))
        · exact False.elim (hconst (Or.inr hm))
        · exact Or.inr rfl
      exact hTT'.trans (boolFlip_divides_z2 T' hsub)
  · left
    have hle : T'.carrier ≤ U2.carrier := by
      intro m hm
      rcases transMap_bool_cases m with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨false, rfl⟩
      · exact Or.inr ⟨true, rfl⟩
      · exact False.elim (hnot hm)
    exact hTT'.trans (Divides.of_le hle)

/-! ## Section 3: Case 1 — Group Composition Series (Kaloujnine–Krasner) -/

/-- **Kaloujnine–Krasner Cascade for a Normal Subgroup:** For any group `G` and normal subgroup
`N ◁ G`, `rightRegular G` divides `Cascade (rightRegular (G ⧸ N)) (rightRegular N)` via the
transversal bijection `(x, n) ↦ n * Quotient.out x`. -/
theorem kr65_normal_subgroup_cascade {G : Type} [Group G] (N : Subgroup G) [N.Normal] :
    Divides (TransMonoid.rightRegular G)
      (Cascade (TransMonoid.rightRegular (G ⧸ N)) (TransMonoid.rightRegular N)) := by
  let s : G ⧸ N → G := Quotient.out
  have hs : ∀ x : G ⧸ N, QuotientGroup.mk (s := N) (s x) = x := fun x => Quotient.out_eq x
  let proj : ↥(Set.univ : Set ((G ⧸ N) × N)) → G := fun p => p.1.2.1 * s p.1.1
  refine ⟨{ dom := Set.univ
            proj := proj
            surj := fun g => ?_
            cover := ?_ }⟩
  · let x : G ⧸ N := QuotientGroup.mk g
    have hmem : g * (s x)⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs x]
      exact mul_inv_cancel x
    refine ⟨⟨(x, ⟨g * (s x)⁻¹, hmem⟩), trivial⟩, ?_⟩
    change (g * (s x)⁻¹) * s x = g
    exact inv_mul_cancel_right g (s x)
  · rintro _ ⟨g, rfl⟩
    let xg : G ⧸ N := QuotientGroup.mk g
    have hhmem : ∀ x : G ⧸ N, s x * g * (s (x * xg))⁻¹ ∈ N := by
      intro x
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, hs x, hs (x * xg)]
      exact mul_inv_cancel (x * xg)
    let h : G ⧸ N → N := fun x => ⟨s x * g * (s (x * xg))⁻¹, hhmem x⟩
    refine ⟨cascadeMap (TransMap.rightMul xg) (fun x => TransMap.rightMul (h x)),
      ⟨TransMap.rightMul xg, ⟨xg, rfl⟩,
        fun x => ⟨TransMap.rightMul (h x), ⟨h x, rfl⟩⟩, rfl⟩,
      fun _ _ => trivial, fun ⟨x, n⟩ _ => ?_⟩
    change (n.1 * (s x * g * (s (x * xg))⁻¹)) * s (x * xg) = (n.1 * s x) * g
    rw [mul_assoc n.1, inv_mul_cancel_right, mul_assoc]

/-- **Case 1 (Group Case — Composition Series):** Every finite group `G` (as `rightRegular G`)
divides a finite cascade consisting strictly of finite simple groups dividing `G`. -/
theorem kr65_group_cascade_simple_factors (G : Type) [Group G] [Fintype G] :
    HasPrimeDecomp (TransMonoid.rightRegular G) (PrimeComp.IsSimpleGroupDividing G) := by
  classical
  have hgen : ∀ n : Nat, ∀ (H : Type) [Group H] [Fintype H],
      Fintype.card H ≤ n →
      HasPrimeDecomp (TransMonoid.rightRegular H) (PrimeComp.IsSimpleGroupDividing H) := by
    intro n
    induction n with
    | zero =>
        intro H _ _ hle
        have hpos := Fintype.card_pos (α := H)
        omega
    | succ n ih =>
        intro H _ _ hle
        by_cases hle1 : Fintype.card H ≤ 1
        · have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp hle1
          exact HasPrimeDecomp.of_subsingleton _ _
        · have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          by_cases hsimp : IsSimpleGroup H
          · exact HasPrimeDecomp.simpleGroup H (MonoidDivides.refl H)
          · have hnot : ¬ ∀ N : Subgroup H, N.Normal → N = ⊥ ∨ N = ⊤ := by
              intro hall
              exact hsimp ⟨hall⟩
            push Not at hnot
            obtain ⟨N, hNnorm, hNneBot, hNneTop⟩ := hnot
            have : N.Normal := hNnorm
            have hcardN_gt : 1 < Fintype.card N := by
              have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNneBot
              exact Fintype.one_lt_card
            have hcardN_lt : Fintype.card N < Fintype.card H := by
              by_contra hge
              have heq : Fintype.card N = Fintype.card H :=
                le_antisymm (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
                  (not_lt.mp hge)
              apply hNneTop
              rw [eq_top_iff]
              intro x _
              have hbij := (Fintype.bijective_iff_injective_and_card
                (Subtype.val : N → H)).mpr ⟨Subtype.val_injective, heq⟩
              obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
              exact hyx ▸ hy
            have hmul : Fintype.card N * N.index = Fintype.card H := by
              simpa [Nat.card_eq_fintype_card] using Subgroup.card_mul_index N
            have hqcard : Fintype.card (H ⧸ N) = N.index := Nat.card_eq_fintype_card.symm
            have hidx_pos : 0 < N.index := Nat.pos_of_ne_zero (by
              intro h0; rw [h0, mul_zero] at hmul
              exact (Fintype.card_pos (α := H)).ne' hmul.symm)
            have hq_lt : Fintype.card (H ⧸ N) < Fintype.card H := by
              rw [hqcard, ← hmul]
              exact lt_mul_of_one_lt_left hidx_pos hcardN_gt
            have hQ : HasPrimeDecomp (TransMonoid.rightRegular (H ⧸ N))
                (PrimeComp.IsSimpleGroupDividing H) :=
              (ih (H ⧸ N) (by omega)).mono (fun c hc => by
                cases c with
                | u2 => exact False.elim hc
                | simpleGroup S instS _ _ =>
                    let _ := instS
                    exact hc.trans (MonoidDivides.ofSurjective (QuotientGroup.mk' N)
                      (QuotientGroup.mk'_surjective N)))
            have hN : HasPrimeDecomp (TransMonoid.rightRegular N)
                (PrimeComp.IsSimpleGroupDividing H) :=
              (ih N (by omega)).mono (fun c hc => by
                cases c with
                | u2 => exact False.elim hc
                | simpleGroup S instS _ _ =>
                    let _ := instS
                    exact hc.trans (MonoidDivides.ofSubmonoid N.toSubmonoid))
            exact (HasPrimeDecomp.cascade hQ hN).of_divides (kr65_normal_subgroup_cascade N)
  exact hgen (Fintype.card G) G le_rfl

/-! ## Section 4: Zeiger Permutation-Reset Cover and Krohn–Rhodes Left-Ideal Splitting -/

/-- The permutation subgroup of a finite transformation monoid `T`: all elements of `T` whose
underlying function `Q → Q` is bijective. -/
def permSubmonoid {Q : Type} (T : TransMonoid Q) : Submonoid T.Elem where
  carrier := { m | Function.Bijective m.1.toFun }
  one_mem' := Function.bijective_id
  mul_mem' := fun ha hb => hb.comp ha

-- For a finite state set `Q`, the permutation submonoid `permSubmonoid T` forms a group.
noncomputable instance permGroupOfTM {Q : Type} [Fintype Q] (T : TransMonoid Q) :
    Group (permSubmonoid T) := by
  classical
  have hinv : ∀ m : permSubmonoid T, ∃ m' : permSubmonoid T, m * m' = 1 ∧ m' * m = 1 := by
    intro m
    obtain ⟨k, hkpos, hkidem⟩ := exists_idempotent_pow m.1
    have hbij : Function.Bijective (m.1 ^ k).1.toFun := by
      have hmem : m.1 ^ k ∈ permSubmonoid T := (permSubmonoid T).pow_mem m.2 k
      exact hmem
    have hpow1 : m.1 ^ k = 1 := by
      apply T.ext_act
      intro q
      have h1 : (m.1 ^ k).1.toFun ((m.1 ^ k).1.toFun q) = (m.1 ^ k).1.toFun q := by
        have := congrArg (fun x : T.Elem => x.1.toFun q) hkidem
        exact this
      exact hbij.1 h1
    let m' : permSubmonoid T := ⟨m.1 ^ (k - 1), (permSubmonoid T).pow_mem m.2 (k - 1)⟩
    refine ⟨m', Subtype.ext ?_, Subtype.ext ?_⟩
    · change m.1 * m.1 ^ (k - 1) = 1
      rw [← pow_succ', show k - 1 + 1 = k by omega, hpow1]
    · change m.1 ^ (k - 1) * m.1 = 1
      rw [← pow_succ, show k - 1 + 1 = k by omega, hpow1]
  exact
    { toMonoid := inferInstance
      inv := fun m => Classical.choose (hinv m)
      inv_mul_cancel := fun m => (Classical.choose_spec (hinv m)).2 }

/-- The permutation-reset transformation monoid associated with `T`: all permutations in `T`
together with all constant reset maps on `Q`. -/
def permResetTM {Q : Type} (T : TransMonoid Q) : TransMonoid Q :=
  TransMonoid.withResets ⟨(permSubmonoid T).map T.carrier.subtype⟩

/-- **Zeiger Permutation-Reset Cover (`kr65_zeiger_perm_reset_cover`):**
For any finite transformation monoid `T` on `Q`, its permutation-reset top `permResetTM T`
(which tracks maximal proper subsets `Q \ {x}` under permutations `Π` and resets `x ↦ y_r ∉ Im r`
under rank-reducing maps `r ∈ R`) divides `Cascade (rightRegular Π) (resetTM Q)`, and every
simple group dividing `Π` divides `T`. -/
theorem kr65_zeiger_perm_reset_cover {Q : Type} [Fintype Q] (T : TransMonoid Q) :
    Divides (permResetTM T)
      (Cascade (TransMonoid.rightRegular (permSubmonoid T)) (TransMonoid.resetTM Q)) ∧
      MonoidDivides (permSubmonoid T) T.Elem := by
  refine ⟨?_, MonoidDivides.ofSubmonoid (permSubmonoid T)⟩
  refine ⟨{ dom := Set.univ
            proj := fun p => p.1.1.1.1.toFun p.1.2
            surj := fun q => ⟨⟨(1, q), trivial⟩, rfl⟩
            cover := ?_ }⟩
  rintro m (⟨p, hp, rfl⟩ | ⟨c, rfl⟩)
  · let gp : permSubmonoid T := ⟨p, hp⟩
    refine ⟨cascadeMap (TransMap.rightMul gp) (fun _ => 1),
      ⟨TransMap.rightMul gp, ⟨gp, rfl⟩, fun _ => 1, rfl⟩,
      fun _ _ => trivial, fun ⟨g, q⟩ _ => rfl⟩
  · refine ⟨cascadeMap 1 (fun g => TransMap.const ((g⁻¹ : permSubmonoid T).1.1.toFun c)),
      ⟨1, ⟨1, TransMap.rightMul_one⟩,
        fun g => ⟨TransMap.const ((g⁻¹ : permSubmonoid T).1.1.toFun c), Or.inr ⟨_, rfl⟩⟩, rfl⟩,
      fun _ _ => trivial, fun ⟨g, q⟩ _ => ?_⟩
    change g.1.1.toFun ((g⁻¹ : permSubmonoid T).1.1.toFun c) = c
    have hmul : (g⁻¹ * g : permSubmonoid T) = 1 := inv_mul_cancel g
    have hact := congrArg (fun x : permSubmonoid T => x.1.1.toFun c) hmul
    exact hact

/-- **Krohn–Rhodes Left-Ideal Cascade (`kr65_left_ideal_cascade`):**
If a monoid `M` decomposes as `M = T ∪ V` where `T` is a submonoid of `M` and `V` is a left ideal
(`∀ m, ∀ v ∈ V, m * v ∈ V`), then letting `V¹ := V ∪ {1}` (a submonoid of `M`),
`rightRegular M` divides `Cascade (withResets (rightRegular T)) (rightRegular V¹)` via
`(t, v) ↦ v * t`. -/
theorem kr65_left_ideal_cascade {M : Type} [Monoid M]
    (T : Submonoid M) (V : Set M) (hV_left : ∀ m : M, ∀ v ∈ V, m * v ∈ V)
    (hcov : ∀ m : M, m ∈ T ∨ m ∈ V) :
    let V1 : Submonoid M :=
      { carrier := V ∪ {1}
        one_mem' := Or.inr rfl
        mul_mem' := by
          rintro a b (ha | rfl) (hb | rfl)
          · exact Or.inl (hV_left a b hb)
          · rw [mul_one]; exact Or.inl ha
          · rw [one_mul]; exact Or.inl hb
          · rw [one_mul]; exact Or.inr rfl }
    Divides (TransMonoid.rightRegular M)
      (Cascade (TransMonoid.withResets (TransMonoid.rightRegular T))
        (TransMonoid.rightRegular V1)) := by
  intro V1
  refine ⟨{ dom := Set.univ
            proj := fun p => p.1.2.1 * p.1.1.1
            surj := fun m => by
              rcases hcov m with hmT | hmV
              · exact ⟨⟨(⟨m, hmT⟩, 1), trivial⟩, one_mul m⟩
              · exact ⟨⟨(1, ⟨m, Or.inl hmV⟩), trivial⟩, mul_one m⟩
            cover := ?_ }⟩
  rintro _ ⟨a, rfl⟩
  rcases hcov a with haT | haV
  · let ta : T := ⟨a, haT⟩
    refine ⟨cascadeMap (TransMap.rightMul ta) (fun _ => 1),
      ⟨TransMap.rightMul ta, Or.inl ⟨ta, rfl⟩, fun _ => 1, rfl⟩,
      fun _ _ => trivial, fun ⟨t, v⟩ _ => ?_⟩
    change v.1 * (t.1 * a) = (v.1 * t.1) * a
    exact (mul_assoc v.1 t.1 a).symm
  · refine ⟨cascadeMap (TransMap.const (1 : T))
        (fun t => TransMap.rightMul (⟨t.1 * a, Or.inl (hV_left t.1 a haV)⟩ : V1)),
      ⟨TransMap.const (1 : T), Or.inr ⟨1, rfl⟩,
        fun t => ⟨TransMap.rightMul ⟨t.1 * a, Or.inl (hV_left t.1 a haV)⟩, ⟨_, rfl⟩⟩, rfl⟩,
      fun _ _ => trivial, fun ⟨t, v⟩ _ => ?_⟩
    change (v.1 * (t.1 * a)) * 1 = (v.1 * t.1) * a
    rw [mul_one, mul_assoc]

/-! ## Section 5: Saturating Counters, Monogenic Monoids, and Left-Simple Ideals -/

/-- The saturating increment step `k ↦ min (k + 1) r` on `Fin (r + 1)`. -/
def satStep (r : Nat) : TransMap (Fin (r + 1)) :=
  ⟨fun k => if h : k.val + 1 ≤ r then ⟨k.val + 1, by omega⟩ else ⟨r, Nat.lt_succ_self r⟩⟩

/-- The `r`-step saturating counter transformation monoid generated by `{satStep r}` on
`Fin (r + 1)`. -/
def satCounterTM (r : Nat) : TransMonoid (Fin (r + 1)) :=
  TransMonoid.ofGenerators {satStep r}

/-- One-step induction: `satCounterTM (r + 1)` divides `Cascade (satCounterTM r) U2`. -/
theorem satCounterTM_succ_divides (r : Nat) :
    Divides (satCounterTM (r + 1)) (Cascade (satCounterTM r) U2) := by
  let dom : Set (Fin (r + 1) × Bool) :=
    { p | p.1.val < r → p.2 = false }
  let proj : dom → Fin (r + 1 + 1) := fun ⟨⟨k, b⟩, _⟩ =>
    if hk : k.val < r then ⟨k.val, by omega⟩
    else if b then ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
    else ⟨r, by omega⟩
  apply divides_of_generators dom proj
  · intro ⟨v, hv⟩
    by_cases hlt : v < r
    · refine ⟨⟨(⟨v, by omega⟩, false), fun _ => rfl⟩, ?_⟩
      simp [proj, hlt]
    · by_cases heq : v = r
      · subst heq
        refine ⟨⟨(⟨v, Nat.lt_succ_self v⟩, false), fun h => False.elim (lt_irrefl v h)⟩, ?_⟩
        simp [proj]
      · have hvr : v = r + 1 := by omega
        subst hvr
        refine ⟨⟨(⟨r, Nat.lt_succ_self r⟩, true), fun h => False.elim (lt_irrefl r h)⟩, ?_⟩
        simp [proj]
  · rintro _ rfl
    let g : Fin (r + 1) → U2.Elem := fun k =>
      if k.val < r then ⟨TransMap.const false, Or.inr ⟨false, rfl⟩⟩
      else ⟨TransMap.const true, Or.inr ⟨true, rfl⟩⟩
    refine ⟨cascadeMap (satStep r) (fun k => (g k).1),
      ⟨satStep r, Submonoid.subset_closure rfl, g, rfl⟩, ?_, ?_⟩
    · rintro ⟨k, b⟩ _ hlt
      change ((satStep r).toFun k).val < r at hlt
      change (g k).1.toFun b = false
      have hklt : k.val < r := by
        by_cases h : k.val + 1 ≤ r
        · omega
        · have hval : ((satStep r).toFun k).val = r := by
            simp only [satStep, h, ↓reduceDIte]
          omega
      simp [g, hklt]
    · rintro ⟨k, b⟩ hdom
      have hproj_val : ∀ (p : dom), (proj p).val =
          if p.1.1.val < r then p.1.1.val else if p.1.2 then r + 1 else r := by
        rintro ⟨⟨k', b'⟩, _⟩; dsimp only [proj]; split_ifs <;> rfl
      have hsat_val : ∀ (n : Nat) (x : Fin (n + 1)),
          ((satStep n).toFun x).val = if x.val + 1 ≤ n then x.val + 1 else n := by
        intro n x; dsimp only [satStep]; split_ifs <;> rfl
      apply Fin.ext
      rw [hsat_val]
      simp only [hproj_val, cascadeMap_toFun]
      rw [hsat_val]
      by_cases hk : k.val < r
      · have hle : k.val + 1 ≤ r := by omega
        have hle1 : k.val + 1 ≤ r + 1 := by omega
        have hgb : (g k).1.toFun b = false := by simp [g, hk]
        simp only [hk, hle, hle1, hgb, ↓reduceIte]
        by_cases hk1 : k.val + 1 < r
        · simp [hk1]
        · have hkeq : k.val + 1 = r := by omega
          simp [hkeq]
      · have hnle : ¬ (k.val + 1 ≤ r) := by omega
        have hgb : (g k).1.toFun b = true := by simp [g, hk]
        simp only [hk, hnle, hgb, lt_irrefl, ↓reduceIte]
        cases b
        · simp
        · have hnr : ¬ (r + 1 + 1 ≤ r + 1) := by omega
          simp [hnr]

/-- Every saturating counter `satCounterTM r` divides a pure `U₂` cascade of length `r`. -/
theorem satCounterTM_divides_u2Cascade (r : Nat) :
    HasPrimeDecomp (satCounterTM r) PrimeComp.IsU2Only := by
  induction r with
  | zero =>
      have : Subsingleton (Fin 1) := inferInstance
      exact HasPrimeDecomp.of_subsingleton _ _
  | succ r ih =>
      exact (HasPrimeDecomp.cascade ih (HasPrimeDecomp.u2 trivial)).of_divides
        (satCounterTM_succ_divides r)

/-- **Monogenic Monoid Cascade (`kr65_monogenic_cascade`):**
Every finite monoid `M` generated by a single element `a` (`∀ m : M, ∃ k : Nat, a ^ k = m`)
divides `Cascade (satCounterTM r) (rightRegular G)` for a local subgroup `G` of `M`. -/
theorem kr65_monogenic_cascade {M : Type} [Monoid M] [Fintype M] (a : M)
    (hgen : ∀ m : M, ∃ k : Nat, a ^ k = m) :
    ∃ (r : Nat) (H : LocalSubgroup M),
      Divides (TransMonoid.rightRegular M)
        (Cascade (satCounterTM r) (TransMonoid.rightRegular H.Elem)) := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : Nat => a ^ (n + 1))
  have hord : ∃ r d : Nat, 0 < r ∧ 0 < d ∧ a ^ (r + d) = a ^ r := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i + 1, j - i, Nat.succ_pos i, Nat.sub_pos_of_lt hlt, by
        rw [show i + 1 + (j - i) = j + 1 by omega]; exact heq.symm⟩
    · exact ⟨j + 1, i - j, Nat.succ_pos j, Nat.sub_pos_of_lt hgt, by
        rw [show j + 1 + (i - j) = i + 1 by omega]; exact heq⟩
  obtain ⟨r, d, hrpos, hdpos, hper⟩ := hord
  have hshift : ∀ m : Nat, r ≤ m → a ^ (m + d) = a ^ m := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    calc a ^ (r + t + d) = a ^ (r + d + t) := by congr 1; omega
      _ = a ^ (r + d) * a ^ t := pow_add a (r + d) t
      _ = a ^ r * a ^ t := by rw [hper]
      _ = a ^ (r + t) := (pow_add a r t).symm
  have hmul_d : ∀ (t m : Nat), r ≤ m → a ^ (m + t * d) = a ^ m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
        intro m hm
        rw [show m + (t + 1) * d = (m + t * d) + d by ring,
          hshift (m + t * d) (le_trans hm (Nat.le_add_right m _)), ih m hm]
  let e : M := a ^ (r * d)
  have hrd : r ≤ r * d := Nat.le_mul_of_pos_right r hdpos
  have he_mul : ∀ m : Nat, r ≤ m → a ^ m * e = a ^ m := fun m hm => by
    rw [← pow_add]; exact hmul_d r m hm
  have hmul_e : ∀ m : Nat, r ≤ m → e * a ^ m = a ^ m := fun m hm => by
    rw [← pow_add, add_comm]; exact hmul_d r m hm
  let H : LocalSubgroup M :=
    { carrier := { x | ∃ m : Nat, r ≤ m ∧ a ^ m = x }
      idElem := e
      id_mem := ⟨r * d, hrd, rfl⟩
      mul_mem := by
        rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
        exact ⟨m₁ + m₂, le_trans hm₁ (Nat.le_add_right m₁ m₂), pow_add a m₁ m₂⟩
      id_mul := by
        rintro _ ⟨m, hm, rfl⟩; exact hmul_e m hm
      mul_id := by
        rintro _ ⟨m, hm, rfl⟩; exact he_mul m hm
      exists_inv := by
        rintro _ ⟨m, hm, rfl⟩
        let q := (m + r) / d + 1
        let s := q * d - m
        have hlt : m + r < q * d := by
          have hmod := Nat.div_add_mod (m + r) d
          have hltm := Nat.mod_lt (m + r) hdpos
          have hq : q * d = (m + r) / d * d + d := Nat.succ_mul ((m + r) / d) d
          rw [hq, Nat.mul_comm ((m + r) / d) d]
          omega
        have hrs : r ≤ s := by omega
        have hms : m + s = q * d := by omega
        have hqd_ge : r ≤ q * d := by omega
        have hpow_qd : a ^ (q * d) = e := by
          have h1 : a ^ (r * d + q * d) = a ^ (r * d) := hmul_d q (r * d) hrd
          have h2 : a ^ (q * d + r * d) = a ^ (q * d) := hmul_d r (q * d) hqd_ge
          rw [add_comm] at h2
          exact h2.symm.trans h1
        refine ⟨a ^ s, ⟨s, hrs, rfl⟩, ?_, ?_⟩
        · rw [← pow_add, hms, hpow_qd]
        · rw [← pow_add, add_comm, hms, hpow_qd] }
  let _ : Group H.Elem := LocalSubgroup.instGroup H
  refine ⟨r, H, ?_⟩
  have hgenTM : (TransMonoid.rightRegular M).carrier =
      (TransMonoid.ofGenerators {TransMap.rightMul a}).carrier := by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      obtain ⟨k, rfl⟩ := hgen m
      have hpow : TransMap.rightMul (a ^ k) = (TransMap.rightMul a) ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, TransMap.rightMul_mul, ih]
      rw [hpow]
      exact (Submonoid.closure {TransMap.rightMul a}).pow_mem
        (Submonoid.subset_closure rfl) k
    · exact Submonoid.closure_le.mpr (by rintro _ rfl; exact ⟨a, rfl⟩)
  have hdiv_gen : Divides (TransMonoid.ofGenerators {TransMap.rightMul a})
      (Cascade (satCounterTM r) (TransMonoid.rightRegular H.Elem)) := by
    let ePow (k : Nat) : H.Elem :=
      ⟨e * a ^ k, ⟨r * d + k, le_trans hrd (Nat.le_add_right _ _), pow_add a (r * d) k⟩⟩
    let dom : Set (Fin (r + 1) × H.Elem) :=
      { p | p.1.val < r → p.2 = ePow p.1.val }
    let proj : dom → M := fun ⟨⟨k, g⟩, _⟩ =>
      if k.val < r then a ^ k.val else g.1
    apply divides_of_generators dom proj
    · intro m
      obtain ⟨k, rfl⟩ := hgen m
      by_cases hk : k < r
      · refine ⟨⟨(⟨k, by omega⟩, ePow k), fun _ => rfl⟩, ?_⟩
        simp [proj, hk]
      · refine ⟨⟨(⟨r, Nat.lt_succ_self r⟩, ⟨a ^ k, ⟨k, by omega, rfl⟩⟩),
          fun h => False.elim (lt_irrefl r h)⟩, ?_⟩
        simp [proj]
    · rintro _ rfl
      let ea : H.Elem := ePow 1
      refine ⟨cascadeMap (satStep r) (fun _ => TransMap.rightMul ea),
        ⟨satStep r, Submonoid.subset_closure rfl,
          fun _ => ⟨TransMap.rightMul ea, ⟨ea, rfl⟩⟩, rfl⟩, ?_, ?_⟩
      · rintro ⟨k, g⟩ hdom hlt
        change ((satStep r).toFun k).val < r at hlt
        have hklt : k.val < r := by
          by_cases h : k.val + 1 ≤ r
          · omega
          · have hval : ((satStep r).toFun k).val = r := by
              simp only [satStep, h, ↓reduceDIte]
            omega
        have hstep : ((satStep r).toFun k).val = k.val + 1 := by
          have hle : k.val + 1 ≤ r := by omega
          simp only [satStep, hle, ↓reduceDIte]
        have hg_eq : g = ePow k.val := hdom hklt
        rw [hg_eq]
        apply Subtype.ext
        change (e * a ^ k.val) * (e * a ^ 1) = e * a ^ ((satStep r).toFun k).val
        have hcomm : a ^ k.val * e = e * a ^ k.val := by simp only [e, ← pow_add, add_comm]
        calc (e * a ^ k.val) * (e * a ^ 1)
            = e * (a ^ k.val * e) * a := by rw [pow_one]; simp only [mul_assoc]
          _ = (e * e) * (a ^ k.val * a) := by rw [hcomm]; simp only [mul_assoc]
          _ = e * a ^ (k.val + 1) := by rw [he_mul (r * d) hrd, pow_succ]
          _ = e * a ^ ((satStep r).toFun k).val := by rw [hstep]
      · rintro ⟨k, g⟩ hdom
        by_cases hk : k.val < r
        · have hstep : ((satStep r).toFun k).val = k.val + 1 := by
            have hle : k.val + 1 ≤ r := by omega
            simp only [satStep, hle, ↓reduceDIte]
          by_cases hk1 : k.val + 1 < r
          · change (if ((satStep r).toFun k).val < r then a ^ ((satStep r).toFun k).val
              else (g * ea).1) = (if k.val < r then a ^ k.val else g.1) * a
            simp only [hk, hstep, hk1, ↓reduceIte, pow_succ]
          · have hkeq : k.val + 1 = r := by omega
            change (if ((satStep r).toFun k).val < r then a ^ ((satStep r).toFun k).val
              else (g * ea).1) = (if k.val < r then a ^ k.val else g.1) * a
            simp only [hk, hstep, hkeq, lt_irrefl, ↓reduceIte]
            have hg_eq : g = ePow k.val := hdom hk
            rw [hg_eq]
            change (e * a ^ k.val) * (e * a ^ 1) = a ^ k.val * a
            have hcomm : a ^ k.val * e = e * a ^ k.val := by simp only [e, ← pow_add, add_comm]
            calc (e * a ^ k.val) * (e * a ^ 1)
                = e * (a ^ k.val * e) * a := by rw [pow_one]; simp only [mul_assoc]
              _ = (e * e) * (a ^ k.val * a) := by rw [hcomm]; simp only [mul_assoc]
              _ = e * a ^ r := by rw [he_mul (r * d) hrd, ← pow_succ, hkeq]
              _ = a ^ r := hmul_e r le_rfl
              _ = a ^ (k.val + 1) := congrArg (a ^ ·) hkeq.symm
              _ = a ^ k.val * a := pow_succ a k.val
        · have hkr : k.val = r := by omega
          have hstep : ((satStep r).toFun k).val = r := by simp [satStep, hkr]
          change (if ((satStep r).toFun k).val < r then a ^ ((satStep r).toFun k).val
            else (g * ea).1) = (if k.val < r then a ^ k.val else g.1) * a
          simp only [hk, hstep, lt_irrefl, ↓reduceIte]
          rcases g.2 with ⟨m, hm, hmg⟩
          change g.1 * (e * a ^ 1) = g.1 * a
          rw [pow_one, ← mul_assoc, ← hmg, he_mul m hm]
  exact (Divides.of_le (le_of_eq hgenTM)).trans hdiv_gen

/-- **Left-Simple Non-Unit Ideal Cascade (`kr65_left_simple_ideal_cascade`):**
Suppose `M` is a finite monoid whose only unit is `1` and whose nonempty non-unit ideal
`I = M \ {1}` is left-simple (`∀ x ∈ I, ∀ y ∈ I, ∃ z ∈ I, z * x = y`). Then `I ≃ L₀ × G` for
a nonempty subset `L₀ ⊆ I` and a local subgroup `G` of `M`, and `rightRegular M` divides
`Cascade (Cascade U2 (resetTM L₀)) (withResets (rightRegular G))`. -/
theorem kr65_left_simple_ideal_cascade {M : Type} [Monoid M] [Fintype M]
    (hU1 : ∀ u : M, IsUnit u → u = 1)
    (hIne : ∃ a : M, ¬ IsUnit a)
    (hI_ideal : ∀ m x : M, ¬ IsUnit x → ¬ IsUnit (m * x))
    (hI_right : ∀ x m : M, ¬ IsUnit x → ¬ IsUnit (x * m))
    (hI_ls : ∀ x y : M, ¬ IsUnit x → ¬ IsUnit y → ∃ z : M, ¬ IsUnit z ∧ z * x = y) :
    ∃ (L₀ : Type) (_ : Fintype L₀) (H : LocalSubgroup M),
      Divides (TransMonoid.rightRegular M)
        (Cascade (Cascade U2 (TransMonoid.resetTM L₀))
          (TransMonoid.withResets (TransMonoid.rightRegular H.Elem))) := by
  classical
  obtain ⟨a, ha⟩ := hIne
  obtain ⟨k, hkpos, hkidem⟩ := exists_idempotent_pow a
  let e : M := a ^ k
  have heI : ¬ IsUnit e := by
    cases k with
    | zero => omega
    | succ k =>
        rw [show e = a ^ k * a from pow_succ a k]
        exact hI_ideal (a ^ k) a ha
  have hI_pow_ls : ∀ n : Nat, 0 < n → ∀ y : M, ¬ IsUnit y → ∃ z : M, ¬ IsUnit z ∧ z * a ^ n = y := by
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
        induction n with
        | zero => intro y hy; simpa using hI_ls a y ha hy
        | succ n ih =>
            intro y hy
            obtain ⟨w, hw, hwa⟩ := hI_ls a y ha hy
            obtain ⟨z, hz, hzw⟩ := ih (Nat.succ_pos n) w hw
            exact ⟨z, hz, by rw [pow_succ, ← mul_assoc, hzw, hwa]⟩
  have hmul_e : ∀ x : M, ¬ IsUnit x → x * e = x := by
    intro x hx
    obtain ⟨z, _, hze⟩ := hI_pow_ls k hkpos x hx
    rw [← hze, mul_assoc, hkidem]
  let H : LocalSubgroup M :=
    { carrier := { g | ¬ IsUnit g ∧ e * g = g }
      idElem := e
      id_mem := ⟨heI, hkidem⟩
      mul_mem := by
        rintro x y ⟨hx, hex⟩ ⟨hy, _⟩
        exact ⟨hI_ideal x y hy, by rw [← mul_assoc, hex]⟩
      id_mul := fun h => h.2
      mul_id := fun h => hmul_e _ h.1
      exists_inv := by
        rintro g ⟨hgI, heg⟩
        obtain ⟨y, hyI, hyg⟩ := hI_ls g e hgI heI
        let g' : M := e * y
        have hg'I : ¬ IsUnit g' := hI_ideal e y hyI
        have heg' : e * g' = g' := by rw [← mul_assoc, hkidem]
        have hg'g : g' * g = e := by rw [mul_assoc, hyg, hkidem]
        obtain ⟨y₂, hy₂I, hy₂g'⟩ := hI_ls g' e hg'I heI
        let g'' : M := e * y₂
        have hg''g' : g'' * g' = e := by rw [mul_assoc, hy₂g', hkidem]
        have hgg' : g * g' = e := by
          calc g * g' = (e * g) * g' := by rw [heg]
            _ = e * (g * g') := mul_assoc e g g'
            _ = (g'' * g') * (g * g') := by rw [hg''g']
            _ = g'' * ((g' * g) * g') := by simp only [mul_assoc]
            _ = g'' * (e * g') := by rw [hg'g]
            _ = g'' * g' := by rw [heg']
            _ = e := hg''g'
        exact ⟨g', ⟨hg'I, heg'⟩, hgg', hg'g⟩ }
  let _ : Group H.Elem := LocalSubgroup.instGroup H
  let L₀ : Type := { l : M // ¬ IsUnit l ∧ e * l = e }
  have hdecomp : ∀ x : M, ¬ IsUnit x → ∃ (l : L₀) (g : H.Elem), l.1 * g.1 = x := by
    intro x hx
    let g : H.Elem := ⟨e * x, ⟨hI_ideal e x hx, by rw [← mul_assoc, hkidem]⟩⟩
    let ginv : H.Elem := g⁻¹
    have hginv_mul : ginv.1 * g.1 = e := congrArg Subtype.val (inv_mul_cancel g)
    have hmul_ginv : g.1 * ginv.1 = e := congrArg Subtype.val (mul_inv_cancel g)
    let l : L₀ := ⟨x * ginv.1, ⟨hI_right x ginv.1 hx, by
      calc e * (x * ginv.1) = (e * x) * ginv.1 := (mul_assoc e x ginv.1).symm
        _ = g.1 * ginv.1 := rfl
        _ = e := hmul_ginv⟩⟩
    refine ⟨l, g, ?_⟩
    change (x * ginv.1) * g.1 = x
    rw [mul_assoc, hginv_mul, hmul_e x hx]
  have hlg_mul : ∀ (l₁ l₂ : L₀) (g₁ g₂ : H.Elem),
      (l₁.1 * g₁.1) * (l₂.1 * g₂.1) = l₁.1 * (g₁ * g₂).1 := by
    intro l₁ l₂ g₁ g₂
    have hg₁l₂ : g₁.1 * l₂.1 = g₁.1 := by
      calc g₁.1 * l₂.1 = (g₁.1 * e) * l₂.1 := by rw [hmul_e g₁.1 g₁.2.1]
        _ = g₁.1 * (e * l₂.1) := mul_assoc _ _ _
        _ = g₁.1 * e := by rw [l₂.2.2]
        _ = g₁.1 := hmul_e g₁.1 g₁.2.1
    calc (l₁.1 * g₁.1) * (l₂.1 * g₂.1)
        = l₁.1 * ((g₁.1 * l₂.1) * g₂.1) := by simp only [mul_assoc]
      _ = l₁.1 * (g₁.1 * g₂.1) := by rw [hg₁l₂]
  refine ⟨L₀, inferInstance, H, ?_⟩
  let l_e : L₀ := ⟨e, ⟨heI, hkidem⟩⟩
  let proj : ↥(Set.univ : Set ((Bool × L₀) × H.Elem)) → M := fun p =>
    if p.1.1.1 then p.1.1.2.1 * p.1.2.1 else 1
  refine ⟨{ dom := Set.univ
            proj := proj
            surj := fun m => by
              by_cases hu : IsUnit m
              · exact ⟨⟨((false, l_e), 1), trivial⟩, (hU1 m hu).symm⟩
              · obtain ⟨l, g, hlg⟩ := hdecomp m hu
                exact ⟨⟨((true, l), g), trivial⟩, hlg⟩
            cover := ?_ }⟩
  rintro _ ⟨m, rfl⟩
  by_cases hu : IsUnit m
  · have hm1 : m = 1 := hU1 m hu
    subst hm1
    exact ⟨1, Submonoid.one_mem _, fun _ _ => trivial, fun _ _ => (mul_one _).symm⟩
  · obtain ⟨l₀, g₀, hm_eq⟩ := hdecomp m hu
    let f12 : TransMap (Bool × L₀) :=
      cascadeMap (TransMap.const true)
        (fun b => if b then 1 else TransMap.const l₀)
    have hf12_mem : f12 ∈ (Cascade U2 (TransMonoid.resetTM L₀)).carrier :=
      ⟨TransMap.const true, Or.inr ⟨true, rfl⟩,
        fun b => if b then 1 else ⟨TransMap.const l₀, Or.inr ⟨l₀, rfl⟩⟩, by
          ext ⟨b, l⟩ <;> cases b <;> rfl⟩
    let g3 : Bool × L₀ → (TransMonoid.withResets (TransMonoid.rightRegular H.Elem)).Elem :=
      fun p => if p.1 then ⟨TransMap.rightMul g₀, Or.inl ⟨g₀, rfl⟩⟩
        else ⟨TransMap.const g₀, Or.inr ⟨g₀, rfl⟩⟩
    refine ⟨cascadeMap f12 (fun p => (g3 p).1), ⟨f12, hf12_mem, g3, rfl⟩,
      fun _ _ => trivial, fun ⟨⟨b, l⟩, g⟩ _ => ?_⟩
    cases b
    · change l₀.1 * g₀.1 = 1 * m
      rw [one_mul, hm_eq]
    · change l.1 * (g * g₀).1 = (l.1 * g.1) * m
      rw [← hm_eq, hlg_mul l l₀ g g₀]

/-! ## Section 6: Exhaustive Krohn–Rhodes Inductive Step -/

/-- In a finite monoid, any product that is a unit has both factors units, so the non-units form
a two-sided ideal. -/
theorem isUnit_of_mul_isUnit_finite {M : Type} [Monoid M] [Finite M] {a b : M}
    (h : IsUnit (a * b)) : IsUnit a ∧ IsUnit b := by
  obtain ⟨u, hu⟩ := h
  have ha_inj : Function.Injective (fun x : M => x * a) := by
    intro x y hxy
    change x * a = y * a at hxy
    have h1 : x * (a * b) = y * (a * b) := by rw [← mul_assoc, ← mul_assoc, hxy]
    have h2 : x * (a * b) * (u⁻¹ : Mˣ).1 = y * (a * b) * (u⁻¹ : Mˣ).1 := congrArg (· * _) h1
    simpa [← hu, mul_assoc] using h2
  have ha_surj : Function.Surjective (fun x : M => x * a) := Finite.injective_iff_surjective.mp ha_inj
  obtain ⟨la, hla⟩ := ha_surj 1
  have ha_unit : IsUnit a := ⟨⟨a, b * (u⁻¹ : Mˣ).1,
    by rw [← mul_assoc, ← hu, Units.mul_inv],
    by calc b * (u⁻¹ : Mˣ).1 * a = 1 * (b * (u⁻¹ : Mˣ).1 * a) := (one_mul _).symm
        _ = (la * a) * (b * (u⁻¹ : Mˣ).1 * a) := by rw [← hla]
        _ = la * (a * b * (u⁻¹ : Mˣ).1) * a := by simp only [mul_assoc]
        _ = la * a := by rw [← hu, Units.mul_inv, mul_one]
        _ = 1 := hla⟩, rfl⟩
  have hb_inj : Function.Injective (fun x : M => b * x) := by
    intro x y hxy
    change b * x = b * y at hxy
    have h1 : (a * b) * x = (a * b) * y := by rw [mul_assoc, mul_assoc, hxy]
    have h2 : (u⁻¹ : Mˣ).1 * ((a * b) * x) = (u⁻¹ : Mˣ).1 * ((a * b) * y) := congrArg (_ * ·) h1
    simpa [← hu, ← mul_assoc] using h2
  have hb_surj : Function.Surjective (fun x : M => b * x) := Finite.injective_iff_surjective.mp hb_inj
  obtain ⟨rb, hrb⟩ := hb_surj 1
  have hb_unit : IsUnit b := ⟨⟨b, (u⁻¹ : Mˣ).1 * a,
    by calc b * ((u⁻¹ : Mˣ).1 * a) = b * ((u⁻¹ : Mˣ).1 * a) * 1 := (mul_one _).symm
        _ = b * ((u⁻¹ : Mˣ).1 * a) * (b * rb) := by rw [← hrb]
        _ = b * ((u⁻¹ : Mˣ).1 * (a * b)) * rb := by simp only [mul_assoc]
        _ = b * rb := by rw [← hu, Units.inv_mul, mul_one]
        _ = 1 := hrb,
    by rw [mul_assoc, ← hu, Units.inv_mul]⟩, rfl⟩
  exact ⟨ha_unit, hb_unit⟩

/-- Strict cardinality bound for any proper submonoid of a finite monoid. -/
theorem card_submonoid_lt_of_not_mem {M : Type} [Monoid M] [Fintype M]
    (S : Submonoid M) [DecidablePred (· ∈ S)] {x : M} (hx : x ∉ S) :
    Fintype.card S < Fintype.card M := by
  have hle : Fintype.card S ≤ Fintype.card M :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine lt_of_le_of_ne hle fun heq => hx ?_
  have hbij := (Fintype.bijective_iff_injective_and_card (Subtype.val : S → M)).mpr
    ⟨Subtype.val_injective, heq⟩
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
  exact hyx ▸ hy

/-- **Krohn–Rhodes Inductive Step (`kr65_inductive_step`):**
Given the induction hypothesis for all strictly smaller finite monoids, every finite monoid `M`
admits a prime cascade decomposition `HasPrimeDecomp (rightRegular M) (PrimeComp.ValidForMonoid M)`
using only `U₂` and finite simple groups dividing `M`. -/
theorem kr65_inductive_step (M : Type) [Monoid M] [Fintype M]
    (ih : ∀ (N : Type) [Monoid N] [Fintype N], Fintype.card N < Fintype.card M →
      HasPrimeDecomp (TransMonoid.rightRegular N) (PrimeComp.ValidForMonoid N)) :
    HasPrimeDecomp (TransMonoid.rightRegular M) (PrimeComp.ValidForMonoid M) := by
  classical
  -- Helper: apply IH to a proper submonoid `S` of `M`.
  have ih_sub : ∀ (S : Submonoid M), (∃ x : M, x ∉ S) →
      HasPrimeDecomp (TransMonoid.rightRegular S) (PrimeComp.ValidForMonoid M) := by
    intro S ⟨x, hx⟩
    exact (ih S (card_submonoid_lt_of_not_mem S hx)).mono (fun c hc => by
      cases c with
      | u2 => trivial
      | simpleGroup G instG _ _ =>
          let _ := instG
          exact hc.trans (MonoidDivides.ofSubmonoid S))
  -- Helper: apply left-ideal splitting when both `T` and `V ∪ {1}` are proper submonoids.
  have split_left_ideal : ∀ (T : Submonoid M) (V : Set M),
      (∀ m : M, ∀ v ∈ V, m * v ∈ V) →
      (∀ m : M, m ∈ T ∨ m ∈ V) →
      (∃ x : M, x ∉ T) →
      (∃ y : M, y ∉ V ∧ y ≠ 1) →
      HasPrimeDecomp (TransMonoid.rightRegular M) (PrimeComp.ValidForMonoid M) := by
    intro T V hV_left hcov hxT ⟨y, hyV, hy1⟩
    let V1 : Submonoid M :=
      { carrier := V ∪ {1}
        one_mem' := Or.inr rfl
        mul_mem' := by
          rintro a b (ha | rfl) (hb | rfl)
          · exact Or.inl (hV_left a b hb)
          · rw [mul_one]; exact Or.inl ha
          · rw [one_mul]; exact Or.inl hb
          · rw [one_mul]; exact Or.inr rfl }
    have hyV1 : y ∉ V1 := by
      rintro (h | h)
      · exact hyV h
      · exact hy1 h
    have hT := (ih_sub T hxT).withResets trivial
    have hV1 := ih_sub V1 ⟨y, hyV1⟩
    exact (HasPrimeDecomp.cascade hT hV1).of_divides
      (kr65_left_ideal_cascade T V hV_left hcov)
  -- Non-units form a two-sided ideal.
  have hI_left : ∀ m x : M, ¬ IsUnit x → ¬ IsUnit (m * x) := fun m x hx hmx =>
    hx (isUnit_of_mul_isUnit_finite hmx).2
  have hI_right : ∀ x m : M, ¬ IsUnit x → ¬ IsUnit (x * m) := fun x m hx hxm =>
    hx (isUnit_of_mul_isUnit_finite hxm).1
  -- Case 1: `M` is a group (every element is a unit).
  by_cases hgrp : ∀ m : M, IsUnit m
  · let e : M ≃* Mˣ :=
      { toFun := fun m => (hgrp m).unit
        invFun := fun u => u.1
        left_inv := fun m => (hgrp m).unit_spec
        right_inv := fun u => Units.ext (hgrp u.1).unit_spec
        map_mul' := fun a b => Units.ext (by simp) }
    have hG : HasPrimeDecomp (TransMonoid.rightRegular Mˣ) (PrimeComp.ValidForMonoid M) :=
      (kr65_group_cascade_simple_factors Mˣ).mono (fun c hc => by
        cases c with
        | u2 => exact False.elim hc
        | simpleGroup S instS _ _ =>
            let _ := instS
            exact MonoidDivides.trans hc (MonoidDivides.ofMulEquiv e.symm))
    exact hG.of_divides ((monoidDivides_iff_divides_rightRegular M Mˣ).mp
      (MonoidDivides.ofMulEquiv e))
  -- Now `I = {x | ¬ IsUnit x}` is nonempty.
  push Not at hgrp
  obtain ⟨a₀, ha₀⟩ := hgrp
  -- Case 2: There is a non-trivial unit `u ≠ 1`.
  by_cases hU2 : ∃ u : M, IsUnit u ∧ u ≠ 1
  · obtain ⟨u, hu, hu1⟩ := hU2
    let Usub : Submonoid M :=
      { carrier := { x | IsUnit x }
        one_mem' := isUnit_one
        mul_mem' := fun hx hy => hx.mul hy }
    exact split_left_ideal Usub { x | ¬ IsUnit x } hI_left
      (fun m => em (IsUnit m)) ⟨a₀, ha₀⟩ ⟨u, not_not.mpr hu, hu1⟩
  -- Case 3: `U = {1}` (the only unit is `1`).
  have hU1 : ∀ u : M, IsUnit u → u = 1 := by
    intro u hu
    by_contra hne
    exact hU2 ⟨u, hu, hne⟩
  let I : Set M := { x | ¬ IsUnit x }
  let L : Set M := { x | ¬ IsUnit x ∧ ∀ y : M, ¬ IsUnit y → ∃ m : M, m * x = y }
  -- Subcase 3a: `L` is empty (no element of `I` generates all of `I` as a left ideal).
  by_cases hLne : ∃ a : M, a ∈ L
  · -- `L` is nonempty.
    -- Subcase 3b: Some `a ∈ L` satisfies `a ∉ I * a`.
    by_cases hgen_strict : ∃ a ∈ L, ¬ ∃ z : M, ¬ IsUnit z ∧ z * a = a
    · obtain ⟨a, ⟨haI, haL⟩, ha_nIa⟩ := hgen_strict
      let A : Submonoid M := Submonoid.powers a
      by_cases hAtop : ∀ m : M, m ∈ A
      · -- Subcase 3b-i: `M` is monogenic, generated by `a`.
        obtain ⟨r, H, hdiv⟩ := kr65_monogenic_cascade a (fun m => hAtop m)
        have hsat : HasPrimeDecomp (satCounterTM r) (PrimeComp.ValidForMonoid M) :=
          (satCounterTM_divides_u2Cascade r).mono (fun c hc => by
            cases c with
            | u2 => trivial
            | simpleGroup _ _ _ _ => exact False.elim hc)
        have hH : HasPrimeDecomp (TransMonoid.rightRegular H.Elem)
            (PrimeComp.ValidForMonoid M) :=
          (kr65_group_cascade_simple_factors H.Elem).mono (fun c hc => by
            cases c with
            | u2 => exact False.elim hc
            | simpleGroup S instS _ _ =>
                let _ := instS
                exact hc.trans H.monoidDivides)
        exact (HasPrimeDecomp.cascade hsat hH).of_divides hdiv
      · -- Subcase 3b-ii: `B = M \ A` is nonempty; split via `A` and `M * B`.
        push Not at hAtop
        obtain ⟨b₀, hb₀⟩ := hAtop
        let V : Set M := { v | ∃ m b : M, b ∉ A ∧ m * b = v }
        have hV_left : ∀ m : M, ∀ v ∈ V, m * v ∈ V := by
          rintro m _ ⟨m', b, hb, rfl⟩
          exact ⟨m * m', b, hb, mul_assoc m m' b⟩
        have hcov : ∀ m : M, m ∈ A ∨ m ∈ V := by
          intro m
          by_cases hm : m ∈ A
          · exact Or.inl hm
          · exact Or.inr ⟨1, m, hm, one_mul m⟩
        have ha_not_V : a ∉ V := by
          rintro ⟨m, b, hb, hmb⟩
          by_cases hmU : IsUnit m
          · rw [hU1 m hmU, one_mul] at hmb
            exact hb (hmb ▸ Submonoid.mem_powers a)
          · have hbI : ¬ IsUnit b := fun hbu => hb (hU1 b hbu ▸ A.one_mem)
            obtain ⟨z, hza⟩ := haL b hbI
            refine ha_nIa ⟨m * z, hI_right m z hmU, ?_⟩
            rw [mul_assoc, hza, hmb]
        have ha_ne1 : a ≠ 1 := fun h => haI (h ▸ isUnit_one)
        exact split_left_ideal A V hV_left hcov ⟨b₀, hb₀⟩ ⟨a, ha_not_V, ha_ne1⟩
    · -- Every `x ∈ L` satisfies `∃ z ∈ I, z * x = x`, hence `I * x = I`!
      have hL_Ix : ∀ x ∈ L, ∀ y : M, ¬ IsUnit y → ∃ z : M, ¬ IsUnit z ∧ z * x = y := by
        intro x hxL y hyI
        have hxIa : ∃ w : M, ¬ IsUnit w ∧ w * x = x := by
          by_contra hnot
          exact hgen_strict ⟨x, hxL, hnot⟩
        obtain ⟨w, hwI, hwx⟩ := hxIa
        obtain ⟨m, hmx⟩ := hxL.2 y hyI
        exact ⟨m * w, hI_left m w hwI, by rw [mul_assoc, hwx, hmx]⟩
      -- Subcase 3c: `K = I \ L` is nonempty; split via `T = {1} ∪ L` and `V = K`.
      by_cases hKne : ∃ b : M, ¬ IsUnit b ∧ b ∉ L
      · obtain ⟨b₀, hb₀I, hb₀nL⟩ := hKne
        obtain ⟨a, haL⟩ := hLne
        let Tsub : Submonoid M :=
          { carrier := { x | x = 1 ∨ x ∈ L }
            one_mem' := Or.inl rfl
            mul_mem' := by
              rintro x y (rfl | hxL) (rfl | hyL)
              · exact Or.inl (one_mul 1)
              · rw [one_mul]; exact Or.inr hyL
              · rw [mul_one]; exact Or.inr hxL
              · right
                refine ⟨hI_left x y hyL.1, fun w hw => ?_⟩
                obtain ⟨z, hzI, hzy⟩ := hL_Ix y hyL w hw
                obtain ⟨m, hmx⟩ := hxL.2 z hzI
                exact ⟨m, by rw [← mul_assoc, hmx, hzy]⟩ }
        let K : Set M := { x | ¬ IsUnit x ∧ x ∉ L }
        have hK_left : ∀ m : M, ∀ v ∈ K, m * v ∈ K := by
          rintro m v ⟨hvI, hvnL⟩
          refine ⟨hI_left m v hvI, fun hmvL => hvnL ⟨hvI, fun y hy => ?_⟩⟩
          obtain ⟨z, hzm⟩ := hmvL.2 y hy
          exact ⟨z * m, by rw [mul_assoc, hzm]⟩
        have hcov : ∀ m : M, m ∈ Tsub ∨ m ∈ K := by
          intro m
          by_cases hmU : IsUnit m
          · exact Or.inl (Or.inl (hU1 m hmU))
          · by_cases hmL : m ∈ L
            · exact Or.inl (Or.inr hmL)
            · exact Or.inr ⟨hmU, hmL⟩
        have ha_ne1 : a ≠ 1 := fun h => haL.1 (h ▸ isUnit_one)
        exact split_left_ideal Tsub K hK_left hcov
          ⟨b₀, by rintro (rfl | h); exact hb₀I isUnit_one; exact hb₀nL h⟩
          ⟨a, fun h => h.2 haL, ha_ne1⟩
      · -- Subcase 3d: `K = ∅`, so `I = L` and `I` is a left-simple semigroup!
        have hI_ls : ∀ x y : M, ¬ IsUnit x → ¬ IsUnit y → ∃ z : M, ¬ IsUnit z ∧ z * x = y := by
          intro x y hxI hyI
          have hxL : x ∈ L := by
            by_contra hnot
            exact hKne ⟨x, hxI, hnot⟩
          exact hL_Ix x hxL y hyI
        obtain ⟨L₀, _, H, hdiv⟩ :=
          kr65_left_simple_ideal_cascade hU1 ⟨a₀, ha₀⟩ hI_left hI_right hI_ls
        have hH : HasPrimeDecomp (TransMonoid.rightRegular H.Elem)
            (PrimeComp.ValidForMonoid M) :=
          (kr65_group_cascade_simple_factors H.Elem).mono (fun c hc => by
            cases c with
            | u2 => exact False.elim hc
            | simpleGroup S instS _ _ =>
                let _ := instS
                exact hc.trans H.monoidDivides)
        exact (HasPrimeDecomp.cascade
          (HasPrimeDecomp.cascade (HasPrimeDecomp.u2 trivial) (HasPrimeDecomp.resetTM L₀ trivial))
          (hH.withResets trivial)).of_divides hdiv
  · -- Subcase 3a: `L` is empty. Pick `a ∈ I` maximizing `|(M * a)|`.
    let lIdeal (x : M) : Finset M := Finset.univ.image (fun m : M => m * x)
    let Ifin : Finset M := Finset.univ.filter (fun x : M => ¬ IsUnit x)
    have hIfin_ne : Ifin.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
    obtain ⟨a, ha_mem, ha_max⟩ := Ifin.exists_max_image (fun x => (lIdeal x).card) hIfin_ne
    have haI : ¬ IsUnit a := (Finset.mem_filter.mp ha_mem).2
    let La : Set M := { x | ¬ IsUnit x ∧ lIdeal x = lIdeal a }
    let Tsub : Submonoid M :=
      { carrier := { x | x ∉ La }
        one_mem' := fun h => h.1 isUnit_one
        mul_mem' := by
          intro x y hx hy hxy
          by_cases hyU : IsUnit y
          · rw [hU1 y hyU, mul_one] at hxy
            exact hx hxy
          · have hsub : lIdeal (x * y) ⊆ lIdeal y := by
              intro z hz
              rcases Finset.mem_image.mp hz with ⟨m, _, rfl⟩
              exact Finset.mem_image.mpr ⟨m * x, Finset.mem_univ _, mul_assoc m x y⟩
            have hle_a : (lIdeal y).card ≤ (lIdeal a).card :=
              ha_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyU⟩)
            have hle_xy : (lIdeal a).card ≤ (lIdeal y).card := by
              rw [← hxy.2]
              exact Finset.card_le_card hsub
            have heq : lIdeal (x * y) = lIdeal y :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hxy.2]; exact hle_a)
            exact hy ⟨hyU, heq.symm.trans hxy.2⟩ }
    let V : Set M := { v | v ∈ lIdeal a }
    have hV_left : ∀ m : M, ∀ v ∈ V, m * v ∈ V := by
      intro m v hv
      rcases Finset.mem_image.mp hv with ⟨m', _, rfl⟩
      exact Finset.mem_image.mpr ⟨m * m', Finset.mem_univ _, mul_assoc m m' a⟩
    have hcov : ∀ m : M, m ∈ Tsub ∨ m ∈ V := by
      intro m
      by_cases hm : m ∈ La
      · right
        change m ∈ lIdeal a
        rw [← hm.2]
        exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, one_mul m⟩
      · exact Or.inl hm
    have ha_not_L : a ∉ L := fun h => hLne ⟨a, h⟩
    have hb_ex : ∃ b : M, ¬ IsUnit b ∧ b ∉ V := by
      by_contra hnot
      push Not at hnot
      refine ha_not_L ⟨haI, fun y hy => ?_⟩
      rcases Finset.mem_image.mp (hnot y hy) with ⟨m, _, hma⟩
      exact ⟨m, hma⟩
    obtain ⟨b, hbI, hbV⟩ := hb_ex
    have hb_ne1 : b ≠ 1 := fun h => hbI (h ▸ isUnit_one)
    exact split_left_ideal Tsub V hV_left hcov ⟨a, fun h => h ⟨haI, rfl⟩⟩ ⟨b, hbV, hb_ne1⟩

/-- **Krohn–Rhodes Prime Decomposition for Finite Monoids (`kr65_monoid_prime_decomp`):**
Every finite monoid `M` (in its right-regular action) divides a finite cascade of copies of `U₂`
and finite simple groups dividing `M`. -/
theorem kr65_monoid_prime_decomp (M : Type) [Monoid M] [Fintype M] :
    HasPrimeDecomp (TransMonoid.rightRegular M) (PrimeComp.ValidForMonoid M) := by
  have hgen : ∀ n : Nat, ∀ (N : Type) [Monoid N] [Fintype N],
      Fintype.card N ≤ n →
      HasPrimeDecomp (TransMonoid.rightRegular N) (PrimeComp.ValidForMonoid N) := by
    intro n
    induction n with
    | zero =>
        intro N _ _ hle
        have hpos := Fintype.card_pos (α := N)
        omega
    | succ n ih =>
        intro N _ _ hle
        exact kr65_inductive_step N (fun K _ _ hlt => ih K (by omega))
  exact hgen (Fintype.card M) M le_rfl

/-- **Krohn–Rhodes Prime Decomposition for Finite Transformation Monoids
(`kr65_transMonoid_prime_decomp`):** Every finite transformation monoid `T` on a finite state set
`Q` divides a finite cascade of copies of `U₂` and finite simple groups dividing `T`. -/
theorem kr65_transMonoid_prime_decomp {Q : Type} [Fintype Q] (T : TransMonoid Q) :
    HasPrimeDecomp T (PrimeComp.ValidForTM T) := by
  classical
  have hId : HasPrimeDecomp (TransMonoid.idTM Q) (PrimeComp.ValidForTM T) :=
    HasPrimeDecomp.idTM Q trivial
  have hRR : HasPrimeDecomp (TransMonoid.rightRegular T.Elem) (PrimeComp.ValidForTM T) :=
    (kr65_monoid_prime_decomp T.Elem).mono (fun c hc => by
      cases c with
      | u2 => trivial
      | simpleGroup G instG _ _ => exact hc)
  exact (HasPrimeDecomp.cascade hId hRR).of_divides T.divides_id_cascade_rightRegular

end PNP.KR65ZeigerHolonomyDecompCore
