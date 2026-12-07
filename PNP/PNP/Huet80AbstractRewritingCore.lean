/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Huet (1980) Abstract Reduction Systems: Confluence, Newman's Lemma, and Normal Forms

This module formalizes the abstract rewriting foundations of Gérard Huet,
*"Confluent Reductions: Abstract Properties and Applications to Term Rewriting Systems"*,
*Journal of the ACM* **27**(4):797–821 (October 1980), `doi:10.1145/322217.322230`
(§§2.1–2.4), together with classical results of Church–Rosser (1936) and Newman (1942).

## Contents

1. **Abstract Reduction Systems & Closures (`ARS`, `RedRefl`, `RedPlus`, `RedStar`, `Conv`):**
   - Reflexive, transitive, reflexive-transitive, and equivalence (conversion) closures of an
     abstract binary reduction relation `R : α → α → Prop`, together with joinability
     (`Joinable`) and normal forms (`IsNormalForm`, `HasNormalForm`).
2. **Confluence Properties (`CR`, `Confluent`, `SemiConfluent`, `WCR`, `Diamond`, `StrongConf`):**
   - Church–Rosser ↔ Confluence equivalence (`cr_iff_confluent`) and semi-confluence equivalence
     (`semiConfluent_iff_confluent`).
   - Diamond property implies confluence (`diamond_implies_confluent`) and sandwich lemma for
     parallel reductions (`diamond_of_sandwich`).
   - **Huet's Strong Confluence Lemma (1980, Lemma 2.5):** `strongConf_implies_confluent`.
3. **Termination & Newman's Lemma (`Noetherian`, `huet80_newman_lemma`):**
   - Well-founded termination (`Noetherian R := WellFounded (fun y x => R x y)`), absence of
     infinite reduction chains (`noetherian_no_infinite_seq`), and measure-based termination
     (`noetherian_of_measure`).
   - **Newman's Lemma (1942; Huet 1980, Lemma 2.4):** `Noetherian R → WCR R → Confluent R`
     proved directly by well-founded induction.
   - **Huet's 4-Element Non-Terminating Counterexample (`huet80_wcr_not_confluent_counterexample`):**
     The ARS `a ↔ b, a → c, b → d` is locally confluent (`WCR`), yet neither confluent nor
     Noetherian, demonstrating that termination is indispensable in Newman's Lemma.
4. **Unique Normal Forms & Decidable Word Problem (`Convergent`, `UN`, `UNR`):**
   - Unique normal forms (`confluent_implies_un`, `un_implies_unr`,
     `convergent_normalForm_unique`) and conversion characterization via normal-form equality
     (`convergent_conv_iff_same_normalForm`).
   - Computable normalization (`normalize`, `normalizeFuel`) and decidable word problem
     (`decideConvOfConvergent`, `decidableConvOfConvergent`) for convergent ARSs equipped with
     a computable one-step redex finder (`StepFinder`).
-/

namespace PNP.Huet80AbstractRewritingCore

universe u

/-! ## Section 1: Abstract Reduction Systems and Closures -/

/-- An Abstract Reduction System (ARS) over a carrier `α` is a binary reduction relation
`R : α → α → Prop`, where `R x y` denotes a one-step reduction `x → y`. -/
abbrev ARS (α : Type u) : Type u := α → α → Prop

/-- Reflexive closure `R^=` of an ARS `R`: either `x = y` or `R x y`. -/
def RedRefl {α : Type u} (R : ARS α) : ARS α :=
  fun x y => x = y ∨ R x y

/-- Symmetric closure `R ↔` of an ARS `R`: either `R x y` or `R y x`. -/
def RedSymm {α : Type u} (R : ARS α) : ARS α :=
  fun x y => R x y ∨ R y x

/-- Transitive closure `R⁺` (one or more reduction steps) of an ARS `R`. -/
inductive RedPlus {α : Type u} (R : ARS α) : α → α → Prop where
  | single {x y : α} : R x y → RedPlus R x y
  | tail {x y z : α} : RedPlus R x y → R y z → RedPlus R x z

/-- Reflexive-transitive closure `R*` (zero or more reduction steps) of an ARS `R`. -/
inductive RedStar {α : Type u} (R : ARS α) : α → α → Prop where
  | refl (x : α) : RedStar R x x
  | tail {x y z : α} : RedStar R x y → R y z → RedStar R x z

/-- Conversion (reflexive-symmetric-transitive closure `↔*`) of an ARS `R`. -/
abbrev Conv {α : Type u} (R : ARS α) : ARS α :=
  RedStar (RedSymm R)

/-- Two elements `x` and `y` are joinable (`x ↓ y`) under `R` if they have a common
reduct `z` with `x →* z` and `y →* z`. -/
def Joinable {α : Type u} (R : ARS α) (x y : α) : Prop :=
  ∃ z, RedStar R x z ∧ RedStar R y z

/-- An element `x` is a normal form (irreducible) under `R` if no one-step reduction leaves `x`. -/
def IsNormalForm {α : Type u} (R : ARS α) (x : α) : Prop :=
  ∀ y, ¬ R x y

/-- Element `y` is a normal form of `x` under `R` if `x →* y` and `y` is irreducible. -/
def HasNormalForm {α : Type u} (R : ARS α) (x y : α) : Prop :=
  RedStar R x y ∧ IsNormalForm R y

/-! ### Basic Closure Lemmas -/

/-- A single `R`-step embeds into `RedStar R`. -/
theorem RedStar.single {α : Type u} {R : ARS α} {x y : α} (h : R x y) : RedStar R x y :=
  RedStar.tail (RedStar.refl x) h

/-- Transitivity of `RedStar R`. -/
theorem RedStar.trans {α : Type u} {R : ARS α} {x y z : α}
    (h1 : RedStar R x y) (h2 : RedStar R y z) : RedStar R x z := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact RedStar.tail ih hstep

/-- Prepending a single step on the left of `RedStar R`. -/
theorem RedStar.head {α : Type u} {R : ARS α} {x y z : α}
    (hstep : R x y) (hrest : RedStar R y z) : RedStar R x z :=
  RedStar.trans (RedStar.single hstep) hrest

/-- Every `RedRefl R` step embeds into `RedStar R`. -/
theorem RedStar.of_redRefl {α : Type u} {R : ARS α} {x y : α}
    (h : RedRefl R x y) : RedStar R x y := by
  rcases h with rfl | hstep
  · exact RedStar.refl x
  · exact RedStar.single hstep

/-- Left-decomposing `RedStar R x z`: either `x = z` or there is a first step `x → y →* z`. -/
theorem RedStar.cases_head {α : Type u} {R : ARS α} {x z : α}
    (h : RedStar R x z) : x = z ∨ ∃ y, R x y ∧ RedStar R y z := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | ⟨w, hxw, hwy⟩
    · exact Or.inr ⟨_, hstep, RedStar.refl _⟩
    · exact Or.inr ⟨w, hxw, RedStar.tail hwy hstep⟩

/-- Head-first induction principle for `RedStar R`. -/
theorem RedStar.induction_head {α : Type u} {R : ARS α}
    {P : α → α → Prop}
    (hrefl : ∀ x, P x x)
    (hhead : ∀ {x y z}, R x y → RedStar R y z → P y z → P x z)
    {x z : α} (h : RedStar R x z) : P x z := by
  suffices ∀ {a b}, RedStar R a b → ∀ {c}, RedStar R b c → P b c → P a c by
    exact this h (RedStar.refl z) (hrefl z)
  intro a b hab
  induction hab with
  | refl => intro c _ hpc; exact hpc
  | tail _ hstep ih =>
    intro c hbc hpc
    exact ih (RedStar.head hstep hbc) (hhead hstep hbc hpc)

/-- Monotonicity of `RedStar` under relation inclusion. -/
theorem RedStar.mono {α : Type u} {R S : ARS α}
    (hsub : ∀ x y, R x y → S x y) {x y : α} (h : RedStar R x y) : RedStar S x y := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.tail ih (hsub _ _ hstep)

/-- Idempotence of `RedStar`: `RedStar (RedStar R) x y` collapses to `RedStar R x y`. -/
theorem RedStar.flatten {α : Type u} {R : ARS α} {x y : α}
    (h : RedStar (RedStar R) x y) : RedStar R x y := by
  induction h with
  | refl => exact RedStar.refl _
  | tail _ hstep ih => exact RedStar.trans ih hstep

/-- Every `RedPlus R` derivation embeds into `RedStar R`. -/
theorem RedPlus.toRedStar {α : Type u} {R : ARS α} {x y : α}
    (h : RedPlus R x y) : RedStar R x y := by
  induction h with
  | single hstep => exact RedStar.single hstep
  | tail _ hstep ih => exact RedStar.tail ih hstep

/-- Transitivity of `RedPlus R`. -/
theorem RedPlus.trans {α : Type u} {R : ARS α} {x y z : α}
    (h1 : RedPlus R x y) (h2 : RedPlus R y z) : RedPlus R x z := by
  induction h2 with
  | single hstep => exact RedPlus.tail h1 hstep
  | tail _ hstep ih => exact RedPlus.tail ih hstep

/-- Prepending a single step to `RedPlus R`. -/
theorem RedPlus.head {α : Type u} {R : ARS α} {x y z : α}
    (hstep : R x y) (hrest : RedPlus R y z) : RedPlus R x z :=
  RedPlus.trans (RedPlus.single hstep) hrest

/-- Composing `RedStar R` with `RedPlus R` yields `RedPlus R`. -/
theorem RedPlus.of_redStar_trans_redPlus {α : Type u} {R : ARS α} {x y z : α}
    (h1 : RedStar R x y) (h2 : RedPlus R y z) : RedPlus R x z := by
  refine RedStar.induction_head (P := fun a b => RedPlus R b z → RedPlus R a z)
    (fun _ hp => hp) (fun hstep _ ih hp => RedPlus.head hstep (ih hp)) h1 h2

/-- Composing `RedPlus R` with `RedStar R` yields `RedPlus R`. -/
theorem RedPlus.of_redPlus_trans_redStar {α : Type u} {R : ARS α} {x y z : α}
    (h1 : RedPlus R x y) (h2 : RedStar R y z) : RedPlus R x z := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact RedPlus.tail ih hstep

/-- `RedStar R x y` holds iff `x = y` or `RedPlus R x y`. -/
theorem redStar_iff_eq_or_redPlus {α : Type u} {R : ARS α} {x y : α} :
    RedStar R x y ↔ x = y ∨ RedPlus R x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rcases ih with rfl | hp
      · exact Or.inr (RedPlus.single hstep)
      · exact Or.inr (RedPlus.tail hp hstep)
  · intro h
    rcases h with rfl | hp
    · exact RedStar.refl _
    · exact hp.toRedStar

/-- Reflexivity of conversion `Conv R`. -/
theorem Conv.refl {α : Type u} {R : ARS α} (x : α) : Conv R x x :=
  RedStar.refl x

/-- Forward single-step embedding into `Conv R`. -/
theorem Conv.of_red {α : Type u} {R : ARS α} {x y : α} (h : R x y) : Conv R x y :=
  RedStar.single (Or.inl h)

/-- Backward single-step embedding into `Conv R`. -/
theorem Conv.of_red_symm {α : Type u} {R : ARS α} {x y : α} (h : R y x) : Conv R x y :=
  RedStar.single (Or.inr h)

/-- Transitivity of conversion `Conv R`. -/
theorem Conv.trans {α : Type u} {R : ARS α} {x y z : α}
    (h1 : Conv R x y) (h2 : Conv R y z) : Conv R x z :=
  RedStar.trans h1 h2

/-- Symmetry of conversion `Conv R`. -/
theorem Conv.symm {α : Type u} {R : ARS α} {x y : α} (h : Conv R x y) : Conv R y x := by
  induction h with
  | refl => exact Conv.refl _
  | tail _ hstep ih =>
    rcases hstep with hfwd | hbwd
    · exact Conv.trans (Conv.of_red_symm hfwd) ih
    · exact Conv.trans (Conv.of_red hbwd) ih

/-- Every `RedStar R` reduction implies conversion `Conv R`. -/
theorem Conv.of_redStar {α : Type u} {R : ARS α} {x y : α} (h : RedStar R x y) : Conv R x y :=
  RedStar.mono (fun _ _ hr => Or.inl hr) h

/-- Every reverse `RedStar R` reduction implies conversion `Conv R`. -/
theorem Conv.of_redStar_symm {α : Type u} {R : ARS α} {x y : α}
    (h : RedStar R y x) : Conv R x y :=
  (Conv.of_redStar h).symm

/-- Joinability is reflexive. -/
theorem Joinable.refl {α : Type u} {R : ARS α} (x : α) : Joinable R x x :=
  ⟨x, RedStar.refl x, RedStar.refl x⟩

/-- Joinability is symmetric. -/
theorem Joinable.symm {α : Type u} {R : ARS α} {x y : α}
    (h : Joinable R x y) : Joinable R y x :=
  let ⟨z, hx, hy⟩ := h; ⟨z, hy, hx⟩

/-- If `x →* y`, then `x` and `y` are joinable. -/
theorem Joinable.of_redStar_left {α : Type u} {R : ARS α} {x y : α}
    (h : RedStar R x y) : Joinable R x y :=
  ⟨y, h, RedStar.refl y⟩

/-- If `y →* x`, then `x` and `y` are joinable. -/
theorem Joinable.of_redStar_right {α : Type u} {R : ARS α} {x y : α}
    (h : RedStar R y x) : Joinable R x y :=
  ⟨x, RedStar.refl x, h⟩

/-- Every joinable pair is convertible under `Conv R`. -/
theorem Joinable.to_conv {α : Type u} {R : ARS α} {x y : α}
    (h : Joinable R x y) : Conv R x y :=
  let ⟨_, hx, hy⟩ := h
  Conv.trans (Conv.of_redStar hx) (Conv.of_redStar_symm hy)

/-- A normal form reduces only to itself under `RedStar R`. -/
theorem IsNormalForm.redStar_eq {α : Type u} {R : ARS α} {x y : α}
    (hnf : IsNormalForm R x) (h : RedStar R x y) : x = y := by
  rcases h.cases_head with rfl | ⟨w, hxw, _⟩
  · rfl
  · exact False.elim (hnf w hxw)

/-- Two normal forms are joinable if and only if they are identical. -/
theorem IsNormalForm.joinable_iff_eq {α : Type u} {R : ARS α} {x y : α}
    (hx : IsNormalForm R x) (hy : IsNormalForm R y) : Joinable R x y ↔ x = y := by
  constructor
  · rintro ⟨z, hxz, hyz⟩
    exact (hx.redStar_eq hxz).trans (hy.redStar_eq hyz).symm
  · rintro rfl
    exact Joinable.refl x

/-! ## Section 2: Confluence Hierarchy (Huet 1980 §§2.1–2.4) -/

/-- Church–Rosser property (`CR`): every convertible pair is joinable. -/
def CR {α : Type u} (R : ARS α) : Prop :=
  ∀ x y, Conv R x y → Joinable R x y

/-- Confluence (`Conf`): every divergent peak `y ←* x →* z` is joinable. -/
def Confluent {α : Type u} (R : ARS α) : Prop :=
  ∀ x y z, RedStar R x y → RedStar R x z → Joinable R y z

/-- Semi-confluence: every single-step vs. multi-step peak `y ← x →* z` is joinable. -/
def SemiConfluent {α : Type u} (R : ARS α) : Prop :=
  ∀ x y z, R x y → RedStar R x z → Joinable R y z

/-- Local confluence (`WCR`, weak Church–Rosser): every one-step peak `y ← x → z` is joinable. -/
def WCR {α : Type u} (R : ARS α) : Prop :=
  ∀ x y z, R x y → R x z → Joinable R y z

/-- Diamond property: every one-step peak `y ← x → z` closes in a single step on both sides. -/
def Diamond {α : Type u} (R : ARS α) : Prop :=
  ∀ x y z, R x y → R x z → ∃ w, R y w ∧ R z w

/-- Strong confluence (Huet 1980, §2.4): every one-step peak `y ← x → z` closes with
`y →* w` and at most one step `z →^= w`. -/
def StrongConf {α : Type u} (R : ARS α) : Prop :=
  ∀ x y z, R x y → R x z → ∃ w, RedStar R y w ∧ RedRefl R z w

/-- Noetherian (terminating / strongly normalizing) ARS: there are no infinite reduction
sequences `x₀ → x₁ → x₂ → ...`, formulated as well-foundedness of the inverse step relation. -/
abbrev Noetherian {α : Type u} (R : ARS α) : Prop :=
  WellFounded (fun y x => R x y)

/-- A convergent (canonical / complete) ARS is both Noetherian and confluent. -/
def Convergent {α : Type u} (R : ARS α) : Prop :=
  Noetherian R ∧ Confluent R

/-- Unique Normal Forms (`UN`): convertible normal forms are equal. -/
def UN {α : Type u} (R : ARS α) : Prop :=
  ∀ x y, IsNormalForm R x → IsNormalForm R y → Conv R x y → x = y

/-- Unique Normal Forms with respect to reduction (`UNR`): any element has at most one
normal form reachable by reduction. -/
def UNR {α : Type u} (R : ARS α) : Prop :=
  ∀ x y z, HasNormalForm R x y → HasNormalForm R x z → y = z

/-- Every confluent ARS is semi-confluent. -/
theorem confluent_implies_semiConfluent {α : Type u} {R : ARS α}
    (h : Confluent R) : SemiConfluent R :=
  fun x y z hxy hxz => h x y z (RedStar.single hxy) hxz

/-- Every confluent ARS is locally confluent (`WCR`). -/
theorem confluent_implies_wcr {α : Type u} {R : ARS α}
    (h : Confluent R) : WCR R :=
  fun x y z hxy hxz => h x y z (RedStar.single hxy) (RedStar.single hxz)

/-- Every semi-confluent ARS satisfies the Church–Rosser property (`CR`). -/
theorem semiConfluent_implies_cr {α : Type u} {R : ARS α}
    (hsc : SemiConfluent R) : CR R := by
  intro x y hconv
  induction hconv with
  | refl => exact Joinable.refl x
  | tail _ hstep ih =>
    rcases ih with ⟨w, hxw, hyw⟩
    rcases hstep with hfwd | hbwd
    · rcases hsc _ _ _ hfwd hyw with ⟨u, hzu, hwu⟩
      exact ⟨u, RedStar.trans hxw hwu, hzu⟩
    · exact ⟨w, hxw, RedStar.head hbwd hyw⟩

/-- Every Church–Rosser ARS is confluent. -/
theorem cr_implies_confluent {α : Type u} {R : ARS α}
    (hcr : CR R) : Confluent R := by
  intro x y z hxy hxz
  exact hcr y z (Conv.trans (Conv.of_redStar_symm hxy) (Conv.of_redStar hxz))

/-- **Church–Rosser / Confluence Equivalence (Huet 1980, §2.1):**
An ARS is Church–Rosser if and only if it is confluent. -/
theorem cr_iff_confluent {α : Type u} {R : ARS α} : CR R ↔ Confluent R :=
  ⟨cr_implies_confluent, fun h => semiConfluent_implies_cr (confluent_implies_semiConfluent h)⟩

/-- Semi-confluence is equivalent to full confluence. -/
theorem semiConfluent_iff_confluent {α : Type u} {R : ARS α} :
    SemiConfluent R ↔ Confluent R :=
  ⟨fun h => cr_implies_confluent (semiConfluent_implies_cr h), confluent_implies_semiConfluent⟩

/-- Strip lemma for the Diamond property: a one-step reduction `x → y` and a multi-step
reduction `x →* z` close with `y →* w` and a single step `z → w`. -/
theorem diamond_strip {α : Type u} {R : ARS α}
    (hd : Diamond R) : ∀ {x y z}, R x y → RedStar R x z → ∃ w, RedStar R y w ∧ R z w := by
  intro x y z hxy hxz
  induction hxz generalizing y with
  | refl => exact ⟨y, RedStar.refl y, hxy⟩
  | tail _ hstep ih =>
    rcases ih hxy with ⟨u, hyu, hzu⟩
    rcases hd _ _ _ hzu hstep with ⟨w, huw, hzw⟩
    exact ⟨w, RedStar.tail hyu huw, hzw⟩

/-- The Diamond property implies confluence (`Diamond R → Confluent R`). -/
theorem diamond_implies_confluent {α : Type u} {R : ARS α}
    (hd : Diamond R) : Confluent R := by
  apply semiConfluent_iff_confluent.mp
  intro x y z hxy hxz
  rcases diamond_strip hd hxy hxz with ⟨w, hyw, hzw⟩
  exact ⟨w, hyw, RedStar.single hzw⟩

/-- Every Diamond relation is strongly confluent. -/
theorem diamond_implies_strongConf {α : Type u} {R : ARS α}
    (hd : Diamond R) : StrongConf R := by
  intro x y z hxy hxz
  rcases hd x y z hxy hxz with ⟨w, hyw, hzw⟩
  exact ⟨w, RedStar.single hyw, Or.inr hzw⟩

/-- **Huet's Strong Confluence Lemma (Huet 1980, Lemma 2.5):**
If every one-step peak `y ← x → z` closes with `y →* w` and `z →^= w`, then `R` is confluent. -/
theorem strongConf_implies_confluent {α : Type u} {R : ARS α}
    (hsc : StrongConf R) : Confluent R := by
  apply semiConfluent_iff_confluent.mp
  intro x y z hxy hxz
  refine RedStar.induction_head (P := fun a c => ∀ b, R a b → Joinable R b c)
    (fun a b hab => ⟨b, RedStar.refl b, RedStar.single hab⟩)
    (fun hx1 hrest ih b hab => by
      rcases hsc _ _ _ hab hx1 with ⟨u, hbu, hx1u⟩
      rcases hx1u with rfl | hx1u_step
      · exact ⟨_, RedStar.trans hbu hrest, RedStar.refl _⟩
      · rcases ih u hx1u_step with ⟨v, huv, hcv⟩
        exact ⟨v, RedStar.trans hbu huv, hcv⟩)
    hxz y hxy

/-- Sandwich lemma for confluence: if `R ⊆ S ⊆ R*` and `S` is confluent, then `R` is confluent.
This is the abstract engine of Tait–Martin-Löf parallel reduction. -/
theorem confluent_of_sandwich {α : Type u} {R S : ARS α}
    (hRS : ∀ x y, R x y → S x y)
    (hSRstar : ∀ x y, S x y → RedStar R x y)
    (hConfS : Confluent S) : Confluent R := by
  intro x y z hxy hxz
  have hxyS : RedStar S x y := RedStar.mono hRS hxy
  have hxzS : RedStar S x z := RedStar.mono hRS hxz
  rcases hConfS x y z hxyS hxzS with ⟨w, hywS, hzwS⟩
  exact ⟨w, (RedStar.mono hSRstar hywS).flatten, (RedStar.mono hSRstar hzwS).flatten⟩

/-- Sandwich corollary for the Diamond property: if `R ⊆ S ⊆ R*` and `S` has the Diamond
property, then `R` is confluent. -/
theorem diamond_of_sandwich {α : Type u} {R S : ARS α}
    (hRS : ∀ x y, R x y → S x y)
    (hSRstar : ∀ x y, S x y → RedStar R x y)
    (hDiamS : Diamond S) : Confluent R :=
  confluent_of_sandwich hRS hSRstar (diamond_implies_confluent hDiamS)

/-! ## Section 3: Termination, Newman's Lemma, and Huet's Counterexample -/

/-- A Noetherian ARS admits no infinite reduction chain `f 0 → f 1 → f 2 → ...`. -/
theorem noetherian_no_infinite_seq {α : Type u} {R : ARS α}
    (hNoeth : Noetherian R) : ¬ ∃ f : Nat → α, ∀ n, R (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have hacc : ∀ x, Acc (fun b a => R a b) x → ∀ n, f n = x → False := by
    intro x hx
    induction hx with
    | intro a _ ih =>
      intro n hn
      subst hn
      exact ih (f (n + 1)) (hf n) (n + 1) rfl
  exact hacc (f 0) (hNoeth.apply (f 0)) 0 rfl

/-- Measure-based termination criterion: any ARS strictly decreasing a natural-number measure
is Noetherian. -/
theorem noetherian_of_measure {α : Type u} {R : ARS α}
    (μ : α → Nat) (hdec : ∀ x y, R x y → μ y < μ x) : Noetherian R := by
  refine Subrelation.wf (r := InvImage (· < ·) μ) ?_ (InvImage.wf μ Nat.lt_wfRel.wf)
  intro y x hxy
  exact hdec x y hxy

/-- **Newman's Lemma (Newman 1942; Huet 1980, Lemma 2.4):**
Every Noetherian (terminating) and locally confluent (`WCR`) ARS is confluent. -/
theorem huet80_newman_lemma {α : Type u} {R : ARS α}
    (hNoeth : Noetherian R) (hWCR : WCR R) : Confluent R := by
  intro x
  refine WellFounded.induction (C := fun a => ∀ y z, RedStar R a y → RedStar R a z → Joinable R y z)
    hNoeth x ?_
  intro a ih y z hay haz
  rcases hay.cases_head with rfl | ⟨y₁, hay₁, hy₁y⟩
  · exact ⟨z, haz, RedStar.refl z⟩
  · rcases haz.cases_head with rfl | ⟨z₁, haz₁, hz₁z⟩
    · exact ⟨y, RedStar.refl y, RedStar.head hay₁ hy₁y⟩
    · rcases hWCR a y₁ z₁ hay₁ haz₁ with ⟨u, hy₁u, hz₁u⟩
      rcases ih y₁ hay₁ y u hy₁y hy₁u with ⟨v, hyv, huv⟩
      have hz₁v : RedStar R z₁ v := RedStar.trans hz₁u huv
      rcases ih z₁ haz₁ v z hz₁v hz₁z with ⟨w, hvw, hzw⟩
      exact ⟨w, RedStar.trans hyv hvw, hzw⟩

/-- Carrier of Huet's 4-element counterexample (`a ↔ b`, `a → c`, `b → d`) showing that
termination (`Noetherian`) cannot be dropped from Newman's Lemma. -/
inductive HuetCounterElem : Type where
  | a : HuetCounterElem
  | b : HuetCounterElem
  | c : HuetCounterElem
  | d : HuetCounterElem
  deriving DecidableEq

/-- Reduction relation for Huet's 4-element counterexample: `a ↔ b`, `a → c`, `b → d`. -/
inductive HuetCounterARS : ARS HuetCounterElem where
  | ab : HuetCounterARS .a .b
  | ba : HuetCounterARS .b .a
  | ac : HuetCounterARS .a .c
  | bd : HuetCounterARS .b .d

/-- Element `c` is a normal form in `HuetCounterARS`. -/
theorem huetCounter_c_nf : IsNormalForm HuetCounterARS .c := by
  intro y h; cases h

/-- Element `d` is a normal form in `HuetCounterARS`. -/
theorem huetCounter_d_nf : IsNormalForm HuetCounterARS .d := by
  intro y h; cases h

/-- `HuetCounterARS` is locally confluent (`WCR`). -/
theorem huetCounter_wcr : WCR HuetCounterARS := by
  intro x y z hxy hxz
  cases hxy with
  | ab =>
    cases hxz with
    | ab => exact Joinable.refl HuetCounterElem.b
    | ac =>
      exact ⟨HuetCounterElem.c,
        RedStar.trans (RedStar.single HuetCounterARS.ba) (RedStar.single HuetCounterARS.ac),
        RedStar.refl HuetCounterElem.c⟩
  | ba =>
    cases hxz with
    | ba => exact Joinable.refl HuetCounterElem.a
    | bd =>
      exact ⟨HuetCounterElem.d,
        RedStar.trans (RedStar.single HuetCounterARS.ab) (RedStar.single HuetCounterARS.bd),
        RedStar.refl HuetCounterElem.d⟩
  | ac =>
    cases hxz with
    | ab =>
      exact ⟨HuetCounterElem.c, RedStar.refl HuetCounterElem.c,
        RedStar.trans (RedStar.single HuetCounterARS.ba) (RedStar.single HuetCounterARS.ac)⟩
    | ac => exact Joinable.refl HuetCounterElem.c
  | bd =>
    cases hxz with
    | ba =>
      exact ⟨HuetCounterElem.d, RedStar.refl HuetCounterElem.d,
        RedStar.trans (RedStar.single HuetCounterARS.ab) (RedStar.single HuetCounterARS.bd)⟩
    | bd => exact Joinable.refl HuetCounterElem.d

/-- `HuetCounterARS` is NOT confluent: `a` reduces to the distinct normal forms `c` and `d`. -/
theorem huetCounter_not_confluent : ¬ Confluent HuetCounterARS := by
  intro hconf
  have hac : RedStar HuetCounterARS .a .c := RedStar.single HuetCounterARS.ac
  have had : RedStar HuetCounterARS .a .d :=
    RedStar.trans (RedStar.single HuetCounterARS.ab) (RedStar.single HuetCounterARS.bd)
  have hj : Joinable HuetCounterARS .c .d := hconf .a .c .d hac had
  have hcd : HuetCounterElem.c = HuetCounterElem.d :=
    (IsNormalForm.joinable_iff_eq huetCounter_c_nf huetCounter_d_nf).mp hj
  cases hcd

/-- `HuetCounterARS` is NOT Noetherian: `a → b → a → b → ...` is an infinite reduction chain. -/
theorem huetCounter_not_noetherian : ¬ Noetherian HuetCounterARS := by
  intro hnoeth
  apply noetherian_no_infinite_seq hnoeth
  refine ⟨fun n => if n % 2 = 0 then .a else .b, ?_⟩
  intro n
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
    exact HuetCounterARS.ab
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]
    exact HuetCounterARS.ba

/-- **Huet's Non-Terminating Counterexample (Huet 1980, §2.4):**
The 4-element ARS `(a ↔ b, a → c, b → d)` is locally confluent (`WCR`), yet NOT confluent
and NOT Noetherian, proving that the termination hypothesis of Newman's Lemma is sharp. -/
theorem huet80_wcr_not_confluent_counterexample :
    WCR HuetCounterARS ∧ ¬ Confluent HuetCounterARS ∧ ¬ Noetherian HuetCounterARS :=
  ⟨huetCounter_wcr, huetCounter_not_confluent, huetCounter_not_noetherian⟩

/-! ## Section 4: Unique Normal Forms and Decidable Word Problem -/

/-- Confluence implies Unique Normal Forms (`UN`): convertible normal forms are equal. -/
theorem confluent_implies_un {α : Type u} {R : ARS α}
    (hconf : Confluent R) : UN R := by
  intro x y hnx hny hconv
  have hj : Joinable R x y := cr_iff_confluent.mpr hconf x y hconv
  exact (IsNormalForm.joinable_iff_eq hnx hny).mp hj

/-- `UN` implies `UNR`: unique normal forms under conversion implies unique normal forms
under reduction. -/
theorem un_implies_unr {α : Type u} {R : ARS α}
    (hun : UN R) : UNR R := by
  intro x y z ⟨hxy, hny⟩ ⟨hxz, hnz⟩
  exact hun y z hny hnz (Conv.trans (Conv.of_redStar_symm hxy) (Conv.of_redStar hxz))

/-- Every element in a Noetherian ARS reduces to at least one normal form. -/
theorem noetherian_exists_normalForm {α : Type u} {R : ARS α}
    (hNoeth : Noetherian R) (x : α) : ∃ y, HasNormalForm R x y := by
  refine WellFounded.induction (C := fun a => ∃ y, HasNormalForm R a y) hNoeth x ?_
  intro a ih
  by_cases hred : ∃ b, R a b
  · rcases hred with ⟨b, hab⟩
    rcases ih b hab with ⟨y, hby, hny⟩
    exact ⟨y, RedStar.head hab hby, hny⟩
  · refine ⟨a, RedStar.refl a, ?_⟩
    intro b hab
    exact hred ⟨b, hab⟩

/-- **Unique Normal Form Existence for Convergent ARSs (Huet 1980, §2.1):**
In a convergent (Noetherian + confluent) ARS, every element admits a unique normal form. -/
theorem convergent_normalForm_unique {α : Type u} {R : ARS α}
    (hConv : Convergent R) (x : α) :
    ∃ y, HasNormalForm R x y ∧ ∀ z, HasNormalForm R x z → z = y := by
  rcases noetherian_exists_normalForm hConv.1 x with ⟨y, hy⟩
  refine ⟨y, hy, ?_⟩
  intro z hz
  exact un_implies_unr (confluent_implies_un hConv.2) x z y hz hy

/-- **Word Problem Characterization for Convergent ARSs:**
In a convergent ARS, two elements are convertible (`x ↔* y`) if and only if their normal
forms are identical. -/
theorem convergent_conv_iff_same_normalForm {α : Type u} {R : ARS α}
    (hConv : Convergent R) {x y nx ny : α}
    (hx : HasNormalForm R x nx) (hy : HasNormalForm R y ny) :
    Conv R x y ↔ nx = ny := by
  constructor
  · intro hxy
    have hnxny : Conv R nx ny :=
      Conv.trans (Conv.of_redStar_symm hx.1) (Conv.trans hxy (Conv.of_redStar hy.1))
    exact confluent_implies_un hConv.2 nx ny hx.2 hy.2 hnxny
  · rintro rfl
    exact Conv.trans (Conv.of_redStar hx.1) (Conv.of_redStar_symm hy.1)

/-- A computable one-step redex finder for an ARS `R`: returns `some y` with `R x y` when `x`
is reducible, and `none` when `x` is a normal form. -/
structure StepFinder {α : Type u} (R : ARS α) where
  -- Computable one-step reduction function.
  step : α → Option α
  -- Every returned step is a valid `R`-step.
  step_sound : ∀ x y, step x = some y → R x y
  -- Returning `none` certifies that `x` is a normal form.
  step_complete : ∀ x, step x = none → IsNormalForm R x

/-- Computable normalization to a normal form in any Noetherian ARS equipped with a
`StepFinder`, defined by well-founded recursion on `Noetherian R`. -/
def normalize {α : Type u} {R : ARS α}
    (hNoeth : Noetherian R) (sf : StepFinder R) (x : α) : α :=
  WellFounded.fix hNoeth (fun a ih =>
    match h : sf.step a with
    | none => a
    | some b => ih b (sf.step_sound a b h)) x

/-- `normalize` always returns a valid normal form of its input. -/
theorem normalize_hasNormalForm {α : Type u} {R : ARS α}
    (hNoeth : Noetherian R) (sf : StepFinder R) (x : α) :
    HasNormalForm R x (normalize hNoeth sf x) := by
  refine WellFounded.induction (C := fun a => HasNormalForm R a (normalize hNoeth sf a))
    hNoeth x ?_
  intro a ih
  unfold normalize
  rw [WellFounded.fix_eq]
  split
  · rename_i h
    exact ⟨RedStar.refl a, sf.step_complete a h⟩
  · rename_i b h
    have hab : R a b := sf.step_sound a b h
    have hnb : HasNormalForm R b (normalize hNoeth sf b) := ih b hab
    exact ⟨RedStar.head hab hnb.1, hnb.2⟩

/-- In a convergent ARS with a computable `StepFinder`, conversion `Conv R x y` is equivalent
to syntactic equality of computed normal forms `normalize hConv.1 sf x = normalize hConv.1 sf y`. -/
theorem convergent_conv_iff_normalize_eq {α : Type u} {R : ARS α}
    (hConv : Convergent R) (sf : StepFinder R) (x y : α) :
    Conv R x y ↔ normalize hConv.1 sf x = normalize hConv.1 sf y :=
  convergent_conv_iff_same_normalForm hConv
    (normalize_hasNormalForm hConv.1 sf x)
    (normalize_hasNormalForm hConv.1 sf y)

/-- Computable Boolean decision procedure for the equational word problem `Conv R x y` of a
convergent ARS with decidable equality and a computable `StepFinder`. -/
def decideConvOfConvergent {α : Type u} [DecidableEq α] {R : ARS α}
    (hConv : Convergent R) (sf : StepFinder R) (x y : α) : Bool :=
  decide (normalize hConv.1 sf x = normalize hConv.1 sf y)

/-- Correctness of `decideConvOfConvergent`: returns `true` iff `Conv R x y`. -/
theorem decideConvOfConvergent_eq_true_iff {α : Type u} [DecidableEq α] {R : ARS α}
    (hConv : Convergent R) (sf : StepFinder R) (x y : α) :
    decideConvOfConvergent hConv sf x y = true ↔ Conv R x y := by
  unfold decideConvOfConvergent
  rw [decide_eq_true_iff]
  exact (convergent_conv_iff_normalize_eq hConv sf x y).symm

/-- Constructive `Decidable` instance for `Conv R x y` in any convergent ARS with decidable
equality and a computable `StepFinder`. -/
def decidableConvOfConvergent {α : Type u} [DecidableEq α] {R : ARS α}
    (hConv : Convergent R) (sf : StepFinder R) (x y : α) : Decidable (Conv R x y) :=
  decidable_of_iff (normalize hConv.1 sf x = normalize hConv.1 sf y)
    (convergent_conv_iff_normalize_eq hConv sf x y).symm

/-- Fueled reduction helper useful for kernel-reducible `decide`/`rfl` evaluation on concrete
terminating systems. -/
def normalizeFuel {α : Type u} {R : ARS α}
    (sf : StepFinder R) : Nat → α → α
  | 0, x => x
  | fuel + 1, x =>
    match sf.step x with
    | none => x
    | some y => normalizeFuel sf fuel y

/-- Every fueled reduction produces a valid `RedStar R` reduct. -/
theorem normalizeFuel_redStar {α : Type u} {R : ARS α}
    (sf : StepFinder R) : ∀ fuel x, RedStar R x (normalizeFuel sf fuel x)
  | 0, x => RedStar.refl x
  | fuel + 1, x => by
    unfold normalizeFuel
    cases h : sf.step x with
    | none => exact RedStar.refl x
    | some y => exact RedStar.head (sf.step_sound x y h) (normalizeFuel_redStar sf fuel y)

/-- If `normalizeFuel` reaches an irreducible term, it agrees with `normalize` in any
convergent ARS. -/
theorem normalizeFuel_eq_normalize_of_nf {α : Type u} {R : ARS α}
    (hConv : Convergent R) (sf : StepFinder R) (fuel : Nat) (x : α)
    (hnf : sf.step (normalizeFuel sf fuel x) = none) :
    normalizeFuel sf fuel x = normalize hConv.1 sf x := by
  have h1 : HasNormalForm R x (normalizeFuel sf fuel x) :=
    ⟨normalizeFuel_redStar sf fuel x, sf.step_complete _ hnf⟩
  have h2 : HasNormalForm R x (normalize hConv.1 sf x) :=
    normalize_hasNormalForm hConv.1 sf x
  exact un_implies_unr (confluent_implies_un hConv.2) x _ _ h1 h2

end PNP.Huet80AbstractRewritingCore
