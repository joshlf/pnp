/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HR23SymFormulaCore
import PNP.HR23ComplexityGameCore
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# He–Rossman (2023) Nonabelian Simple Group Lower Bounds (`Lemmas 14–22`, `Theorem 23`, & CFSG-Free `A_n`)

This module formalizes Section 6.1 (`Definition 13`, `Lemmas 14–22`, and `Theorem 23`) of William He
and Benjamin Rossman, *Symmetric Formulas for Products of Permutations* (ITCS 2023, LIPIcs vol. 251,
pp. 68:1–68:23, `https://doi.org/10.4230/LIPIcs.ITCS.2023.68`; full version arXiv:2211.15520,
`https://doi.org/10.48550/arXiv.2211.15520`), completely eliminating the Classification of Finite
Simple Groups (CFSG) from `Corollary 19` and instantiating `Theorem 23` for `A_n` (`n ≥ 5`):

1. **Structural Subgroup Theory (`Section 1`):**
   - Self-contained Goursat's Lemma (`hr23_lemma14_goursat`) with exact index identity
     `K.index = N₁.index = N₂.index`.
   - Simple-group specialization `Corollary 15` (`hr23_corollary15_diag_maximal`).
   - Coordinate slices and subgroup support (`sliceAt`, `IsSupport`, `Definition 16`).
   - Direct commutator-center proof of `Lemma 17` (`hr23_lemma17_normal_quotient_simple`).
   - Exact index factorization `H.index = N₁.index * H₂.index` and **CFSG-free `Corollary 19`**
     (`hr23_corollary19_cfsg_free`) under explicit pure-`ℕ` hypotheses `c ^ 2 ≤ Nat.card G` and
     `∀ A < ⊤, c ≤ A.index` (zero logarithms, zero CFSG).
2. **Shifted-Diagonal Supergroup `Q`, Exact Stabilizer, & Interval Measure `μ` (`Section 2`):**
   - Defines `QParam G k := Fin (k - 1) → G × G` and the faithful permutation embedding
     `embedBlockQ : QParam G k →* Equiv.Perm (Fin (k * n * n))` with image `QSub G k`.
   - Proves the exact stabilizer identity `Stab_Q(Word_{G, k}) = G^{k-1}`
     (`hr23_funcStab_wordFn_eq_shiftedDiag`) for any nonabelian simple `G ≤ S_n` moving `0`
     (no transitivity assumption needed).
   - Defines the path-graph component complexity `nonAbelianMu` (`Definition 13`) and proves
     `Lemma 20` (syntactic `coordStab`), `Lemma 21` (rightward shift induction fixing the paper's
     index typo), and repaired `Lemma 22` (fixing `[H : H ∩ U]` and `μ(H, L)` via contiguous
     interval pigeonhole `interval_split_pigeonhole`).
3. **`Theorem 23` & CFSG-Free `A_n` / `S_n` (`n ≥ 5`) Instantiation (`Section 3`):**
   - Proves `hr23_theorem23_beta_depth_lb`, `hr23_theorem23_betaInf_lb`, and direct `TCFormula`/
     `ACFormula` leaf-size lower bounds `c^{d(k^{1/d} - 1)}` and `c^{log_2 k}` for all `k ≥ 1`.
   - Verifies all CFSG-free parameters for `alternatingGroup (Fin n)` (`n ≥ 5`, `c = n`) using
     Mathlib's `alternatingGroup.isSimpleGroup` and `two_mul_nat_card_alternatingGroup`, yielding
     `hr23_an_tc_lb` and `hr23_sn_ge5_tc_lb`.
-/

set_option autoImplicit false

namespace PNP.HR23NonAbelianSimpleCore

open PNP.HR23SymFormulaCore PNP.HR23ComplexityGameCore

/-! ## Section 1: Goursat's Lemma (`Lemma 14`), Support (`Def 16`), `Lemma 17`, & CFSG-Free `Corollary 19` -/

/-- Nonabelian predicate for a group `G`. -/
def NonAbelian (G : Type*) [Group G] : Prop :=
  ∃ a b : G, a * b ≠ b * a

/-- The center of a nonabelian simple group is trivial (`⊥`). -/
theorem center_eq_bot_of_nonAbelian_simple {G : Type*} [Group G]
    [IsSimpleGroup G] (hna : NonAbelian G) :
    Subgroup.center G = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hbot | htop
  · exact hbot
  · exfalso
    rcases hna with ⟨a, b, hab⟩
    have ha : a ∈ Subgroup.center G := htop ▸ Subgroup.mem_top a
    exact hab ((Subgroup.mem_center_iff.mp ha b).symm)

/-- The diagonal subgroup `{(g, g) | g ∈ G} ≤ G × G`. -/
def diagSubgroup (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {p | p.1 = p.2}
  mul_mem' {x y} hx hy := by show x.1 * y.1 = x.2 * y.2; rw [hx, hy]
  one_mem' := rfl
  inv_mem' {x} hx := by show x.1⁻¹ = x.2⁻¹; rw [hx]

/-- Left Goursat kernel `{a ∈ A | (a, 1) ∈ K}` of `K ≤ A × B`. -/
def goursatLeft {A B : Type*} [Group A] [Group B] (K : Subgroup (A × B)) : Subgroup A where
  carrier := {a | (a, (1 : B)) ∈ K}
  mul_mem' {x y} hx hy := by simpa using K.mul_mem hx hy
  one_mem' := K.one_mem
  inv_mem' {x} hx := by simpa using K.inv_mem hx

/-- Right Goursat kernel `{b ∈ B | (1, b) ∈ K}` of `K ≤ A × B`. -/
def goursatRight {A B : Type*} [Group A] [Group B] (K : Subgroup (A × B)) : Subgroup B where
  carrier := {b | ((1 : A), b) ∈ K}
  mul_mem' {x y} hx hy := by simpa using K.mul_mem hx hy
  one_mem' := K.one_mem
  inv_mem' {x} hx := by simpa using K.inv_mem hx

/-- Normality of `goursatLeft K` when the first projection of `K` is surjective. -/
theorem goursatLeft_normal {A B : Type*} [Group A] [Group B] (K : Subgroup (A × B))
    (hA : ∀ a : A, ∃ b : B, (a, b) ∈ K) : (goursatLeft K).Normal where
  conj_mem a ha g := by
    obtain ⟨b, hab⟩ := hA g
    have hconj : (g, b) * (a, (1 : B)) * (g, b)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem hab ha) (K.inv_mem hab)
    simpa [goursatLeft] using hconj

/-- Normality of `goursatRight K` when the second projection of `K` is surjective. -/
theorem goursatRight_normal {A B : Type*} [Group A] [Group B] (K : Subgroup (A × B))
    (hB : ∀ b : B, ∃ a : A, (a, b) ∈ K) : (goursatRight K).Normal where
  conj_mem b hb g := by
    obtain ⟨a, hab⟩ := hB g
    have hconj : (a, g) * ((1 : A), b) * (a, g)⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem hab hb) (K.inv_mem hab)
    simpa [goursatRight] using hconj

/-- **Goursat's Lemma (`hr23_lemma14_goursat`):**
If `K ≤ A × B` has surjective projections onto `A` and `B`, then `A ⧸ M ≃* B ⧸ N` where
`M = goursatLeft K ◁ A` and `N = goursatRight K ◁ B`, with graph characterization
`(a, b) ∈ K ↔ θ (mk a) = mk b` and exact index identity `K.index = M.index = N.index`. -/
theorem hr23_lemma14_goursat {A B : Type*} [Group A] [Group B] (K : Subgroup (A × B))
    (hA : ∀ a : A, ∃ b : B, (a, b) ∈ K) (hB : ∀ b : B, ∃ a : A, (a, b) ∈ K) :
    haveI : (goursatLeft K).Normal := goursatLeft_normal K hA
    haveI : (goursatRight K).Normal := goursatRight_normal K hB
    ∃ θ : (A ⧸ goursatLeft K) ≃* (B ⧸ goursatRight K),
      (∀ a b, (a, b) ∈ K ↔ θ (QuotientGroup.mk a) = QuotientGroup.mk b) ∧
      K.index = (goursatLeft K).index ∧
      K.index = (goursatRight K).index := by
  have hM : (goursatLeft K).Normal := goursatLeft_normal K hA
  have hN : (goursatRight K).Normal := goursatRight_normal K hB
  let pickB : A → B := fun a => (hA a).choose
  have hpickB : ∀ a, (a, pickB a) ∈ K := fun a => (hA a).choose_spec
  let pickA : B → A := fun b => (hB b).choose
  have hpickA : ∀ b, (pickA b, b) ∈ K := fun b => (hB b).choose_spec
  have hrelB : ∀ a₁ a₂ b₁ b₂, (a₁, b₁) ∈ K → (a₂, b₂) ∈ K →
      ((QuotientGroup.mk a₁ : A ⧸ goursatLeft K) = QuotientGroup.mk a₂ ↔
       (QuotientGroup.mk b₁ : B ⧸ goursatRight K) = QuotientGroup.mk b₂) := by
    intro a₁ a₂ b₁ b₂ h1 h2
    rw [QuotientGroup.eq, QuotientGroup.eq]
    constructor
    · intro hm
      have hdiff : (a₁⁻¹ * a₂, b₁⁻¹ * b₂) ∈ K := by simpa using K.mul_mem (K.inv_mem h1) h2
      have hminv : ((a₁⁻¹ * a₂)⁻¹, (1 : B)) ∈ K := by simpa using K.inv_mem hm
      have hprod : ((a₁⁻¹ * a₂)⁻¹, (1 : B)) * (a₁⁻¹ * a₂, b₁⁻¹ * b₂) ∈ K :=
        K.mul_mem hminv hdiff
      simpa [goursatRight] using hprod
    · intro hn
      have hdiff : (a₁⁻¹ * a₂, b₁⁻¹ * b₂) ∈ K := by simpa using K.mul_mem (K.inv_mem h1) h2
      have hninv : ((1 : A), (b₁⁻¹ * b₂)⁻¹) ∈ K := by simpa using K.inv_mem hn
      have hprod : (a₁⁻¹ * a₂, b₁⁻¹ * b₂) * ((1 : A), (b₁⁻¹ * b₂)⁻¹) ∈ K :=
        K.mul_mem hdiff hninv
      simpa [goursatLeft] using hprod
  let fwd : (A ⧸ goursatLeft K) →* (B ⧸ goursatRight K) :=
    QuotientGroup.lift (goursatLeft K)
      { toFun := fun a => QuotientGroup.mk (pickB a)
        map_one' := by
          symm
          exact (hrelB 1 1 1 (pickB 1) K.one_mem (hpickB 1)).mp rfl
        map_mul' := fun a₁ a₂ => by
          change (QuotientGroup.mk (pickB (a₁ * a₂)) : B ⧸ goursatRight K) =
            QuotientGroup.mk (pickB a₁ * pickB a₂)
          exact (hrelB (a₁ * a₂) (a₁ * a₂) (pickB (a₁ * a₂)) (pickB a₁ * pickB a₂)
            (hpickB (a₁ * a₂)) (K.mul_mem (hpickB a₁) (hpickB a₂))).mp rfl }
      (fun a ha => by
        change (QuotientGroup.mk (pickB a) : B ⧸ goursatRight K) = QuotientGroup.mk 1
        have hainv : a⁻¹ ∈ goursatLeft K := (goursatLeft K).inv_mem ha
        exact (hrelB a 1 (pickB a) 1 (hpickB a) K.one_mem).mp
          (QuotientGroup.eq.mpr (by simpa using hainv)))
  let bwd : (B ⧸ goursatRight K) →* (A ⧸ goursatLeft K) :=
    QuotientGroup.lift (goursatRight K)
      { toFun := fun b => QuotientGroup.mk (pickA b)
        map_one' := by
          symm
          exact (hrelB 1 (pickA 1) 1 1 K.one_mem (hpickA 1)).mpr rfl
        map_mul' := fun b₁ b₂ => by
          change (QuotientGroup.mk (pickA (b₁ * b₂)) : A ⧸ goursatLeft K) =
            QuotientGroup.mk (pickA b₁ * pickA b₂)
          exact (hrelB (pickA (b₁ * b₂)) (pickA b₁ * pickA b₂) (b₁ * b₂) (b₁ * b₂)
            (hpickA (b₁ * b₂)) (K.mul_mem (hpickA b₁) (hpickA b₂))).mpr rfl }
      (fun b hb => by
        change (QuotientGroup.mk (pickA b) : A ⧸ goursatLeft K) = QuotientGroup.mk 1
        have hbinv : b⁻¹ ∈ goursatRight K := (goursatRight K).inv_mem hb
        exact (hrelB (pickA b) 1 b 1 (hpickA b) K.one_mem).mpr
          (QuotientGroup.eq.mpr (by simpa using hbinv)))
  let θ : (A ⧸ goursatLeft K) ≃* (B ⧸ goursatRight K) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun q => Quotient.inductionOn' q fun a => by
        change (QuotientGroup.mk (pickA (pickB a)) : A ⧸ goursatLeft K) = QuotientGroup.mk a
        exact (hrelB (pickA (pickB a)) a (pickB a) (pickB a) (hpickA _) (hpickB a)).mpr rfl
      right_inv := fun q => Quotient.inductionOn' q fun b => by
        change (QuotientGroup.mk (pickB (pickA b)) : B ⧸ goursatRight K) = QuotientGroup.mk b
        exact (hrelB (pickA b) (pickA b) (pickB (pickA b)) b (hpickB _) (hpickA b)).mp rfl
      map_mul' := fwd.map_mul }
  have hgraph : ∀ a b, (a, b) ∈ K ↔ θ (QuotientGroup.mk a) = QuotientGroup.mk b := by
    intro a b
    change (a, b) ∈ K ↔ (QuotientGroup.mk (pickB a) : B ⧸ goursatRight K) = QuotientGroup.mk b
    constructor
    · intro hab
      exact (hrelB a a (pickB a) b (hpickB a) hab).mp rfl
    · intro hq
      have hrb : (pickB a)⁻¹ * b ∈ goursatRight K := QuotientGroup.eq.mp hq
      have hprod : (a, pickB a) * ((1 : A), (pickB a)⁻¹ * b) ∈ K := K.mul_mem (hpickB a) hrb
      simpa using hprod
  have hcardK : K.index = (goursatRight K).index := by
    let ψ : (A × B) ⧸ K → B ⧸ goursatRight K := fun q =>
      Quotient.liftOn' q (fun p : A × B => QuotientGroup.mk p.2 * (θ (QuotientGroup.mk p.1))⁻¹)
        (fun p₁ p₂ hrel => by
          rw [QuotientGroup.leftRel_apply] at hrel
          have hθ := (hgraph (p₁.1⁻¹ * p₂.1) (p₁.2⁻¹ * p₂.2)).mp hrel
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv] at hθ
          calc (QuotientGroup.mk p₁.2 : B ⧸ goursatRight K) * (θ (QuotientGroup.mk p₁.1))⁻¹
              = QuotientGroup.mk p₂.2 * ((QuotientGroup.mk p₂.2)⁻¹ * QuotientGroup.mk p₁.2) *
                  (θ (QuotientGroup.mk p₁.1))⁻¹ := by group
            _ = QuotientGroup.mk p₂.2 * ((QuotientGroup.mk p₁.2)⁻¹ * QuotientGroup.mk p₂.2)⁻¹ *
                  (θ (QuotientGroup.mk p₁.1))⁻¹ := by group
            _ = QuotientGroup.mk p₂.2 * ((θ (QuotientGroup.mk p₁.1))⁻¹ * θ (QuotientGroup.mk p₂.1))⁻¹ *
                  (θ (QuotientGroup.mk p₁.1))⁻¹ := by rw [← hθ]
            _ = QuotientGroup.mk p₂.2 * (θ (QuotientGroup.mk p₂.1))⁻¹ := by group)
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn' with
        | _ p₁ =>
          induction q₂ using Quotient.inductionOn' with
          | _ p₂ =>
            apply Quotient.sound'
            rw [QuotientGroup.leftRel_apply]
            have hq' : (QuotientGroup.mk p₁.2 : B ⧸ goursatRight K) *
                (θ (QuotientGroup.mk p₁.1))⁻¹ =
                QuotientGroup.mk p₂.2 * (θ (QuotientGroup.mk p₂.1))⁻¹ := hq
            have hθ : θ (QuotientGroup.mk (p₁.1⁻¹ * p₂.1)) =
                QuotientGroup.mk (p₁.2⁻¹ * p₂.2) := by
              simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
              calc (θ (QuotientGroup.mk p₁.1))⁻¹ * θ (QuotientGroup.mk p₂.1)
                  = (QuotientGroup.mk p₁.2)⁻¹ * (QuotientGroup.mk p₁.2 *
                      (θ (QuotientGroup.mk p₁.1))⁻¹) * θ (QuotientGroup.mk p₂.1) := by group
                _ = (QuotientGroup.mk p₁.2)⁻¹ * (QuotientGroup.mk p₂.2 *
                      (θ (QuotientGroup.mk p₂.1))⁻¹) * θ (QuotientGroup.mk p₂.1) := by rw [hq']
                _ = (QuotientGroup.mk p₁.2)⁻¹ * QuotientGroup.mk p₂.2 := by group
            exact (hgraph _ _).mpr hθ
      · intro q
        induction q using Quotient.inductionOn' with
        | _ b =>
          refine ⟨QuotientGroup.mk ((1 : A), b), ?_⟩
          change (QuotientGroup.mk b : B ⧸ goursatRight K) * (θ (QuotientGroup.mk 1))⁻¹ =
            QuotientGroup.mk b
          simp
    exact Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
  have hcardMN : (goursatLeft K).index = (goursatRight K).index :=
    Nat.card_congr θ.toEquiv
  exact ⟨θ, hgraph, hcardK.trans hcardMN.symm, hcardK⟩

/-- **He–Rossman (2023) Corollary 15 (`hr23_corollary15_diag_maximal`):**
For any simple group `G`, `diagSubgroup G` is maximal in `G × G`: every `H ≤ G × G` strictly
containing `diagSubgroup G` equals `⊤`. -/
theorem hr23_corollary15_diag_maximal {G : Type*} [Group G] [IsSimpleGroup G]
    {H : Subgroup (G × G)} (hgt : diagSubgroup G < H) : H = ⊤ := by
  have hle : diagSubgroup G ≤ H := le_of_lt hgt
  have hA : ∀ a : G, ∃ b : G, (a, b) ∈ H := fun a => ⟨a, hle rfl⟩
  have hB : ∀ b : G, ∃ a : G, (a, b) ∈ H := fun b => ⟨b, hle rfl⟩
  have hN : (goursatLeft H).Normal := goursatLeft_normal H hA
  have hne : goursatLeft H ≠ ⊥ := by
    intro hbot
    apply not_le_of_gt hgt
    rintro ⟨p1, p2⟩ hp
    have hdiff : (p1 * p2⁻¹, (1 : G)) ∈ H := by
      simpa using H.mul_mem hp (hle (x := (p2⁻¹, p2⁻¹)) rfl)
    have h1 : p1 * p2⁻¹ = 1 := by
      have : p1 * p2⁻¹ ∈ (⊥ : Subgroup G) := hbot ▸ hdiff
      exact Subgroup.mem_bot.mp this
    show p1 = p2
    exact mul_inv_eq_one.mp h1
  have htop : goursatLeft H = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (goursatLeft H) hN with hbot | htop
    · exact absurd hbot hne
    · exact htop
  rw [eq_top_iff]
  rintro ⟨p1, p2⟩ _
  have h1 : (p1 * p2⁻¹, (1 : G)) ∈ H := by
    show p1 * p2⁻¹ ∈ goursatLeft H; rw [htop]; exact Subgroup.mem_top _
  have h2 : (p2, p2) ∈ H := hle rfl
  simpa using H.mul_mem h1 h2

/-- Coordinate slice `H ↾ {i} = {g ∈ G | Pi.mulSingle i g ∈ H}` of a subgroup `H ≤ (ι → G)`. -/
def sliceAt {ι : Type*} [DecidableEq ι] {G : Type*} [Group G]
    (i : ι) (H : Subgroup (ι → G)) : Subgroup G :=
  H.comap (MonoidHom.mulSingle (fun _ : ι => G) i)

/-- **Definition 16 (`IsSupport`):** A subset `T : Finset ι` supports `H ≤ (ι → G)` when every
coordinate outside `T` has full slice `sliceAt i H = ⊤`. -/
def IsSupport {ι : Type*} [DecidableEq ι] {G : Type*} [Group G]
    (H : Subgroup (ι → G)) (T : Finset ι) : Prop :=
  ∀ i : ι, i ∉ T → sliceAt i H = ⊤

/-- Every element of `ι → G` supported outside `T` belongs to `H` when `IsSupport H T`. -/
theorem mem_of_isSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    {H : Subgroup (ι → G)} {T : Finset ι} (hT : IsSupport H T)
    (f : ι → G) (hf : ∀ i ∈ T, f i = 1) : f ∈ H := by
  have hprod : ∀ (S : Finset ι) (g : ι → G), (∀ i ∉ S, g i = 1) →
      (∀ i ∈ S, sliceAt i H = ⊤) → g ∈ H := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro g hg _
      have hg1 : g = 1 := funext fun i => hg i (Finset.notMem_empty i)
      rw [hg1]; exact H.one_mem
    | insert a s ha ih =>
      intro g hg hslice
      let g' : ι → G := Function.update g a 1
      have hg' : g' ∈ H := ih g'
        (fun i hi => by
          by_cases hia : i = a
          · subst hia; simp [g']
          · simp [g', hia, hg i (by simp [hia, hi])])
        (fun i hi => hslice i (Finset.mem_insert_of_mem hi))
      have hsingle : Pi.mulSingle a (g a) ∈ H := by
        show g a ∈ sliceAt a H
        rw [hslice a (Finset.mem_insert_self a s)]
        exact Subgroup.mem_top _
      have hdecomp : g = Pi.mulSingle a (g a) * g' := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [g']
        · simp [g', hia]
      rw [hdecomp]; exact H.mul_mem hsingle hg'
  exact hprod Tᶜ f (fun i hi => hf i (by simpa using hi))
    (fun i hi => hT i (by simpa using hi))

/-- **He–Rossman (2023) Lemma 17 (`hr23_lemma17_normal_quotient_simple`):**
If `G` is a finite nonabelian simple group and `N ◁ (ι → G)` satisfies `(ι → G) ⧸ N ≃* G`,
then `N = (Pi.evalMonoidHom (fun _ => G) j).ker` for a unique coordinate `j : ι`. -/
theorem hr23_lemma17_normal_quotient_simple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (hna : NonAbelian G)
    (N : Subgroup (ι → G)) [N.Normal] (e : ((ι → G) ⧸ N) ≃* G) :
    ∃ j : ι, N = (Pi.evalMonoidHom (fun _ : ι => G) j).ker := by
  have hN_ne_top : N ≠ ⊤ := by
    intro htop
    obtain ⟨a, b, hab⟩ := hna
    have hsub : Subsingleton ((ι → G) ⧸ N) := by
      refine ⟨fun x y => ?_⟩
      induction x using Quotient.inductionOn' with
      | _ f₁ =>
        induction y using Quotient.inductionOn' with
        | _ f₂ =>
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply, htop]
          exact Subgroup.mem_top _
    exact hab (by
      have heq : e.symm a = e.symm b := Subsingleton.elim _ _
      have : a = b := e.symm.injective heq
      rw [this])
  have hslice_norm : ∀ i : ι, (sliceAt i N).Normal := fun i =>
    { conj_mem := fun g hg a => by
        have hconj : Pi.mulSingle i a * Pi.mulSingle i g * (Pi.mulSingle i a)⁻¹ ∈ N :=
          ‹N.Normal›.conj_mem (Pi.mulSingle i g) hg (Pi.mulSingle i a)
        have heq : Pi.mulSingle (M := fun _ => G) i (a * g * a⁻¹) =
            Pi.mulSingle (M := fun _ => G) i a * Pi.mulSingle (M := fun _ => G) i g *
              (Pi.mulSingle (M := fun _ => G) i a)⁻¹ := by
          funext t
          by_cases hti : t = i
          · subst hti; simp
          · simp [hti]
        show Pi.mulSingle i (a * g * a⁻¹) ∈ N
        rw [heq]; exact hconj }
  have hex_bot : ∃ j : ι, sliceAt j N = ⊥ := by
    by_contra hall
    push Not at hall
    have htop_all : ∀ i : ι, sliceAt i N = ⊤ := fun i => by
      have := hslice_norm i
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (sliceAt i N) this with hb | ht
      · exact absurd hb (hall i)
      · exact ht
    have hNtop : N = ⊤ := eq_top_iff.mpr fun f _ =>
      mem_of_isSupport (T := ∅) (fun i _ => htop_all i) f (fun _ hi => absurd hi (Finset.notMem_empty _))
    exact hN_ne_top hNtop
  rcases hex_bot with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have hle : N ≤ (Pi.evalMonoidHom (fun _ : ι => G) j).ker := by
    intro f hf
    show f j = 1
    have hcenter : f j ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro a
      let c : ι → G := Pi.mulSingle (M := fun _ => G) j a * f *
        (Pi.mulSingle (M := fun _ => G) j a)⁻¹ * f⁻¹
      have hcN : c ∈ N :=
        N.mul_mem (‹N.Normal›.conj_mem f hf (Pi.mulSingle (M := fun _ => G) j a))
          (N.inv_mem hf)
      have hc_eq : c = Pi.mulSingle j (a * f j * a⁻¹ * (f j)⁻¹) := by
        funext t
        by_cases htj : t = j
        · subst htj; simp [c]
        · simp [c, htj]
      have hmem : a * f j * a⁻¹ * (f j)⁻¹ ∈ sliceAt j N := by
        show Pi.mulSingle j (a * f j * a⁻¹ * (f j)⁻¹) ∈ N
        rw [← hc_eq]; exact hcN
      rw [hj, Subgroup.mem_bot] at hmem
      calc a * f j = (a * f j * a⁻¹ * (f j)⁻¹) * (f j * a) := by group
        _ = 1 * (f j * a) := by rw [hmem]
        _ = f j * a := one_mul _
    rw [center_eq_bot_of_nonAbelian_simple hna, Subgroup.mem_bot] at hcenter
    exact hcenter
  have hidx_N : N.index = Nat.card G := Nat.card_congr e.toEquiv
  have hsurj : Function.Surjective (Pi.evalMonoidHom (fun _ : ι => G) j) := fun g =>
    ⟨Pi.mulSingle j g, by simp⟩
  have hidx_ker : (Pi.evalMonoidHom (fun _ : ι => G) j).ker.index = Nat.card G :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
  have hrel : N.relIndex (Pi.evalMonoidHom (fun _ : ι => G) j).ker = 1 := by
    have hmul := Subgroup.relIndex_mul_index hle
    rw [hidx_N, hidx_ker] at hmul
    have hGpos : 0 < Nat.card G := Nat.card_pos
    nlinarith
  have hsub_top : N.subgroupOf (Pi.evalMonoidHom (fun _ : ι => G) j).ker = ⊤ :=
    Subgroup.index_eq_one.mp hrel
  refine le_antisymm hle fun f hf => ?_
  have hmem : (⟨f, hf⟩ : (Pi.evalMonoidHom (fun _ : ι => G) j).ker) ∈
      N.subgroupOf (Pi.evalMonoidHom (fun _ : ι => G) j).ker := hsub_top ▸ Subgroup.mem_top _
  exact hmem

/-- Exact index factorization for any subgroup `H ≤ A × B`:
`H.index = (goursatLeft H).index * (H.map (MonoidHom.snd A B)).index`. -/
theorem subgroup_prod_index_eq {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (H : Subgroup (A × B)) :
    H.index = (goursatLeft H).index * (H.map (MonoidHom.snd A B)).index := by
  let H₂ := H.map (MonoidHom.snd A B)
  let π₂ : H →* H₂ :=
    { toFun := fun x => ⟨x.1.2, ⟨x.1, x.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ₂_surj : Function.Surjective π₂ := by
    rintro ⟨b, ⟨⟨a, b'⟩, hab, rfl⟩⟩
    exact ⟨⟨(a, b'), hab⟩, rfl⟩
  have hker_card : Nat.card π₂.ker = Nat.card (goursatLeft H) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1.1, by
          have h2 : x.1.1.2 = 1 := congrArg Subtype.val x.2
          have hm : (x.1.1.1, x.1.1.2) ∈ H := x.1.2
          rw [h2] at hm; exact hm⟩
        invFun := fun a => ⟨⟨(a.1, 1), a.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, h2⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Prod.ext
          · rfl
          · exact (congrArg Subtype.val h2).symm
        right_inv := fun ⟨_, _⟩ => rfl }
  have hH_card : Nat.card H = Nat.card (goursatLeft H) * Nat.card H₂ := by
    have h1 := Subgroup.index_mul_card π₂.ker
    have hidx : π₂.ker.index = Nat.card H₂ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π₂ hπ₂_surj).toEquiv
    rw [hidx, hker_card, mul_comm] at h1
    exact h1.symm
  have hAB : H.index * Nat.card H = Nat.card A * Nat.card B := by
    rw [Subgroup.index_mul_card, Nat.card_prod]
  have hA : (goursatLeft H).index * Nat.card (goursatLeft H) = Nat.card A :=
    Subgroup.index_mul_card _
  have hB : H₂.index * Nat.card H₂ = Nat.card B := Subgroup.index_mul_card _
  have hmul : H.index * (Nat.card (goursatLeft H) * Nat.card H₂) =
      ((goursatLeft H).index * H₂.index) * (Nat.card (goursatLeft H) * Nat.card H₂) := by
    calc H.index * (Nat.card (goursatLeft H) * Nat.card H₂)
        = H.index * Nat.card H := by rw [hH_card]
      _ = Nat.card A * Nat.card B := hAB
      _ = ((goursatLeft H).index * Nat.card (goursatLeft H)) * (H₂.index * Nat.card H₂) := by
          rw [hA, hB]
      _ = ((goursatLeft H).index * H₂.index) * (Nat.card (goursatLeft H) * Nat.card H₂) := by ring
  have hpos : 0 < Nat.card (goursatLeft H) * Nat.card H₂ := Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Coordinate splitting equivalence `(Fin (k + 1) → G) ≃* (Fin k → G) × G`. -/
def finSuccSplitMulEquiv (G : Type*) [Group G] (k : Nat) :
    (Fin (k + 1) → G) ≃* (Fin k → G) × G where
  toFun f := (fun i => f i.castSucc, f (Fin.last k))
  invFun p i := if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2
  left_inv f := by
    funext i
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hi : i = Fin.last k := Fin.ext (by simp; omega)
      rw [hi]
  right_inv p := by
    apply Prod.ext
    · funext i; simp
    · simp
  map_mul' f g := rfl

/-- **CFSG-Free `Corollary 19` (`hr23_corollary19_cfsg_free`):**
Let `G` be a finite nonabelian simple group and `c ≥ 1` satisfy `c ^ 2 ≤ Nat.card G` and
`∀ A < ⊤, c ≤ A.index`. Then every subgroup `H ≤ (Fin k → G)` admits a support `T : Finset (Fin k)`
such that `c ^ T.card ≤ H.index`. -/
theorem hr23_corollary19_cfsg_free {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hna : NonAbelian G) {c : Nat} (hc : 1 ≤ c) (hc_sq : c ^ 2 ≤ Nat.card G)
    (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index) :
    ∀ (k : Nat) (H : Subgroup (Fin k → G)),
      ∃ T : Finset (Fin k), IsSupport H T ∧ c ^ T.card ≤ H.index := by
  intro k
  induction k with
  | zero =>
    intro H
    refine ⟨∅, fun i => Fin.elim0 i, ?_⟩
    simp [Nat.one_le_iff_ne_zero.mpr (Subgroup.index_ne_zero_of_finite (H := H))]
  | succ k ih =>
    intro H
    let e := finSuccSplitMulEquiv G k
    let K : Subgroup ((Fin k → G) × G) := H.map e.toMonoidHom
    have hK_idx : K.index = H.index := by
      refine Nat.card_congr
        { toFun := fun q => Quotient.liftOn' q (fun p => QuotientGroup.mk (e.symm p))
            (fun p₁ p₂ hrel => by
              apply Quotient.sound'
              rw [QuotientGroup.leftRel_apply] at hrel ⊢
              rcases hrel with ⟨x, hx, hxe⟩
              have : (e.symm p₁)⁻¹ * e.symm p₂ = x := by
                apply e.injective; simpa [map_mul, map_inv] using hxe.symm
              rw [this]; exact hx)
          invFun := fun q => Quotient.liftOn' q (fun f => QuotientGroup.mk (e f))
            (fun f₁ f₂ hrel => by
              apply Quotient.sound'
              rw [QuotientGroup.leftRel_apply] at hrel ⊢
              exact ⟨f₁⁻¹ * f₂, hrel, by simp [map_mul, map_inv]⟩)
          left_inv := fun q => Quotient.inductionOn' q fun p => by
            change QuotientGroup.mk (e (e.symm p)) = QuotientGroup.mk p; simp
          right_inv := fun q => Quotient.inductionOn' q fun f => by
            change QuotientGroup.mk (e.symm (e f)) = QuotientGroup.mk f; simp }
    let N₁ : Subgroup (Fin k → G) := goursatLeft K
    let H₁ : Subgroup (Fin k → G) := K.map (MonoidHom.fst (Fin k → G) G)
    let H₂ : Subgroup G := K.map (MonoidHom.snd (Fin k → G) G)
    have hidx_fac : H.index = N₁.index * H₂.index := by
      rw [← hK_idx]; exact subgroup_prod_index_eq K
    have hN₁_slice : ∀ i : Fin k, sliceAt i N₁ ≤ sliceAt i.castSucc H := by
      intro i g hg
      have hmemK : (Pi.mulSingle i g, (1 : G)) ∈ K := hg
      rcases hmemK with ⟨f, hf, hfe⟩
      have hfeq : f = Pi.mulSingle i.castSucc g := by
        apply e.injective
        change e f = _ at hfe; rw [hfe]
        apply Prod.ext
        · funext r
          change (Pi.mulSingle (M := fun _ => G) i g) r =
            (Pi.mulSingle (M := fun _ => G) i.castSucc g) r.castSucc
          by_cases hri : r = i
          · subst hri; simp
          · have hne : r.castSucc ≠ i.castSucc := fun h => hri (Fin.castSucc_inj.mp h)
            simp [hri, hne]
        · change (1 : G) = (Pi.mulSingle (M := fun _ => G) i.castSucc g) (Fin.last k)
          have hne : Fin.last k ≠ i.castSucc := Fin.ne_of_gt i.is_lt
          simp [hne]
      show Pi.mulSingle i.castSucc g ∈ H
      rw [← hfeq]; exact hf
    by_cases hH₂_top : H₂ = ⊤
    · let Ksub : Subgroup (H₁ × G) := K.comap (MonoidHom.prodMap H₁.subtype (MonoidHom.id G))
      have hKsub_A : ∀ a : H₁, ∃ b : G, (a, b) ∈ Ksub := by
        rintro ⟨f, ⟨p, hpK, rfl⟩⟩
        exact ⟨p.2, hpK⟩
      have hKsub_B : ∀ b : G, ∃ a : H₁, (a, b) ∈ Ksub := by
        intro b
        have hb : b ∈ H₂ := hH₂_top ▸ Subgroup.mem_top b
        rcases hb with ⟨p, hpK, rfl⟩
        exact ⟨⟨p.1, ⟨p, hpK, rfl⟩⟩, hpK⟩
      have hMnorm : (goursatLeft Ksub).Normal := goursatLeft_normal Ksub hKsub_A
      have hNnorm : (goursatRight Ksub).Normal := goursatRight_normal Ksub hKsub_B
      obtain ⟨θ, _, hKsub_idx_M, hKsub_idx_N⟩ := hr23_lemma14_goursat Ksub hKsub_A hKsub_B
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (goursatRight Ksub) hNnorm with hNbot | hNtop
      · -- Subcase B2: `goursatRight Ksub = ⊥`, so `H₁ ⧸ M ≃* G` and `H.index = H₁.index * |G|`.
        have hN₁_le_H₁ : N₁ ≤ H₁ := fun f hf => ⟨(f, 1), hf, rfl⟩
        have hM_eq : goursatLeft Ksub = N₁.subgroupOf H₁ := by ext ⟨f, hf⟩; rfl
        have hM_idx : (goursatLeft Ksub).index = Nat.card G := by
          have h1 : (goursatRight Ksub).index = Nat.card G := by
            rw [hNbot, Subgroup.index_bot]
          omega
        have hN₁_idx : N₁.index = H₁.index * Nat.card G := by
          have hrel := Subgroup.relIndex_mul_index hN₁_le_H₁
          have hrel_eq : N₁.relIndex H₁ = Nat.card G := by
            show (N₁.subgroupOf H₁).index = Nat.card G
            rw [← hM_eq]; exact hM_idx
          rw [hrel_eq, mul_comm] at hrel; exact hrel.symm
        have hH_idx_eq : H.index = H₁.index * Nat.card G := by
          rw [hidx_fac, hH₂_top, Subgroup.index_top, mul_one, hN₁_idx]
        obtain ⟨T₁, hT₁_supp, hT₁_card⟩ := ih H₁
        let eBot : (G ⧸ goursatRight Ksub) ≃* G :=
          (QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot
        let ψ : H₁ →* G := eBot.toMonoidHom.comp (θ.toMonoidHom.comp (QuotientGroup.mk' _))
        have hψ_surj : Function.Surjective ψ :=
          eBot.surjective.comp (θ.surjective.comp (QuotientGroup.mk'_surjective (goursatLeft Ksub)))
        have hψ_ker : ∀ x : H₁, ψ x = 1 ↔ x.1 ∈ N₁ := by
          intro x
          change eBot (θ (QuotientGroup.mk x)) = 1 ↔ x.1 ∈ N₁
          rw [map_eq_one_iff _ eBot.injective, map_eq_one_iff _ θ.injective,
            QuotientGroup.eq_one_iff, hM_eq]
          rfl
        let freeSub : Subgroup (Fin k → G) :=
          { carrier := {f | ∀ i ∈ T₁, f i = 1}
            mul_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
            one_mem' := fun _ _ => rfl
            inv_mem' := fun {a} ha i hi => by simp [ha i hi] }
        have hfree_le : freeSub ≤ H₁ := fun f hf => mem_of_isSupport hT₁_supp f hf
        let freeInH₁ : Subgroup H₁ := freeSub.subgroupOf H₁
        have hfree_norm : freeInH₁.Normal :=
          { conj_mem := fun x hx g => by
              intro i hi
              have hxi : x.1 i = 1 := hx i hi
              change (g.1 * x.1 * g.1⁻¹) i = 1
              simp [hxi] }
        let imFree : Subgroup G := freeInH₁.map ψ
        have him_norm : imFree.Normal :=
          { conj_mem := by
              rintro _ ⟨x, hx, rfl⟩ g
              obtain ⟨h, rfl⟩ := hψ_surj g
              exact ⟨h * x * h⁻¹, hfree_norm.conj_mem x hx h, by simp⟩ }
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal imFree him_norm with him_bot | him_top
        · -- `freeSub ≤ N₁`, so `T₁ ∪ {last k}` supports `H`!
          let T : Finset (Fin (k + 1)) :=
            insert (Fin.last k) (T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)
          have hlast_not : Fin.last k ∉ T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
            intro i _; exact Fin.ne_of_lt i.is_lt
          refine ⟨T, ?_, ?_⟩
          · intro j hj
            have hj_ne : j ≠ Fin.last k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
            let i : Fin k := ⟨j.1, by have := j.is_lt; have : j.1 ≠ k := fun h => hj_ne (Fin.ext h); omega⟩
            have hj_eq : j = i.castSucc := Fin.ext rfl
            have hi_not : i ∉ T₁ := fun hi =>
              hj (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, hj_eq.symm⟩))
            rw [hj_eq, eq_top_iff]
            intro g _
            apply hN₁_slice i
            show Pi.mulSingle i g ∈ N₁
            have hmem_free : Pi.mulSingle i g ∈ freeSub := fun r hr => by
              have hri : r ≠ i := fun h => hi_not (h ▸ hr)
              simp [hri]
            have hψ1 : ψ ⟨Pi.mulSingle i g, hfree_le hmem_free⟩ = 1 := by
              have hmem_im : ψ ⟨Pi.mulSingle i g, hfree_le hmem_free⟩ ∈ imFree :=
                ⟨⟨Pi.mulSingle i g, hfree_le hmem_free⟩, hmem_free, rfl⟩
              rw [him_bot, Subgroup.mem_bot] at hmem_im; exact hmem_im
            exact (hψ_ker _).mp hψ1
          · have hcardT : T.card = T₁.card + 1 := by
              rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map]
            have hc_le_G : c ≤ Nat.card G := le_trans (by nlinarith) hc_sq
            rw [hcardT, pow_succ, hH_idx_eq]
            exact Nat.mul_le_mul hT₁_card hc_le_G
        · -- `ψ(freeSub) = G`, so apply `Lemma 17` on `ι := {i : Fin k // i ∉ T₁}`!
          let compEquiv : ({i : Fin k // i ∉ T₁} → G) ≃* freeInH₁ :=
            { toFun := fun f =>
                let f' : Fin k → G := fun i => if hi : i ∉ T₁ then f ⟨i, hi⟩ else 1
                have hf'_free : f' ∈ freeSub := fun i hi => by simp [f', hi]
                ⟨⟨f', hfree_le hf'_free⟩, hf'_free⟩
              invFun := fun x i => x.1.1 i.1
              left_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi]
              right_inv := fun x => by
                apply Subtype.ext; apply Subtype.ext; funext i
                by_cases hi : i ∉ T₁
                · simp [hi]
                · simp only [hi, ↓reduceDIte]
                  exact (x.2 i (by simpa using hi)).symm
              map_mul' := fun f g => by
                apply Subtype.ext; apply Subtype.ext; funext i
                by_cases hi : i ∉ T₁
                · simp [hi]
                · have hin : i ∈ T₁ := not_not.mp hi
                  simp [hin] }
          let ψcomp : ({i : Fin k // i ∉ T₁} → G) →* G :=
            (ψ.comp freeInH₁.subtype).comp compEquiv.toMonoidHom
          have hψcomp_surj : Function.Surjective ψcomp := by
            intro g
            have hg : g ∈ imFree := him_top ▸ Subgroup.mem_top g
            rcases hg with ⟨x, hx, rfl⟩
            exact ⟨compEquiv.symm ⟨x, hx⟩, by simp [ψcomp]⟩
          have eQuot : (({i : Fin k // i ∉ T₁} → G) ⧸ ψcomp.ker) ≃* G :=
            QuotientGroup.quotientKerEquivOfSurjective ψcomp hψcomp_surj
          obtain ⟨j0, hj0⟩ := hr23_lemma17_normal_quotient_simple hna ψcomp.ker eQuot
          let T : Finset (Fin (k + 1)) :=
            insert (Fin.last k)
              (insert j0.1.castSucc (T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩))
          have hcardT : T.card ≤ T₁.card + 2 := by
            calc T.card
                ≤ (insert j0.1.castSucc (T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ ((T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩).card + 1) + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = T₁.card + 2 := by rw [Finset.card_map]
          refine ⟨T, ?_, ?_⟩
          · intro j hj
            have hj_ne : j ≠ Fin.last k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
            let i : Fin k := ⟨j.1, by have := j.is_lt; have : j.1 ≠ k := fun h => hj_ne (Fin.ext h); omega⟩
            have hj_eq : j = i.castSucc := Fin.ext rfl
            have hi_ne_j0 : i ≠ j0.1 := fun h =>
              hj (Finset.mem_insert_of_mem (by rw [hj_eq, h]; exact Finset.mem_insert_self _ _))
            have hi_not : i ∉ T₁ := fun hi =>
              hj (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨i, hi, hj_eq.symm⟩)))
            rw [hj_eq, eq_top_iff]
            intro g _
            apply hN₁_slice i
            show Pi.mulSingle i g ∈ N₁
            let f : {r : Fin k // r ∉ T₁} → G := Pi.mulSingle ⟨i, hi_not⟩ g
            have hf_ker : f ∈ ψcomp.ker := by
              rw [hj0]
              show f j0 = 1
              have hne : j0 ≠ ⟨i, hi_not⟩ := fun h => hi_ne_j0 (congrArg Subtype.val h).symm
              simp [f, hne]
            have hcomp_eq : (compEquiv f).1.1 = Pi.mulSingle i g := by
              funext r
              by_cases hr : r = i
              · subst hr; simp [compEquiv, f, hi_not]
              · by_cases hrT : r ∉ T₁
                · have hne : (⟨r, hrT⟩ : {t : Fin k // t ∉ T₁}) ≠ ⟨i, hi_not⟩ := fun h =>
                    hr (congrArg Subtype.val h)
                  simp [compEquiv, f, hrT, hne, hr]
                · simp [compEquiv, hrT, hr]
            have hψ1 : ψ (compEquiv f).1 = 1 := hf_ker
            have hmemN₁ : (compEquiv f).1.1 ∈ N₁ := (hψ_ker _).mp hψ1
            rwa [hcomp_eq] at hmemN₁
          · rw [hH_idx_eq]
            calc c ^ T.card
                ≤ c ^ (T₁.card + 2) := Nat.pow_le_pow_right hc hcardT
              _ = c ^ T₁.card * c ^ 2 := by rw [pow_add]
              _ ≤ H₁.index * Nat.card G := Nat.mul_le_mul hT₁_card hc_sq
      · -- Subcase B1: `goursatRight Ksub = ⊤`, so `sliceAt (last k) H = ⊤` and `H.index = H₁.index`.
        have hN₁_eq_H₁ : N₁ = H₁ := by
          refine le_antisymm (fun f hf => ⟨(f, 1), hf, rfl⟩) fun f hf => ?_
          rcases hf with ⟨⟨f', b⟩, hpK, rfl⟩
          have hb1 : ((1 : H₁), b⁻¹) ∈ Ksub := by
            have : b⁻¹ ∈ goursatRight Ksub := hNtop ▸ Subgroup.mem_top b⁻¹
            exact this
          have hprod : (f', b) * ((1 : Fin k → G), b⁻¹) ∈ K := K.mul_mem hpK hb1
          simpa [N₁, goursatLeft] using hprod
        have hH_idx_eq : H.index = H₁.index := by
          rw [hidx_fac, hH₂_top, Subgroup.index_top, mul_one, hN₁_eq_H₁]
        have hlast_top : sliceAt (Fin.last k) H = ⊤ := by
          rw [eq_top_iff]
          intro g _
          have hgK : ((1 : Fin k → G), g) ∈ K := by
            have : g ∈ goursatRight Ksub := hNtop ▸ Subgroup.mem_top g
            exact this
          rcases hgK with ⟨f, hf, hfe⟩
          have hfeq : f = Pi.mulSingle (Fin.last k) g := by
            apply e.injective
            change e f = _ at hfe; rw [hfe]
            apply Prod.ext
            · funext r
              change (1 : G) = (Pi.mulSingle (M := fun _ => G) (Fin.last k) g) r.castSucc
              have hne : r.castSucc ≠ Fin.last k := Fin.ne_of_lt r.is_lt
              simp [hne]
            · change g = (Pi.mulSingle (M := fun _ => G) (Fin.last k) g) (Fin.last k); simp
          show Pi.mulSingle (Fin.last k) g ∈ H
          rw [← hfeq]; exact hf
        obtain ⟨T₁, hT₁_supp, hT₁_card⟩ := ih H₁
        let T : Finset (Fin (k + 1)) := T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩
        refine ⟨T, ?_, ?_⟩
        · intro j hj
          by_cases hlast : j = Fin.last k
          · rw [hlast]; exact hlast_top
          · let i : Fin k := ⟨j.1, by have := j.is_lt; have : j.1 ≠ k := fun h => hlast (Fin.ext h); omega⟩
            have hj_eq : j = i.castSucc := Fin.ext rfl
            have hi_not : i ∉ T₁ := fun hi =>
              hj (Finset.mem_map.mpr ⟨i, hi, hj_eq.symm⟩)
            rw [hj_eq, eq_top_iff]
            intro g _
            apply hN₁_slice i
            rw [hN₁_eq_H₁, hT₁_supp i hi_not]
            exact Subgroup.mem_top g
        · rw [Finset.card_map, hH_idx_eq]; exact hT₁_card
    · -- Case A: `H₂ < ⊤`, so `c ≤ H₂.index` and we apply IH directly to `N₁`!
      have hH₂_lt : H₂ < ⊤ := lt_top_iff_ne_top.mpr hH₂_top
      have hc_le : c ≤ H₂.index := hc_idx H₂ hH₂_lt
      obtain ⟨T₁, hT₁_supp, hT₁_card⟩ := ih N₁
      let T : Finset (Fin (k + 1)) :=
        insert (Fin.last k) (T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)
      have hlast_not : Fin.last k ∉ T₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro i _; exact Fin.ne_of_lt i.is_lt
      refine ⟨T, ?_, ?_⟩
      · intro j hj
        have hj_ne : j ≠ Fin.last k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
        let i : Fin k := ⟨j.1, by have := j.is_lt; have : j.1 ≠ k := fun h => hj_ne (Fin.ext h); omega⟩
        have hj_eq : j = i.castSucc := Fin.ext rfl
        have hi_not : i ∉ T₁ := fun hi =>
          hj (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, hj_eq.symm⟩))
        rw [hj_eq, eq_top_iff]
        intro g _
        apply hN₁_slice i
        rw [hT₁_supp i hi_not]; exact Subgroup.mem_top g
      · rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map, pow_succ, hidx_fac]
        exact Nat.mul_le_mul hT₁_card hc_le

/-! ## Section 2: Shifted-Diagonal Supergroup `Q`, Exact Stabilizer, & Interval Measure `μ` -/

/-- Parameter group `QParam G k = Fin (k - 1) → G × G` encoding interior boundary pairs
`(g_{2i}, g_{2i+1})` with endpoints fixed at `g_1 = g_{2k} = 1`. -/
abbrev QParam {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) : Type :=
  Fin (k - 1) → G × G

/-- Left action element of `q : QParam G k` on matrix index `j : Fin k`. -/
def qLeftAct {n k : Nat} {G : Subgroup (Equiv.Perm (Fin n))} (q : QParam G k) (j : Fin k) : G :=
  if h : 0 < j.1 then (q ⟨j.1 - 1, by omega⟩).2 else 1

/-- Right action element of `q : QParam G k` on matrix index `j : Fin k`. -/
def qRightAct {n k : Nat} {G : Subgroup (Equiv.Perm (Fin n))} (q : QParam G k) (j : Fin k) : G :=
  if h : j.1 < k - 1 then (q ⟨j.1, h⟩).1 else 1

/-- Permutation of `Fin (k * n * n)` induced by `q : QParam G k`. -/
def qPerm {n k : Nat} {G : Subgroup (Equiv.Perm (Fin n))} (q : QParam G k) :
    Equiv.Perm (Fin (k * n * n)) :=
  let mid : Equiv.Perm (Fin k × Fin n × Fin n) :=
    { toFun := fun ⟨j, a, b⟩ => (j, (qLeftAct q j).1 a, (qRightAct q j).1 b)
      invFun := fun ⟨j, a, b⟩ => (j, (qLeftAct q j).1⁻¹ a, (qRightAct q j).1⁻¹ b)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  ((wordVarEquiv k n).symm.trans mid).trans (wordVarEquiv k n)

/-- Action of `qPerm q` on `wordVarEquiv k n (j, a, b)`. -/
@[simp] theorem qPerm_apply {n k : Nat} {G : Subgroup (Equiv.Perm (Fin n))} (q : QParam G k)
    (j : Fin k) (a b : Fin n) :
    qPerm q (wordVarEquiv k n (j, a, b)) =
      wordVarEquiv k n (j, (qLeftAct q j).1 a, (qRightAct q j).1 b) := by
  simp [qPerm]

/-- Group homomorphism `embedBlockQ : QParam G k →* Equiv.Perm (Fin (k * n * n))`. -/
def embedBlockQ {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    QParam G k →* Equiv.Perm (Fin (k * n * n)) where
  toFun := qPerm
  map_one' := by
    refine Equiv.ext fun idx => ?_
    obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
    simp [qLeftAct, qRightAct]
  map_mul' q₁ q₂ := by
    refine Equiv.ext fun idx => ?_
    obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
    simp only [Equiv.Perm.mul_apply, qPerm_apply]
    refine congrArg (wordVarEquiv k n) (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [qLeftAct]; split_ifs <;> simp
    · simp only [qRightAct]; split_ifs <;> simp

/-- `embedBlockQ` is injective for every `NeZero n`. -/
theorem embedBlockQ_injective {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    Function.Injective (embedBlockQ G k) := by
  intro q₁ q₂ hq
  funext r
  apply Prod.ext
  · apply Subtype.ext; refine Equiv.ext fun b => ?_
    have hact := congrArg (fun π => π (wordVarEquiv k n (⟨r.1, by omega⟩, 0, b))) hq
    simp only [embedBlockQ, MonoidHom.coe_mk, OneHom.coe_mk, qPerm_apply,
      Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and] at hact
    have hR : ∀ q : QParam G k, qRightAct q ⟨r.1, by omega⟩ = (q r).1 := fun q => by
      simp [qRightAct, r.is_lt]
    simpa [hR] using hact.2
  · apply Subtype.ext; refine Equiv.ext fun a => ?_
    have hact := congrArg (fun π => π (wordVarEquiv k n (⟨r.1 + 1, by omega⟩, a, 0))) hq
    simp only [embedBlockQ, MonoidHom.coe_mk, OneHom.coe_mk, qPerm_apply,
      Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and] at hact
    have hL : ∀ q : QParam G k, qLeftAct q ⟨r.1 + 1, by omega⟩ = (q r).2 := fun q => by
      simp [qLeftAct]
    simpa [hL] using hact.1

/-- Ambient supergroup `QSub G k ≤ Equiv.Perm (Fin (k * n * n))` (`Q = {g ∈ G^{2k} : g_1 = g_{2k} = 1}`). -/
def QSub {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    Subgroup (Equiv.Perm (Fin (k * n * n))) where
  carrier := Set.range (embedBlockQ G k)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ a b⟩
  one_mem' := ⟨1, map_one _⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv _ a⟩

/-- Group isomorphism `QParam G k ≃* QSub G k`. -/
noncomputable def qParamEquiv {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    QParam G k ≃* QSub G k :=
  let f : QParam G k →* QSub G k :=
    { toFun := fun q => ⟨embedBlockQ G k q, ⟨q, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b) }
  MulEquiv.ofBijective f
    ⟨fun _ _ h => embedBlockQ_injective G k (congrArg Subtype.val h),
     fun ⟨_, ⟨q, hq⟩⟩ => ⟨q, Subtype.ext hq⟩⟩

/-- Underlying permutation of `qParamEquiv G k q` is `embedBlockQ G k q`. -/
@[simp] theorem qParamEquiv_val {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat)
    (q : QParam G k) : (qParamEquiv G k q).1 = embedBlockQ G k q :=
  rfl

/-- Action of `embedBlockQ G k q` on `wordInput M`. -/
theorem permActInput_embedBlockQ {n k : Nat} {G : Subgroup (Equiv.Perm (Fin n))}
    (q : QParam G k) (M : Fin k → Equiv.Perm (Fin n)) :
    permActInput (embedBlockQ G k q) (wordInput M) =
      wordInput (fun j => (qLeftAct q j).1 * M j * (qRightAct q j).1⁻¹) := by
  funext idx
  obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  have hinv : (embedBlockQ G k q)⁻¹ (wordVarEquiv k n (j, a, b)) =
      wordVarEquiv k n (j, (qLeftAct q j).1⁻¹ a, (qRightAct q j).1⁻¹ b) := by
    apply (embedBlockQ G k q).injective
    simp [embedBlockQ]
  simp only [permActInput, hinv, wordInput_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Equiv.Perm.mul_apply]
  exact ⟨fun heq => by rw [← heq]; simp, fun heq => by simp [heq]⟩

/-- `wordDomain G k` is invariant under `QSub G k`. -/
theorem wordDomain_QSub_invariant {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    IsDomainInvariant (QSub G k) (wordDomain G k) := by
  rintro ⟨_, ⟨q, rfl⟩⟩ _ ⟨M, rfl⟩
  exact ⟨fun j => ⟨_, G.mul_mem (G.mul_mem (qLeftAct q j).2 (M j).2) (G.inv_mem (qRightAct q j).2)⟩,
    permActInput_embedBlockQ q _⟩

/-- Diagonal embedding `(Fin (k - 1) → G) →* QParam G k`. -/
def diagParamEmb {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    (Fin (k - 1) → G) →* QParam G k where
  toFun h r := (h r, h r)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `embedBlockQ G k (diagParamEmb G k h)` equals `shiftedDiagHom G k h`. -/
theorem embedBlockQ_diagParamEmb {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat)
    (h : Fin (k - 1) → G) :
    embedBlockQ G k (diagParamEmb G k h) = shiftedDiagHom G k h := by
  refine Equiv.ext fun idx => ?_
  obtain ⟨⟨j, a, b⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  simp only [embedBlockQ, MonoidHom.coe_mk, OneHom.coe_mk, qPerm_apply, shiftedDiagHom,
    shiftedDiagPerm, fullShiftPerm_apply]
  refine congrArg (wordVarEquiv k n) (Prod.ext rfl (Prod.ext ?_ ?_))
  · simp only [qLeftAct, diagParamEmb, extendBoundaryOnes, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  · simp only [qRightAct, diagParamEmb, extendBoundaryOnes, Fin.val_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    split_ifs <;> first | rfl | omega

/-- The shifted-diagonal subgroup inside `QSub G k`. -/
noncomputable def shiftedDiagInQ {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    Subgroup (QSub G k) :=
  ((diagParamEmb G k).range).map (qParamEquiv G k).toMonoidHom

/-- The diagonal subgroup `G^{k-1}` inside `QParam G k`. -/
def diagParamSub {n : Nat} (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) : Subgroup (QParam G k) where
  carrier := {q | ∀ r, (q r).1 = (q r).2}
  mul_mem' {a b} ha hb r := by show (a r).1 * (b r).1 = (a r).2 * (b r).2; rw [ha r, hb r]
  one_mem' _ := rfl
  inv_mem' {a} ha r := by show (a r).1⁻¹ = (a r).2⁻¹; rw [ha r]

/-- `shiftedDiagInQ G k` pulls back along `qParamEquiv` to `diagParamSub G k`. -/
theorem comap_shiftedDiagInQ {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    (shiftedDiagInQ G k).comap (qParamEquiv G k).toMonoidHom = diagParamSub G k := by
  ext q
  simp only [Subgroup.mem_comap, shiftedDiagInQ, Subgroup.mem_map]
  constructor
  · rintro ⟨q', ⟨h, rfl⟩, hq'⟩
    have heq := (qParamEquiv G k).injective hq'
    rw [← heq]; intro _; rfl
  · intro hq
    refine ⟨q, ⟨fun r => (q r).1, funext fun r => Prod.ext rfl (hq r)⟩, rfl⟩

/-- Every element of `shiftedDiagInQ G k` lies in `shiftedDiagGroup G k`. -/
theorem shiftedDiagInQ_val_mem {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat)
    {q : QSub G k} (hq : q ∈ shiftedDiagInQ G k) : q.1 ∈ shiftedDiagGroup G k := by
  rcases hq with ⟨_, ⟨h, rfl⟩, rfl⟩
  refine ⟨h, ?_⟩
  change shiftedDiagHom G k h = (qParamEquiv G k (diagParamEmb G k h)).1
  rw [qParamEquiv_val, embedBlockQ_diagParamEmb]

/-- Extended `Word_{G, k}` Boolean function on `{0, 1}^{k n^2}` agreeing with `wordFn` on `wordDomain`. -/
noncomputable def wordFnExt {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat) :
    (Fin (k * n * n) → Bool) → Bool := fun x =>
  letI := Classical.propDecidable
  if h : ∃ M : Fin k → G, x = wordInput (fun j => (M j).1) then
    wordFn (fun j => (h.choose j).1)
  else false

/-- `wordInput` is injective on permutation tuples. -/
theorem wordInput_injective {k n : Nat} :
    Function.Injective (wordInput (k := k) (n := n)) := by
  intro M₁ M₂ hM
  funext j; refine Equiv.ext fun b => ?_
  have h1 := congrFun hM (wordVarEquiv k n (j, M₁ j b, b))
  simp only [wordInput_apply, decide_true] at h1
  exact decide_eq_true_eq.mp h1.symm

/-- `wordFnExt G k` agrees with `wordFn` on every `M : Fin k → G`. -/
theorem wordFnExt_wordInput {n : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n))) (k : Nat)
    (M : Fin k → G) :
    wordFnExt G k (wordInput (fun j => (M j).1)) = wordFn (fun j => (M j).1) := by
  unfold wordFnExt
  have hex : ∃ M' : Fin k → G, wordInput (fun j => (M j).1) = wordInput (fun j => (M' j).1) :=
    ⟨M, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hM : (fun j => (M j).1) = (fun j => (hex.choose j).1) := wordInput_injective hex.choose_spec
  exact congrArg wordFn hM.symm

/-- Product expansion of `wordPermProd` under `q : QParam G k` in terms of boundary discrepancies
`c_r = (q r).1⁻¹ * (q r).2`. -/
private theorem wordPermProd_qAct_step {n k : Nat} {G : Subgroup (Equiv.Perm (Fin n))}
    (q : QParam G k) (_M : Fin k → G) (r : Fin (k - 1)) (x : G) :
    let c : Fin (k - 1) → G := fun s => (q s).1⁻¹ * (q s).2
    let L : G := ((List.ofFn c).take r.1).prod
    let R : G := ((List.ofFn c).drop (r.1 + 1)).prod
    let Mspec : Fin k → G := fun j =>
      if j.1 = r.1 then L⁻¹ * x
      else if j.1 = r.1 + 1 then x⁻¹ * L
      else 1
    wordPermProd (fun j => (Mspec j).1) = 1 ∧
    wordPermProd (fun j => (qLeftAct q j).1 * (Mspec j).1 * (qRightAct q j).1⁻¹) =
      (x * c r * x⁻¹ * (L * R)).1 := by
  intro c L R Mspec
  have hrlt : r.1 < k - 1 := r.is_lt
  have hk2 : 2 ≤ k := by omega
  have hlen_prefix : ∀ (t : Nat) (ht : t ≤ k),
      ((List.ofFn (fun j : Fin k => (qLeftAct q j).1 * (Mspec j).1 * (qRightAct q j).1⁻¹)).take t).prod =
        if ht0 : t = 0 then 1
        else if htk : t < k then
          (((List.ofFn (fun j : Fin k =>
              (Mspec j).1 * (if hj : j.1 < k - 1 then (c ⟨j.1, hj⟩).1 else 1))).take (t - 1)).prod *
            (Mspec ⟨t - 1, by omega⟩).1) * (q ⟨t - 1, by omega⟩).1.1⁻¹
        else
          ((List.ofFn (fun j : Fin k =>
            (Mspec j).1 * (if hj : j.1 < k - 1 then (c ⟨j.1, hj⟩).1 else 1))).take k).prod := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.prod_append, List.prod_singleton]
      simp only [List.getElem_ofFn, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases ht0 : t = 0
      · subst ht0
        have h1k : 1 < k := by omega
        simp [qLeftAct, qRightAct, h1k, show (0 : Nat) < k - 1 by omega]
      · have htk : t < k := by omega
        rw [iht (by omega)]
        simp only [ht0, htk, ↓reduceDIte]
        have hLt : qLeftAct q ⟨t, htk⟩ = (q ⟨t - 1, by omega⟩).2 := by
          simp [qLeftAct, show 0 < t by omega]
        let gL : List (Equiv.Perm (Fin n)) :=
          List.ofFn (fun j : Fin k => (Mspec j).1 * (if hj : j.1 < k - 1 then (c ⟨j.1, hj⟩).1 else 1))
        have htake_t : (gL.take t).prod =
            (gL.take (t - 1)).prod * ((Mspec ⟨t - 1, by omega⟩).1 * (c ⟨t - 1, by omega⟩).1) := by
          have h1 : t = (t - 1) + 1 := by omega
          conv_lhs => rw [h1]
          rw [List.take_succ_eq_append_getElem (by simp [gL]; omega), List.prod_append,
            List.prod_singleton]
          simp [gL, show t - 1 < k - 1 by omega]
        by_cases ht1k : t + 1 < k
        · simp only [ht1k, ↓reduceDIte, hLt, qRightAct, show t < k - 1 by omega]
          change ((gL.take (t - 1)).prod * (Mspec ⟨t - 1, by omega⟩).1 *
              (q ⟨t - 1, by omega⟩).1.1⁻¹) *
            ((q ⟨t - 1, by omega⟩).2.1 * (Mspec ⟨t, htk⟩).1 * (q ⟨t, by omega⟩).1.1⁻¹) =
            (gL.take t).prod * (Mspec ⟨t, htk⟩).1 * (q ⟨t, by omega⟩).1.1⁻¹
          rw [htake_t]
          simp only [c, Subgroup.coe_mul, InvMemClass.coe_inv]
          group
        · have htk_eq : t + 1 = k := by omega
          simp only [ht1k, ↓reduceDIte, hLt, qRightAct, show ¬ t < k - 1 by omega, Subgroup.coe_one,
            inv_one, mul_one]
          have htake_k : (gL.take k).prod = (gL.take t).prod * (Mspec ⟨t, htk⟩).1 := by
            have htk_take : gL.take k = gL.take (t + 1) := by rw [htk_eq]
            rw [htk_take, List.take_succ_eq_append_getElem (by simp [gL]; omega), List.prod_append,
              List.prod_singleton]
            simp [gL, show ¬ t < k - 1 by omega]
          change ((gL.take (t - 1)).prod * (Mspec ⟨t - 1, by omega⟩).1 *
              (q ⟨t - 1, by omega⟩).1.1⁻¹) *
            ((q ⟨t - 1, by omega⟩).2.1 * (Mspec ⟨t, htk⟩).1) = (gL.take k).prod
          rw [htake_k, htake_t]
          simp only [c, Subgroup.coe_mul, InvMemClass.coe_inv]
          group
  have h1_prod : ∀ (f : Fin k → G), (∀ j : Fin k, j.1 ≠ r.1 → j.1 ≠ r.1 + 1 → f j = 1) →
      (List.ofFn f).prod = f ⟨r.1, by omega⟩ * f ⟨r.1 + 1, by omega⟩ := by
    intro f hf
    have hsplit1 : List.ofFn f = (List.ofFn f).take r.1 ++ (List.ofFn f).drop r.1 :=
      (List.take_append_drop r.1 _).symm
    have hdrop1 : (List.ofFn f).drop r.1 =
        f ⟨r.1, by omega⟩ :: f ⟨r.1 + 1, by omega⟩ :: (List.ofFn f).drop (r.1 + 2) := by
      rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hpre1 : ((List.ofFn f).take r.1).prod = 1 :=
      List.prod_eq_one fun g hg => by
        rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
        simp only [List.length_take, List.length_ofFn] at hi
        have hir : i < r.1 := (lt_min_iff.mp hi).1
        simp only [List.getElem_take, List.getElem_ofFn]
        exact hf ⟨i, by omega⟩ (by simp; omega) (by simp; omega)
    have hpost1 : ((List.ofFn f).drop (r.1 + 2)).prod = 1 :=
      List.prod_eq_one fun g hg => by
        rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
        simp only [List.length_drop, List.length_ofFn] at hi
        simp only [List.getElem_drop, List.getElem_ofFn]
        exact hf ⟨r.1 + 2 + i, by omega⟩ (by simp; omega) (by simp; omega)
    rw [hsplit1, hdrop1, List.prod_append, hpre1, one_mul, List.prod_cons, List.prod_cons,
      hpost1, mul_one]
  constructor
  · have hM_prod : (List.ofFn Mspec).prod = 1 := by
      rw [h1_prod Mspec (fun j h1 h2 => by simp [Mspec, h1, h2])]
      have hm1 : Mspec ⟨r.1, by omega⟩ = L⁻¹ * x := by simp [Mspec]
      have hm2 : Mspec ⟨r.1 + 1, by omega⟩ = x⁻¹ * L := by simp [Mspec]
      rw [hm1, hm2]; group
    have hmap : List.ofFn (fun j : Fin k => (Mspec j).1) = (List.ofFn Mspec).map G.subtype := by
      refine List.ext_getElem (by simp) fun i _ _ => by simp
    show (List.ofFn (fun j : Fin k => (Mspec j).1)).prod = 1
    rw [hmap, ← map_list_prod G.subtype, hM_prod, map_one]
  · have hk_pos : 0 < k := by omega
    have hfull := hlen_prefix k le_rfl
    have hlt_len : (List.ofFn (fun j : Fin k =>
        (qLeftAct q j).1 * (Mspec j).1 * (qRightAct q j).1⁻¹)).length ≤ k := by simp
    have hlt_len2 : (List.ofFn (fun j : Fin k =>
        (Mspec j).1 * (if hj : j.1 < k - 1 then (c ⟨j.1, hj⟩).1 else 1))).length ≤ k := by simp
    rw [List.take_of_length_le hlt_len] at hfull
    simp only [Nat.ne_of_gt hk_pos, lt_self_iff_false, ↓reduceDIte,
      List.take_of_length_le hlt_len2] at hfull
    show (List.ofFn (fun j : Fin k =>
      (qLeftAct q j).1 * (Mspec j).1 * (qRightAct q j).1⁻¹)).prod = _
    rw [hfull]
    let gFun : Fin k → G := fun j =>
      Mspec j * (if hj : j.1 < k - 1 then c ⟨j.1, hj⟩ else 1)
    have hmap : List.ofFn (fun j : Fin k =>
        (Mspec j).1 * (if hj : j.1 < k - 1 then (c ⟨j.1, hj⟩).1 else 1)) =
        (List.ofFn gFun).map G.subtype := by
      refine List.ext_getElem (by simp) fun i _ _ => by
        simp only [List.getElem_ofFn, List.getElem_map, gFun, Subgroup.coe_subtype, Subgroup.coe_mul]
        split_ifs <;> rfl
    rw [hmap, ← map_list_prod G.subtype]
    show (G.subtype (List.ofFn gFun).prod : Equiv.Perm (Fin n)) = G.subtype (x * c r * x⁻¹ * (L * R))
    congr 1
    have hsplit : List.ofFn gFun = (List.ofFn gFun).take r.1 ++
        gFun ⟨r.1, by omega⟩ :: gFun ⟨r.1 + 1, by omega⟩ :: (List.ofFn gFun).drop (r.1 + 2) := by
      conv_lhs => rw [← List.take_append_drop r.1 (List.ofFn gFun)]
      congr 1
      rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hpre : (List.ofFn gFun).take r.1 = (List.ofFn c).take r.1 := by
      refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
      simp only [List.length_take, List.length_ofFn] at hi
      have hir : i < r.1 := by omega
      simp [List.getElem_take, gFun, Mspec, show i ≠ r.1 by omega, show i ≠ r.1 + 1 by omega,
        show i < k - 1 by omega]
    have hpost : ((List.ofFn gFun).drop (r.1 + 2)).prod =
        ((List.ofFn c).drop (r.1 + 2)).prod := by
      by_cases hlast : r.1 + 1 = k - 1
      · have h1 : (List.ofFn gFun).drop (r.1 + 2) = [] := List.drop_of_length_le (by simp; omega)
        have h2 : (List.ofFn c).drop (r.1 + 2) = [] := List.drop_of_length_le (by simp; omega)
        rw [h1, h2]
      · have hsplit2 : (List.ofFn gFun).drop (r.1 + 2) =
            (List.ofFn c).drop (r.1 + 2) ++ [1] := by
          refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
          simp only [List.length_drop, List.length_ofFn] at hi
          simp only [List.getElem_drop, List.getElem_ofFn, List.getElem_append,
            List.length_drop, List.length_ofFn]
          split_ifs with hlt
          · simp [gFun, Mspec, show r.1 + 2 + i ≠ r.1 by omega,
              show r.1 + 2 + i ≠ r.1 + 1 by omega, show r.1 + 2 + i < k - 1 by omega]
          · simp [gFun, Mspec, show r.1 + 2 + i ≠ r.1 by omega,
              show r.1 + 2 + i ≠ r.1 + 1 by omega, show ¬ r.1 + 2 + i < k - 1 by omega]
        rw [hsplit2, List.prod_append, List.prod_singleton, mul_one]
    have hg1 : gFun ⟨r.1, by omega⟩ = L⁻¹ * x * c r := by
      simp [gFun, Mspec, r.is_lt]
    have hg2 : gFun ⟨r.1 + 1, by omega⟩ =
        x⁻¹ * L * (if h : r.1 + 1 < k - 1 then c ⟨r.1 + 1, h⟩ else 1) := by
      simp [gFun, Mspec]
    have hR_eq : (if h : r.1 + 1 < k - 1 then c ⟨r.1 + 1, h⟩ else 1) *
        ((List.ofFn c).drop (r.1 + 2)).prod = R := by
      by_cases h : r.1 + 1 < k - 1
      · simp only [h, ↓reduceDIte]
        conv_rhs => unfold R; rw [List.drop_eq_getElem_cons (by simp; omega), List.prod_cons]
        simp
      · simp only [h, ↓reduceDIte, one_mul, R]
        rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
    rw [hsplit, List.prod_append, hpre, List.prod_cons, List.prod_cons, hpost, hg1, hg2]
    calc L * (L⁻¹ * x * c r * (x⁻¹ * L *
            (if h : r.1 + 1 < k - 1 then c ⟨r.1 + 1, h⟩ else 1) *
              ((List.ofFn c).drop (r.1 + 2)).prod))
        = x * c r * x⁻¹ * (L * ((if h : r.1 + 1 < k - 1 then c ⟨r.1 + 1, h⟩ else 1) *
            ((List.ofFn c).drop (r.1 + 2)).prod)) := by group
      _ = x * c r * x⁻¹ * (L * R) := by rw [hR_eq]

/-- **Exact Stabilizer Identity (`hr23_funcStab_wordFn_eq_shiftedDiag`):**
For any finite nonabelian simple permutation group `G ≤ S_n` moving `0` (`∃ g ∈ G, g 0 ≠ 0`),
the `QSub G k`-stabilizer of `Word_{G, k}` on `wordDomain G k` is **exactly** `shiftedDiagInQ G k`
(`G^{k-1}`). -/
theorem hr23_funcStab_wordFn_eq_shiftedDiag {n : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G] (hna : NonAbelian G)
    (hmove : ∃ g : G, g.1 0 ≠ 0) (k : Nat) :
    funcStab (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) (wordFnExt G k) =
      shiftedDiagInQ G k := by
  apply le_antisymm
  · intro q hq
    obtain ⟨p, hp⟩ := (qParamEquiv G k).surjective q
    rw [← hp]
    suffices hdiag : p ∈ diagParamSub G k by
      rw [← comap_shiftedDiagInQ G k] at hdiag; exact hdiag
    intro r
    let c : Fin (k - 1) → G := fun s => (p s).1⁻¹ * (p s).2
    let L : G := ((List.ofFn c).take r.1).prod
    let R : G := ((List.ofFn c).drop (r.1 + 1)).prod
    have hfix : ∀ x : G, (x * c r * x⁻¹ * (L * R)).1 0 = 0 := by
      intro x
      let Mspec : Fin k → G := fun j =>
        if j.1 = r.1 then L⁻¹ * x
        else if j.1 = r.1 + 1 then x⁻¹ * L
        else 1
      have hspec := wordPermProd_qAct_step p Mspec r x
      have hact := hq (wordInput (fun j => (Mspec j).1)) ⟨Mspec, rfl⟩
      have hqval : q.1 = embedBlockQ G k p := by rw [← hp, qParamEquiv_val]
      rw [hqval, permActInput_embedBlockQ] at hact
      have hmem : ∀ j : Fin k,
          (qLeftAct p j).1 * (Mspec j).1 * (qRightAct p j).1⁻¹ ∈ G := fun j =>
        G.mul_mem (G.mul_mem (qLeftAct p j).2 (Mspec j).2) (G.inv_mem (qRightAct p j).2)
      let M' : Fin k → G := fun j => ⟨_, hmem j⟩
      have heqM' : wordInput (fun j => (qLeftAct p j).1 * (Mspec j).1 * (qRightAct p j).1⁻¹) =
          wordInput (fun j => (M' j).1) := rfl
      rw [heqM', wordFnExt_wordInput, wordFnExt_wordInput] at hact
      simp only [wordFn, wordFnEntry] at hact
      have hM'eq : wordPermProd (fun j => (M' j).1) = (x * c r * x⁻¹ * (L * R)).1 := hspec.2
      rw [hM'eq, hspec.1] at hact
      simp only [Equiv.Perm.coe_one, id_eq, decide_true, decide_eq_true_eq] at hact
      exact hact.symm
    let S0 : Subgroup G :=
      { carrier := {g : G | g.1 0 = 0}
        mul_mem' := fun {a b} ha hb => by show a.1 (b.1 0) = 0; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by
          show a.1⁻¹ 0 = 0; conv_lhs => rw [← ha]; simp }
    have hS0_ne_top : S0 ≠ ⊤ := by
      intro htop
      rcases hmove with ⟨g, hg⟩
      have hg0 : g ∈ S0 := by rw [htop]; exact Subgroup.mem_top g
      exact hg hg0
    let coreS0 : Subgroup G := normalCoreIn (⊤ : Subgroup G) S0
    have hcore_norm : coreS0.Normal :=
      { conj_mem := fun g hg a b _ => by
          have : b⁻¹ * (a * g * a⁻¹) * b = (a⁻¹ * b)⁻¹ * g * (a⁻¹ * b) := by group
          rw [this]; exact hg (a⁻¹ * b) (Subgroup.mem_top _) }
    have hcore_bot : coreS0 = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal coreS0 hcore_norm with hb | ht
      · exact hb
      · exfalso; apply hS0_ne_top; rw [eq_top_iff]
        intro g _
        have hg : g ∈ coreS0 := ht ▸ Subgroup.mem_top g
        simpa using hg 1 (Subgroup.mem_top _)
    have hcr_center : c r ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro x
      have hcomm_core : x * c r * x⁻¹ * (c r)⁻¹ ∈ coreS0 := by
        intro z _
        have ha : (z⁻¹ * x) * c r * (z⁻¹ * x)⁻¹ * (L * R) ∈ S0 := hfix (z⁻¹ * x)
        have hb : z⁻¹ * c r * (z⁻¹)⁻¹ * (L * R) ∈ S0 := hfix z⁻¹
        have hmul := S0.mul_mem ha (S0.inv_mem hb)
        have heq : ((z⁻¹ * x) * c r * (z⁻¹ * x)⁻¹ * (L * R)) *
            (z⁻¹ * c r * (z⁻¹)⁻¹ * (L * R))⁻¹ =
            z⁻¹ * (x * c r * x⁻¹ * (c r)⁻¹) * z := by group
        rwa [heq] at hmul
      rw [hcore_bot, Subgroup.mem_bot] at hcomm_core
      calc x * c r = (x * c r * x⁻¹ * (c r)⁻¹) * (c r * x) := by group
        _ = 1 * (c r * x) := by rw [hcomm_core]
        _ = c r * x := one_mul _
    rw [center_eq_bot_of_nonAbelian_simple hna, Subgroup.mem_bot] at hcr_center
    exact inv_mul_eq_one.mp hcr_center
  · rintro q ⟨_, ⟨h, rfl⟩, rfl⟩ x ⟨M, rfl⟩
    change wordFnExt G k (permActInput (qParamEquiv G k (diagParamEmb G k h)).1 _) = _
    rw [qParamEquiv_val, embedBlockQ_diagParamEmb, shiftedDiagHom, MonoidHom.coe_mk, OneHom.coe_mk,
      shiftedDiagPerm, permActInput_fullShiftPerm]
    have hmem : ∀ j : Fin k,
        extendBoundaryOnes (fun r => (h r).1) j.castSucc * (M j).1 *
          (extendBoundaryOnes (fun r => (h r).1) j.succ)⁻¹ ∈ G := fun j => by
      have hbd : ∀ i : Fin (k + 1), extendBoundaryOnes (fun r => (h r).1) i ∈ G := fun i => by
        simp only [extendBoundaryOnes]; split_ifs
        · exact G.one_mem
        · exact (h _).2
        · exact G.one_mem
      exact G.mul_mem (G.mul_mem (hbd _) (M j).2) (G.inv_mem (hbd _))
    let M' : Fin k → G := fun j => ⟨_, hmem j⟩
    have heqM' : wordInput (fun j => extendBoundaryOnes (fun r => (h r).1) j.castSucc * (M j).1 *
        (extendBoundaryOnes (fun r => (h r).1) j.succ)⁻¹) = wordInput (fun j => (M' j).1) := rfl
    rw [heqM', wordFnExt_wordInput, wordFnExt_wordInput]
    simp only [wordFn, wordFnEntry]
    have hprod : wordPermProd (fun j => (M' j).1) = wordPermProd (fun j => (M j).1) :=
      wordPermProd_shiftedDiag (fun r => (h r).1) (fun j => (M j).1)
    rw [hprod]

/-! ### `Definition 13`: Pair Slices, Path-Graph Edges `E(H)`, & Complexity Measure `μ(H, K)` -/

/-- Pair slice `H ↾ {2r, 2r+1} ≤ G × G` of a subgroup `H ≤ QSub G k` at boundary `r : Fin (k - 1)`. -/
noncomputable def pairSlice {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (r : Fin (k - 1)) (H : Subgroup (QSub G k)) : Subgroup (G × G) :=
  (H.comap (qParamEquiv G k).toMonoidHom).comap (MonoidHom.mulSingle (fun _ : Fin (k - 1) => G × G) r)

/-- Edge predicate `r ∈ E(H)` (`pairSlice r H = diagSubgroup G`) in `Definition 13`. -/
def hasEdge {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (H : Subgroup (QSub G k)) (r : Fin (k - 1)) : Prop :=
  pairSlice r H = diagSubgroup G

/-- Contiguous path interval `[a, b]` (`0 ≤ a ≤ b < k`) whose edges all lie in `E(H) ∩ E(K)`. -/
def ValidPathInterval {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (H K : Subgroup (QSub G k)) (a b : Nat) : Prop :=
  a ≤ b ∧ b < k ∧ ∀ r : Fin (k - 1), a ≤ r.1 → r.1 < b → hasEdge H r ∧ hasEdge K r

/-- **Definition 13 (`nonAbelianMu`):** Largest connected component size in `([k], E(H) ∩ E(K))`
when `K ≠ ⊤`, and `0` when `K = ⊤`. -/
noncomputable def nonAbelianMu {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    (H K : Subgroup (QSub G k)) : Nat :=
  letI := Classical.propDecidable
  if K = ⊤ then 0
  else
    Finset.univ.sup fun p : Fin k × Fin k =>
      if ValidPathInterval H K p.1.1 p.2.1 then p.2.1 - p.1.1 + 1 else 0

/-- Lower bound on `nonAbelianMu` from any valid interval `[a, b]` when `K ≠ ⊤`. -/
theorem nonAbelianMu_ge_of_interval {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    {H K : Subgroup (QSub G k)} (hK : K ≠ ⊤) {a b : Nat} (hiv : ValidPathInterval H K a b) :
    b - a + 1 ≤ nonAbelianMu H K := by
  classical
  have hab : a ≤ b := hiv.1
  have hbk : b < k := hiv.2.1
  unfold nonAbelianMu
  simp only [hK, ↓reduceIte]
  let pa : Fin k := ⟨a, by omega⟩
  let pb : Fin k := ⟨b, hbk⟩
  have hle := Finset.le_sup
    (f := fun p : Fin k × Fin k =>
      if ValidPathInterval H K p.1.1 p.2.1 then p.2.1 - p.1.1 + 1 else 0)
    (Finset.mem_univ (pa, pb))
  simpa [pa, pb, hiv] using hle

/-- Every positive `nonAbelianMu H K` is achieved by a `ValidPathInterval` with `b - a + 1 = μ`. -/
theorem exists_interval_of_nonAbelianMu {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    {H K : Subgroup (QSub G k)} (hpos : 1 ≤ nonAbelianMu H K) :
    K ≠ ⊤ ∧ ∃ a b : Nat, ValidPathInterval H K a b ∧ b - a + 1 = nonAbelianMu H K := by
  classical
  have hK : K ≠ ⊤ := by
    intro htop; unfold nonAbelianMu at hpos; simp [htop] at hpos
  refine ⟨hK, ?_⟩
  unfold nonAbelianMu at hpos ⊢
  simp only [hK, ↓reduceIte] at hpos ⊢
  have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hpos; simp at hpos
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun p : Fin k × Fin k => if ValidPathInterval H K p.1.1 p.2.1 then p.2.1 - p.1.1 + 1 else 0)
  rw [hp] at hpos ⊢
  by_cases hiv : ValidPathInterval H K p.1.1 p.2.1
  · refine ⟨p.1.1, p.2.1, hiv, ?_⟩
    simp [hiv]
  · simp [hiv] at hpos

/-- Upper bound `nonAbelianMu H K ≤ M` if every valid interval has length `≤ M`. -/
theorem nonAbelianMu_le_of_forall_interval {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    {H K : Subgroup (QSub G k)} {M : Nat}
    (hall : ∀ a b, ValidPathInterval H K a b → b - a + 1 ≤ M) :
    nonAbelianMu H K ≤ M := by
  classical
  unfold nonAbelianMu
  split_ifs with hK
  · exact Nat.zero_le _
  · refine Finset.sup_le fun p _ => ?_
    split_ifs with hiv
    · exact hall p.1.1 p.2.1 hiv
    · exact Nat.zero_le _

/-- Value of `nonAbelianMu` on `(shiftedDiagInQ G k, shiftedDiagInQ G k)` is `k` for `k ≥ 2`. -/
theorem nonAbelianMu_shiftedDiag {n k : Nat} [NeZero n] (G : Subgroup (Equiv.Perm (Fin n)))
    [Nontrivial G] (hk : 2 ≤ k) :
    nonAbelianMu (shiftedDiagInQ G k) (shiftedDiagInQ G k) = k := by
  have hslice : ∀ r : Fin (k - 1), pairSlice r (shiftedDiagInQ G k) = diagSubgroup G := by
    intro r
    ext ⟨a, b⟩
    simp only [pairSlice, Subgroup.mem_comap, MonoidHom.mulSingle_apply, comap_shiftedDiagInQ]
    change (∀ s, (Pi.mulSingle (M := fun _ => G × G) r (a, b) s).1 =
        (Pi.mulSingle (M := fun _ => G × G) r (a, b) s).2) ↔ a = b
    constructor
    · intro h; simpa using h r
    · intro hab s
      by_cases hsr : s = r
      · subst hsr; simpa using hab
      · simp [hsr]
  have hne_top : shiftedDiagInQ G k ≠ ⊤ := by
    intro htop
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hmem : (g, (1 : G)) ∈ pairSlice ⟨0, by omega⟩ (shiftedDiagInQ G k) := by
      simp [pairSlice, htop]
    rw [hslice] at hmem
    exact hg hmem
  apply le_antisymm
  · exact nonAbelianMu_le_of_forall_interval fun a b hiv => by
      have := hiv.1; have := hiv.2.1; omega
  · have hiv : ValidPathInterval (shiftedDiagInQ G k) (shiftedDiagInQ G k) 0 (k - 1) :=
      ⟨Nat.zero_le _, by omega, fun r _ _ => ⟨hslice r, hslice r⟩⟩
    have hge := nonAbelianMu_ge_of_interval hne_top hiv
    omega

/-- **Repaired `Lemma 20` (`hr23_lemma20_coordStab`):**
For any syntactic coordinate stabilizer `H = coordStab (QSub G k) idx`, `nonAbelianMu H K ≤ 1`. -/
theorem hr23_lemma20_coordStab {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    [Nontrivial G] (idx : Fin (k * n * n)) (K : Subgroup (QSub G k)) :
    nonAbelianMu (coordStab (QSub G k) idx) K ≤ 1 := by
  obtain ⟨⟨j₀, a₀, b₀⟩, rfl⟩ := (wordVarEquiv k n).surjective idx
  have hno_edge : ∀ r : Fin (k - 1), ¬ hasEdge (coordStab (QSub G k) (wordVarEquiv k n (j₀, a₀, b₀))) r := by
    intro r hedge
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    by_cases hrj : r.1 = j₀.1
    · have hmem : ((1 : G), g) ∈ pairSlice r (coordStab (QSub G k) (wordVarEquiv k n (j₀, a₀, b₀))) := by
        show (qParamEquiv G k (Pi.mulSingle r ((1 : G), g))).1 (wordVarEquiv k n (j₀, a₀, b₀)) =
          wordVarEquiv k n (j₀, a₀, b₀)
        rw [qParamEquiv_val]
        simp only [embedBlockQ, MonoidHom.coe_mk, OneHom.coe_mk, qPerm_apply]
        refine congrArg (wordVarEquiv k n) (Prod.ext rfl (Prod.ext ?_ ?_))
        · have hL : qLeftAct (Pi.mulSingle r ((1 : G), g)) j₀ = 1 := by
            unfold qLeftAct
            split_ifs with h0
            · have hne : (⟨j₀.1 - 1, by omega⟩ : Fin (k - 1)) ≠ r :=
                Fin.ne_of_lt (show (⟨j₀.1 - 1, by omega⟩ : Fin (k - 1)).1 < r.1 by simp; omega)
              simp [hne]
            · rfl
          rw [hL]; rfl
        · have hR : qRightAct (Pi.mulSingle r ((1 : G), g)) j₀ = 1 := by
            unfold qRightAct
            split_ifs with hlt
            · have heq : (⟨j₀.1, hlt⟩ : Fin (k - 1)) = r := Fin.ext hrj.symm
              rw [heq]; simp
            · rfl
          rw [hR]; rfl
      rw [hedge] at hmem
      exact hg hmem.symm
    · have hmem : (g, (1 : G)) ∈ pairSlice r (coordStab (QSub G k) (wordVarEquiv k n (j₀, a₀, b₀))) := by
        show (qParamEquiv G k (Pi.mulSingle r (g, (1 : G)))).1 (wordVarEquiv k n (j₀, a₀, b₀)) =
          wordVarEquiv k n (j₀, a₀, b₀)
        rw [qParamEquiv_val]
        simp only [embedBlockQ, MonoidHom.coe_mk, OneHom.coe_mk, qPerm_apply]
        refine congrArg (wordVarEquiv k n) (Prod.ext rfl (Prod.ext ?_ ?_))
        · have hL : qLeftAct (Pi.mulSingle r (g, (1 : G))) j₀ = 1 := by
            unfold qLeftAct
            split_ifs with h0
            · by_cases heq : (⟨j₀.1 - 1, by omega⟩ : Fin (k - 1)) = r
              · rw [heq]; simp
              · simp [heq]
            · rfl
          rw [hL]; rfl
        · have hR : qRightAct (Pi.mulSingle r (g, (1 : G))) j₀ = 1 := by
            unfold qRightAct
            split_ifs with hlt
            · have hne : (⟨j₀.1, hlt⟩ : Fin (k - 1)) ≠ r := fun h => hrj (congrArg Fin.val h).symm
              simp [hne]
            · rfl
          rw [hR]; rfl
      rw [hedge] at hmem
      exact hg hmem
  exact nonAbelianMu_le_of_forall_interval fun a b hiv => by
    have hbk : b < k := hiv.2.1
    by_contra hgt
    have hab : a < b := by omega
    have hbad := (hiv.2.2 ⟨a, by omega⟩ le_rfl hab).1
    exact hno_edge ⟨a, by omega⟩ hbad

/-- **He–Rossman (2023) Lemma 21 (`hr23_lemma21_item_i`):**
Repaired rightward shift-propagation proof of `HR23Witness.item_i` for `nonAbelianMu`. -/
theorem hr23_lemma21_item_i {n k : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    [IsSimpleGroup G] {H K : Subgroup (QSub G k)} (_hHK : H ≤ K)
    (hmu : 1 ≤ nonAbelianMu H K)
    (t : GoodTuple (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) H K) :
    ∃ i : Fin t.r, nonAbelianMu H K ≤ nonAbelianMu (t.Hs i) (t.Ls i) := by
  obtain ⟨hK_ne_top, a, b, hiv, hlen⟩ := exists_interval_of_nonAbelianMu hmu
  have hab_le : a ≤ b := hiv.1
  have hbk : b < k := hiv.2.1
  by_cases hab : a = b
  · -- Length 1: pick any `i` with `t.Ls i ≠ ⊤` (must exist since `⨅ i, t.Ls i ≤ K < ⊤`).
    have hex_ne : ∃ i : Fin t.r, t.Ls i ≠ ⊤ := by
      by_contra hall; push Not at hall
      have htop : (⨅ i, t.Ls i) = ⊤ := by
        rw [eq_top_iff]; intro q _; rw [Subgroup.mem_iInf]; intro i; rw [hall i]; exact Subgroup.mem_top _
      exact hK_ne_top (top_le_iff.mp (htop ▸ t.hL_inf))
    rcases hex_ne with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← hlen, hab, Nat.sub_self, Nat.zero_add]
    simpa using nonAbelianMu_ge_of_interval (H := t.Hs i) hi
      ⟨le_rfl, hbk, fun _ h1 h2 => by omega⟩
  · -- Length ≥ 2: `a < b`, so `b - 1` is an active edge in `[a, b)`.
    have halt : a < b := lt_of_le_of_ne hab_le hab
    have hH_le_Hi : ∀ i : Fin t.r, H ≤ t.Hs i := fun i =>
      le_trans (le_of_eq t.hH_inf.symm) (iInf_le t.Hs i)
    -- Rightward propagation helper: if `L ∈ NatStabs` contains `diag` on `[a, b)` and has full
    -- pair slice at some `j ∈ [a, b)`, then `((1, g)) ∈ pairSlice (b - 1) L` for all `g ∈ G`.
    have hprop : ∀ (L : Subgroup (QSub G k)), L ∈ NatStabs (QSub G k) (wordDomain G k)
        (wordDomain_QSub_invariant G k) →
        (∀ r : Fin (k - 1), a ≤ r.1 → r.1 < b → diagSubgroup G ≤ pairSlice r L) →
        (∃ j : Fin (k - 1), a ≤ j.1 ∧ j.1 < b ∧ diagSubgroup G < pairSlice j L) →
        ∀ g : G, ((1 : G), g) ∈ pairSlice ⟨b - 1, by omega⟩ L := by
      rintro L ⟨f, rfl⟩ hdiag ⟨j, hja, hjb, hjgt⟩
      have hfull_j : pairSlice j (funcStab (QSub G k) (wordDomain G k)
          (wordDomain_QSub_invariant G k) f) = ⊤ :=
        hr23_corollary15_diag_maximal hjgt
      have hstep : ∀ (d : Nat) (hjd : j.1 + d < b),
          ∀ g : G, ((1 : G), g) ∈ pairSlice ⟨j.1 + d, by omega⟩
            (funcStab (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) f) := by
        intro d
        induction d with
        | zero =>
          intro _ g
          have : (⟨j.1 + 0, by omega⟩ : Fin (k - 1)) = j := Fin.ext (by simp)
          rw [this, hfull_j]; exact Subgroup.mem_top _
        | succ d ihd =>
          intro hlt g₀
          let r : Fin (k - 1) := ⟨j.1 + d, by omega⟩
          let r' : Fin (k - 1) := ⟨j.1 + d + 1, by omega⟩
          have hr_ih : ∀ g : G, ((1 : G), g) ∈ pairSlice r
              (funcStab (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) f) :=
            ihd (by omega)
          have hr'_diag : ∀ g : G, (g, g) ∈ pairSlice r'
              (funcStab (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) f) := fun g =>
            hdiag r' (by simp [r']; omega) (by simp [r']; omega) rfl
          -- Prove `qParamEquiv (Pi.mulSingle r' (1, g₀))` stabilizes `f` on every `M : Fin k → G`.
          rintro _ ⟨M, rfl⟩
          change f (permActInput (embedBlockQ G k (Pi.mulSingle r' ((1 : G), g₀)))
              (wordInput (fun t => (M t).1))) = f (wordInput (fun t => (M t).1))
          let g₁ : G := M ⟨r'.1, by omega⟩ * g₀ * (M ⟨r'.1, by omega⟩)⁻¹
          let M1 : Fin k → G := fun t =>
            if h : t.1 = r'.1 + 1 then g₀ * M t else M t
          let M2 : Fin k → G := fun t =>
            if h : t.1 = r'.1 then M t * g₀ else M t
          have hM1 : permActInput (embedBlockQ G k (Pi.mulSingle r' ((1 : G), g₀)))
              (wordInput (fun t => (M t).1)) = wordInput (fun t => (M1 t).1) := by
            rw [permActInput_embedBlockQ]; congr 1; funext t
            by_cases ht1 : t.1 = r'.1 + 1
            · have hL1 : qLeftAct (Pi.mulSingle r' ((1 : G), g₀)) t = g₀ := by
                unfold qLeftAct
                have hpos : 0 < t.1 := by omega
                simp only [hpos, ↓reduceDIte]
                have heq : (⟨t.1 - 1, by omega⟩ : Fin (k - 1)) = r' := Fin.ext (by simp; omega)
                rw [heq]; simp
              have hR1 : qRightAct (Pi.mulSingle r' ((1 : G), g₀)) t = 1 := by
                unfold qRightAct; split_ifs with hltR
                · have hne : (⟨t.1, hltR⟩ : Fin (k - 1)) ≠ r' :=
                    Fin.ne_of_gt (show r'.1 < (⟨t.1, hltR⟩ : Fin (k - 1)).1 by simp; omega)
                  simp [hne]
                · rfl
              rw [hL1, hR1]; simp [M1, ht1]
            · have hL1 : qLeftAct (Pi.mulSingle r' ((1 : G), g₀)) t = 1 := by
                unfold qLeftAct; split_ifs with h0
                · have hne : (⟨t.1 - 1, by omega⟩ : Fin (k - 1)) ≠ r' := fun h =>
                    ht1 (by have := congrArg Fin.val h; simp at this; omega)
                  simp [hne]
                · rfl
              have hR1 : qRightAct (Pi.mulSingle r' ((1 : G), g₀)) t = 1 := by
                unfold qRightAct; split_ifs with hltR
                · by_cases heq : (⟨t.1, hltR⟩ : Fin (k - 1)) = r'
                  · rw [heq]; simp
                  · simp [heq]
                · rfl
              rw [hL1, hR1]; simp [M1, ht1]
          have hM1_to_M2 : permActInput (embedBlockQ G k (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)))
              (wordInput (fun t => (M1 t).1)) = wordInput (fun t => (M2 t).1) := by
            rw [permActInput_embedBlockQ]; congr 1; funext t
            by_cases ht0 : t.1 = r'.1
            · have hL1 : qLeftAct (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)) t = 1 := by
                unfold qLeftAct; split_ifs with h0
                · have hne : (⟨t.1 - 1, by omega⟩ : Fin (k - 1)) ≠ r' :=
                    Fin.ne_of_lt (show (⟨t.1 - 1, by omega⟩ : Fin (k - 1)).1 < r'.1 by simp; omega)
                  simp [hne]
                · rfl
              have hR1 : qRightAct (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)) t = g₀⁻¹ := by
                unfold qRightAct
                have hltR : t.1 < k - 1 := by omega
                simp only [hltR, ↓reduceDIte]
                have heq : (⟨t.1, hltR⟩ : Fin (k - 1)) = r' := Fin.ext ht0
                rw [heq]; simp
              rw [hL1, hR1]
              simp [M1, M2, ht0]
            · by_cases ht1 : t.1 = r'.1 + 1
              · have hL1 : qLeftAct (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)) t = g₀⁻¹ := by
                  unfold qLeftAct
                  have h0 : 0 < t.1 := by omega
                  simp only [h0, ↓reduceDIte]
                  have heq : (⟨t.1 - 1, by omega⟩ : Fin (k - 1)) = r' := Fin.ext (by simp; omega)
                  rw [heq]; simp
                have hR1 : qRightAct (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)) t = 1 := by
                  unfold qRightAct; split_ifs with hltR
                  · have hne : (⟨t.1, hltR⟩ : Fin (k - 1)) ≠ r' :=
                      Fin.ne_of_gt (show r'.1 < (⟨t.1, hltR⟩ : Fin (k - 1)).1 by simp; omega)
                    simp [hne]
                  · rfl
                rw [hL1, hR1]
                simp only [M1, M2, ht0, ↓reduceDIte]
                simp only [ht1, ↓reduceDIte, Subgroup.coe_mul, InvMemClass.coe_inv,
                  Subgroup.coe_one, inv_one, mul_one]
                group
              · have hL1 : qLeftAct (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)) t = 1 := by
                  unfold qLeftAct; split_ifs with h0
                  · have hne : (⟨t.1 - 1, by omega⟩ : Fin (k - 1)) ≠ r' := fun h =>
                      ht1 (by have := congrArg Fin.val h; simp at this; omega)
                    simp [hne]
                  · rfl
                have hR1 : qRightAct (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)) t = 1 := by
                  unfold qRightAct; split_ifs with hltR
                  · have hne : (⟨t.1, hltR⟩ : Fin (k - 1)) ≠ r' := fun h =>
                      ht0 (congrArg Fin.val h)
                    simp [hne]
                  · rfl
                rw [hL1, hR1]
                simp [M1, M2, ht0, ht1]
          have hM2_to_M : permActInput (embedBlockQ G k (Pi.mulSingle r ((1 : G), g₁⁻¹)))
              (wordInput (fun t => (M2 t).1)) = wordInput (fun t => (M t).1) := by
            rw [permActInput_embedBlockQ]; congr 1; funext t
            by_cases ht0 : t.1 = r'.1
            · have hL1 : qLeftAct (Pi.mulSingle r ((1 : G), g₁⁻¹)) t = g₁⁻¹ := by
                unfold qLeftAct
                have h0 : 0 < t.1 := by simp [r'] at ht0; omega
                simp only [h0, ↓reduceDIte]
                have heq : (⟨t.1 - 1, by omega⟩ : Fin (k - 1)) = r :=
                  Fin.ext (by simp [r, r'] at ht0 ⊢; omega)
                rw [heq]; simp
              have hR1 : qRightAct (Pi.mulSingle r ((1 : G), g₁⁻¹)) t = 1 := by
                unfold qRightAct; split_ifs with hltR
                · have hne : (⟨t.1, hltR⟩ : Fin (k - 1)) ≠ r :=
                    Fin.ne_of_gt (by simp [r, r'] at ht0 ⊢; omega)
                  simp [hne]
                · rfl
              rw [hL1, hR1]
              have hteq : t = ⟨r'.1, by omega⟩ := Fin.ext ht0
              simp only [M2, ht0, ↓reduceDIte, Subgroup.coe_one, inv_one, mul_one, g₁, ← hteq]
              simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
              group
            · have hL1 : qLeftAct (Pi.mulSingle r ((1 : G), g₁⁻¹)) t = 1 := by
                unfold qLeftAct; split_ifs with h0
                · have hne : (⟨t.1 - 1, by omega⟩ : Fin (k - 1)) ≠ r := fun h =>
                    ht0 (by have := congrArg Fin.val h; simp [r, r'] at this ⊢; omega)
                  simp [hne]
                · rfl
              have hR1 : qRightAct (Pi.mulSingle r ((1 : G), g₁⁻¹)) t = 1 := by
                unfold qRightAct; split_ifs with hltR
                · by_cases heq : (⟨t.1, hltR⟩ : Fin (k - 1)) = r
                  · rw [heq]; simp
                  · simp [heq]
                · rfl
              rw [hL1, hR1]
              simp [M2, ht0]
          have hf1 := hr'_diag g₀⁻¹ (wordInput (fun t => (M1 t).1)) ⟨M1, rfl⟩
          have hf2 := hr_ih g₁⁻¹ (wordInput (fun t => (M2 t).1)) ⟨M2, rfl⟩
          change f (permActInput (embedBlockQ G k (Pi.mulSingle r' (g₀⁻¹, g₀⁻¹)))
            (wordInput (fun t => (M1 t).1))) = f (wordInput (fun t => (M1 t).1)) at hf1
          change f (permActInput (embedBlockQ G k (Pi.mulSingle r ((1 : G), g₁⁻¹)))
            (wordInput (fun t => (M2 t).1))) = f (wordInput (fun t => (M2 t).1)) at hf2
          rw [hM1, ← hf1, hM1_to_M2, ← hf2, hM2_to_M]
      have hd := hstep (b - 1 - j.1) (by omega)
      have heq : (⟨j.1 + (b - 1 - j.1), by omega⟩ : Fin (k - 1)) = ⟨b - 1, by omega⟩ :=
        Fin.ext (by simp; omega)
      rwa [heq] at hd
    -- Now prove some `i : Fin t.r` has `hasEdge (t.Ls i) r` for all `r ∈ [a, b)`.
    have hex_i : ∃ i : Fin t.r, ∀ r : Fin (k - 1), a ≤ r.1 → r.1 < b → hasEdge (t.Ls i) r := by
      by_contra hall
      push Not at hall
      have hbad_mem : ∀ g : G, ((1 : G), g) ∈ pairSlice ⟨b - 1, by omega⟩ K := by
        intro g
        have hin : qParamEquiv G k (Pi.mulSingle ⟨b - 1, by omega⟩ ((1 : G), g)) ∈
            ⨅ i : Fin t.r, t.Ls i := by
          rw [Subgroup.mem_iInf]
          intro i
          rcases hall i with ⟨j, hja, hjb, hjne⟩
          have hdiag_i : ∀ r : Fin (k - 1), a ≤ r.1 → r.1 < b → diagSubgroup G ≤ pairSlice r (t.Ls i) :=
            fun r hra hrb => by
              rw [← (hiv.2.2 r hra hrb).1]
              exact fun p hp => t.hH_le_L i (hH_le_Hi i hp)
          have hjgt : diagSubgroup G < pairSlice j (t.Ls i) :=
            lt_of_le_of_ne (hdiag_i j hja hjb) (Ne.symm hjne)
          exact hprop (t.Ls i) (t.hL_mem i) hdiag_i ⟨j, hja, hjb, hjgt⟩ g
        exact t.hL_inf hin
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have hKedge := (hiv.2.2 ⟨b - 1, by omega⟩ (by simp; omega) (by simp; omega)).2
      have hmem := hbad_mem g
      rw [hKedge] at hmem
      exact hg hmem.symm
    rcases hex_i with ⟨i, hiL⟩
    refine ⟨i, ?_⟩
    have hiH : ∀ r : Fin (k - 1), a ≤ r.1 → r.1 < b → hasEdge (t.Hs i) r := fun r hra hrb => by
      apply le_antisymm
      · rw [← hiL r hra hrb]; exact fun p hp => t.hH_le_L i hp
      · rw [← (hiv.2.2 r hra hrb).1]; exact fun p hp => hH_le_Hi i hp
    have hLi_ne_top : t.Ls i ≠ ⊤ := by
      intro htop
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have hmem : ((1 : G), g) ∈ pairSlice ⟨b - 1, by omega⟩ (t.Ls i) := by
        simp [pairSlice, htop]
      rw [hiL ⟨b - 1, by omega⟩ (by simp; omega) (by simp; omega)] at hmem
      exact hg hmem.symm
    rw [← hlen]
    exact nonAbelianMu_ge_of_interval hLi_ne_top ⟨hiv.1, hiv.2.1, fun r hra hrb => ⟨hiH r hra hrb, hiL r hra hrb⟩⟩

/-- Elementary contiguous-interval pigeonhole: deleting `|T|` edges from a path of `r + 1` vertices
leaves a contiguous edge-free subinterval `[u, v]` with `r + 1 ≤ (|T| + 1) * (v - u + 1)`. -/
theorem interval_split_pigeonhole :
    ∀ (m r : Nat) (T : Finset (Fin r)), T.card = m →
      ∃ u v : Nat, u ≤ v ∧ v ≤ r ∧
        (∀ s : Fin r, u ≤ s.1 → s.1 < v → s ∉ T) ∧
        r + 1 ≤ (m + 1) * (v - u + 1) := by
  intro m
  induction m with
  | zero =>
    intro r T hcard
    have hemp : T = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨0, r, Nat.zero_le r, le_rfl, fun s _ _ => by simp [hemp], by simp⟩
  | succ m ih =>
    intro r T hcard
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let s₀ : Fin r := T.min' hne
    have hs₀_mem : s₀ ∈ T := Finset.min'_mem T hne
    have hs₀_min : ∀ s ∈ T, s₀.1 ≤ s.1 := fun s hs => Finset.min'_le T s hs
    let r' : Nat := r - (s₀.1 + 1)
    let T' : Finset (Fin r') := Finset.univ.filter fun t : Fin r' =>
      (⟨s₀.1 + 1 + t.1, by omega⟩ : Fin r) ∈ T
    have hT'_card : T'.card = m := by
      let emb : Fin r' ↪ Fin r :=
        ⟨fun t => ⟨s₀.1 + 1 + t.1, by omega⟩, fun a b h => Fin.ext (by
          have := congrArg Fin.val h; simp at this; omega)⟩
      have hmap_eq : T'.map emb = T.erase s₀ := by
        ext s
        simp only [Finset.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨Fin.ne_of_gt (show s₀.1 < s₀.1 + 1 + t.1 by omega), ht⟩
        · rintro ⟨hne_s, hsT⟩
          have hgt : s₀.1 < s.1 := lt_of_le_of_ne (hs₀_min s hsT) (fun h => hne_s (Fin.ext h.symm))
          refine ⟨⟨s.1 - (s₀.1 + 1), by omega⟩, ?_,
            Fin.ext (show s₀.1 + 1 + (s.1 - (s₀.1 + 1)) = s.1 by omega)⟩
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨s₀.1 + 1 + (s.1 - (s₀.1 + 1)), by omega⟩ : Fin r) = s :=
            Fin.ext (by simp; omega)
          rwa [heq]
      have h1 := congrArg Finset.card hmap_eq
      rw [Finset.card_map, Finset.card_erase_of_mem hs₀_mem, hcard] at h1
      omega
    obtain ⟨u', v', huv', hv'r', havoid', hlen'⟩ := ih r' T' hT'_card
    by_cases hcmp : v' - u' + 1 ≤ s₀.1 + 1
    · refine ⟨0, s₀.1, Nat.zero_le _, by omega, fun s _ hlt hsT => ?_, ?_⟩
      · have := hs₀_min s hsT; omega
      · have h1 : r' + 1 ≤ (m + 1) * (s₀.1 + 1) :=
          le_trans hlen' (Nat.mul_le_mul_left (m + 1) hcmp)
        have hr_eq : r + 1 = (s₀.1 + 1) + (r' + 1) := by omega
        rw [hr_eq, Nat.sub_zero]; nlinarith
    · refine ⟨s₀.1 + 1 + u', s₀.1 + 1 + v', by omega, by omega, fun s h1 h2 hsT => ?_, ?_⟩
      · let t : Fin r' := ⟨s.1 - (s₀.1 + 1), by omega⟩
        have htT' : t ∈ T' := by
          simp only [T', Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨s₀.1 + 1 + t.1, by omega⟩ : Fin r) = s := Fin.ext (by simp [t]; omega)
          rwa [heq]
        exact havoid' t (by simp [t]; omega) (by simp [t]; omega) htT'
      · have hsub : (s₀.1 + 1 + v') - (s₀.1 + 1 + u') + 1 = v' - u' + 1 := by omega
        have hr_eq : r + 1 = (s₀.1 + 1) + (r' + 1) := by omega
        rw [hsub, hr_eq]; nlinarith

/-- **Repaired `Lemma 22` (`hr23_lemma22_item_ii`):**
Proves `HR23Witness.item_ii` for `nonAbelianMu` with integer `m = T.card + 1` via CFSG-free
`Corollary 19` and `interval_split_pigeonhole`. -/
theorem hr23_lemma22_item_ii {n k c : Nat} [NeZero n] {G : Subgroup (Equiv.Perm (Fin n))}
    [IsSimpleGroup G] (hna : NonAbelian G) (hc : 1 ≤ c) (hc_sq : c ^ 2 ≤ Nat.card G)
    (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index)
    {H L U V : Subgroup (QSub G k)} (_hHL : H ≤ L) (hUV : U ≤ V)
    (hU_core : normalCoreIn H U ≤ H) (hV_core : normalCoreIn H V ≤ L) :
    ∃ m : Nat, 1 ≤ m ∧ c ^ (m - 1) ≤ U.relIndex H ∧
      nonAbelianMu H L ≤ m * nonAbelianMu U V := by
  have hrel_pos : 1 ≤ U.relIndex H :=
    Nat.one_le_iff_ne_zero.mpr (Subgroup.index_ne_zero_of_finite (H := U.subgroupOf H))
  by_cases hmu0 : nonAbelianMu H L = 0
  · refine ⟨1, le_rfl, by simpa using hrel_pos, by omega⟩
  have hmu_pos : 1 ≤ nonAbelianMu H L := by omega
  obtain ⟨hL_ne_top, a, b, hiv, hlen⟩ := exists_interval_of_nonAbelianMu hmu_pos
  have hab_le : a ≤ b := hiv.1
  have hbk : b < k := hiv.2.1
  have hV_ne_top : V ≠ ⊤ := by
    intro hVtop
    have hcore_top : normalCoreIn H V = ⊤ := by
      rw [eq_top_iff]; intro q _ _ _; rw [hVtop]; exact Subgroup.mem_top _
    exact hL_ne_top (top_le_iff.mp (hcore_top ▸ hV_core))
  by_cases hab : a = b
  · refine ⟨1, le_rfl, by simpa using hrel_pos, ?_⟩
    have h1 : nonAbelianMu H L = 1 := by omega
    have hge : 1 ≤ nonAbelianMu U V := by
      simpa using nonAbelianMu_ge_of_interval (H := U) hV_ne_top
        ⟨le_rfl, hbk, fun _ h1 h2 => by omega⟩
    omega
  have halt : a < b := lt_of_le_of_ne hab_le hab
  let r : Nat := b - a
  let ι : (Fin r → G) →* QParam G k :=
    { toFun := fun f j =>
        if h : a ≤ j.1 ∧ j.1 < b then (f ⟨j.1 - a, by omega⟩, f ⟨j.1 - a, by omega⟩) else (1, 1)
      map_one' := by funext j; split_ifs <;> rfl
      map_mul' := fun f g => by funext j; dsimp only [Pi.mul_apply]; split_ifs <;> simp }
  have hι_mem_H : ∀ f : Fin r → G, qParamEquiv G k (ι f) ∈ H := by
    intro f
    have hH_comap : ι f ∈ H.comap (qParamEquiv G k).toMonoidHom := by
      have hprod : ∀ (S : Finset (Fin r)) (g : Fin r → G), (∀ s ∉ S, g s = 1) →
          ι g ∈ H.comap (qParamEquiv G k).toMonoidHom := by
        intro S
        induction S using Finset.induction with
        | empty =>
          intro g hg
          have hg1 : g = 1 := funext fun s => hg s (Finset.notMem_empty s)
          rw [hg1, map_one]; exact Subgroup.one_mem _
        | insert s₀ S' hs₀ ih =>
          intro g hg
          let g' : Fin r → G := Function.update g s₀ 1
          have hg' := ih g' (fun s hs => by
            by_cases hss : s = s₀
            · subst hss; simp [g']
            · simp [g', hss, hg s (by simp [hss, hs])])
          have hsingle : ι (Pi.mulSingle s₀ (g s₀)) ∈ H.comap (qParamEquiv G k).toMonoidHom := by
            let j₀ : Fin (k - 1) := ⟨a + s₀.1, by omega⟩
            have heq : ι (Pi.mulSingle s₀ (g s₀)) = Pi.mulSingle j₀ (g s₀, g s₀) := by
              funext j
              by_cases hjj : j = j₀
              · subst hjj
                have hcond : a ≤ j₀.1 ∧ j₀.1 < b := ⟨by simp [j₀], by simp [j₀]; omega⟩
                simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, hcond, and_self, ↓reduceDIte,
                  Pi.mulSingle_eq_same]
                have hs_eq : (⟨j₀.1 - a, by omega⟩ : Fin r) = s₀ := Fin.ext (by simp [j₀])
                rw [hs_eq]; simp
              · simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_eq_of_ne hjj]
                split_ifs with hcond
                · have hne : (⟨j.1 - a, by omega⟩ : Fin r) ≠ s₀ := fun h =>
                    hjj (Fin.ext (by have := congrArg Fin.val h; simp [j₀] at this ⊢; omega))
                  simp [hne]
                · rfl
            rw [heq]
            have hedge := (hiv.2.2 j₀ (by simp [j₀]) (by simp [j₀]; omega)).1
            have hmem : (g s₀, g s₀) ∈ pairSlice j₀ H := by rw [hedge]; rfl
            exact hmem
          have hdecomp : g = Pi.mulSingle s₀ (g s₀) * g' := by
            funext s; by_cases hss : s = s₀
            · subst hss; simp [g']
            · simp [g', hss]
          rw [hdecomp, map_mul]
          exact Subgroup.mul_mem _ hsingle hg'
      exact hprod Finset.univ f (fun s hs => absurd (Finset.mem_univ s) hs)
    exact hH_comap
  let ιH : (Fin r → G) →* H :=
    { toFun := fun f => ⟨qParamEquiv G k (ι f), hι_mem_H f⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun f g => by apply Subtype.ext; simp }
  let W : Subgroup (Fin r → G) := (U.subgroupOf H).comap ιH
  have hW_idx : W.index ≤ U.relIndex H := by
    show Nat.card ((Fin r → G) ⧸ W) ≤ Nat.card (H ⧸ U.subgroupOf H)
    let f : ((Fin r → G) ⧸ W) → (H ⧸ U.subgroupOf H) :=
      fun q => Quotient.liftOn' q (fun x => QuotientGroup.mk (s := U.subgroupOf H) (ιH x))
        (fun x y h => QuotientGroup.eq.mpr (by
          have hxy : x⁻¹ * y ∈ W := QuotientGroup.leftRel_apply.mp h
          simpa [W, map_mul, map_inv] using hxy))
    have hf : Function.Injective f := by
      intro q₁ q₂ h
      refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy => ?_) h
      have h' : (ιH x)⁻¹ * ιH y ∈ U.subgroupOf H := QuotientGroup.eq.mp hxy
      exact QuotientGroup.eq.mpr (show x⁻¹ * y ∈ W by simpa [W, map_mul, map_inv] using h')
    exact Nat.card_le_card_of_injective f hf
  obtain ⟨T, hT_supp, hT_card⟩ := hr23_corollary19_cfsg_free hna hc hc_sq hc_idx r W
  have hedge_UV : ∀ s : Fin r, s ∉ T →
      hasEdge U ⟨a + s.1, by omega⟩ ∧ hasEdge V ⟨a + s.1, by omega⟩ := by
    intro s hsT
    let j : Fin (k - 1) := ⟨a + s.1, by omega⟩
    have hdiag_U : diagSubgroup G ≤ pairSlice j U := by
      rintro ⟨g, g'⟩ hgg
      have hgg' : g = g' := hgg
      subst hgg'
      have hmemW : Pi.mulSingle s g ∈ W := by
        show g ∈ sliceAt s W
        rw [hT_supp s hsT]; exact Subgroup.mem_top g
      have hmemU : qParamEquiv G k (ι (Pi.mulSingle s g)) ∈ U := hmemW
      have heq : ι (Pi.mulSingle s g) = Pi.mulSingle j (g, g) := by
        funext t
        by_cases htj : t = j
        · subst htj
          have hcond : a ≤ j.1 ∧ j.1 < b := ⟨by simp [j], by simp [j]; omega⟩
          simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, hcond, and_self, ↓reduceDIte,
            Pi.mulSingle_eq_same]
          have hs_eq : (⟨j.1 - a, by omega⟩ : Fin r) = s := Fin.ext (by simp [j])
          rw [hs_eq]; simp
        · simp only [ι, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_eq_of_ne htj]
          split_ifs with hcond
          · have hne : (⟨t.1 - a, by omega⟩ : Fin r) ≠ s := fun h =>
              htj (Fin.ext (by have := congrArg Fin.val h; simp [j] at this ⊢; omega))
            simp [hne]
          · rfl
      show qParamEquiv G k (Pi.mulSingle j (g, g)) ∈ U
      rwa [← heq]
    have hfull_core : ∀ (A B : Subgroup (QSub G k)),
        pairSlice j A = ⊤ → normalCoreIn H A ≤ B → pairSlice j B = ⊤ := by
      intro A B hAtop hcore
      rw [eq_top_iff]
      intro p _
      have hmem_core : qParamEquiv G k (Pi.mulSingle j p) ∈ normalCoreIn H A := by
        intro h _
        obtain ⟨hp, hpeq⟩ := (qParamEquiv G k).surjective h
        rw [← hpeq]
        have hconj_eq : (qParamEquiv G k hp)⁻¹ * qParamEquiv G k (Pi.mulSingle j p) *
            qParamEquiv G k hp =
            qParamEquiv G k (Pi.mulSingle j ((hp j)⁻¹ * p * hp j)) := by
          rw [← map_inv, ← map_mul, ← map_mul]
          congr 1; funext t
          by_cases htj : t = j
          · subst htj; simp
          · simp [htj]
        rw [hconj_eq]
        have hmemA : (hp j)⁻¹ * p * hp j ∈ pairSlice j A := hAtop ▸ Subgroup.mem_top _
        exact hmemA
      exact hcore hmem_core
    have hU_eq : pairSlice j U = diagSubgroup G := by
      apply le_antisymm _ hdiag_U
      by_contra hnot
      have hgt : diagSubgroup G < pairSlice j U :=
        lt_of_le_of_ne hdiag_U (fun h => hnot (le_of_eq h.symm))
      have hUtop := hr23_corollary15_diag_maximal hgt
      have hHtop := hfull_core U H hUtop hU_core
      have hHedge : pairSlice j H = diagSubgroup G := (hiv.2.2 j (by simp [j]) (by simp [j]; omega)).1
      rw [hHtop] at hHedge
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have : (g, (1 : G)) ∈ diagSubgroup G := hHedge ▸ Subgroup.mem_top (g, (1 : G))
      exact hg this
    have hdiag_V : diagSubgroup G ≤ pairSlice j V := le_trans hdiag_U (fun _ hp => hUV hp)
    have hV_eq : pairSlice j V = diagSubgroup G := by
      apply le_antisymm _ hdiag_V
      by_contra hnot
      have hgt : diagSubgroup G < pairSlice j V :=
        lt_of_le_of_ne hdiag_V (fun h => hnot (le_of_eq h.symm))
      have hVtop := hr23_corollary15_diag_maximal hgt
      have hLtop := hfull_core V L hVtop hV_core
      have hLedge : pairSlice j L = diagSubgroup G := (hiv.2.2 j (by simp [j]) (by simp [j]; omega)).2
      rw [hLtop] at hLedge
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have : (g, (1 : G)) ∈ diagSubgroup G := hLedge ▸ Subgroup.mem_top (g, (1 : G))
      exact hg this
    exact ⟨hU_eq, hV_eq⟩
  obtain ⟨u, v, huv, hvr, havoid, hpigeon⟩ := interval_split_pigeonhole T.card r T rfl
  refine ⟨T.card + 1, by omega, by simpa using le_trans hT_card hW_idx, ?_⟩
  have hiv_UV : ValidPathInterval U V (a + u) (a + v) := by
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
    let s : Fin r := ⟨j.1 - a, by omega⟩
    have hs_not : s ∉ T := havoid s (by simp [s]; omega) (by simp [s]; omega)
    have hj_eq : (⟨a + s.1, by omega⟩ : Fin (k - 1)) = j := Fin.ext (by simp [s]; omega)
    simpa [hj_eq] using hedge_UV s hs_not
  have hge := nonAbelianMu_ge_of_interval hV_ne_top hiv_UV
  have hsub : (a + v) - (a + u) + 1 = v - u + 1 := by omega
  rw [hsub] at hge
  calc nonAbelianMu H L = r + 1 := by omega
    _ ≤ (T.card + 1) * (v - u + 1) := hpigeon
    _ ≤ (T.card + 1) * nonAbelianMu U V := Nat.mul_le_mul_left _ hge

/-! ## Section 3: `Theorem 23` & CFSG-Free `A_n` / `S_n` (`n ≥ 5`) Lower Bounds -/

/-- Assembled `HR23Witness` for any finite nonabelian simple `G ≤ S_n` with CFSG-free parameters
`c ^ 2 ≤ |G|` and `∀ A < ⊤, c ≤ A.index`. -/
noncomputable def nonAbelianWitness {n k c : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G] (hna : NonAbelian G)
    (hc : 1 ≤ c) (hc_sq : c ^ 2 ≤ Nat.card G) (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index) :
    HR23Witness (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) c where
  mu := nonAbelianMu
  item_i hHK _ hmu t := hr23_lemma21_item_i hHK hmu t
  item_ii hHL _ hUV _ hUc hVc := hr23_lemma22_item_ii hna hc hc_sq hc_idx hHL hUV hUc hVc
  item_iii idx K _ _ := hr23_lemma20_coordStab idx K
  item_iv := by simp [nonAbelianMu]

/-- **He–Rossman (2023) Theorem 23 (Depth-`d` `β` Lower Bound):**
`c ^ (d * (k^{1/d} - 1)) ≤ β_{Q, G^k, d}(G^{k-1}, G^{k-1})` for all `k ≥ 2`, `d ≥ 1`. -/
theorem hr23_theorem23_beta_depth_lb {n k d c : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G] (hna : NonAbelian G)
    (hmove : ∃ g : G, g.1 0 ≠ 0) (hk : 2 ≤ k) (hd : 1 ≤ d) (hc : 2 ≤ c)
    (hc_sq : c ^ 2 ≤ Nat.card G) (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index) :
    realLeENat ((c : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)))
      (beta (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) d
        (shiftedDiagInQ G k) (shiftedDiagInQ G k)) := by
  let W := nonAbelianWitness (k := k) G hna (by omega) hc_sq hc_idx
  have hmu : W.mu (shiftedDiagInQ G k) (shiftedDiagInQ G k) = k :=
    nonAbelianMu_shiftedDiag G hk
  have hmem : shiftedDiagInQ G k ∈ BoolStabs (QSub G k) (wordDomain G k)
      (wordDomain_QSub_invariant G k) :=
    ⟨wordFnExt G k, (hr23_funcStab_wordFn_eq_shiftedDiag G hna hmove k).symm⟩
  have hbound := hr23_lemma11_depth_bound hc W d hd le_rfl hmem (by omega)
  rwa [hmu] at hbound

/-- **He–Rossman (2023) Theorem 23 (Unbounded-Depth `β` Lower Bound):**
`c ^ (log_2 k) ≤ β_{Q, G^k}(G^{k-1}, G^{k-1})` for all `k ≥ 2`. -/
theorem hr23_theorem23_betaInf_lb {n k c : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G] (hna : NonAbelian G)
    (hmove : ∃ g : G, g.1 0 ≠ 0) (hk : 2 ≤ k) (hc : 2 ≤ c)
    (hc_sq : c ^ 2 ≤ Nat.card G) (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index) :
    realLeENat ((c : ℝ) ^ Real.logb 2 (k : ℝ))
      (betaInf (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k)
        (shiftedDiagInQ G k) (shiftedDiagInQ G k)) := by
  let W := nonAbelianWitness (k := k) G hna (by omega) hc_sq hc_idx
  have hmu : W.mu (shiftedDiagInQ G k) (shiftedDiagInQ G k) = k :=
    nonAbelianMu_shiftedDiag G hk
  have hmem : shiftedDiagInQ G k ∈ BoolStabs (QSub G k) (wordDomain G k)
      (wordDomain_QSub_invariant G k) :=
    ⟨wordFnExt G k, (hr23_funcStab_wordFn_eq_shiftedDiag G hna hmove k).symm⟩
  have hbound := hr23_lemma11_unbounded_bound hc W le_rfl hmem (by omega)
  rwa [hmu] at hbound

/-- Any `TCFormula` taking two distinct values has leaf size `≥ 1`. -/
theorem tcFormula_leafSize_pos_of_nonconst {m : Nat} (Φ : TCFormula m)
    {x y : Fin m → Bool} (hxy : Φ.evalTC x ≠ Φ.evalTC y) : 1 ≤ Φ.leafSize := by
  induction Φ using Quotient.inductionOn with
  | _ φ =>
    change 1 ≤ φ.leafSize
    change φ.eval tcGateEval x ≠ φ.eval tcGateEval y at hxy
    induction φ using RawSymFormula.ind with
    | const b => simp at hxy
    | lit _ _ => simp
    | gate op cs ih =>
      simp only [RawSymFormula.leafSize]
      by_contra h0
      have hsum0 : (cs.map RawSymFormula.leafSize).sum = 0 := by omega
      have hconst : ∀ c ∈ cs, c.eval tcGateEval x = c.eval tcGateEval y := fun c hc => by
        by_contra hne
        have hpos := ih c hc hne
        have hle : c.leafSize ≤ (cs.map RawSymFormula.leafSize).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
        omega
      have hmap : cs.map (fun c => c.eval tcGateEval x) = cs.map (fun c => c.eval tcGateEval y) :=
        List.map_congr_left hconst
      apply hxy; simp [RawSymFormula.eval, hmap]

/-- **He–Rossman (2023) Theorem 23 (Direct `TCFormula` Lower Bounds for All `k ≥ 1`, `d ≥ 1`):**
Every `G^{k-1}`-invariant `TCFormula` computing `Word_{G, k}` on `G^k` obeys:
1. If `Φ.depth ≤ d`, then `c ^ (d * (k^{1/d} - 1)) ≤ Φ.leafSize`;
2. At any depth, `c ^ (log_2 k) ≤ Φ.leafSize`. -/
theorem hr23_theorem23_nonabelian_simple_tc_lb {n k c : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G] (hna : NonAbelian G)
    (hmove : ∃ g : G, g.1 0 ≠ 0) (hk : 1 ≤ k) (hc : 2 ≤ c)
    (hc_sq : c ^ 2 ≤ Nat.card G) (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index)
    (Φ : TCFormula (k * n * n)) (hinv : Φ.IsInvariant (shiftedDiagGroup G k))
    (hcomp : ∀ M : Fin k → G, Φ.evalTC (wordInput (fun j => (M j).1)) = wordFn (fun j => (M j).1)) :
    (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
      (c : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
    ((c : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨g, hg⟩ := hmove
    have hnonconst : Φ.evalTC (wordInput (fun _ : Fin 1 => (1 : Equiv.Perm (Fin n)))) ≠
        Φ.evalTC (wordInput (fun _ : Fin 1 => g.1)) := by
      have h1eval := hcomp (fun _ => (1 : G))
      simp only [Subgroup.coe_one] at h1eval
      rw [h1eval, hcomp (fun _ => g)]
      simp only [wordFn, wordFnEntry, wordPermProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Equiv.Perm.coe_one, id_eq, decide_true, ne_eq]
      intro h; exact hg (decide_eq_true_eq.mp h.symm).symm
    have h1 : 1 ≤ Φ.leafSize := tcFormula_leafSize_pos_of_nonconst Φ hnonconst
    refine ⟨fun d _ _ => ?_, ?_⟩
    · simp only [Nat.cast_one, Real.one_rpow, sub_self, mul_zero, Real.rpow_zero]
      exact_mod_cast h1
    · simp only [Nat.cast_one, Real.logb_one, Real.rpow_zero]
      exact_mod_cast h1
  · have hk2 : 2 ≤ k := by omega
    have hfunc_eq : funcStab (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) Φ.evalTC =
        shiftedDiagInQ G k := by
      rw [← hr23_funcStab_wordFn_eq_shiftedDiag G hna hmove k]
      ext q
      change (∀ x ∈ wordDomain G k, Φ.evalTC (permActInput q.1 x) = Φ.evalTC x) ↔
        (∀ x ∈ wordDomain G k, wordFnExt G k (permActInput q.1 x) = wordFnExt G k x)
      have hagree : ∀ x ∈ wordDomain G k, Φ.evalTC x = wordFnExt G k x := by
        rintro _ ⟨M, rfl⟩; rw [hcomp M, wordFnExt_wordInput]
      exact ⟨fun h x hx => by
          rw [← hagree _ (wordDomain_QSub_invariant G k q x hx), ← hagree x hx]; exact h x hx,
        fun h x hx => by
          rw [hagree _ (wordDomain_QSub_invariant G k q x hx), hagree x hx]; exact h x hx⟩
    have hform_eq : formulaStab (QSub G k) Φ = shiftedDiagInQ G k := by
      apply le_antisymm
      · rw [← hfunc_eq]
        exact formulaStab_le_funcStab (QSub G k) (wordDomain G k) (wordDomain_QSub_invariant G k) Φ
      · intro q hq
        exact hinv q.1 (shiftedDiagInQ_val_mem G k hq)
    refine ⟨fun d hd hdep => ?_, ?_⟩
    · have hbeta := hr23_lemma10_beta_le_leafSize (QSub G k) (wordDomain G k)
        (wordDomain_QSub_invariant G k) d Φ hdep
      rw [hform_eq, hfunc_eq] at hbeta
      exact hr23_theorem23_beta_depth_lb G hna hmove hk2 hd hc hc_sq hc_idx Φ.leafSize hbeta
    · have hbeta := hr23_lemma10_betaInf_le_leafSize (QSub G k) (wordDomain G k)
        (wordDomain_QSub_invariant G k) Φ
      rw [hform_eq, hfunc_eq] at hbeta
      exact hr23_theorem23_betaInf_lb G hna hmove hk2 hc hc_sq hc_idx Φ.leafSize hbeta

/-- Direct `ACFormula` specialization of `Theorem 23` via `ACFormula.toTCFormula`. -/
theorem hr23_theorem23_nonabelian_simple_ac_lb {n k c : Nat} [NeZero n]
    (G : Subgroup (Equiv.Perm (Fin n))) [IsSimpleGroup G] (hna : NonAbelian G)
    (hmove : ∃ g : G, g.1 0 ≠ 0) (hk : 1 ≤ k) (hc : 2 ≤ c)
    (hc_sq : c ^ 2 ≤ Nat.card G) (hc_idx : ∀ A : Subgroup G, A < ⊤ → c ≤ A.index)
    (Φ : ACFormula (k * n * n)) (hinv : Φ.IsInvariant (shiftedDiagGroup G k))
    (hcomp : ∀ M : Fin k → G, Φ.evalAC (wordInput (fun j => (M j).1)) = wordFn (fun j => (M j).1)) :
    (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
      (c : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
    ((c : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  have htc := hr23_theorem23_nonabelian_simple_tc_lb G hna hmove hk hc hc_sq hc_idx
    Φ.toTCFormula (ACFormula.IsInvariant.toTCFormula hinv) (fun M => by simp [hcomp M])
  rw [ACFormula.leafSize_toTCFormula] at htc
  exact ⟨fun d hd hdep => htc.1 d hd (le_trans (ACFormula.depth_toTCFormula_le Φ) hdep), htc.2⟩

/-! ### CFSG-Free Instantiation for `A_n` and `S_n` (`n ≥ 5`) -/

/-- Elementary factorial bound `2 * n ^ 2 ≤ n!` for all `n ≥ 5`. -/
theorem two_mul_sq_le_factorial {n : Nat} (hn : 5 ≤ n) : 2 * n ^ 2 ≤ Nat.factorial n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : 2 * (m + 1 + 5) ^ 2 ≤ (m + 1 + 5) * (2 * (m + 5) ^ 2) := by nlinarith
    have hfac : Nat.factorial (m + 1 + 5) = (m + 1 + 5) * Nat.factorial (m + 5) :=
      Nat.factorial_succ (m + 5)
    rw [hfac]
    exact le_trans hstep (Nat.mul_le_mul_left _ ih)

/-- All CFSG-free hypotheses of `Theorem 23` hold for `alternatingGroup (Fin n)` (`n ≥ 5`, `c = n`). -/
theorem hr23_an_cfsg_free_params {n : Nat} (hn : 5 ≤ n) :
    haveI : NeZero n := ⟨by omega⟩
    IsSimpleGroup (alternatingGroup (Fin n)) ∧
    NonAbelian (alternatingGroup (Fin n)) ∧
    (∃ g : alternatingGroup (Fin n), g.1 0 ≠ 0) ∧
    n ^ 2 ≤ Nat.card (alternatingGroup (Fin n)) ∧
    (∀ A : Subgroup (alternatingGroup (Fin n)), A < ⊤ → n ≤ A.index) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hsimp : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  have h13 : i1 ≠ i3 := by simp [i1, i3]
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h03 : i0 ≠ i3 := by simp [i0, i3]
  have h23 : i2 ≠ i3 := by simp [i2, i3]
  let α : alternatingGroup (Fin n) :=
    ⟨Equiv.swap i0 i1 * Equiv.swap i1 i2, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
        Equiv.Perm.sign_swap h12]; decide⟩
  let β : alternatingGroup (Fin n) :=
    ⟨Equiv.swap i0 i1 * Equiv.swap i1 i3, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
        Equiv.Perm.sign_swap h13]; decide⟩
  have hna : NonAbelian (alternatingGroup (Fin n)) := by
    refine ⟨α, β, fun heq => ?_⟩
    have hval0 := congrArg (fun g : alternatingGroup (Fin n) => g.1 i0) heq
    have hα0 : α.1 i0 = i1 := by
      simp [α, Equiv.swap_apply_of_ne_of_ne h01 h02]
    have hβ0 : β.1 i0 = i1 := by
      simp [β, Equiv.swap_apply_of_ne_of_ne h01 h03]
    have hα1 : α.1 i1 = i2 := by
      simp [α, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    have hβ1 : β.1 i1 = i3 := by
      simp [β, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hα0, hβ0, hα1, hβ1] at hval0
    exact h23 hval0
  have hmove : ∃ g : alternatingGroup (Fin n), g.1 0 ≠ 0 := by
    refine ⟨α, ?_⟩
    have h0eq : (0 : Fin n) = i0 := rfl
    rw [h0eq]
    have hα0 : α.1 i0 = i1 := by simp [α, Equiv.swap_apply_of_ne_of_ne h01 h02]
    rw [hα0]; exact h01.symm
  have hcardA : 2 * Nat.card (alternatingGroup (Fin n)) = Nat.factorial n := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  have hsq : n ^ 2 ≤ Nat.card (alternatingGroup (Fin n)) := by
    have hfac := two_mul_sq_le_factorial hn
    omega
  have hidx : ∀ A : Subgroup (alternatingGroup (Fin n)), A < ⊤ → n ≤ A.index := by
    intro A hA
    let φ : alternatingGroup (Fin n) →* Equiv.Perm (alternatingGroup (Fin n) ⧸ A) :=
      MulAction.toPermHom (alternatingGroup (Fin n)) (alternatingGroup (Fin n) ⧸ A)
    have hker_le : φ.ker ≤ A := by
      intro g hg
      have hfix : g • (QuotientGroup.mk 1 : alternatingGroup (Fin n) ⧸ A) = QuotientGroup.mk 1 := by
        have := congrArg (fun π => π (QuotientGroup.mk 1 : alternatingGroup (Fin n) ⧸ A)) hg
        exact this
      change (QuotientGroup.mk (g * 1) : alternatingGroup (Fin n) ⧸ A) = QuotientGroup.mk 1 at hfix
      rw [mul_one, QuotientGroup.eq] at hfix
      simpa using A.inv_mem hfix
    have hker_bot : φ.ker = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance with hb | ht
      · exact hb
      · exfalso; exact ne_of_lt hA (top_le_iff.mp (ht ▸ hker_le))
    have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
    have hcard_le : Nat.card (alternatingGroup (Fin n)) ≤ Nat.factorial A.index := by
      calc Nat.card (alternatingGroup (Fin n))
          ≤ Nat.card (Equiv.Perm (alternatingGroup (Fin n) ⧸ A)) :=
            Nat.card_le_card_of_injective φ hφ_inj
        _ = Nat.factorial A.index := by rw [Nat.card_perm]; rfl
    by_contra hlt
    have hle_pred : A.index ≤ n - 1 := by omega
    have hfac_le : Nat.factorial A.index ≤ Nat.factorial (n - 1) :=
      Nat.factorial_le hle_pred
    have hfac_n : Nat.factorial n = n * Nat.factorial (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hpos_fac : 0 < Nat.factorial (n - 1) := Nat.factorial_pos _
    nlinarith
  exact ⟨hsimp, hna, hmove, hsq, hidx⟩

/-- **CFSG-Free `A_n` Lower Bound (`hr23_an_tc_lb`):**
For all `n ≥ 5` and `k ≥ 1`, every `A_n^{k-1}`-invariant `TCFormula` computing `Word_{A_n, k}`
on `A_n^k` has leaf size `≥ n^{d(k^{1/d} - 1)}` at depth `≤ d` (`d ≥ 1`) and `≥ n^{log_2 k}` at
unbounded depth. -/
theorem hr23_an_tc_lb {n k : Nat} (hn : 5 ≤ n) (hk : 1 ≤ k) :
    haveI : NeZero n := ⟨by omega⟩
    ∀ (Φ : TCFormula (k * n * n)),
      Φ.IsInvariant (shiftedDiagGroup (alternatingGroup (Fin n)) k) →
      (∀ M : Fin k → alternatingGroup (Fin n),
        Φ.evalTC (wordInput (fun j => (M j).1)) = wordFn (fun j => (M j).1)) →
      (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
        (n : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
      ((n : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hsimp, hna, hmove, hsq, hidx⟩ := hr23_an_cfsg_free_params hn
  have := hsimp
  intro Φ hinv hcomp
  exact hr23_theorem23_nonabelian_simple_tc_lb (alternatingGroup (Fin n)) hna hmove hk
    (by omega) hsq hidx Φ hinv hcomp

/-- **CFSG-Free `S_n` (`n ≥ 5`) Lower Bound (`hr23_sn_ge5_tc_lb`):**
For all `n ≥ 5` and `k ≥ 1`, every `S_n^{k-1}`-invariant `TCFormula` computing `Word_{S_n, k}`
on `S_n^k` has leaf size `≥ n^{d(k^{1/d} - 1)}` at depth `≤ d` (`d ≥ 1`) and `≥ n^{log_2 k}` at
unbounded depth. -/
theorem hr23_sn_ge5_tc_lb {n k : Nat} (hn : 5 ≤ n) (hk : 1 ≤ k) :
    haveI : NeZero n := ⟨by omega⟩
    ∀ (Φ : TCFormula (k * n * n)),
      Φ.IsInvariant (shiftedDiagGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) k) →
      (∀ M : Fin k → Equiv.Perm (Fin n), Φ.evalTC (wordInput M) = wordFn M) →
      (∀ d : Nat, 1 ≤ d → Φ.depth ≤ d →
        (n : ℝ) ^ ((d : ℝ) * ((k : ℝ) ^ (1 / (d : ℝ)) - 1)) ≤ (Φ.leafSize : ℝ)) ∧
      ((n : ℝ) ^ Real.logb 2 (k : ℝ) ≤ (Φ.leafSize : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  intro Φ hinv hcomp
  exact hr23_an_tc_lb hn hk Φ
    (fun π hπ => hinv π (shiftedDiagGroup_mono le_top k hπ))
    (fun M => hcomp (fun j => (M j).1))

end PNP.HR23NonAbelianSimpleCore
