/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KR65ZeigerHolonomyDecompCore
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

/-!
# The Krohn–Rhodes Prime Decomposition Theorem, Corollaries, and Sharpness Witnesses

Main theorem module formalizing the Krohn–Rhodes Prime Decomposition Theorem (Kenneth Krohn and
John Rhodes, *"Algebraic theory of machines. I. Prime decomposition theorem for finite semigroups
and machines"*, *Trans. Amer. Math. Soc.* 116:450–464, 1965,
`doi:10.1090/s0002-9947-1965-0188316-1`):

1. **Simple-Group Primality in Cascades (`kr65_simple_group_prime_in_binary_cascade`,
   `kr65_simple_group_prime_in_cascade`):**
   Every finite simple group dividing a binary cascade `Cascade T₁ T₂` divides `T₁` or `T₂`, and
   by induction every finite simple group dividing `cascadeOfList L` divides some factor in `L`.
2. **Flagship Theorem 1 (`kr65_prime_decomposition_theorem`,
   `kr65_machine_prime_decomposition`):**
   Every finite transformation monoid `T` (and every finite deterministic state machine `M`)
   divides a finite cascade `cascadeOfList L` of copies of `U₂` and finite simple groups dividing
   `T` (and conversely every simple group dividing `T` divides some simple-group factor in `L`).
3. **Flagship Theorem 2 (`kr65_aperiodic_and_solvable_corollaries`):**
   - **Aperiodic Corollary (`kr65_aperiodic_iff_u2_cascade`):** A finite transformation monoid `T`
     is aperiodic iff `T` divides a finite cascade of copies of `U₂` alone.
   - **Solvable Corollary (`kr65_solvable_iff_u2_and_cyclic_prime_cascade`):** A finite
     transformation monoid `T` has all dividing groups solvable iff `T` divides a finite cascade
     of `U₂` and cyclic groups of prime order `ℤ/pℤ`.
   - **Non-Solvable Separation (`kr65_a5_not_divides_solvable_cascade`):** The alternating group
     `A₅` (non-abelian simple of order 60) cannot divide any cascade of `U₂` and solvable groups.
4. **Flagship Theorem 3 (`kr65_necessity_sharpness_and_witnesses`):**
   - Necessity of group factors (`kr65_z2_not_divides_u2_cascade`).
   - Kernel-verified concrete cascades (directly checked by the Lean kernel):
     - 2-state parity counter `parityMach` (`ℤ/2ℤ`, non-aperiodic),
     - 3-state saturating reset counter `satCounterTM 2` (`U₂ ∘ U₂`, aperiodic),
     - symmetric group `S₃` (`ℤ/2ℤ ∘ ℤ/3ℤ` in front-to-back cascade order, equivalently
       `ℤ/3ℤ ∘ ℤ/2ℤ` in right-to-left composition order).
-/

namespace PNP.KR65PrimeDecompositionTheorem

open PNP.KR65TransformationSemigroupCore
open PNP.KR65ZeigerHolonomyDecompCore

/-! ## Section 1: Primality of Finite Simple Groups in Cascades -/

/-- Image of a subgroup `K ≤ H.Elem` under a surjective homomorphism `ψ : H.Elem →* G` is normal
when `K` is normal in `H.Elem`. -/
private theorem normal_map_of_surjective {H G : Type} [Group H] [Group G]
    (ψ : H →* G) (hψ : Function.Surjective ψ) (K : Subgroup H) [K.Normal] :
    (K.map ψ).Normal := by
  constructor
  rintro g ⟨k, hk, rfl⟩ x
  obtain ⟨h, rfl⟩ := hψ x
  refine ⟨h * k * h⁻¹, Subgroup.Normal.conj_mem ‹K.Normal› k hk h, ?_⟩
  simp [map_mul, map_inv]

/-- Auxiliary lemma: if a finite simple group `G` is a surjective image of a finite group `N`
whose elements are separated by a finite list of semigroup homomorphisms into a monoid `M`,
then `G` divides `M` as a monoid. -/
private theorem simpleGroup_monoidDivides_of_separating_list {N G M : Type}
    [Group N] [Group G] [IsSimpleGroup G] [Monoid M]
    (ψ : N →* G)
    (fs : List (N → M))
    (hfs_mul : ∀ f ∈ fs, ∀ x y : N, f (x * y) = f x * f y) :
    ∀ (K : Subgroup N),
      (∀ g : G, ∃ k : K, ψ k.1 = g) →
      (∀ k : K, (∀ f ∈ fs, f k.1 = f 1) → k = 1) →
      MonoidDivides G M := by
  classical
  induction fs with
  | nil =>
      intro K hKsurj hKsep
      exfalso
      have hnt : Nontrivial G := inferInstance
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      obtain ⟨k, hk⟩ := hKsurj g
      have hk1 : k = 1 := hKsep k (fun _ h => False.elim (List.not_mem_nil h))
      rw [hk1] at hk
      exact hg (hk.symm.trans (map_one ψ))
  | cons f rest ih =>
      intro K hKsurj hKsep
      have hf_mul : ∀ x y : N, f (x * y) = f x * f y := hfs_mul f List.mem_cons_self
      have hrest_mul : ∀ g ∈ rest, ∀ x y : N, g (x * y) = g x * g y :=
        fun g hg => hfs_mul g (List.mem_cons_of_mem f hg)
      have hf_idem : f 1 * f 1 = f 1 := by simpa using (hf_mul 1 1).symm
      have hf_unit_l : ∀ x : N, f 1 * f x = f x := fun x => by
        rw [← hf_mul, one_mul]
      have hf_unit_r : ∀ x : N, f x * f 1 = f x := fun x => by
        rw [← hf_mul, mul_one]
      let K' : Subgroup K :=
        { carrier := { k | f k.1 = f 1 }
          mul_mem' := fun ha hb => by
            change f (↑(_ * _)) = f 1
            rw [hf_mul, ha, hb, hf_idem]
          one_mem' := rfl
          inv_mem' := by
            intro k hk
            change f k.1⁻¹ = f 1
            calc f k.1⁻¹ = f 1 * f k.1⁻¹ := (hf_unit_l _).symm
              _ = f k.1 * f k.1⁻¹ := by rw [hk]
              _ = f (k.1 * k.1⁻¹) := (hf_mul _ _).symm
              _ = f 1 := by rw [mul_inv_cancel] }
      have hK'_norm : K'.Normal := by
        constructor
        intro k hk x
        change f (x.1 * k.1 * x.1⁻¹) = f 1
        calc f (x.1 * k.1 * x.1⁻¹)
            = f x.1 * f k.1 * f x.1⁻¹ := by rw [hf_mul, hf_mul]
          _ = f x.1 * f 1 * f x.1⁻¹ := by rw [hk]
          _ = f x.1 * f x.1⁻¹ := by rw [hf_unit_r]
          _ = f (x.1 * x.1⁻¹) := (hf_mul _ _).symm
          _ = f 1 := by rw [mul_inv_cancel]
      let ψK : K →* G := ψ.comp K.subtype
      have hψK_surj : Function.Surjective ψK := hKsurj
      have hmap_norm : (K'.map ψK).Normal := normal_map_of_surjective ψK hψK_surj K'
      rcases hmap_norm.eq_bot_or_eq_top with hbot | htop
      · -- `ψK` factors through the local subgroup `f '' K` of `M`.
        let H₁ : LocalSubgroup M :=
          { carrier := { m | ∃ k : K, f k.1 = m }
            idElem := f 1
            id_mem := ⟨1, rfl⟩
            mul_mem := by
              rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
              exact ⟨a * b, by rw [Subgroup.coe_mul, hf_mul]⟩
            id_mul := by rintro _ ⟨a, rfl⟩; exact hf_unit_l a.1
            mul_id := by rintro _ ⟨a, rfl⟩; exact hf_unit_r a.1
            exists_inv := by
              rintro _ ⟨a, rfl⟩
              refine ⟨f a.1⁻¹, ⟨a⁻¹, rfl⟩, ?_, ?_⟩
              · rw [← hf_mul, mul_inv_cancel]
              · rw [← hf_mul, inv_mul_cancel] }
        let _ : Group H₁.Elem := LocalSubgroup.instGroup H₁
        have hwell : ∀ a b : K, f a.1 = f b.1 → ψK a = ψK b := by
          intro a b hab
          have hmem : a * b⁻¹ ∈ K' := by
            change f (a.1 * b.1⁻¹) = f 1
            rw [hf_mul, hab, ← hf_mul, mul_inv_cancel]
          have hψab : ψK (a * b⁻¹) ∈ (⊥ : Subgroup G) :=
            hbot ▸ Subgroup.mem_map_of_mem ψK hmem
          have h1 : ψK a * (ψK b)⁻¹ = 1 := by
            simpa [map_mul, map_inv] using Subgroup.mem_bot.mp hψab
          exact eq_of_mul_inv_eq_one h1
        let φ₁Fun : H₁.Elem → G := fun x => ψK (Classical.choose x.2)
        have hφ₁_eq : ∀ (x : H₁.Elem) (k : K), f k.1 = x.1 → φ₁Fun x = ψK k := fun x k hk =>
          hwell (Classical.choose x.2) k ((Classical.choose_spec x.2).trans hk.symm)
        let φ₁ : H₁.Elem →* G :=
          { toFun := φ₁Fun
            map_one' := by rw [hφ₁_eq 1 1 rfl, map_one]
            map_mul' := fun x y => by
              let a := Classical.choose x.2
              let b := Classical.choose y.2
              have ha : f a.1 = x.1 := Classical.choose_spec x.2
              have hb : f b.1 = y.1 := Classical.choose_spec y.2
              have hab : f (a * b).1 = (x * y).1 := by
                change f (a.1 * b.1) = x.1 * y.1
                rw [hf_mul, ha, hb]
              rw [hφ₁_eq (x * y) (a * b) hab, map_mul, hφ₁_eq x a ha, hφ₁_eq y b hb] }
        refine H₁.monoidDivides_of_surjective φ₁ (fun g => ?_)
        obtain ⟨k, rfl⟩ := hψK_surj g
        exact ⟨⟨f k.1, ⟨k, rfl⟩⟩, hφ₁_eq ⟨f k.1, ⟨k, rfl⟩⟩ k rfl⟩
      · -- `ψ` remains surjective on `K'`, so drop `f` and recurse on `rest`.
        let K₂ : Subgroup N := K'.map K.subtype
        refine ih hrest_mul K₂ ?_ ?_
        · intro g
          have hg : g ∈ K'.map ψK := htop.symm ▸ Subgroup.mem_top g
          rcases hg with ⟨k, hkK', rfl⟩
          exact ⟨⟨k.1, ⟨k, hkK', rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨k, hkK', rfl⟩⟩ hrest
          apply Subtype.ext
          have hk1 : k = 1 := hKsep k (fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hgrest
            · exact hkK'
            · exact hrest g hgrest)
          exact congrArg (fun y : K => y.1) hk1

/-- **Simple-Group Primality in a Binary Cascade (`kr65_simple_group_prime_in_binary_cascade`):**
If a finite simple group `G` divides `Cascade T₁ T₂`, then `G` divides `T₁` or `G` divides `T₂`. -/
theorem kr65_simple_group_prime_in_binary_cascade {Q₁ Q₂ G : Type}
    [Fintype Q₁] [Fintype Q₂] [Group G] [Fintype G] [IsSimpleGroup G]
    (T₁ : TransMonoid Q₁) (T₂ : TransMonoid Q₂)
    (hdiv : GroupDivides G (Cascade T₁ T₂)) :
    GroupDivides G T₁ ∨ GroupDivides G T₂ := by
  classical
  by_cases hQ₂ : Nonempty Q₂
  · obtain ⟨q₂₀⟩ := hQ₂
    obtain ⟨H, ψ, hψ⟩ := exists_localSubgroup_surj_of_monoidDivides hdiv
    let _ : Group H.Elem := LocalSubgroup.instGroup H
    -- First-coordinate projection `(Cascade T₁ T₂).Elem →* T₁.Elem`.
    have hfst_mem : ∀ m : (Cascade T₁ T₂).Elem,
        (⟨fun q₁ => (m.1.toFun (q₁, q₂₀)).1⟩ : TransMap Q₁) ∈ T₁.carrier := by
      rintro ⟨_, f, hf, g, rfl⟩
      exact hf
    let fstMap : (Cascade T₁ T₂).Elem →* T₁.Elem :=
      { toFun := fun m => ⟨⟨fun q₁ => (m.1.toFun (q₁, q₂₀)).1⟩, hfst_mem m⟩
        map_one' := by apply Subtype.ext; ext q₁; rfl
        map_mul' := by
          rintro ⟨_, f₁, hf₁, g₁, rfl⟩ ⟨_, f₂, hf₂, g₂, rfl⟩
          apply Subtype.ext; ext q₁; rfl }
    have hfst_proj : ∀ (m : (Cascade T₁ T₂).Elem) (q₁ : Q₁) (q₂ : Q₂),
        (m.1.toFun (q₁, q₂)).1 = (fstMap m).1.toFun q₁ := by
      rintro ⟨_, f, hf, g, rfl⟩ q₁ q₂
      rfl
    let e₁ : T₁.Elem := fstMap H.idElem
    have he₁_idem : e₁ * e₁ = e₁ := by
      rw [← map_mul, H.id_mul H.id_mem]
    -- Kernel `N` of `fstMap` restricted to `H.Elem`.
    let N : Subgroup H.Elem :=
      { carrier := { h | fstMap h.1 = e₁ }
        mul_mem' := by
          intro a b ha hb
          change fstMap (a.1 * b.1) = e₁
          rw [map_mul, ha, hb, he₁_idem]
        one_mem' := rfl
        inv_mem' := by
          intro a ha
          change fstMap a⁻¹.1 = e₁
          have h1 : a⁻¹.1 = H.idElem * a⁻¹.1 := (H.id_mul a⁻¹.2).symm
          have h2 : a.1 * a⁻¹.1 = H.idElem := congrArg Subtype.val (mul_inv_cancel a)
          calc fstMap a⁻¹.1 = fstMap (H.idElem * a⁻¹.1) := congrArg fstMap h1
            _ = e₁ * fstMap a⁻¹.1 := map_mul fstMap _ _
            _ = fstMap a.1 * fstMap a⁻¹.1 := by rw [ha]
            _ = fstMap (a.1 * a⁻¹.1) := (map_mul fstMap _ _).symm
            _ = e₁ := by rw [h2] }
    have hN_norm : N.Normal := by
      constructor
      intro n hn x
      change fstMap ((x * n * x⁻¹ : H.Elem).1) = e₁
      have h1 : fstMap (x.1 * n.1 * x⁻¹.1) = fstMap x.1 * e₁ * fstMap x⁻¹.1 := by
        rw [map_mul, map_mul, hn]
      have h2 : fstMap x.1 * e₁ = fstMap x.1 := by
        rw [← map_mul, H.mul_id x.2]
      have h3 : x.1 * x⁻¹.1 = H.idElem := congrArg Subtype.val (mul_inv_cancel x)
      calc fstMap ((x * n * x⁻¹ : H.Elem).1)
          = fstMap x.1 * e₁ * fstMap x⁻¹.1 := h1
        _ = fstMap x.1 * fstMap x⁻¹.1 := by rw [h2]
        _ = fstMap (x.1 * x⁻¹.1) := (map_mul fstMap _ _).symm
        _ = e₁ := by rw [h3]
    have hmap_norm : (N.map ψ).Normal := normal_map_of_surjective ψ hψ N
    rcases hmap_norm.eq_bot_or_eq_top with hbot | htop
    · -- Case 1: `ψ(N) = ⊥`, so `G` divides `T₁`.
      left
      have hwell : ∀ a b : H.Elem, fstMap a.1 = fstMap b.1 → ψ a = ψ b := by
        intro a b hab
        have hmem : a * b⁻¹ ∈ N := by
          change fstMap (a.1 * b⁻¹.1) = e₁
          have hbb : b.1 * b⁻¹.1 = H.idElem := congrArg Subtype.val (mul_inv_cancel b)
          rw [map_mul, hab, ← map_mul, hbb]
        have hψab : ψ (a * b⁻¹) ∈ (⊥ : Subgroup G) :=
          hbot ▸ Subgroup.mem_map_of_mem ψ hmem
        have h1 : ψ a * (ψ b)⁻¹ = 1 := by
          simpa [map_mul, map_inv] using Subgroup.mem_bot.mp hψab
        exact eq_of_mul_inv_eq_one h1
      let H₁ : LocalSubgroup T₁.Elem :=
        { carrier := { x | ∃ h : H.Elem, fstMap h.1 = x }
          idElem := e₁
          id_mem := ⟨1, rfl⟩
          mul_mem := by
            rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
            exact ⟨a * b, map_mul fstMap a.1 b.1⟩
          id_mul := by
            rintro _ ⟨a, rfl⟩
            rw [← map_mul, H.id_mul a.2]
          mul_id := by
            rintro _ ⟨a, rfl⟩
            rw [← map_mul, H.mul_id a.2]
          exists_inv := by
            rintro _ ⟨a, rfl⟩
            refine ⟨fstMap a⁻¹.1, ⟨a⁻¹, rfl⟩, ?_, ?_⟩
            · rw [← map_mul, show a.1 * a⁻¹.1 = H.idElem from
                congrArg Subtype.val (mul_inv_cancel a)]
            · rw [← map_mul, show a⁻¹.1 * a.1 = H.idElem from
                congrArg Subtype.val (inv_mul_cancel a)] }
      let _ : Group H₁.Elem := LocalSubgroup.instGroup H₁
      let φ₁Fun : H₁.Elem → G := fun x => ψ (Classical.choose x.2)
      have hφ₁_eq : ∀ (x : H₁.Elem) (h : H.Elem), fstMap h.1 = x.1 → φ₁Fun x = ψ h :=
        fun x h hh => hwell (Classical.choose x.2) h ((Classical.choose_spec x.2).trans hh.symm)
      let φ₁ : H₁.Elem →* G :=
        { toFun := φ₁Fun
          map_one' := by rw [hφ₁_eq 1 1 rfl, map_one]
          map_mul' := fun x y => by
            let a := Classical.choose x.2
            let b := Classical.choose y.2
            have ha : fstMap a.1 = x.1 := Classical.choose_spec x.2
            have hb : fstMap b.1 = y.1 := Classical.choose_spec y.2
            have hab : fstMap (a * b).1 = (x * y).1 := by
              change fstMap (a.1 * b.1) = x.1 * y.1
              rw [map_mul, ha, hb]
            rw [hφ₁_eq (x * y) (a * b) hab, map_mul, hφ₁_eq x a ha, hφ₁_eq y b hb] }
      refine H₁.monoidDivides_of_surjective φ₁ (fun g => ?_)
      obtain ⟨h, rfl⟩ := hψ g
      exact ⟨⟨fstMap h.1, ⟨h, rfl⟩⟩, hφ₁_eq ⟨fstMap h.1, ⟨h, rfl⟩⟩ h rfl⟩
    · -- Case 2: `ψ(N) = ⊤`, so evaluation at fixed points of `e₁` separates `N` into `T₂`.
      right
      let Fix : Type := { q₁ : Q₁ // e₁.1.toFun q₁ = q₁ }
      have hev_mem : ∀ (q₁ : Q₁) (h : N),
          (⟨fun q₂ => (h.1.1.1.toFun (q₁, q₂)).2⟩ : TransMap Q₂) ∈ T₂.carrier := by
        rintro q₁ ⟨⟨⟨_, f, hf, g, rfl⟩, _⟩, _⟩
        exact (g q₁).2
      let ev : Fix → N → T₂.Elem := fun q h =>
        ⟨⟨fun q₂ => (h.1.1.1.toFun (q.1, q₂)).2⟩, hev_mem q.1 h⟩
      have hev_mul : ∀ (q : Fix) (a b : N), ev q (a * b) = ev q a * ev q b := by
        intro q a b
        apply Subtype.ext
        ext q₂
        change (b.1.1.1.toFun (a.1.1.1.toFun (q.1, q₂))).2 =
          (b.1.1.1.toFun (q.1, (a.1.1.1.toFun (q.1, q₂)).2)).2
        have hfst_a : (a.1.1.1.toFun (q.1, q₂)).1 = q.1 := by
          rw [hfst_proj a.1.1 q.1 q₂, a.2, q.2]
        have hpair : a.1.1.1.toFun (q.1, q₂) = (q.1, (a.1.1.1.toFun (q.1, q₂)).2) :=
          Prod.ext hfst_a rfl
        rw [hpair]
      let fs : List (N → T₂.Elem) := (Finset.univ : Finset Fix).toList.map ev
      have hfs_mul : ∀ f ∈ fs, ∀ x y : N, f (x * y) = f x * f y := by
        intro f hf
        rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
        exact hev_mul q
      let ψN : N →* G := ψ.comp N.subtype
      have hψN_surj : ∀ g : G, ∃ k : (⊤ : Subgroup N), ψN k.1 = g := by
        intro g
        have hg : g ∈ N.map ψ := htop.symm ▸ Subgroup.mem_top g
        rcases hg with ⟨h, hhN, rfl⟩
        exact ⟨⟨⟨h, hhN⟩, Subgroup.mem_top _⟩, rfl⟩
      have hsep : ∀ k : (⊤ : Subgroup N), (∀ f ∈ fs, f k.1 = f 1) → k = 1 := by
        intro ⟨k, _⟩ hall
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        ext ⟨q₁, q₂⟩
        · change (k.1.1.1.toFun (q₁, q₂)).1 = (H.idElem.1.toFun (q₁, q₂)).1
          rw [hfst_proj k.1.1 q₁ q₂, hfst_proj H.idElem q₁ q₂, k.2]
        · have hk1 : H.idElem * k.1.1 = k.1.1 := H.id_mul k.1.2
          have he1 : H.idElem * H.idElem = H.idElem := H.id_mul H.id_mem
          let q₁' : Q₁ := e₁.1.toFun q₁
          have hq₁'_fix : e₁.1.toFun q₁' = q₁' := by
            have := congrArg (fun x : T₁.Elem => x.1.toFun q₁) he₁_idem
            exact this
          let qfix : Fix := ⟨q₁', hq₁'_fix⟩
          have hqmem : ev qfix ∈ fs :=
            List.mem_map.mpr ⟨qfix, Finset.mem_toList.mpr (Finset.mem_univ qfix), rfl⟩
          have hev_eq := hall (ev qfix) hqmem
          let q₂' : Q₂ := (H.idElem.1.toFun (q₁, q₂)).2
          have hid_pair : H.idElem.1.toFun (q₁, q₂) = (q₁', q₂') :=
            Prod.ext (hfst_proj H.idElem q₁ q₂) rfl
          have hL : (k.1.1.1.toFun (q₁, q₂)).2 = (k.1.1.1.toFun (q₁', q₂')).2 := by
            have hact := congrArg (fun x : (Cascade T₁ T₂).Elem => (x.1.toFun (q₁, q₂)).2) hk1
            simpa [hid_pair] using hact.symm
          have hR : (H.idElem.1.toFun (q₁, q₂)).2 = (H.idElem.1.toFun (q₁', q₂')).2 := by
            have hact := congrArg (fun x : (Cascade T₁ T₂).Elem => (x.1.toFun (q₁, q₂)).2) he1
            simpa [hid_pair] using hact.symm
          have hmid : (k.1.1.1.toFun (q₁', q₂')).2 = (H.idElem.1.toFun (q₁', q₂')).2 :=
            congrArg (fun x : T₂.Elem => x.1.toFun q₂') hev_eq
          exact hL.trans (hmid.trans hR.symm)
      exact simpleGroup_monoidDivides_of_separating_list ψN fs hfs_mul ⊤ hψN_surj hsep
  · -- `Q₂` is empty, so `Cascade T₁ T₂` is subsingleton, contradicting `Nontrivial G`.
    exfalso
    have hsub : Subsingleton (Cascade T₁ T₂).Elem := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      ext ⟨_, q₂⟩ <;> exact False.elim (hQ₂ ⟨q₂⟩)
    rcases hdiv with ⟨S, φ, hφ⟩
    have hnt : Nontrivial G := inferInstance
    obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
    obtain ⟨s₁, rfl⟩ := hφ g₁
    obtain ⟨s₂, rfl⟩ := hφ g₂
    exact hne (congrArg φ (Subtype.ext (Subsingleton.elim s₁.1 s₂.1)))

/-- **Simple-Group Primality in Arbitrary Finite Cascades (`kr65_simple_group_prime_in_cascade`):**
Any finite simple group `G` dividing `cascadeOfList L` must divide at least one component
`c ∈ L`. -/
theorem kr65_simple_group_prime_in_cascade {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (L : List PrimeComp) (hdiv : GroupDivides G (cascadeOfList L)) :
    ∃ c ∈ L, GroupDivides G c.toTM := by
  induction L with
  | nil =>
      exfalso
      have hsub : Subsingleton (cascadeOfList []).Elem := by
        refine ⟨fun a b => ?_⟩
        apply Subtype.ext
        ext ⟨⟩
        rfl
      rcases hdiv with ⟨S, φ, hφ⟩
      obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
      obtain ⟨s₁, rfl⟩ := hφ g₁
      obtain ⟨s₂, rfl⟩ := hφ g₂
      exact hne (congrArg φ (Subtype.ext (Subsingleton.elim s₁.1 s₂.1)))
  | cons c rest ih =>
      rcases kr65_simple_group_prime_in_binary_cascade c.toTM (cascadeOfList rest) hdiv with
        hc | hrest
      · exact ⟨c, List.mem_cons_self, hc⟩
      · obtain ⟨d, hdmem, hddiv⟩ := ih hrest
        exact ⟨d, List.mem_cons_of_mem c hdmem, hddiv⟩

/-! ## Section 2: Flagship Theorem 1 — Krohn–Rhodes Prime Decomposition Theorem -/

/-- **Flagship Theorem 1 (`kr65_prime_decomposition_theorem`, Krohn & Rhodes 1965):**
Every finite transformation monoid `(Q, T)` divides a finite serial cascade `cascadeOfList L`
of copies of the flip-flop reset monoid `U₂` and finite simple groups `G_i`, such that:
1. Every simple-group factor in `L` divides `T`;
2. Conversely, every finite simple group dividing `T` divides at least one simple-group factor
   in `L`. -/
theorem kr65_prime_decomposition_theorem {Q : Type} [Fintype Q] (T : TransMonoid Q) :
    ∃ L : List PrimeComp,
      Divides T (cascadeOfList L) ∧
      (∀ c ∈ L, PrimeComp.ValidForTM T c) ∧
      (∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
        GroupDivides G T → ∃ c ∈ L, GroupDivides G c.toTM) := by
  obtain ⟨L, hLvalid, hLdiv⟩ := kr65_transMonoid_prime_decomp T
  refine ⟨L, hLdiv, hLvalid, fun G _ _ _ hGT => ?_⟩
  exact kr65_simple_group_prime_in_cascade L (hGT.of_divides hLdiv)

/-- **Machine Form of Flagship Theorem 1 (`kr65_machine_prime_decomposition`):**
Every deterministic finite state machine `M : KRMach Q Alph` on a finite state set `Q` has its
transition monoid `M.transMonoid` dividing a finite cascade of `U₂` and finite simple groups
dividing `M.transMonoid`. -/
theorem kr65_machine_prime_decomposition {Q Alph : Type} [Fintype Q] (M : KRMach Q Alph) :
    ∃ L : List PrimeComp,
      Divides M.transMonoid (cascadeOfList L) ∧
      (∀ c ∈ L, PrimeComp.ValidForTM M.transMonoid c) ∧
      (∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
        GroupDivides G M.transMonoid → ∃ c ∈ L, GroupDivides G c.toTM) :=
  kr65_prime_decomposition_theorem M.transMonoid

/-! ## Section 3: Flagship Theorem 2 — Aperiodic & Solvable Corollaries and `A₅` Separation -/

/-- **Aperiodic (Group-Free) Corollary (`kr65_aperiodic_iff_u2_cascade`):**
A finite transformation monoid `T` is aperiodic (contains no nontrivial subgroup) iff `T` divides
a finite cascade consisting solely of copies of the flip-flop reset monoid `U₂`. -/
theorem kr65_aperiodic_iff_u2_cascade {Q : Type} [Fintype Q] (T : TransMonoid Q) :
    IsAperiodic T ↔ HasPrimeDecomp T PrimeComp.IsU2Only := by
  constructor
  · intro hap
    obtain ⟨L, hLvalid, hLdiv⟩ := kr65_transMonoid_prime_decomp T
    refine ⟨L, fun c hc => ?_, hLdiv⟩
    have hv := hLvalid c hc
    cases c with
    | u2 => trivial
    | simpleGroup G instG instF instS =>
        let _ := instG
        let _ := instF
        have := instS
        exact False.elim ((isAperiodic_iff_no_simple_group_divides T).mp hap G ⟨instS, hv⟩)
  · rintro ⟨L, hLu2, hLdiv⟩
    rw [isAperiodic_iff_no_simple_group_divides]
    intro G _ _ ⟨hsimp, hGT⟩
    obtain ⟨c, hcmem, hcdiv⟩ := kr65_simple_group_prime_in_cascade L (hGT.of_divides hLdiv)
    have hcu2 := hLu2 c hcmem
    cases c with
    | u2 =>
        exact (isAperiodic_iff_no_simple_group_divides U2).mp isAperiodic_u2 G ⟨hsimp, hcdiv⟩
    | simpleGroup _ _ _ _ =>
        exact False.elim hcu2

/-- Every finite cyclic group of prime order `p` is simple. -/
theorem zmod_prime_isSimpleGroup {p : Nat} (hp : Nat.Prime p) :
    IsSimpleGroup (Multiplicative (ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Fintype.card (Multiplicative (ZMod p)) = p :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)
  have hnt : Nontrivial (Multiplicative (ZMod p)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hcard]
    exact hp.one_lt
  refine ⟨fun H _ => ?_⟩
  have hdvd : Fintype.card H ∣ p := by
    have h1 : Fintype.card H ∣ Fintype.card (Multiplicative (ZMod p)) := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
    rwa [hcard] at h1
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · left
    rw [eq_bot_iff]
    intro x hx
    have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1))
  · right
    rw [eq_top_iff]
    intro x _
    have hbij := (Fintype.bijective_iff_injective_and_card
      (Subtype.val : H → Multiplicative (ZMod p))).mpr
      ⟨Subtype.val_injective, hp'.trans hcard.symm⟩
    obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
    exact hyx ▸ hy

/-- Classification of finite solvable simple groups: a finite group `G` is simple and solvable iff
`G` is isomorphic to a cyclic group `Multiplicative (ZMod p)` of prime order `p`. -/
theorem isSimpleGroup_solvable_iff_zmod_prime (G : Type) [Group G] [Fintype G] :
    (IsSimpleGroup G ∧ Group.IsSolvable G) ↔
      ∃ p : Nat, Nat.Prime p ∧ Nonempty (G ≃* Multiplicative (ZMod p)) := by
  classical
  constructor
  · rintro ⟨hsimp, hsol⟩
    have hcomm : ∀ a b : G, a * b = b * a := isMulCommutative_of_isSimple_isSolvable
    have hnt : Nontrivial G := inferInstance
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hord_ne1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
    let p := (orderOf g).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hord_ne1
    have hp_dvd : p ∣ orderOf g := Nat.minFac_dvd (orderOf g)
    let q := orderOf g / p
    have hqp : q * p = orderOf g := Nat.div_mul_cancel hp_dvd
    let x : G := g ^ q
    have hq_lt : q < orderOf g := by
      have hp1 : 1 < p := hp.one_lt
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hqp; omega)
      nlinarith
    have hx_ne1 : x ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ q := orderOf_dvd_of_pow_eq_one h1
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hqp; omega)
      have hle : orderOf g ≤ q := Nat.le_of_dvd hq_pos hdvd
      omega
    have hx_pow_p : x ^ p = 1 := by
      dsimp only [x]
      rw [← pow_mul, hqp, pow_orderOf_eq_one]
    have hord_x : orderOf x = p := by
      have hdvd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hx_pow_p
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
      · exact False.elim (hx_ne1 (orderOf_eq_one_iff.mp h1))
      · exact hp'
    let H : Subgroup G := Subgroup.zpowers x
    have hH_norm : H.Normal := ⟨fun n hn y => by
      rw [hcomm y n, mul_inv_cancel_right]; exact hn⟩
    have hH_top : H = ⊤ := by
      rcases hH_norm.eq_bot_or_eq_top with hbot | htop
      · exfalso
        have hmem : x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers x
        exact hx_ne1 (Subgroup.mem_bot.mp hmem)
      · exact htop
    have : NeZero p := ⟨hp.ne_zero⟩
    let φ : Multiplicative (ZMod p) →* G :=
      { toFun := fun k => x ^ (Multiplicative.toAdd k).val
        map_one' := by
          change x ^ (0 : ZMod p).val = 1
          simp
        map_mul' := fun a b => by
          change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
            x ^ (Multiplicative.toAdd a).val * x ^ (Multiplicative.toAdd b).val
          rw [← pow_add, ZMod.val_add]
          exact (pow_mod_orderOf x _).symm.trans (by rw [hord_x]) |>.symm }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : x ^ (Multiplicative.toAdd a).val = x ^ (Multiplicative.toAdd b).val := hab
      have hmod : (Multiplicative.toAdd a).val % orderOf x =
          (Multiplicative.toAdd b).val % orderOf x := by
        have ha_lt : (Multiplicative.toAdd a).val < p := (Multiplicative.toAdd a).val_lt
        have hb_lt : (Multiplicative.toAdd b).val < p := (Multiplicative.toAdd b).val_lt
        rw [hord_x, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsub : x ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) = 1 := by
            have hmul : x ^ (Multiplicative.toAdd a).val *
                x ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) =
                x ^ (Multiplicative.toAdd a).val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, h1]
            exact mul_left_cancel hmul
          have hdvd := orderOf_dvd_of_pow_eq_one hsub
          rw [hord_x] at hdvd
          have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
          omega
        · have hsub : x ^ ((Multiplicative.toAdd a).val - (Multiplicative.toAdd b).val) = 1 := by
            have hmul : x ^ (Multiplicative.toAdd b).val *
                x ^ ((Multiplicative.toAdd a).val - (Multiplicative.toAdd b).val) =
                x ^ (Multiplicative.toAdd b).val * 1 := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, h1]
            exact mul_left_cancel hmul
          have hdvd := orderOf_dvd_of_pow_eq_one hsub
          rw [hord_x] at hdvd
          have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
          omega
      rw [hord_x, Nat.mod_eq_of_lt (Multiplicative.toAdd a).val_lt,
        Nat.mod_eq_of_lt (Multiplicative.toAdd b).val_lt] at hmod
      exact Multiplicative.toAdd.injective (ZMod.val_injective p hmod)
    have hφ_surj : Function.Surjective φ := by
      intro y
      have hy : y ∈ H := hH_top.symm ▸ Subgroup.mem_top y
      rcases hy with ⟨z, rfl⟩
      let k : ZMod p := (z : ZMod p)
      refine ⟨Multiplicative.ofAdd k, ?_⟩
      change x ^ k.val = x ^ z
      have hdiv : (p : ℤ) ∣ (k.val : ℤ) - z := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [k]
      obtain ⟨t, ht⟩ := hdiv
      have hzeq : (k.val : ℤ) = z + (p : ℤ) * t := by omega
      rw [← zpow_natCast, hzeq, zpow_add, zpow_mul, zpow_natCast, hx_pow_p, one_zpow, mul_one]
    exact ⟨p, hp, ⟨(MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩⟩
  · rintro ⟨p, hp, ⟨e⟩⟩
    have hsimp : IsSimpleGroup (Multiplicative (ZMod p)) := zmod_prime_isSimpleGroup hp
    have hsol : Group.IsSolvable (Multiplicative (ZMod p)) :=
      Group.isSolvable_of_comm (fun a b => mul_comm a b)
    exact ⟨e.isSimpleGroup, Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective⟩

/-- Side condition allowing only `U₂` and finite cyclic groups of prime order `ℤ/pℤ`. -/
def PrimeComp.IsU2OrCyclicPrime : PrimeComp → Prop
  | .u2 => True
  | .simpleGroup G instG _ _ =>
      ∃ p : Nat, Nat.Prime p ∧ Nonempty (@MulEquiv G (Multiplicative (ZMod p))
        instG.toMul inferInstance)

/-- Every finite group dividing a solvable group is solvable. -/
theorem isSolvable_of_monoidDivides_group {G H : Type} [Group G] [Fintype G]
    [Group H] [Fintype H] [Group.IsSolvable H] (hdiv : MonoidDivides G H) :
    Group.IsSolvable G := by
  obtain ⟨K, φ, hφ⟩ := exists_localSubgroup_surj_of_monoidDivides hdiv
  let _ : Group K.Elem := LocalSubgroup.instGroup K
  have h1 : K.idElem = 1 := by
    have hmul : K.idElem * K.idElem = 1 * K.idElem := by rw [K.id_mul K.id_mem, one_mul]
    exact mul_right_cancel hmul
  let emb : K.Elem →* H :=
    { toFun := Subtype.val
      map_one' := h1
      map_mul' := fun _ _ => rfl }
  have : Group.IsSolvable K.Elem :=
    Group.isSolvable_of_isSolvable_injective (f := emb) Subtype.val_injective
  exact Group.isSolvable_of_surjective hφ

/-- **Solvable Corollary (`kr65_solvable_iff_u2_and_cyclic_prime_cascade`):**
A finite transformation monoid `T` has all dividing finite groups solvable iff `T` divides a
finite cascade of `U₂` and cyclic groups of prime order `ℤ/pℤ`. -/
theorem kr65_solvable_iff_u2_and_cyclic_prime_cascade {Q : Type} [Fintype Q]
    (T : TransMonoid Q) :
    AllGroupsSolvable T ↔ HasPrimeDecomp T PrimeComp.IsU2OrCyclicPrime := by
  classical
  constructor
  · intro hsol
    obtain ⟨L, hLvalid, hLdiv⟩ := kr65_transMonoid_prime_decomp T
    refine ⟨L, fun c hc => ?_, hLdiv⟩
    have hv := hLvalid c hc
    cases c with
    | u2 => trivial
    | simpleGroup G instG instF instS =>
        let _ := instG
        let _ := instF
        have hGsol : Group.IsSolvable G := hsol G hv
        exact (isSimpleGroup_solvable_iff_zmod_prime G).mp ⟨instS, hGsol⟩
  · rintro ⟨L, hLcyc, hLdiv⟩
    intro G _ _ hGT
    -- Prove by strong induction on `|G|` that any finite group whose simple quotients are
    -- solvable is itself solvable.
    have hsol_of_simple : ∀ n : Nat, ∀ (K : Type) [Group K] [Fintype K],
        Fintype.card K ≤ n → GroupDivides K T → Group.IsSolvable K := by
      intro n
      induction n with
      | zero =>
          intro K _ _ hle _
          have := Fintype.card_pos (α := K)
          omega
      | succ n ih =>
          intro K _ _ hle hKT
          by_cases hle1 : Fintype.card K ≤ 1
          · have : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp hle1
            exact Group.isSolvable_of_comm (fun _ _ => Subsingleton.elim _ _)
          · have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            by_cases hsimp : IsSimpleGroup K
            · obtain ⟨c, hcmem, hcdiv⟩ :=
                kr65_simple_group_prime_in_cascade L (hKT.of_divides hLdiv)
              have hccyc := hLcyc c hcmem
              cases c with
              | u2 =>
                  exact False.elim ((isAperiodic_iff_no_simple_group_divides U2).mp
                    isAperiodic_u2 K ⟨hsimp, hcdiv⟩)
              | simpleGroup S instS instF instSS =>
                  let _ := instS
                  let _ := instF
                  obtain ⟨p, hp, ⟨e⟩⟩ := hccyc
                  have hSsol : Group.IsSolvable S :=
                    ((isSimpleGroup_solvable_iff_zmod_prime S).mpr ⟨p, hp, ⟨e⟩⟩).2
                  have hKS : MonoidDivides K S :=
                    hcdiv.trans (MonoidDivides.ofMulEquiv (TransMonoid.rightRegularEquiv S).symm)
                  exact isSolvable_of_monoidDivides_group hKS
            · have hnot : ¬ ∀ N : Subgroup K, N.Normal → N = ⊥ ∨ N = ⊤ := fun hall => hsimp ⟨hall⟩
              push Not at hnot
              obtain ⟨N, hNnorm, hNneBot, hNneTop⟩ := hnot
              have : N.Normal := hNnorm
              have hcardN_gt : 1 < Fintype.card N := by
                have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNneBot
                exact Fintype.one_lt_card
              have hcardN_lt : Fintype.card N < Fintype.card K := by
                by_contra hge
                have heq : Fintype.card N = Fintype.card K :=
                  le_antisymm (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
                    (not_lt.mp hge)
                apply hNneTop
                rw [eq_top_iff]
                intro x _
                have hbij := (Fintype.bijective_iff_injective_and_card
                  (Subtype.val : N → K)).mpr ⟨Subtype.val_injective, heq⟩
                obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 x
                exact hyx ▸ hy
              have hmul : Fintype.card N * N.index = Fintype.card K := by
                simpa [Nat.card_eq_fintype_card] using Subgroup.card_mul_index N
              have hqcard : Fintype.card (K ⧸ N) = N.index := Nat.card_eq_fintype_card.symm
              have hidx_pos : 0 < N.index := Nat.pos_of_ne_zero (fun h0 => by
                rw [h0, mul_zero] at hmul; exact (Fintype.card_pos (α := K)).ne' hmul.symm)
              have hq_lt : Fintype.card (K ⧸ N) < Fintype.card K := by
                rw [hqcard, ← hmul]
                exact lt_mul_of_one_lt_left hidx_pos hcardN_gt
              have : Group.IsSolvable N :=
                ih N (by omega) ((MonoidDivides.ofSubmonoid N.toSubmonoid).trans hKT)
              have : Group.IsSolvable (K ⧸ N) :=
                ih (K ⧸ N) (by omega)
                  ((MonoidDivides.ofSurjective (QuotientGroup.mk' N)
                    (QuotientGroup.mk'_surjective N)).trans hKT)
              exact Group.isSolvable_of_subgroup_quotient N
    exact hsol_of_simple (Fintype.card G) G le_rfl hGT

/-- **Non-Solvable Separation (`kr65_a5_not_divides_solvable_cascade`):**
The non-abelian finite simple group `A₅` cannot divide any finite cascade whose components are
copies of `U₂` and solvable finite simple groups (in particular, any `U₂ + ℤ/pℤ` cascade). -/
theorem kr65_a5_not_divides_solvable_cascade (L : List PrimeComp)
    (hsol : ∀ c ∈ L, PrimeComp.IsSolvablePrime c) :
    ¬ Divides A5TM (cascadeOfList L) := by
  intro hdiv
  have : IsSimpleGroup A5Group := a5_isSimpleGroup
  have hA5div : GroupDivides A5Group (cascadeOfList L) :=
    a5_simpleGroupDivisor_a5TM.2.of_divides hdiv
  obtain ⟨c, hcmem, hcdiv⟩ := kr65_simple_group_prime_in_cascade L hA5div
  have hcsol := hsol c hcmem
  cases c with
  | u2 =>
      exact (isAperiodic_iff_no_simple_group_divides U2).mp isAperiodic_u2 A5Group
        ⟨a5_isSimpleGroup, hcdiv⟩
  | simpleGroup S instS instF instSS =>
      let _ := instS
      let _ := instF
      have : Group.IsSolvable S := hcsol
      have hA5S : MonoidDivides A5Group S :=
        hcdiv.trans (MonoidDivides.ofMulEquiv (TransMonoid.rightRegularEquiv S).symm)
      exact a5_not_solvable (isSolvable_of_monoidDivides_group hA5S)

/-- **Flagship Theorem 2 (`kr65_aperiodic_and_solvable_corollaries`):**
Packages the aperiodic `U₂`-cascade characterization, the solvable `U₂ + ℤ/pℤ`-cascade
characterization, and the unconditional non-divisibility of `A₅` by any solvable cascade. -/
theorem kr65_aperiodic_and_solvable_corollaries :
    (∀ (Q : Type) [Fintype Q] (T : TransMonoid Q),
      IsAperiodic T ↔ HasPrimeDecomp T PrimeComp.IsU2Only) ∧
    (∀ (Q : Type) [Fintype Q] (T : TransMonoid Q),
      AllGroupsSolvable T ↔ HasPrimeDecomp T PrimeComp.IsU2OrCyclicPrime) ∧
    (∀ L : List PrimeComp, (∀ c ∈ L, PrimeComp.IsSolvablePrime c) →
      ¬ Divides A5TM (cascadeOfList L)) :=
  ⟨fun _ _ T => kr65_aperiodic_iff_u2_cascade T,
   fun _ _ T => kr65_solvable_iff_u2_and_cyclic_prime_cascade T,
   kr65_a5_not_divides_solvable_cascade⟩

/-! ## Section 4: Flagship Theorem 3 — Sharpness and Concrete Kernel-Verified Witnesses -/

/-- **Sharpness 1 (`kr65_z2_not_divides_u2_cascade`):** `ℤ/2ℤ` cannot divide any pure `U₂`
cascade. -/
theorem kr65_z2_not_divides_u2_cascade (L : List PrimeComp)
    (hu2 : ∀ c ∈ L, PrimeComp.IsU2Only c) :
    ¬ Divides (cyclicTM 2) (cascadeOfList L) := by
  intro hdiv
  have hap : IsAperiodic (cyclicTM 2) :=
    (kr65_aperiodic_iff_u2_cascade (cyclicTM 2)).mpr ⟨L, hu2, hdiv⟩
  exact (isAperiodic_iff_no_simple_group_divides (cyclicTM 2)).mp hap (Multiplicative (ZMod 2))
    ⟨zmod2_isSimpleGroup, MonoidDivides.ofMulEquiv (TransMonoid.rightRegularEquiv _)⟩

/-- Concrete 2-state parity counter machine: input `false` keeps state, `true` flips state. -/
def parityMach : KRMach Bool Bool where
  step q b := xor q b

/-- Every transition in `parityMach.transMonoid` is either `1` or `boolNotMap`. -/
theorem parityMach_transMonoid_subset :
    ∀ m ∈ parityMach.transMonoid.carrier, m = 1 ∨ m = boolNotMap := by
  intro m hm
  let S : Submonoid (TransMap Bool) :=
    { carrier := { f | f = 1 ∨ f = boolNotMap }
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (one_mul 1)
        · exact Or.inr (one_mul _)
        · exact Or.inr (mul_one _)
        · left; ext x; cases x <;> rfl }
  have hle : parityMach.transMonoid.carrier ≤ S := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨b, rfl⟩
    cases b
    · left; ext q; cases q <;> rfl
    · right; ext q; cases q <;> rfl
  exact hle hm

/-- **Concrete Witness 1 (2-State Parity Counter):** `parityMach.transMonoid` divides `ℤ/2ℤ`,
has `ℤ/2ℤ` as a group divisor, is not aperiodic, and cannot divide any pure `U₂` cascade. -/
theorem kr65_parity_counter_witness :
    Divides parityMach.transMonoid (cyclicTM 2) ∧
      GroupDivides (Multiplicative (ZMod 2)) parityMach.transMonoid ∧
      ¬ IsAperiodic parityMach.transMonoid ∧
      ¬ HasPrimeDecomp parityMach.transMonoid PrimeComp.IsU2Only := by
  have hdiv : Divides parityMach.transMonoid (cyclicTM 2) :=
    boolFlip_divides_z2 parityMach.transMonoid parityMach_transMonoid_subset
  have hnot_mem : boolNotMap ∈ parityMach.transMonoid.carrier := by
    have hstep : parityMach.stepMap true ∈ parityMach.transMonoid.carrier :=
      Submonoid.subset_closure ⟨true, rfl⟩
    have heq : parityMach.stepMap true = boolNotMap := by ext q; cases q <;> rfl
    exact heq ▸ hstep
  have hz2 : GroupDivides (Multiplicative (ZMod 2)) parityMach.transMonoid :=
    zmod2_groupDivides_of_boolNot hnot_mem
  have hnap : ¬ IsAperiodic parityMach.transMonoid := fun hap =>
    (isAperiodic_iff_no_simple_group_divides _).mp hap (Multiplicative (ZMod 2))
      ⟨zmod2_isSimpleGroup, hz2⟩
  have hnu2 : ¬ HasPrimeDecomp parityMach.transMonoid PrimeComp.IsU2Only := fun h =>
    hnap ((kr65_aperiodic_iff_u2_cascade _).mpr h)
  exact ⟨hdiv, hz2, hnap, hnu2⟩

/-- **Concrete Witness 2 (3-State Saturating Reset Counter `U₂ ∘ U₂`):** `satCounterTM 2` on
`Fin 3` divides `Cascade U2 U2` and is aperiodic (verified directly in the kernel). -/
theorem kr65_reset_counter3_witness :
    Divides (satCounterTM 2) (Cascade U2 U2) ∧ IsAperiodic (satCounterTM 2) := by
  have h1_u2 : Divides (satCounterTM 1) U2 := by
    let proj : ↥(Set.univ : Set Bool) → Fin 2 := fun b => if b.1 then 1 else 0
    apply divides_of_generators Set.univ proj
    · intro i
      fin_cases i
      · exact ⟨⟨false, trivial⟩, rfl⟩
      · exact ⟨⟨true, trivial⟩, rfl⟩
    · rintro _ rfl
      refine ⟨TransMap.const true, Or.inr ⟨true, rfl⟩, fun _ _ => trivial, fun b _ => ?_⟩
      cases b <;> rfl
  have hdiv : Divides (satCounterTM 2) (Cascade U2 U2) :=
    (satCounterTM_succ_divides 1).trans (cascade_mono_divides h1_u2 (Divides.refl U2))
  have hap : IsAperiodic (satCounterTM 2) :=
    (kr65_aperiodic_iff_u2_cascade (satCounterTM 2)).mpr (satCounterTM_divides_u2Cascade 2)
  exact ⟨hdiv, hap⟩

/-- **Concrete Witness 3 (`S₃ ≺ Cascade (ℤ/2ℤ) (ℤ/3ℤ)`):** Explicit kernel-verified cascade
decomposition of the symmetric group `S₃` into `cyclicTM 2` (front/quotient `S₃ / A₃`) and
`cyclicTM 3` (back/normal subgroup `A₃`), verified directly in the Lean kernel. -/
theorem kr65_s3_cascade_witness :
    Divides S3TM (Cascade (cyclicTM 2) (cyclicTM 3)) := by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hc3 : c ^ 3 = 1 := by decide
  have ht2 : t ^ 2 = 1 := by decide
  have htc : t * c = c ^ 2 * t := by decide
  have htc2 : t * c ^ 2 = c * t := by decide
  have hpow_c : ∀ n : Nat, c ^ (n % 3) = c ^ n := by
    intro n
    have hdiv := Nat.div_add_mod n 3
    calc c ^ (n % 3) = (c ^ 3) ^ (n / 3) * c ^ (n % 3) := by rw [hc3, one_pow, one_mul]
      _ = c ^ (3 * (n / 3) + n % 3) := by rw [← pow_mul, ← pow_add]
      _ = c ^ n := by rw [hdiv]
  have hpow_t : ∀ n : Nat, t ^ (n % 2) = t ^ n := by
    intro n
    have hdiv := Nat.div_add_mod n 2
    calc t ^ (n % 2) = (t ^ 2) ^ (n / 2) * t ^ (n % 2) := by rw [ht2, one_pow, one_mul]
      _ = t ^ (2 * (n / 2) + n % 2) := by rw [← pow_mul, ← pow_add]
      _ = t ^ n := by rw [hdiv]
  have hs3_rep : ∀ σ : Equiv.Perm (Fin 3),
      ∃ (b : ZMod 2) (k : ZMod 3), c ^ k.val * t ^ b.val = σ := by
    decide
  let proj : ↥(Set.univ : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) →
      Equiv.Perm (Fin 3) := fun p =>
    c ^ (Multiplicative.toAdd p.1.2).val * t ^ (Multiplicative.toAdd p.1.1).val
  refine ⟨{ dom := Set.univ
            proj := proj
            surj := fun σ => by
              obtain ⟨b, k, hbk⟩ := hs3_rep σ
              exact ⟨⟨(Multiplicative.ofAdd b, Multiplicative.ofAdd k), trivial⟩, hbk⟩
            cover := ?_ }⟩
  rintro _ ⟨σ, rfl⟩
  obtain ⟨d, m, rfl⟩ := hs3_rep σ
  let f : TransMap (Multiplicative (ZMod 2)) := TransMap.rightMul (Multiplicative.ofAdd d)
  let g : Multiplicative (ZMod 2) → (cyclicTM 3).Elem := fun b =>
    let step : ZMod 3 := if Multiplicative.toAdd b = 0 then m else -m
    ⟨TransMap.rightMul (Multiplicative.ofAdd step), ⟨Multiplicative.ofAdd step, rfl⟩⟩
  refine ⟨cascadeMap f (fun b => (g b).1), ⟨f, ⟨Multiplicative.ofAdd d, rfl⟩, g, rfl⟩,
    fun _ _ => trivial, fun ⟨b, k⟩ _ => ?_⟩
  change c ^ (Multiplicative.toAdd k + (if Multiplicative.toAdd b = 0 then m else -m)).val *
      t ^ (Multiplicative.toAdd b + d).val =
    (c ^ (Multiplicative.toAdd k).val * t ^ (Multiplicative.toAdd b).val) *
      (c ^ m.val * t ^ d.val)
  have hb_cases : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 :=
    zmod2_toAdd_cases b
  have htc_pow : ∀ x : ZMod 3, t * c ^ x.val = c ^ (-x).val * t := by
    intro x
    fin_cases x
    · change t * c ^ 0 = c ^ 0 * t; simp
    · change t * c ^ 1 = c ^ 2 * t; simpa using htc
    · change t * c ^ 2 = c ^ 1 * t; simpa using htc2
  rcases hb_cases with hb0 | hb1
  · simp only [hb0, ↓reduceIte]
    rw [ZMod.val_add, ZMod.val_add, hpow_c, hpow_t, pow_add, pow_add]
    change c ^ (Multiplicative.toAdd k).val * c ^ m.val * (t ^ (0 : ZMod 2).val * t ^ d.val) =
      c ^ (Multiplicative.toAdd k).val * t ^ (0 : ZMod 2).val * (c ^ m.val * t ^ d.val)
    simp [mul_assoc]
  · simp only [hb1, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    rw [ZMod.val_add, ZMod.val_add, hpow_c, hpow_t, pow_add, pow_add]
    change c ^ (Multiplicative.toAdd k).val * c ^ (-m).val * (t ^ (1 : ZMod 2).val * t ^ d.val) =
      c ^ (Multiplicative.toAdd k).val * t ^ (1 : ZMod 2).val * (c ^ m.val * t ^ d.val)
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [h1, pow_one]
    calc c ^ (Multiplicative.toAdd k).val * c ^ (-m).val * (t * t ^ d.val)
        = c ^ (Multiplicative.toAdd k).val * (c ^ (-m).val * t) * t ^ d.val := by
            simp only [mul_assoc]
      _ = c ^ (Multiplicative.toAdd k).val * (t * c ^ m.val) * t ^ d.val := by rw [htc_pow m]
      _ = c ^ (Multiplicative.toAdd k).val * t * (c ^ m.val * t ^ d.val) := by
            simp only [mul_assoc]

/-- **Flagship Theorem 3 (`kr65_necessity_sharpness_and_witnesses`):**
Bundles simple-group primality in cascades, the impossibility of simulating `ℤ/2ℤ` with `U₂`
cascades alone, and the three kernel-verified concrete cascade witnesses (`parityMach`,
`satCounterTM 2`, and `S₃`). -/
theorem kr65_necessity_sharpness_and_witnesses :
    (∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G] (L : List PrimeComp),
      GroupDivides G (cascadeOfList L) → ∃ c ∈ L, GroupDivides G c.toTM) ∧
    (∀ L : List PrimeComp, (∀ c ∈ L, PrimeComp.IsU2Only c) →
      ¬ Divides (cyclicTM 2) (cascadeOfList L)) ∧
    (Divides parityMach.transMonoid (cyclicTM 2) ∧
      ¬ HasPrimeDecomp parityMach.transMonoid PrimeComp.IsU2Only) ∧
    (Divides (satCounterTM 2) (Cascade U2 U2) ∧ IsAperiodic (satCounterTM 2)) ∧
    Divides S3TM (Cascade (cyclicTM 2) (cyclicTM 3)) :=
  ⟨fun _ _ _ _ L h => kr65_simple_group_prime_in_cascade L h,
   kr65_z2_not_divides_u2_cascade,
   ⟨kr65_parity_counter_witness.1, kr65_parity_counter_witness.2.2.2⟩,
   kr65_reset_counter3_witness,
   kr65_s3_cascade_witness⟩

end PNP.KR65PrimeDecompositionTheorem
