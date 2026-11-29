import PNP.AlgebraicProofCore

/-!
# Algebraic Proof-System Simulations and Faithful Bridges (`NS`, `PC`, `PCR`, `F2PC`)

This module builds constructive polynomial-size simulations and bridges over `PNP.AlgebraicProofCore`:
- **`pcr_p_simulates_pc` & `pcr_p_simulates_algNS`:** Polynomial Calculus with Resolution (`PCR`)
  `p`-simulates Polynomial Calculus (`PC`) and Nullstellensatz (`NS`) over any nontrivial commutative
  ring `R`.
- **`ns_to_algNS` & `algNS_to_idealNS`:** Faithful polynomial-size translations between
  `IdealProofSystem.NSProof` and `AlgebraicProofCore.AlgNSRefutation` (with multilinearization
  ideal-membership decomposition `mlPoly_sub_decomp`).
- **`f2pc_to_pc`:** Polynomial-size simulation of multilinear `𝔽₂` Polynomial Calculus (`f2PCSystem`)
  by `pcCNFSystem (ZMod 2)`.
-/

namespace PNP.AlgebraicProofSimulations

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.AlgebraicProofCore
open PNP.IdealProofSystem
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PigeonholeTreeResolution hiding Word

section PCRSimulationAndBridges

/-- Positive-variable embedding `x_v ↦ x_{2v}` from `PC` variables `Fin n` to `PCR` twin
variables `Fin (2 * n)`. -/
noncomputable def pcToPcrHom (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.rename (fun v => pcrVar v true)

private theorem pcrVar_true_injective {n : Nat} :
    Function.Injective (fun v : Fin n => pcrVar v true) := by
  intro u v huv
  have hval := congrArg Fin.val huv
  simp only [pcrVar, ↓reduceIte, Nat.add_zero] at hval
  exact Fin.ext (by omega)

/-- `pcToPcrHom` preserves monomial support size (`polySize`). -/
theorem polySize_pcToPcrHom (R : Type) [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    polySize (pcToPcrHom R n p) = polySize p := by
  dsimp only [polySize, pcToPcrHom]
  rw [MvPolynomial.support_rename_of_injective pcrVar_true_injective, Finset.card_image_of_injective]
  exact Finsupp.mapDomain_injective pcrVar_true_injective

/-- `pcToPcrHom` maps `litPoly R l` with `l.sign = false` directly to `X (pcrVar l.var true)`. -/
theorem pcToPcrHom_litPoly_false (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    pcToPcrHom R n (litPoly R ⟨v, false⟩) = MvPolynomial.X (pcrVar v true) := by
  simp [pcToPcrHom, litPoly]

/-- `pcToPcrHom` maps `litPoly R l` with `l.sign = true` to `1 - X (pcrVar l.var true)`. -/
theorem pcToPcrHom_litPoly_true (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    pcToPcrHom R n (litPoly R ⟨v, true⟩) = 1 - MvPolynomial.X (pcrVar v true) := by
  simp [pcToPcrHom, litPoly]

/-- `pcToPcrHom` maps boolean axioms `X v ^ 2 - X v` to `X (pcrVar v true) ^ 2 - X (pcrVar v true)`. -/
theorem pcToPcrHom_boolAx (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    pcToPcrHom R n (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
      MvPolynomial.X (pcrVar v true) ^ 2 - MvPolynomial.X (pcrVar v true) := by
  simp [pcToPcrHom]

private theorem clausePoly_append {R : Type} [CommRing R] {n : Nat} (c₁ c₂ : Clause n) :
    clausePoly R (c₁ ++ c₂) = clausePoly R c₁ * clausePoly R c₂ := by
  simp [clausePoly, List.map_append, List.prod_append]

private theorem pcrClausePoly_append {R : Type} [CommRing R] {n : Nat} (c₁ c₂ : Clause n) :
    pcrClausePoly R (c₁ ++ c₂) = pcrClausePoly R c₁ * pcrClausePoly R c₂ := by
  simp [pcrClausePoly, List.map_append, List.prod_append]

private theorem clausePoly_filter_partition {R : Type} [CommRing R] {n : Nat}
    (p : Lit n → Bool) (c : Clause n) :
    clausePoly R c = clausePoly R (c.filter p) * clausePoly R (c.filter fun l => !(p l)) := by
  induction c with
  | nil => simp [clausePoly]
  | cons l ls ih =>
      simp only [clausePoly, List.map_cons, List.prod_cons, List.filter_cons]
      cases hp : p l with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
          dsimp only [clausePoly] at ih
          rw [ih, mul_assoc]
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
          dsimp only [clausePoly] at ih
          rw [ih]; ring

private theorem pcrClausePoly_filter_partition {R : Type} [CommRing R] {n : Nat}
    (p : Lit n → Bool) (c : Clause n) :
    pcrClausePoly R c = pcrClausePoly R (c.filter p) * pcrClausePoly R (c.filter fun l => !(p l)) := by
  induction c with
  | nil => simp [pcrClausePoly]
  | cons l ls ih =>
      simp only [pcrClausePoly, List.map_cons, List.prod_cons, List.filter_cons]
      cases hp : p l with
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
          dsimp only [pcrClausePoly] at ih
          rw [ih, mul_assoc]
      | false =>
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons]
          dsimp only [pcrClausePoly] at ih
          rw [ih]; ring

private theorem clausePoly_mem_support_var_lt {R : Type} [CommRing R] {n : Nat}
    (c : Clause n) (k : Nat) (hk : ∀ l ∈ c, l.var.val < k) :
    ∀ μ ∈ (clausePoly R c).support, ∀ v : Fin n, k ≤ v.val → μ v = 0 := by
  induction c with
  | nil =>
      intro μ hμ v _
      simp only [clausePoly, List.map_nil, List.prod_nil] at hμ
      rw [mem_support_one_eq_zero hμ]
      rfl
  | cons l ls ih =>
      intro μ hμ v hv
      rw [clausePoly, List.map_cons, List.prod_cons] at hμ
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
      have hlv : l.var ≠ v := by
        have := hk l List.mem_cons_self
        intro heq; rw [heq] at this; omega
      have h1 : μ₁ v = 0 := by
        dsimp only [litPoly] at hμ₁
        split_ifs at hμ₁ with hs
        · rw [sub_eq_add_neg] at hμ₁
          rcases Finset.mem_union.mp (MvPolynomial.support_add hμ₁) with hone | hneg
          · rw [mem_support_one_eq_zero hone]; rfl
          · have hsupp : (-MvPolynomial.X l.var : MvPolynomial (Fin n) R).support =
                (MvPolynomial.X l.var : MvPolynomial (Fin n) R).support := by
              ext m; simp [MvPolynomial.mem_support_iff]
            rw [hsupp] at hneg
            rw [mem_support_X_eq_single hneg]
            exact Finsupp.single_eq_of_ne hlv.symm
        · rw [mem_support_X_eq_single hμ₁]
          exact Finsupp.single_eq_of_ne hlv.symm
      have h2 := ih (fun x hx => hk x (List.mem_cons_of_mem l hx)) μ₂ hμ₂ v hv
      simp [Finsupp.add_apply, h1, h2]

private theorem clausePoly_eq_var_coeff_top {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) :
    ∀ (c : Clause n), (∀ l ∈ c, l.var = v) →
      (∀ μ ∈ (clausePoly R c).support,
        (∀ u : Fin n, u ≠ v → μ u = 0) ∧ μ v ≤ c.length) ∧
      ∃ s : Int, (s = 1 ∨ s = -1) ∧
        (clausePoly R c).coeff (Finsupp.single v c.length) = (s : R) := by
  intro c
  induction c with
  | nil =>
      intro _
      refine ⟨fun μ hμ => ?_, 1, Or.inl rfl, ?_⟩
      · simp only [clausePoly, List.map_nil, List.prod_nil] at hμ
        rw [mem_support_one_eq_zero hμ]
        exact ⟨fun _ _ => rfl, Nat.zero_le _⟩
      · simp [clausePoly]
  | cons l ls ih =>
      intro hl
      have hlv : l.var = v := hl l List.mem_cons_self
      obtain ⟨hrest_supp, s, hs, hrest_coeff⟩ := ih fun x hx => hl x (List.mem_cons_of_mem l hx)
      rw [clausePoly, List.map_cons, List.prod_cons]
      have hl_eq : litPoly R l = if l.sign then 1 - MvPolynomial.X v else MvPolynomial.X v := by
        simp [litPoly, hlv]
      refine ⟨?_, ?_⟩
      · intro μ hμ
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ) with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
        obtain ⟨hu₂, hle₂⟩ := hrest_supp μ₂ hμ₂
        have h1 : (∀ u : Fin n, u ≠ v → μ₁ u = 0) ∧ μ₁ v ≤ 1 := by
          rw [hl_eq] at hμ₁
          split_ifs at hμ₁
          · rw [sub_eq_add_neg] at hμ₁
            rcases Finset.mem_union.mp (MvPolynomial.support_add hμ₁) with hone | hneg
            · rw [mem_support_one_eq_zero hone]; exact ⟨fun _ _ => rfl, Nat.zero_le _⟩
            · have hsupp : (-MvPolynomial.X v : MvPolynomial (Fin n) R).support =
                  (MvPolynomial.X v : MvPolynomial (Fin n) R).support := by
                ext m; simp [MvPolynomial.mem_support_iff]
              rw [hsupp] at hneg
              rw [mem_support_X_eq_single hneg]
              exact ⟨fun u hu => Finsupp.single_eq_of_ne hu, by simp⟩
          · rw [mem_support_X_eq_single hμ₁]
            exact ⟨fun u hu => Finsupp.single_eq_of_ne hu, by simp⟩
        refine ⟨fun u hu => ?_, ?_⟩
        · simp [Finsupp.add_apply, h1.1 u hu, hu₂ u hu]
        · simp only [Finsupp.add_apply, List.length_cons]; omega
      · have hX_mul_coeff : ∀ (P : MvPolynomial (Fin n) R) (k : Nat),
            (MvPolynomial.X v * P).coeff (Finsupp.single v (k + 1)) =
              P.coeff (Finsupp.single v k) := by
          intro P k
          rw [MvPolynomial.coeff_X_mul']
          have hmem : v ∈ (Finsupp.single v (k + 1)).support := by simp
          simp only [hmem, ↓reduceIte]
          congr 1
          ext u
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs <;> omega
        have hnot_top : (clausePoly R ls).coeff (Finsupp.single v (ls.length + 1)) = 0 := by
          by_contra hnz
          have hmem := MvPolynomial.mem_support_iff.mpr hnz
          have hle := (hrest_supp _ hmem).2
          simp at hle
        by_cases hsign : l.sign = true
        · refine ⟨-s, by rcases hs with rfl | rfl <;> simp, ?_⟩
          simp only [hl_eq, hsign, ↓reduceIte, sub_mul, one_mul, List.length_cons]
          change (MvPolynomial.lcoeff R (Finsupp.single v (ls.length + 1)))
              (clausePoly R ls - MvPolynomial.X v * clausePoly R ls) = ((-s : Int) : R)
          rw [map_sub]
          change (clausePoly R ls).coeff (Finsupp.single v (ls.length + 1)) -
            (MvPolynomial.X v * clausePoly R ls).coeff (Finsupp.single v (ls.length + 1)) =
              ((-s : Int) : R)
          rw [hnot_top, hX_mul_coeff, hrest_coeff, zero_sub, Int.cast_neg]
        · refine ⟨s, hs, ?_⟩
          simp only [hl_eq, hsign, List.length_cons]
          change (MvPolynomial.X v * clausePoly R ls).coeff (Finsupp.single v (ls.length + 1)) =
            (s : R)
          rw [hX_mul_coeff, hrest_coeff]

private theorem verif_polySize_mul_unit_top {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (v : Fin n) (d : Nat) (s : Int) (hs : s = 1 ∨ s = -1)
    (A B : MvPolynomial (Fin n) R)
    (hA_supp : ∀ σ ∈ A.support, (∀ u : Fin n, u ≠ v → σ u = 0) ∧ σ v ≤ d)
    (hA_top : A.coeff (Finsupp.single v d) = (s : R))
    (hB_zero : ∀ μ ∈ B.support, μ v = 0) :
    polySize B ≤ polySize (A * B) := by
  dsimp only [polySize]
  refine Finset.card_le_card_of_injOn (fun μ => μ + Finsupp.single v d) ?_ ?_
  · intro μ hμ
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul]
    have huniq : ∀ ab ∈ Finset.antidiagonal (μ + Finsupp.single v d),
        ab ≠ (Finsupp.single v d, μ) → A.coeff ab.1 * B.coeff ab.2 = 0 := by
      intro ⟨a, b⟩ hab hne
      by_cases ha : A.coeff a = 0
      · simp [ha]
      by_cases hb : B.coeff b = 0
      · simp [hb]
      exfalso
      have ha_mem := MvPolynomial.mem_support_iff.mpr ha
      have hb_mem := MvPolynomial.mem_support_iff.mpr hb
      have hsum : a + b = μ + Finsupp.single v d := Finset.mem_antidiagonal.mp hab
      have hv_eq : a v + b v = μ v + (Finsupp.single v d) v := by
        simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) v
      have hbv0 : b v = 0 := hB_zero b hb_mem
      have hμv0 : μ v = 0 := hB_zero μ hμ
      have havd : a v = d := by
        simp [hbv0, hμv0, Finsupp.single_eq_same] at hv_eq
        exact hv_eq
      have ha_single : a = Finsupp.single v d := by
        ext u
        by_cases huv : u = v
        · subst huv; simp [havd, Finsupp.single_eq_same]
        · rw [(hA_supp a ha_mem).1 u huv, Finsupp.single_apply]
          simp [Ne.symm huv]
      apply hne
      have hb_eq : b = μ := by
        rw [ha_single] at hsum
        rw [add_comm (Finsupp.single v d) b] at hsum
        exact add_right_cancel hsum
      exact Prod.ext ha_single hb_eq
    have hmem_pair : (Finsupp.single v d, μ) ∈ Finset.antidiagonal (μ + Finsupp.single v d) :=
      Finset.mem_antidiagonal.mpr (add_comm _ _)
    rw [Finset.sum_eq_single (Finsupp.single v d, μ) huniq (fun h => absurd hmem_pair h)]
    rw [hA_top]
    have hBnz : B.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    rcases hs with rfl | rfl
    · simpa using hBnz
    · simp [hBnz]
  · intro μ₁ _ μ₂ _ h
    exact add_right_cancel h

private theorem polySize_clausePoly_filter_lt_le {R : Type} [CommRing R] [Nontrivial R]
    {n : Nat} (c : Clause n) :
    ∀ k ≤ n, polySize (clausePoly R (c.filter fun l => decide (l.var.val < k))) ≤
      polySize (clausePoly R c) := by
  have hstep : ∀ k < n,
      polySize (clausePoly R (c.filter fun l => decide (l.var.val < k))) ≤
        polySize (clausePoly R (c.filter fun l => decide (l.var.val < k + 1))) := by
    intro k hk
    let v : Fin n := ⟨k, hk⟩
    let c1 := c.filter fun l => decide (l.var.val < k + 1)
    have hpart := clausePoly_filter_partition (R := R) (fun l => decide (l.var == v)) c1
    have hf1 : c1.filter (fun l => decide (l.var == v)) = c.filter (fun l => decide (l.var == v)) := by
      rw [List.filter_filter]
      congr 1; funext l
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · intro h; exact h.1
      · intro hlv
        exact ⟨hlv, by rw [hlv]; change k < k + 1; exact Nat.lt_succ_self k⟩
    have hf2 : c1.filter (fun l => !decide (l.var == v)) =
        c.filter (fun l => decide (l.var.val < k)) := by
      rw [List.filter_filter]
      congr 1; funext l
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
        beq_iff_eq]
      constructor
      · rintro ⟨hne, hlt1⟩
        have hne_val : l.var.val ≠ k := fun h => hne (Fin.ext (by change l.var.val = k; exact h))
        omega
      · intro hlt
        exact ⟨fun h => by rw [h] at hlt; change k < k at hlt; exact Nat.lt_irrefl k hlt,
          Nat.lt_succ_of_lt hlt⟩
    rw [hf1, hf2] at hpart
    rw [hpart]
    obtain ⟨hA_supp, s, hs, hA_top⟩ := clausePoly_eq_var_coeff_top (R := R) v
      (c.filter fun l => decide (l.var == v))
      (fun l hl => by simpa [beq_iff_eq] using (List.mem_filter.mp hl).2)
    refine verif_polySize_mul_unit_top v _ s hs _ _ hA_supp hA_top ?_
    intro μ hμ
    exact clausePoly_mem_support_var_lt (c.filter fun l => decide (l.var.val < k)) k
      (fun l hl => by simpa using (List.mem_filter.mp hl).2) μ hμ v (le_refl _)
  have hdown : ∀ m ≤ n,
      polySize (clausePoly R (c.filter fun l => decide (l.var.val < n - m))) ≤
        polySize (clausePoly R (c.filter fun l => decide (l.var.val < n))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        have hk : n - (m + 1) < n := by omega
        have h1 := hstep (n - (m + 1)) hk
        have hsucc : n - (m + 1) + 1 = n - m := by omega
        rw [hsucc] at h1
        exact le_trans h1 (ih (by omega))
  intro k hk
  have hn_eq : c.filter (fun l => decide (l.var.val < n)) = c := by
    rw [List.filter_eq_self]
    intro l _; simp [l.var.isLt]
  have hm := hdown (n - k) (Nat.sub_le n k)
  rw [show n - (n - k) = k by omega, hn_eq] at hm
  exact hm

private theorem verif_polySize_monomial_le {R : Type} [CommRing R] {m : Nat}
    (μ : Fin m →₀ Nat) (r : R) :
    polySize (MvPolynomial.monomial μ r) ≤ 1 := by
  dsimp only [polySize]
  exact Finset.card_le_one.mpr fun a ha b hb => by
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha),
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]

private theorem verif_polySize_monomial_mul_le {R : Type} [CommRing R] {m : Nat}
    (μ : Fin m →₀ Nat) (r : R) (p : MvPolynomial (Fin m) R) :
    polySize (MvPolynomial.monomial μ r * p) ≤ polySize p := by
  refine le_trans (polySize_mul_le _ _) ?_
  calc polySize (MvPolynomial.monomial μ r) * polySize p
      ≤ 1 * polySize p := Nat.mul_le_mul_right _ (verif_polySize_monomial_le μ r)
    _ = polySize p := Nat.one_mul _

private theorem verif_polySize_clausePoly_sameVar {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (c : Clause n) (hc : ∀ l ∈ c, l.var = v) :
    polySize (clausePoly R c) ≤ c.length + 1 := by
  obtain ⟨hsupp, _, _, _⟩ := clausePoly_eq_var_coeff_top (R := R) v c hc
  dsimp only [polySize]
  rw [← Finset.card_range (c.length + 1)]
  refine Finset.card_le_card_of_injOn (fun μ => μ v) ?_ ?_
  · intro μ hμ
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp μ (Finset.mem_coe.mp hμ)).2))
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    ext u
    by_cases huv : u = v
    · subst huv; exact heq
    · rw [(hsupp μ₁ (Finset.mem_coe.mp hμ₁)).1 u huv,
        (hsupp μ₂ (Finset.mem_coe.mp hμ₂)).1 u huv]

private theorem verif_pcrClausePoly_monomial {R : Type} [CommRing R] {n : Nat} :
    ∀ c : Clause n, ∃ μ : Fin (2 * n) →₀ Nat,
      pcrClausePoly R c = MvPolynomial.monomial μ (1 : R) ∧
      (μ.sum fun _ k => k) = c.length
  | [] => ⟨0, by simp [pcrClausePoly], by simp⟩
  | l :: ls => by
      obtain ⟨μ, hμ, hsum⟩ := verif_pcrClausePoly_monomial (R := R) ls
      let w := pcrVar l.var (!l.sign)
      refine ⟨Finsupp.single w 1 + μ, ?_, ?_⟩
      · simp only [pcrClausePoly, List.map_cons, List.prod_cons]
        change MvPolynomial.X w * pcrClausePoly R ls = _
        rw [hμ, ← pow_one (MvPolynomial.X w : MvPolynomial (Fin (2 * n)) R),
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, hsum, List.length_cons]
        omega

private theorem verif_polySize_pcrClausePoly_le {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    polySize (pcrClausePoly R c) ≤ 1 := by
  obtain ⟨μ, hμ, _⟩ := verif_pcrClausePoly_monomial (R := R) c
  rw [hμ]; exact verif_polySize_monomial_le μ 1

private theorem verif_polyDeg_pcrClausePoly_le {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    polyDeg (pcrClausePoly R c) ≤ c.length := by
  obtain ⟨μ, hμ, hsum⟩ := verif_pcrClausePoly_monomial (R := R) c
  rw [hμ]
  dsimp only [polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro ν hν
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν), hsum]

private theorem verif_polySize_twinBoolAx_le {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    polySize (twinBoolAx R v) ≤ 3 := by
  dsimp only [twinBoolAx]
  rw [sub_eq_add_neg]
  refine le_trans (polySize_add_le _ _) ?_
  have h12 : polySize (MvPolynomial.X (pcrVar v true) + MvPolynomial.X (pcrVar v false)) ≤ 1 + 1 :=
    le_trans (polySize_add_le _ _)
      (Nat.add_le_add (polySize_X_le (R := R) (pcrVar v true))
        (polySize_X_le (R := R) (pcrVar v false)))
  have h1 : polySize (-1 : MvPolynomial (Fin (2 * n)) R) ≤ 1 := by
    rw [← map_one (MvPolynomial.C : R →+* MvPolynomial (Fin (2 * n)) R), ← map_neg]
    exact polySize_C_le (R := R) (n := 2 * n) (-1 : R)
  have h13 := Nat.add_le_add h12 h1
  omega

private theorem verif_pcrAxioms_twin {R : Type} [CommRing R] {n : Nat} (cnf : CNF n) (v : Fin n) :
    (pcrAxioms R cnf).getD (cnf.length + v.val) 0 = twinBoolAx R v := by
  dsimp only [pcrAxioms]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map,
    Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact v.isLt),
    List.getElem_finRange]
  rfl

private theorem verif_pcrAxioms_clause {R : Type} [CommRing R] {n : Nat} (cnf : CNF n) {j : Nat}
    (hj : j < cnf.length) :
    (pcrAxioms R cnf).getD j 0 = pcrClausePoly R cnf[j] := by
  dsimp only [pcrAxioms]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
    List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

private theorem verif_pcLinesAux_exists_tail {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (steps : List (PCStep R m)) :
    ∃ tail : List (MvPolynomial (Fin m) R),
      pcLinesAux axioms acc steps = acc ++ tail ∧
      tail.length = steps.length := by
  induction steps generalizing acc with
  | nil => exact ⟨[], by simp [pcLinesAux]⟩
  | cons s ss ih =>
      obtain ⟨t, ht, hlen⟩ := ih (acc ++ [pcEvalStep axioms acc s])
      refine ⟨pcEvalStep axioms acc s :: t, ?_, by simp [hlen]⟩
      rw [pcLinesAux, ht, List.append_assoc, List.singleton_append]

private theorem verif_polyDeg_mul_le {R : Type} [CommRing R] {m : Nat}
    (p q : MvPolynomial (Fin m) R) :
    polyDeg (p * q) ≤ polyDeg p + polyDeg q :=
  MvPolynomial.totalDegree_mul p q

private noncomputable def verif_pcrEmitVarStep {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (v : Fin n) (c_lt c_gt : Clause n) :
    Clause n → Clause n → Nat → Nat → List (PCStep R (2 * n)) × Nat
  | _, [], curIdx, _ => ([], curIdx)
  | done, l :: todo, curIdx, nextIdx =>
      if l.sign then
        let Q := pcToPcrHom R n (clausePoly R (c_lt ++ done)) * pcrClausePoly R (todo ++ c_gt)
        let axTwinIdx := nextIdx
        let zeroIdx := nextIdx + 1
        let termRes := algCore_pcEmitTermList Q axTwinIdx Q.support.toList zeroIdx (nextIdx + 2)
        let nextCurIdx := nextIdx + 2 + termRes.1.length
        let stHere : List (PCStep R (2 * n)) :=
          [.axiomStep (cnf.length + v.val), .lincomb 0 0 0 0] ++ termRes.1 ++
            [.lincomb 1 curIdx (-1) termRes.2]
        let recRes := verif_pcrEmitVarStep cnf v c_lt c_gt (done ++ [l]) todo nextCurIdx (nextCurIdx + 1)
        (stHere ++ recRes.1, recRes.2)
      else
        verif_pcrEmitVarStep cnf v c_lt c_gt (done ++ [l]) todo curIdx nextIdx

private theorem verif_pcrEmitVarStep_spec {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (c : Clause n) (v : Fin n) (c_lt c_gt : Clause n)
    (hlt_sz : polySize (clausePoly R c_lt) ≤ polySize (clausePoly R c))
    (hdeg_lt : polyDeg (clausePoly R c_lt) ≤ c_lt.length)
    (M : Nat)
    (hM_bd : 3 * polySize (clausePoly R c) * (c.length + 1) + 3 ≤ M) :
    ∀ (todo done : Clause n),
      (∀ l ∈ done, l.var = v) →
      (∀ l ∈ todo, l.var = v) →
      c_lt.length + done.length + todo.length + c_gt.length ≤ c.length →
      ∀ (acc : List (MvPolynomial (Fin (2 * n)) R)) (curIdx : Nat),
      curIdx < acc.length →
      (∀ q ∈ acc, polySize q ≤ M) →
      acc.getD curIdx 0 =
        pcToPcrHom R n (clausePoly R (c_lt ++ done)) * pcrClausePoly R (todo ++ c_gt) →
      let res := verif_pcrEmitVarStep cnf v c_lt c_gt done todo curIdx acc.length
      let out := pcLinesAux (pcrAxioms R cnf) acc res.1
      out.length ≤ acc.length +
        todo.length * (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) ∧
      (∀ q ∈ out, polySize q ≤ M) ∧
      res.2 < out.length ∧
      out.getD res.2 0 =
        pcToPcrHom R n (clausePoly R (c_lt ++ done ++ todo)) * pcrClausePoly R c_gt := by
  intro todo
  induction todo with
  | nil =>
      intro done _ _ _ acc curIdx hcur hacc hcur_eq
      simp only [verif_pcrEmitVarStep, pcLinesAux, List.length_nil, Nat.zero_mul, add_zero,
        List.append_nil]
      exact ⟨le_refl _, hacc, hcur, hcur_eq⟩
  | cons l todo ih =>
      intro done hdone_v htodo_v hlen_sum acc curIdx hcur hacc hcur_eq
      have hlv : l.var = v := htodo_v l List.mem_cons_self
      have htodo_v' : ∀ x ∈ todo, x.var = v := fun x hx => htodo_v x (List.mem_cons_of_mem l hx)
      have hdone_v' : ∀ x ∈ done ++ [l], x.var = v := fun x hx => by
        rcases List.mem_append.mp hx with hd | hl
        · exact hdone_v x hd
        · rw [List.mem_singleton.mp hl]; exact hlv
      have hlen' : c_lt.length + (done ++ [l]).length + todo.length + c_gt.length ≤ c.length := by
        have hdl : (done ++ [l]).length = done.length + 1 := by simp
        rw [List.length_cons] at hlen_sum
        omega
      by_cases hsign : l.sign = true
      · let Q := pcToPcrHom R n (clausePoly R (c_lt ++ done)) * pcrClausePoly R (todo ++ c_gt)
        have hQ_sz : polySize Q ≤ polySize (clausePoly R c) * (c.length + 1) := by
          obtain ⟨μ, hμ, _⟩ := verif_pcrClausePoly_monomial (R := R) (todo ++ c_gt)
          dsimp only [Q]
          rw [mul_comm (pcToPcrHom R n _), hμ]
          refine le_trans (verif_polySize_monomial_mul_le μ 1 _) ?_
          rw [polySize_pcToPcrHom, clausePoly_append]
          refine le_trans (polySize_mul_le _ _) ?_
          refine Nat.mul_le_mul hlt_sz ?_
          have hdl_le : done.length ≤ c.length := by
            rw [List.length_cons] at hlen_sum; omega
          exact le_trans (verif_polySize_clausePoly_sameVar v done hdone_v) (Nat.succ_le_succ hdl_le)
        have hQ_deg : polyDeg Q ≤ c.length := by
          dsimp only [Q]
          refine le_trans (verif_polyDeg_mul_le _ _) ?_
          have hd1 : polyDeg (pcToPcrHom R n (clausePoly R (c_lt ++ done))) ≤ c_lt.length + done.length := by
            dsimp only [pcToPcrHom]
            refine le_trans (MvPolynomial.totalDegree_rename_le _ _) ?_
            rw [clausePoly_append]
            refine le_trans (verif_polyDeg_mul_le _ _) ?_
            exact Nat.add_le_add hdeg_lt (polyDeg_clausePoly_le R done)
          have hd2 : polyDeg (pcrClausePoly R (todo ++ c_gt)) ≤ todo.length + c_gt.length := by
            refine le_trans (verif_polyDeg_pcrClausePoly_le _) ?_
            rw [List.length_append]
          rw [List.length_cons] at hlen_sum
          omega
        let axioms := pcrAxioms R cnf
        let acc1 := acc ++ [twinBoolAx R v, 0]
        have hacc1_len : acc1.length = acc.length + 2 := by simp [acc1]
        have hacc1_bd : ∀ q ∈ acc1, polySize q ≤ M := by
          intro q hq
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact hacc q hq0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with rfl | rfl
            · have ht := verif_polySize_twinBoolAx_le (R := R) v; omega
            · simp [polySize]
        let axTwinIdx := acc.length
        let zeroIdx := acc.length + 1
        have hax_lt : axTwinIdx < acc1.length := by dsimp only [axTwinIdx]; omega
        have hzero_lt : zeroIdx < acc1.length := by dsimp only [zeroIdx]; omega
        have hax_eq : acc1.getD axTwinIdx 0 = twinBoolAx R v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hzero_eq : acc1.getD zeroIdx 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            show zeroIdx - acc.length = 1 by dsimp only [zeroIdx]; omega]
          rfl
        let termRes := algCore_pcEmitTermList Q axTwinIdx Q.support.toList zeroIdx (acc.length + 2)
        have hterm := algCore_pcEmitTermList_spec axioms Q (twinBoolAx R v) axTwinIdx c.length
          hQ_deg Q.support.toList (fun μ hμ => Finset.mem_toList.mp hμ) acc1 zeroIdx 0
          hax_lt hzero_lt hax_eq hzero_eq
        rw [hacc1_len] at hterm
        let acc2 := pcLinesAux axioms acc1 termRes.1
        have hacc2_len : acc2.length = acc.length + 2 + termRes.1.length := by
          rw [pcLinesAux_length_eq, hacc1_len, add_assoc]
        have hacc2_bd : ∀ q ∈ acc2, polySize q ≤ M := by
          intro q hq
          rcases hterm.2.1 q hq with hq1 | ⟨t, hqt, ht_bd⟩
          · exact hacc1_bd q hq1
          · have h0_sz : polySize (0 : MvPolynomial (Fin (2 * n)) R) = 0 := by simp [polySize]
            rw [h0_sz, zero_add, Finset.length_toList] at ht_bd
            have htwin := verif_polySize_twinBoolAx_le (R := R) v
            have ht3 : polySize t ≤ polySize Q * 3 := le_trans ht_bd (Nat.mul_le_mul_left _ htwin)
            have hq_max : polySize q ≤ max 3 (polySize Q * 3) :=
              le_trans hqt (max_le_max htwin ht3)
            have hq_mul : polySize Q * 3 ≤ 3 * polySize (clausePoly R c) * (c.length + 1) := by
              calc polySize Q * 3 = 3 * polySize Q := Nat.mul_comm _ _
                _ ≤ 3 * (polySize (clausePoly R c) * (c.length + 1)) := Nat.mul_le_mul_left 3 hQ_sz
                _ = 3 * polySize (clausePoly R c) * (c.length + 1) := (Nat.mul_assoc ..).symm
            omega
        have hterm_val : acc2.getD termRes.2 0 = Q * twinBoolAx R v := by
          have htoList :
              (Q.support.toList.map fun μ =>
                MvPolynomial.monomial μ (Q.coeff μ) * twinBoolAx R v).sum =
              ∑ μ ∈ Q.support, MvPolynomial.monomial μ (Q.coeff μ) * twinBoolAx R v := by
            dsimp only [Finset.toList]
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
            rfl
          rw [hterm.2.2.2, zero_add, htoList, ← Finset.sum_mul, ← MvPolynomial.as_sum Q]
        have hcur_pres : acc2.getD curIdx 0 = Q * MvPolynomial.X (pcrVar v false) := by
          have hcur1 : acc1.getD curIdx 0 = acc.getD curIdx 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hcur, ← List.getD_eq_getElem?_getD]
          rw [pcLinesAux_getD_lt axioms acc1 termRes.1 curIdx (by omega), hcur1, hcur_eq]
          dsimp only [Q]
          rw [List.cons_append, pcrClausePoly, List.map_cons, List.prod_cons]
          simp only [pcrClausePoly, hlv, hsign, Bool.not_true]
          ring
        let nextCurIdx := acc.length + 2 + termRes.1.length
        let nextPoly := pcToPcrHom R n (clausePoly R (c_lt ++ (done ++ [l]))) *
          pcrClausePoly R (todo ++ c_gt)
        have hsub_eq : acc2.getD curIdx 0 + (-1 : R) • acc2.getD termRes.2 0 = nextPoly := by
          rw [hcur_pres, hterm_val, neg_one_smul]
          have hlit : pcToPcrHom R n (litPoly R l) = 1 - MvPolynomial.X (pcrVar v true) := by
            simp [litPoly, hlv, hsign, pcToPcrHom]
          have hc1 : clausePoly R (c_lt ++ (done ++ [l])) =
              clausePoly R (c_lt ++ done) * litPoly R l := by
            rw [clausePoly_append c_lt (done ++ [l]), clausePoly_append done [l],
              clausePoly_append c_lt done, show clausePoly R [l] = litPoly R l by simp [clausePoly]]
            ring
          dsimp only [nextPoly, Q, twinBoolAx]
          rw [hc1, map_mul, hlit]
          ring
        let acc3 := acc2 ++ [nextPoly]
        have hacc3_len : acc3.length = nextCurIdx + 1 := by
          dsimp only [acc3, nextCurIdx]; rw [List.length_append, List.length_singleton, hacc2_len]
        have hacc3_bd : ∀ q ∈ acc3, polySize q ≤ M := by
          intro q hq
          rcases List.mem_append.mp hq with h2 | h3
          · exact hacc2_bd q h2
          · rw [List.mem_singleton.mp h3]
            obtain ⟨μ, hμ, _⟩ := verif_pcrClausePoly_monomial (R := R) (todo ++ c_gt)
            dsimp only [nextPoly]
            rw [mul_comm (pcToPcrHom R n _), hμ]
            refine le_trans (verif_polySize_monomial_mul_le μ 1 _) ?_
            rw [polySize_pcToPcrHom, clausePoly_append]
            refine le_trans (polySize_mul_le _ _) ?_
            have hdn1 := verif_polySize_clausePoly_sameVar (R := R) v (done ++ [l]) hdone_v'
            have hdl : (done ++ [l]).length + 1 ≤ c.length + 1 := by
              have : (done ++ [l]).length = done.length + 1 := by simp
              rw [List.length_cons] at hlen_sum
              omega
            have hmul_bd : polySize (clausePoly R c_lt) * polySize (clausePoly R (done ++ [l])) ≤
                polySize (clausePoly R c) * (c.length + 1) :=
              Nat.mul_le_mul hlt_sz (le_trans hdn1 hdl)
            have hmul3 : polySize (clausePoly R c) * (c.length + 1) ≤
                3 * polySize (clausePoly R c) * (c.length + 1) := by
              rw [Nat.mul_assoc]
              exact Nat.le_mul_of_pos_left _ (by decide)
            omega
        have hacc3_get : acc3.getD nextCurIdx 0 = nextPoly := by
          dsimp only [acc3, nextCurIdx]
          rw [← hacc2_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hrec := ih (done ++ [l]) hdone_v' htodo_v' hlen' acc3 nextCurIdx (by omega) hacc3_bd hacc3_get
        dsimp only [verif_pcrEmitVarStep]
        simp only [hsign, ↓reduceIte]
        have heq_step : pcLinesAux axioms acc
            (([.axiomStep (cnf.length + v.val), .lincomb 0 0 0 0] ++ termRes.1 ++
              [.lincomb 1 curIdx (-1) termRes.2]) ++
              (verif_pcrEmitVarStep cnf v c_lt c_gt (done ++ [l]) todo nextCurIdx
                acc3.length).1) =
            pcLinesAux axioms acc3
              (verif_pcrEmitVarStep cnf v c_lt c_gt (done ++ [l]) todo nextCurIdx
                acc3.length).1 := by
          rw [pcLinesAux_append, pcLinesAux_append, pcLinesAux_append]
          have hs0 : pcLinesAux axioms acc [.axiomStep (cnf.length + v.val), .lincomb 0 0 0 0] = acc1 := by
            simp only [pcLinesAux, pcEvalStep, axioms]
            rw [verif_pcrAxioms_twin]
            simp [acc1]
          rw [hs0]
          change pcLinesAux axioms (pcLinesAux axioms acc2 [.lincomb 1 curIdx (-1) termRes.2]) _ = _
          have hs3 : pcLinesAux axioms acc2 [.lincomb 1 curIdx (-1) termRes.2] = acc3 := by
            simp only [pcLinesAux, pcEvalStep, one_smul]
            rw [hsub_eq]
          rw [hs3]
        have hlen_nx : nextCurIdx + 1 = acc3.length := hacc3_len.symm
        rw [hlen_nx, heq_step]
        have hterm_len : termRes.1.length ≤ polySize Q * (c.length + 2) := by
          have h1 := hterm.1
          rw [hacc2_len, Finset.length_toList] at h1
          dsimp only [polySize]
          omega
        have hstep_len : 2 + termRes.1.length + 1 ≤
            polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3 := by
          have := Nat.mul_le_mul_right (c.length + 2) hQ_sz
          omega
        refine ⟨?_, hrec.2.1, hrec.2.2.1, ?_⟩
        · have h1 := hrec.1
          rw [List.length_cons, Nat.succ_mul todo.length _]
          dsimp only [nextCurIdx, axioms] at h1 ⊢
          omega
        · rw [hrec.2.2.2]; simp [List.append_assoc]
      · have hsign_f : l.sign = false := Bool.eq_false_iff.mpr hsign
        have hcur_next : acc.getD curIdx 0 =
            pcToPcrHom R n (clausePoly R (c_lt ++ (done ++ [l]))) * pcrClausePoly R (todo ++ c_gt) := by
          have hc1 : clausePoly R (c_lt ++ (done ++ [l])) =
              clausePoly R (c_lt ++ done) * litPoly R l := by
            rw [clausePoly_append c_lt (done ++ [l]), clausePoly_append done [l],
              clausePoly_append c_lt done, show clausePoly R [l] = litPoly R l by simp [clausePoly]]
            ring
          have hx : pcToPcrHom R n (MvPolynomial.X l.var) = MvPolynomial.X (pcrVar v true) := by
            simp [pcToPcrHom, hlv]
          have hpcr_cons : pcrClausePoly R (l :: (todo ++ c_gt)) =
              MvPolynomial.X (pcrVar v true) * pcrClausePoly R (todo ++ c_gt) := by
            simp [pcrClausePoly, hlv, hsign_f]
          rw [hcur_eq, hc1, map_mul, show litPoly R l = MvPolynomial.X l.var by simp [litPoly, hsign_f],
            hx, List.cons_append, hpcr_cons]
          ring
        have hrec := ih (done ++ [l]) hdone_v' htodo_v' hlen' acc curIdx hcur hacc hcur_next
        dsimp only [verif_pcrEmitVarStep]
        simp only [hsign, ↓reduceIte, Bool.false_eq_true]
        refine ⟨le_trans hrec.1 (Nat.add_le_add_left (by
          rw [List.length_cons, Nat.succ_mul todo.length _]; omega) _), hrec.2.1, hrec.2.2.1, ?_⟩
        rw [hrec.2.2.2]; simp [List.append_assoc]

private theorem clausePoly_filter_lt_succ {R : Type} [CommRing R] {n : Nat}
    (c : Clause n) {k : Nat} (hk : k < n) :
    clausePoly R (c.filter fun l => decide (l.var.val < k + 1)) =
      clausePoly R (c.filter fun l => decide (l.var.val < k)) *
        clausePoly R (c.filter fun l => decide (l.var == (⟨k, hk⟩ : Fin n))) := by
  let v : Fin n := ⟨k, hk⟩
  let c1 := c.filter fun l => decide (l.var.val < k + 1)
  have hpart := clausePoly_filter_partition (R := R) (fun l => decide (l.var == v)) c1
  have hf1 : c1.filter (fun l => decide (l.var == v)) = c.filter (fun l => decide (l.var == v)) := by
    rw [List.filter_filter]
    congr 1; funext l
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => h.1, fun hlv => ⟨hlv, by rw [hlv]; change k < k + 1; exact Nat.lt_succ_self k⟩⟩
  have hf2 : c1.filter (fun l => !decide (l.var == v)) =
      c.filter (fun l => decide (l.var.val < k)) := by
    rw [List.filter_filter]
    congr 1; funext l
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      beq_iff_eq]
    constructor
    · rintro ⟨hne, hlt1⟩
      have hne_val : l.var.val ≠ k := fun h => hne (Fin.ext (by change l.var.val = k; exact h))
      omega
    · intro hlt
      exact ⟨fun h => by rw [h] at hlt; change k < k at hlt; exact Nat.lt_irrefl k hlt,
        Nat.lt_succ_of_lt hlt⟩
  rw [hf1, hf2] at hpart
  rw [hpart, mul_comm]

private theorem pcrClausePoly_filter_ge_split {R : Type} [CommRing R] {n : Nat}
    (c : Clause n) {k : Nat} (hk : k < n) :
    pcrClausePoly R (c.filter fun l => decide (k ≤ l.var.val)) =
      pcrClausePoly R ((c.filter fun l => decide (l.var == (⟨k, hk⟩ : Fin n))) ++
        (c.filter fun l => decide (k + 1 ≤ l.var.val))) ∧
    (c.filter fun l => decide (k ≤ l.var.val)).length =
      (c.filter fun l => decide (l.var == (⟨k, hk⟩ : Fin n))).length +
        (c.filter fun l => decide (k + 1 ≤ l.var.val)).length := by
  let v : Fin n := ⟨k, hk⟩
  let cge := c.filter fun l => decide (k ≤ l.var.val)
  have hf1 : cge.filter (fun l => decide (l.var == v)) = c.filter (fun l => decide (l.var == v)) := by
    rw [List.filter_filter]
    congr 1; funext l
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun h => h.1, fun hlv => ⟨hlv, by rw [hlv]⟩⟩
  have hf2 : cge.filter (fun l => !decide (l.var == v)) =
      c.filter (fun l => decide (k + 1 ≤ l.var.val)) := by
    rw [List.filter_filter]
    congr 1; funext l
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      beq_iff_eq]
    constructor
    · rintro ⟨hne, hge⟩
      have hne_val : l.var.val ≠ k := fun h => hne (Fin.ext (by change l.var.val = k; exact h))
      omega
    · intro hge1
      exact ⟨fun h => by rw [h] at hge1; change k + 1 ≤ k at hge1; omega, by omega⟩
  have hpart := pcrClausePoly_filter_partition (R := R) (fun l => decide (l.var == v)) cge
  rw [hf1, hf2] at hpart
  have hlen : ∀ (xs : Clause n) (p : Lit n → Bool), xs.length =
      (xs.filter p).length + (xs.filter fun l => !p l).length := by
    intro xs p
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.length_cons, List.filter_cons, List.filter_cons]
        cases p x <;> simp <;> omega
  have hlen_cge := hlen cge (fun l => decide (l.var == v))
  rw [hf1, hf2] at hlen_cge
  exact ⟨by rw [hpart, pcrClausePoly_append], hlen_cge⟩

private noncomputable def verif_pcrEmitClauseVars {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (c : Clause n) :
    Nat → Nat → Nat → List (PCStep R (2 * n)) × Nat
  | 0, curIdx, _ => ([], curIdx)
  | r + 1, curIdx, nextIdx =>
      let k := n - (r + 1)
      if hk : k < n then
        let v : Fin n := ⟨k, hk⟩
        let c_lt := c.filter fun l => decide (l.var.val < k)
        let c_v := c.filter fun l => decide (l.var == v)
        let c_gt := c.filter fun l => decide (k + 1 ≤ l.var.val)
        let s1 := verif_pcrEmitVarStep cnf v c_lt c_gt [] c_v curIdx nextIdx
        let s2 := verif_pcrEmitClauseVars cnf c r s1.2 (nextIdx + s1.1.length)
        (s1.1 ++ s2.1, s2.2)
      else
        verif_pcrEmitClauseVars cnf c r curIdx nextIdx

private theorem verif_pcrEmitClauseVars_spec {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (cnf : CNF n) (c : Clause n) (M : Nat)
    (hM_bd : 3 * polySize (clausePoly R c) * (c.length + 1) + 3 ≤ M) :
    ∀ (r : Nat), r ≤ n →
      ∀ (acc : List (MvPolynomial (Fin (2 * n)) R)) (curIdx : Nat),
      curIdx < acc.length →
      (∀ q ∈ acc, polySize q ≤ M) →
      acc.getD curIdx 0 =
        pcToPcrHom R n (clausePoly R (c.filter fun l => decide (l.var.val < n - r))) *
          pcrClausePoly R (c.filter fun l => decide (n - r ≤ l.var.val)) →
      let res := verif_pcrEmitClauseVars (R := R) cnf c r curIdx acc.length
      let out := pcLinesAux (pcrAxioms R cnf) acc res.1
      out.length ≤ acc.length +
        (c.filter fun l => decide (n - r ≤ l.var.val)).length *
          (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) ∧
      (∀ q ∈ out, polySize q ≤ M) ∧
      res.2 < out.length ∧
      out.getD res.2 0 = pcToPcrHom R n (clausePoly R c) := by
  intro r
  induction r with
  | zero =>
      intro _ acc curIdx hcur hacc hcur_eq
      simp only [verif_pcrEmitClauseVars, pcLinesAux]
      have hn_lt : c.filter (fun l => decide (l.var.val < n)) = c := by
        rw [List.filter_eq_self]; intro l _; simp [l.var.isLt]
      have hn_ge : c.filter (fun l => decide (n ≤ l.var.val)) = [] := by
        rw [List.filter_eq_nil_iff]; intro l _; simp only [decide_eq_true_eq]; have := l.var.isLt; omega
      have hge_len : (c.filter fun l => decide (n - 0 ≤ l.var.val)).length = 0 := by
        rw [Nat.sub_zero, hn_ge, List.length_nil]
      rw [Nat.sub_zero, hn_lt, hn_ge] at hcur_eq
      simp only [pcrClausePoly, List.map_nil, List.prod_nil, mul_one] at hcur_eq
      rw [hge_len, Nat.zero_mul, add_zero]
      exact ⟨le_refl _, hacc, hcur, hcur_eq⟩
  | succ r ih =>
      intro hrn acc curIdx hcur hacc hcur_eq
      let k := n - (r + 1)
      have hk : k < n := by dsimp only [k]; omega
      let v : Fin n := ⟨k, hk⟩
      let c_lt := c.filter fun l => decide (l.var.val < k)
      let c_v := c.filter fun l => decide (l.var == v)
      let c_gt := c.filter fun l => decide (k + 1 ≤ l.var.val)
      have hlt_sz := polySize_clausePoly_filter_lt_le (R := R) c k (by omega)
      have hdeg_lt : polyDeg (clausePoly R c_lt) ≤ c_lt.length := polyDeg_clausePoly_le R c_lt
      have hv_all : ∀ l ∈ c_v, l.var = v := fun l hl => by
        simpa [c_v, beq_iff_eq] using (List.mem_filter.mp hl).2
      have hpart_ge := pcrClausePoly_filter_ge_split (R := R) c hk
      have hlen_sum : c_lt.length + ([] : Clause n).length + c_v.length + c_gt.length ≤ c.length := by
        have hsum_k : c_lt.length + (c.filter fun l => decide (k ≤ l.var.val)).length = c.length := by
          have hsub : ∀ (xs : Clause n), xs.length =
              (xs.filter fun l => decide (l.var.val < k)).length +
                (xs.filter fun l => decide (k ≤ l.var.val)).length := by
            intro xs
            induction xs with
            | nil => simp
            | cons x xs ihx =>
                rw [List.length_cons, List.filter_cons, List.filter_cons]
                by_cases hlt : x.var.val < k
                · have hge : ¬ (k ≤ x.var.val) := by omega
                  simp [hlt, hge]; omega
                · have hge : k ≤ x.var.val := by omega
                  simp [hlt, hge]; omega
          exact (hsub c).symm
        have hge_len := hpart_ge.2
        change (c.filter fun l => decide (k ≤ l.var.val)).length = c_v.length + c_gt.length at hge_len
        rw [List.length_nil]
        omega
      have hcur_eq' : acc.getD curIdx 0 =
          pcToPcrHom R n (clausePoly R (c_lt ++ [])) * pcrClausePoly R (c_v ++ c_gt) := by
        change acc.getD curIdx 0 = pcToPcrHom R n (clausePoly R c_lt) *
          pcrClausePoly R (c.filter fun l => decide (k ≤ l.var.val)) at hcur_eq
        rw [List.append_nil, hcur_eq, hpart_ge.1]
      have hs1 := verif_pcrEmitVarStep_spec cnf c v c_lt c_gt hlt_sz hdeg_lt M hM_bd
        c_v [] (fun _ h => nomatch h) hv_all hlen_sum acc curIdx hcur hacc hcur_eq'
      let s1 := verif_pcrEmitVarStep (R := R) cnf v c_lt c_gt [] c_v curIdx acc.length
      let acc1 := pcLinesAux (pcrAxioms R cnf) acc s1.1
      have hacc1_len : acc1.length = acc.length + s1.1.length := pcLinesAux_length_eq _ _ _
      have hlt_succ_eq : c_lt ++ [] ++ c_v = c_lt ++ c_v := by simp
      have hs1_val : acc1.getD s1.2 0 =
          pcToPcrHom R n (clausePoly R (c.filter fun l => decide (l.var.val < n - r))) *
            pcrClausePoly R (c.filter fun l => decide (n - r ≤ l.var.val)) := by
        have hk_succ : n - r = k + 1 := by dsimp only [k]; omega
        rw [hk_succ, hs1.2.2.2, hlt_succ_eq, clausePoly_append, map_mul, ← map_mul]
        dsimp only [c_lt, c_v, v]
        rw [← clausePoly_filter_lt_succ (R := R) c hk]
      have hs2 := ih (by omega) acc1 s1.2 hs1.2.2.1 hs1.2.1 hs1_val
      have hk' : n - (r + 1) < n := hk
      dsimp only [verif_pcrEmitClauseVars]
      simp only [hk', ↓reduceDIte]
      rw [pcLinesAux_append]
      rw [← hacc1_len]
      have hk_succ : n - r = k + 1 := by dsimp only [k]; omega
      have hstep_comb :
          acc1.length + (c.filter fun l => decide (n - r ≤ l.var.val)).length *
            (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) ≤
          acc.length + (c.filter fun l => decide (n - (r + 1) ≤ l.var.val)).length *
            (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) := by
        have hlen1 : acc1.length ≤ acc.length +
            c_v.length * (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) := hs1.1
        have hge_len := hpart_ge.2
        change (c.filter fun l => decide (k ≤ l.var.val)).length = c_v.length + c_gt.length at hge_len
        rw [show n - (r + 1) = k from rfl, hk_succ, hge_len, Nat.add_mul]
        dsimp only [c_v, c_gt] at hlen1 ⊢
        omega
      refine ⟨le_trans hs2.1 hstep_comb, hs2.2.1, hs2.2.2.1, hs2.2.2.2⟩

private noncomputable def verif_pcrEmitClause {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (j : Nat) (c : Clause n) (nextIdx : Nat) :
    List (PCStep R (2 * n)) × Nat :=
  let s := verif_pcrEmitClauseVars cnf c n nextIdx (nextIdx + 1)
  (.axiomStep j :: s.1 ++ [.lincomb 1 s.2 0 0], nextIdx + 1 + s.1.length)

private theorem verif_pcrEmitClause_spec {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (cnf : CNF n) {j : Nat} (hj : j < cnf.length)
    (M : Nat) (hM_bd : 3 * polySize (clausePoly R cnf[j]) * (cnf[j].length + 1) + 3 ≤ M)
    (acc : List (MvPolynomial (Fin (2 * n)) R)) (hacc : ∀ q ∈ acc, polySize q ≤ M) :
    let c := cnf[j]
    let res := verif_pcrEmitClause cnf j c acc.length
    let out := pcLinesAux (pcrAxioms R cnf) acc res.1
    out.length ≤ acc.length +
      c.length * (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) + 2 ∧
    (∀ q ∈ out, polySize q ≤ M) ∧
    res.2 = out.length - 1 ∧
    res.2 < out.length ∧
    out.getD res.2 0 = pcToPcrHom R n (clausePoly R c) ∧
    out.getLast? = some (pcToPcrHom R n (clausePoly R c)) := by
  intro c res out
  let axioms := pcrAxioms R cnf
  let acc1 := acc ++ [pcrClausePoly R c]
  have hacc1_len : acc1.length = acc.length + 1 := by simp [acc1]
  have hacc1_bd : ∀ q ∈ acc1, polySize q ≤ M := by
    intro q hq
    rcases List.mem_append.mp hq with h0 | h1
    · exact hacc q h0
    · rw [List.mem_singleton.mp h1]
      have hpc := verif_polySize_pcrClausePoly_le (R := R) c
      omega
  have hcur1 : acc.length < acc1.length := by omega
  have hcur1_eq : acc1.getD acc.length 0 =
      pcToPcrHom R n (clausePoly R (c.filter fun l => decide (l.var.val < n - n))) *
        pcrClausePoly R (c.filter fun l => decide (n - n ≤ l.var.val)) := by
    rw [Nat.sub_self]
    have hf0 : c.filter (fun l => decide (l.var.val < 0)) = [] := by
      rw [List.filter_eq_nil_iff]; intro l _; simp
    have hf_all : c.filter (fun l => decide (0 ≤ l.var.val)) = c := by
      rw [List.filter_eq_self]; intro l _; simp
    rw [hf0, hf_all]
    simp only [clausePoly, List.map_nil, List.prod_nil, map_one, one_mul]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hs := verif_pcrEmitClauseVars_spec cnf c M hM_bd n (le_refl n) acc1 acc.length
    hcur1 hacc1_bd hcur1_eq
  let s := verif_pcrEmitClauseVars (R := R) cnf c n acc.length (acc.length + 1)
  have hs_rw : s = verif_pcrEmitClauseVars (R := R) cnf c n acc.length acc1.length := by
    dsimp only [s]; rw [hacc1_len]
  let acc2 := pcLinesAux axioms acc1 s.1
  have hacc2_len : acc2.length = acc.length + 1 + s.1.length := by
    rw [pcLinesAux_length_eq, hacc1_len, add_assoc]
  have hge_zero_len : (c.filter fun l => decide (n - n ≤ l.var.val)).length ≤ c.length := by
    rw [Nat.sub_self]; exact List.length_filter_le _ _
  have hout_eq : out = acc2 ++ [pcToPcrHom R n (clausePoly R c)] := by
    dsimp only [out, res, verif_pcrEmitClause, s]
    rw [show (.axiomStep j :: s.1 ++ [.lincomb 1 s.2 0 0]) =
        [.axiomStep j] ++ s.1 ++ [.lincomb 1 s.2 0 0] from rfl]
    rw [pcLinesAux_append, pcLinesAux_append]
    have ha : pcLinesAux axioms acc [.axiomStep j] = acc1 := by
      simp only [pcLinesAux, pcEvalStep, axioms]
      rw [verif_pcrAxioms_clause cnf hj]
    rw [ha]
    change pcLinesAux axioms acc2 [.lincomb 1 s.2 0 0] = _
    have hget : acc2.getD s.2 0 = pcToPcrHom R n (clausePoly R c) := by
      dsimp only [acc2]; rw [hs_rw]; exact hs.2.2.2
    simp only [pcLinesAux, pcEvalStep, one_smul, zero_smul, add_zero, hget]
  have hout_len : out.length = acc.length + 1 + s.1.length + 1 := by
    rw [hout_eq, List.length_append, List.length_singleton, hacc2_len]
  have hlast : out.getLast? = some (pcToPcrHom R n (clausePoly R c)) := by
    rw [hout_eq, List.getLast?_concat]
  have hres2_eq : res.2 = acc.length + 1 + s.1.length := rfl
  have hs_len_bd : acc2.length ≤ acc.length + 1 +
      c.length * (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) := by
    have h1 := hs.1
    rw [← hs_rw] at h1
    change acc2.length ≤ acc1.length + _ at h1
    have hmul := Nat.mul_le_mul_right
      (polySize (clausePoly R c) * (c.length + 1) * (c.length + 2) + 3) hge_zero_len
    omega
  refine ⟨by rw [hout_eq, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_, ?_, hlast⟩
  · intro q hq
    rw [hout_eq] at hq
    rcases List.mem_append.mp hq with h2 | hlast_m
    · dsimp only [acc2] at h2; rw [hs_rw] at h2; exact hs.2.1 q h2
    · rw [List.mem_singleton.mp hlast_m, polySize_pcToPcrHom]
      have h1 : polySize (clausePoly R c) ≤ 3 * polySize (clausePoly R c) * (c.length + 1) := by
        calc polySize (clausePoly R c) = 1 * polySize (clausePoly R c) * 1 := by ring
          _ ≤ 3 * polySize (clausePoly R c) * (c.length + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.succ_pos _)
      change polySize (clausePoly R cnf[j]) ≤ M
      dsimp only [c] at h1
      omega
  · rw [hres2_eq, hout_len]; omega
  · rw [hres2_eq, hout_len]; omega
  · rw [hout_eq, hres2_eq, ← hacc2_len, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private noncomputable def pcrSimStep {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (prev : List (MvPolynomial (Fin n) R)) (accLen : Nat) (idxMap : List Nat) :
    PCStep R n → List (PCStep R (2 * n)) × Nat
  | .axiomStep j =>
      if _hj : j < cnf.length then
        if _hz : clausePoly R cnf[j] = 0 then ([.lincomb 0 0 0 0], accLen)
        else verif_pcrEmitClause cnf j cnf[j] accLen
      else ([.lincomb 0 0 0 0], accLen)
  | .boolStep i => ([.boolStep (pcrVar i true)], accLen)
  | .lincomb a i₁ b i₂ =>
      let a' := if i₁ < prev.length then a else 0
      let i₁' := if i₁ < prev.length then idxMap.getD i₁ 0 else 0
      let b' := if i₂ < prev.length then b else 0
      let i₂' := if i₂ < prev.length then idxMap.getD i₂ 0 else 0
      ([.lincomb a' i₁' b' i₂'], accLen)
  | .mulVar i v =>
      if i < prev.length then ([.mulVar (idxMap.getD i 0) (pcrVar v true)], accLen)
      else ([.lincomb 0 0 0 0], accLen)

private noncomputable def pcrSimCompile {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) :
    List (MvPolynomial (Fin n) R) → Nat → List Nat → List (PCStep R n) → List (PCStep R (2 * n))
  | _, _, _, [] => []
  | prev, accLen, idxMap, s :: ss =>
      let p_s := pcEvalStep (cnf.map (clausePoly R)) prev s
      let stepPair := pcrSimStep cnf prev accLen idxMap s
      stepPair.1 ++ pcrSimCompile cnf (prev ++ [p_s]) (accLen + stepPair.1.length)
        (idxMap ++ [stepPair.2]) ss

private theorem pcrSimCompile_spec {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (cnf : CNF n) (Pmax K StepCap : Nat)
    (hK_ge : 3 * Pmax * (cnfSize cnf + 1) + 4 ≤ K)
    (hStep_ge : cnfSize cnf * (Pmax * (cnfSize cnf + 1) * (cnfSize cnf + 2) + 3) + 2 ≤ StepCap) :
    ∀ (steps : List (PCStep R n)) (prev : List (MvPolynomial (Fin n) R))
      (pcrAcc : List (MvPolynomial (Fin (2 * n)) R)) (idxMap : List Nat),
      idxMap.length = prev.length →
      (∀ k < prev.length, idxMap.getD k 0 < pcrAcc.length ∧
        pcrAcc.getD (idxMap.getD k 0) 0 = pcToPcrHom R n (prev.getD k 0)) →
      (∀ q ∈ pcrAcc, polySize q ≤ K) →
      pcrAcc.getLast? = prev.getLast?.map (pcToPcrHom R n) →
      (∀ p ∈ pcLinesAux (cnf.map (clausePoly R)) prev steps, polySize p ≤ Pmax) →
      ∃ (tailPcr : List (MvPolynomial (Fin (2 * n)) R))
        (tailPc : List (MvPolynomial (Fin n) R)),
        pcLinesAux (pcrAxioms R cnf) pcrAcc (pcrSimCompile cnf prev pcrAcc.length idxMap steps) =
          pcrAcc ++ tailPcr ∧
        pcLinesAux (cnf.map (clausePoly R)) prev steps = prev ++ tailPc ∧
        (tailPcr.map polySize).sum ≤ StepCap * K * (tailPc.map polySize).sum ∧
        (pcLinesAux (pcrAxioms R cnf) pcrAcc
          (pcrSimCompile cnf prev pcrAcc.length idxMap steps)).getLast? =
            (pcLinesAux (cnf.map (clausePoly R)) prev steps).getLast?.map (pcToPcrHom R n) := by
  intro steps
  induction steps with
  | nil =>
      intro prev pcrAcc idxMap _ _ _ hlast _
      exact ⟨[], [], by simp [pcrSimCompile, pcLinesAux], by simp [pcLinesAux], by simp, hlast⟩
  | cons s ss ih =>
      intro prev pcrAcc idxMap hlen hmap hbd hlast hPmax
      let axioms := cnf.map (clausePoly R)
      let p_s := pcEvalStep axioms prev s
      have hp_s_in : p_s ∈ pcLinesAux axioms prev (s :: ss) := by
        obtain ⟨t, ht, _⟩ := verif_pcLinesAux_exists_tail axioms (prev ++ [p_s]) ss
        rw [pcLinesAux, ht]
        simp
      have hp_s_bd : polySize p_s ≤ Pmax := hPmax p_s hp_s_in
      let stepPair := pcrSimStep cnf prev pcrAcc.length idxMap s
      let pcrAcc1 := pcLinesAux (pcrAxioms R cnf) pcrAcc stepPair.1
      have hpcrAcc1_len : pcrAcc1.length = pcrAcc.length + stepPair.1.length :=
        pcLinesAux_length_eq _ _ _
      have hstep : ∃ stepTail : List (MvPolynomial (Fin (2 * n)) R),
          pcrAcc1 = pcrAcc ++ stepTail ∧
          (stepTail.map polySize).sum ≤ StepCap * K * polySize p_s ∧
          (∀ q ∈ pcrAcc1, polySize q ≤ K) ∧
          stepPair.2 < pcrAcc1.length ∧
          pcrAcc1.getD stepPair.2 0 = pcToPcrHom R n p_s ∧
          pcrAcc1.getLast? = some (pcToPcrHom R n p_s) := by
        cases s with
        | axiomStep j =>
            by_cases hj : j < cnf.length
            · have hc_in : cnf[j] ∈ cnf := List.getElem_mem hj
              have hc_len : cnf[j].length ≤ cnfSize cnf := le_of_lt (length_lt_cnfSize hc_in)
              have hax_eq : axioms.getD j 0 = clausePoly R cnf[j] := by
                dsimp only [axioms]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
                rfl
              have hax_sz : polySize (clausePoly R cnf[j]) ≤ Pmax := by
                have hp_eq : p_s = axioms.getD j 0 := rfl
                rw [← hax_eq, ← hp_eq]
                exact hp_s_bd
              by_cases hz : clausePoly R cnf[j] = 0
              · have hps0 : p_s = 0 := by dsimp only [p_s, pcEvalStep]; rw [hax_eq, hz]
                have hpcr1_eq : pcrAcc1 = pcrAcc ++ [0] := by
                  dsimp only [pcrAcc1, stepPair, pcrSimStep]
                  simp only [hj, hz, ↓reduceDIte, pcLinesAux, pcEvalStep, zero_smul, add_zero]
                have hlen1 : stepPair.2 = pcrAcc.length := by
                  dsimp only [stepPair, pcrSimStep]; simp only [hj, hz, ↓reduceDIte]
                refine ⟨[0], hpcr1_eq, by simp [polySize], ?_, ?_, ?_, ?_⟩
                · intro q hq
                  rw [hpcr1_eq, List.mem_append, List.mem_singleton] at hq
                  rcases hq with h0 | rfl
                  · exact hbd q h0
                  · simp [polySize]
                · rw [hlen1, hpcr1_eq, List.length_append, List.length_singleton]; omega
                · rw [hlen1, hpcr1_eq, hps0, map_zero, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (le_refl _), Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                · rw [hpcr1_eq, hps0, map_zero, List.getLast?_concat]
              · have hM_bd : 3 * polySize (clausePoly R cnf[j]) * (cnf[j].length + 1) + 3 ≤ K := by
                  have h1 : 3 * polySize (clausePoly R cnf[j]) ≤ 3 * Pmax :=
                    Nat.mul_le_mul_left 3 hax_sz
                  have h2 : cnf[j].length + 1 ≤ cnfSize cnf + 1 := by omega
                  have h3 := Nat.mul_le_mul h1 h2
                  omega
                have hemit := verif_pcrEmitClause_spec cnf hj K hM_bd pcrAcc hbd
                have hpcr1_def : pcrAcc1 =
                    pcLinesAux (pcrAxioms R cnf) pcrAcc (verif_pcrEmitClause cnf j cnf[j] pcrAcc.length).1 := by
                  dsimp only [pcrAcc1, stepPair, pcrSimStep]; simp only [hj, hz, ↓reduceDIte]
                have hsp2 : stepPair.2 = (verif_pcrEmitClause (R := R) cnf j cnf[j] pcrAcc.length).2 := by
                  dsimp only [stepPair, pcrSimStep]; simp only [hj, hz, ↓reduceDIte]
                obtain ⟨stepTail, htail_eq, _⟩ :=
                  verif_pcLinesAux_exists_tail (pcrAxioms R cnf) pcrAcc
                    (verif_pcrEmitClause (R := R) cnf j cnf[j] pcrAcc.length).1
                have htail_len_bd : stepTail.length ≤ StepCap := by
                  have h1 := hemit.1
                  rw [htail_eq, List.length_append] at h1
                  have h12 := Nat.mul_le_mul hax_sz (show cnf[j].length + 1 ≤ cnfSize cnf + 1 by omega)
                  have h13 := Nat.mul_le_mul h12 (show cnf[j].length + 2 ≤ cnfSize cnf + 2 by omega)
                  have hmul1 : polySize (clausePoly R cnf[j]) * (cnf[j].length + 1) * (cnf[j].length + 2) + 3 ≤
                      Pmax * (cnfSize cnf + 1) * (cnfSize cnf + 2) + 3 := by omega
                  have hmul2 := Nat.mul_le_mul hc_len hmul1
                  omega
                have htail_sum : (stepTail.map polySize).sum ≤ stepTail.length * K := by
                  have hgen : ∀ (xs : List (MvPolynomial (Fin (2 * n)) R)),
                      (∀ q ∈ xs, polySize q ≤ K) → (xs.map polySize).sum ≤ xs.length * K := by
                    intro xs hxs
                    induction xs with
                    | nil => simp
                    | cons x xs ihx =>
                        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul xs.length K]
                        have hx := hxs x List.mem_cons_self
                        have htl := ihx (fun y hy => hxs y (List.mem_cons_of_mem x hy))
                        omega
                  refine hgen stepTail fun q hq => hemit.2.1 q (by rw [htail_eq]; exact List.mem_append_right _ hq)
                have hnz_sz : 1 ≤ polySize (clausePoly R cnf[j]) := by
                  dsimp only [polySize]
                  exact Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hz)
                have hsum_le : (stepTail.map polySize).sum ≤ StepCap * K * polySize (clausePoly R cnf[j]) := by
                  calc (stepTail.map polySize).sum ≤ stepTail.length * K := htail_sum
                    _ ≤ StepCap * K := Nat.mul_le_mul_right K htail_len_bd
                    _ = StepCap * K * 1 := (Nat.mul_one _).symm
                    _ ≤ StepCap * K * polySize (clausePoly R cnf[j]) := Nat.mul_le_mul_left _ hnz_sz
                have hp_eq_c : p_s = clausePoly R cnf[j] := by dsimp only [p_s, pcEvalStep]; exact hax_eq
                rw [hp_eq_c, hpcr1_def, hsp2]
                exact ⟨stepTail, htail_eq, hsum_le, hemit.2.1, hemit.2.2.2.1, hemit.2.2.2.2.1,
                  hemit.2.2.2.2.2⟩
            · have hax_eq : axioms.getD j 0 = 0 := by
                dsimp only [axioms]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_none (by omega)]
                rfl
              have hps0 : p_s = 0 := by dsimp only [p_s, pcEvalStep]; rw [hax_eq]
              have hpcr1_eq : pcrAcc1 = pcrAcc ++ [0] := by
                dsimp only [pcrAcc1, stepPair, pcrSimStep]
                simp only [hj, ↓reduceDIte, pcLinesAux, pcEvalStep, zero_smul, add_zero]
              have hlen1 : stepPair.2 = pcrAcc.length := by
                dsimp only [stepPair, pcrSimStep]; simp only [hj, ↓reduceDIte]
              refine ⟨[0], hpcr1_eq, by simp [polySize], ?_, ?_, ?_, ?_⟩
              · intro q hq
                rw [hpcr1_eq, List.mem_append, List.mem_singleton] at hq
                rcases hq with h0 | rfl
                · exact hbd q h0
                · simp [polySize]
              · rw [hlen1, hpcr1_eq, List.length_append, List.length_singleton]; omega
              · rw [hlen1, hpcr1_eq, hps0, map_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              · rw [hpcr1_eq, hps0, map_zero, List.getLast?_concat]
        | boolStep i =>
            let bP : MvPolynomial (Fin (2 * n)) R :=
              MvPolynomial.X (pcrVar i true) ^ 2 - MvPolynomial.X (pcrVar i true)
            have hb_hom : bP = pcToPcrHom R n p_s := by
              simp [bP, p_s, pcEvalStep, pcToPcrHom]
            have hb_sz : polySize bP ≤ 2 := by
              rw [hb_hom, polySize_pcToPcrHom]
              dsimp only [polySize, p_s, pcEvalStep]
              rw [sub_eq_add_neg]
              refine le_trans (Finset.card_le_card MvPolynomial.support_add) ?_
              have h1 := polySize_X_le (R := R) (n := n) i
              have h2 : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R).support.card ≤ 1 := by
                rw [MvPolynomial.X_pow_eq_monomial]; exact verif_polySize_monomial_le _ 1
              have h3 : (-MvPolynomial.X i : MvPolynomial (Fin n) R).support.card ≤ 1 := by
                have hs : (-MvPolynomial.X i : MvPolynomial (Fin n) R).support =
                    (MvPolynomial.X i : MvPolynomial (Fin n) R).support := by
                  ext m; simp [MvPolynomial.mem_support_iff]
                rw [hs]; exact h1
              have hu := Finset.card_union_le (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) R).support
                (-MvPolynomial.X i : MvPolynomial (Fin n) R).support
              omega
            have hpcr1_eq : pcrAcc1 = pcrAcc ++ [bP] := by
              dsimp only [pcrAcc1, stepPair, pcrSimStep]; simp [pcLinesAux, pcEvalStep, bP]
            have hlen1 : stepPair.2 = pcrAcc.length := rfl
            refine ⟨[bP], hpcr1_eq, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.map_singleton, List.sum_singleton, hb_hom, polySize_pcToPcrHom]
              calc polySize p_s = 1 * polySize p_s := (Nat.one_mul _).symm
                _ ≤ (StepCap * K) * polySize p_s :=
                    Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
            · intro q hq
              rw [hpcr1_eq, List.mem_append, List.mem_singleton] at hq
              rcases hq with h0 | rfl
              · exact hbd q h0
              · exact le_trans hb_sz (by omega)
            · rw [hlen1, hpcr1_eq, List.length_append, List.length_singleton]; omega
            · rw [hlen1, hpcr1_eq, ← hb_hom, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            · rw [hpcr1_eq, hb_hom, List.getLast?_concat]
        | lincomb a i₁ b i₂ =>
            have h1_eq : (if i₁ < prev.length then a else 0) •
                  pcrAcc.getD (if i₁ < prev.length then idxMap.getD i₁ 0 else 0) 0 =
                pcToPcrHom R n (a • prev.getD i₁ 0) := by
              by_cases hi1 : i₁ < prev.length
              · simp only [hi1, ↓reduceIte]
                rw [(hmap i₁ hi1).2, map_smul]
              · simp only [hi1, ↓reduceIte, zero_smul]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                simp
            have h2_eq : (if i₂ < prev.length then b else 0) •
                  pcrAcc.getD (if i₂ < prev.length then idxMap.getD i₂ 0 else 0) 0 =
                pcToPcrHom R n (b • prev.getD i₂ 0) := by
              by_cases hi2 : i₂ < prev.length
              · simp only [hi2, ↓reduceIte]
                rw [(hmap i₂ hi2).2, map_smul]
              · simp only [hi2, ↓reduceIte, zero_smul]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                simp
            have hval_eq : pcEvalStep (pcrAxioms R cnf) pcrAcc
                (.lincomb (if i₁ < prev.length then a else 0)
                  (if i₁ < prev.length then idxMap.getD i₁ 0 else 0)
                  (if i₂ < prev.length then b else 0)
                  (if i₂ < prev.length then idxMap.getD i₂ 0 else 0)) = pcToPcrHom R n p_s := by
              dsimp only [pcEvalStep, p_s]
              rw [h1_eq, h2_eq, ← map_add]
            have hpcr1_eq : pcrAcc1 = pcrAcc ++ [pcToPcrHom R n p_s] := by
              dsimp only [pcrAcc1, stepPair, pcrSimStep]
              simp only [pcLinesAux]
              rw [hval_eq]
            have hlen1 : stepPair.2 = pcrAcc.length := rfl
            refine ⟨[pcToPcrHom R n p_s], hpcr1_eq, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.map_singleton, List.sum_singleton, polySize_pcToPcrHom]
              calc polySize p_s = 1 * polySize p_s := (Nat.one_mul _).symm
                _ ≤ (StepCap * K) * polySize p_s :=
                    Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
            · intro q hq
              rw [hpcr1_eq, List.mem_append, List.mem_singleton] at hq
              rcases hq with h0 | rfl
              · exact hbd q h0
              · rw [polySize_pcToPcrHom]
                have hPK : Pmax ≤ K := by
                  have h1 : Pmax ≤ 3 * Pmax * (cnfSize cnf + 1) := by
                    calc Pmax = 1 * Pmax * 1 := by ring
                      _ ≤ 3 * Pmax * (cnfSize cnf + 1) :=
                          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.succ_pos _)
                  omega
                exact le_trans hp_s_bd hPK
            · rw [hlen1, hpcr1_eq, List.length_append, List.length_singleton]; omega
            · rw [hlen1, hpcr1_eq, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            · rw [hpcr1_eq, List.getLast?_concat]
        | mulVar i v =>
            by_cases hi : i < prev.length
            · have hval_eq : pcEvalStep (pcrAxioms R cnf) pcrAcc
                  (.mulVar (idxMap.getD i 0) (pcrVar v true)) = pcToPcrHom R n p_s := by
                dsimp only [pcEvalStep, p_s]
                rw [(hmap i hi).2, map_mul, show MvPolynomial.X (pcrVar v true) =
                  pcToPcrHom R n (MvPolynomial.X v) by simp [pcToPcrHom]]
              have hpcr1_eq : pcrAcc1 = pcrAcc ++ [pcToPcrHom R n p_s] := by
                dsimp only [pcrAcc1, stepPair, pcrSimStep]
                simp only [hi, ↓reduceIte, pcLinesAux]
                rw [hval_eq]
              have hlen1 : stepPair.2 = pcrAcc.length := by
                dsimp only [stepPair, pcrSimStep]; simp only [hi, ↓reduceIte]
              refine ⟨[pcToPcrHom R n p_s], hpcr1_eq, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [List.map_singleton, List.sum_singleton, polySize_pcToPcrHom]
                calc polySize p_s = 1 * polySize p_s := (Nat.one_mul _).symm
                  _ ≤ (StepCap * K) * polySize p_s :=
                      Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
              · intro q hq
                rw [hpcr1_eq, List.mem_append, List.mem_singleton] at hq
                rcases hq with h0 | rfl
                · exact hbd q h0
                · rw [polySize_pcToPcrHom]
                  have hPK : Pmax ≤ K := by
                    have h1 : Pmax ≤ 3 * Pmax * (cnfSize cnf + 1) := by
                      calc Pmax = 1 * Pmax * 1 := by ring
                        _ ≤ 3 * Pmax * (cnfSize cnf + 1) :=
                            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.succ_pos _)
                    omega
                  exact le_trans hp_s_bd hPK
              · rw [hlen1, hpcr1_eq, List.length_append, List.length_singleton]; omega
              · rw [hlen1, hpcr1_eq, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              · rw [hpcr1_eq, List.getLast?_concat]
            · have hps0 : p_s = 0 := by
                dsimp only [p_s, pcEvalStep]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, mul_zero]
              have hpcr1_eq : pcrAcc1 = pcrAcc ++ [0] := by
                dsimp only [pcrAcc1, stepPair, pcrSimStep]
                simp only [hi, ↓reduceIte, pcLinesAux, pcEvalStep, zero_smul, add_zero]
              have hlen1 : stepPair.2 = pcrAcc.length := by
                dsimp only [stepPair, pcrSimStep]; simp only [hi, ↓reduceIte]
              refine ⟨[0], hpcr1_eq, by simp [polySize], ?_, ?_, ?_, ?_⟩
              · intro q hq
                rw [hpcr1_eq, List.mem_append, List.mem_singleton] at hq
                rcases hq with h0 | rfl
                · exact hbd q h0
                · simp [polySize]
              · rw [hlen1, hpcr1_eq, List.length_append, List.length_singleton]; omega
              · rw [hlen1, hpcr1_eq, hps0, map_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
              · rw [hpcr1_eq, hps0, map_zero, List.getLast?_concat]
      rcases hstep with ⟨stepTail, hstepTail_eq, hstepTail_sum, hbd1, hstep2_lt, hstep2_eq, hlast1⟩
      have hmap1 : (idxMap ++ [stepPair.2]).length = (prev ++ [p_s]).length ∧
          ∀ k < (prev ++ [p_s]).length,
            (idxMap ++ [stepPair.2]).getD k 0 < pcrAcc1.length ∧
            pcrAcc1.getD ((idxMap ++ [stepPair.2]).getD k 0) 0 =
              pcToPcrHom R n ((prev ++ [p_s]).getD k 0) := by
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        rw [List.length_append, List.length_singleton] at hk
        by_cases hkp : k < prev.length
        · have hidx_k : (idxMap ++ [stepPair.2]).getD k 0 = idxMap.getD k 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
              ← List.getD_eq_getElem?_getD]
          have hprev_k : (prev ++ [p_s]).getD k 0 = prev.getD k 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hkp, ← List.getD_eq_getElem?_getD]
          rw [hidx_k, hprev_k]
          obtain ⟨hlt, heq⟩ := hmap k hkp
          have hlt1 : idxMap.getD k 0 < pcrAcc1.length := by rw [hstepTail_eq, List.length_append]; omega
          refine ⟨hlt1, ?_⟩
          rw [hstepTail_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            ← List.getD_eq_getElem?_getD, heq]
        · have hkeq : k = prev.length := by omega
          subst hkeq
          have hidx_k : (idxMap ++ [stepPair.2]).getD prev.length 0 = stepPair.2 := by
            rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hprev_k : (prev ++ [p_s]).getD prev.length 0 = p_s := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hidx_k, hprev_k]
          exact ⟨hstep2_lt, hstep2_eq⟩
      have hlast1' : pcrAcc1.getLast? = (prev ++ [p_s]).getLast?.map (pcToPcrHom R n) := by
        rw [hlast1, List.getLast?_concat]; rfl
      have hih := ih (prev ++ [p_s]) pcrAcc1 (idxMap ++ [stepPair.2]) hmap1.1 hmap1.2 hbd1 hlast1' hPmax
      rcases hih with ⟨tailPcr', tailPc', hpcr_ih, hpc_ih, hsum_ih, hlast_ih⟩
      have hpc_comp : pcrSimCompile cnf prev pcrAcc.length idxMap (s :: ss) =
          stepPair.1 ++ pcrSimCompile cnf (prev ++ [p_s]) pcrAcc1.length (idxMap ++ [stepPair.2]) ss := by
        dsimp only [pcrSimCompile]
        rw [hpcrAcc1_len]
      refine ⟨stepTail ++ tailPcr', p_s :: tailPc', ?_, ?_, ?_, ?_⟩
      · rw [hpc_comp, pcLinesAux_append]
        change pcLinesAux (pcrAxioms R cnf) pcrAcc1
          (pcrSimCompile cnf (prev ++ [p_s]) pcrAcc1.length (idxMap ++ [stepPair.2]) ss) = _
        rw [hpcr_ih, hstepTail_eq, List.append_assoc]
      · dsimp only [pcLinesAux]
        rw [hpc_ih, List.append_assoc, List.singleton_append]
      · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add hstepTail_sum hsum_ih
      · rw [hpc_comp, pcLinesAux_append]
        exact hlast_ih

/-- **`PCR` `p`-simulates `PC` (`pcr_p_simulates_pc`):**
Over any nontrivial commutative ring `R`, `pcrCNFSystem R` `p`-simulates `pcCNFSystem R`. -/
theorem pcr_p_simulates_pc (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (pcrCNFSystem R) (pcCNFSystem R) := by
  refine ⟨17, 7, fun {n cnf} π => ?_⟩
  change PCProof R (cnf.map (clausePoly R)) at π
  let Z := π.size + cnfSize cnf + n + 2
  let K := 3 * π.size * (cnfSize cnf + 1) + 4
  let StepCap := cnfSize cnf * (π.size * (cnfSize cnf + 1) * (cnfSize cnf + 2) + 3) + 2
  have hPmax : ∀ p ∈ pcLinesAux (cnf.map (clausePoly R)) [] π.steps, polySize p ≤ π.size := by
    intro p hp
    have hgen : ∀ (xs : List (MvPolynomial (Fin n) R)), p ∈ xs → polySize p ≤ (xs.map polySize).sum := by
      intro xs hxs
      induction xs with
      | nil => cases hxs
      | cons x xs ihx =>
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hxs with rfl | htl
          · exact Nat.le_add_right _ _
          · exact le_trans (ihx htl) (Nat.le_add_left _ _)
    have hs := hgen (pcLines (cnf.map (clausePoly R)) π.steps) hp
    dsimp only [PCProof.size] at *
    omega
  have hspec := pcrSimCompile_spec cnf π.size K StepCap (le_refl _) (le_refl _)
    π.steps [] [] [] rfl (fun _ h => nomatch h) (fun _ h => nomatch h) rfl hPmax
  rcases hspec with ⟨tailPcr, tailPc, hpcr_eq, hpc_eq, hsum_le, hlast_eq⟩
  let steps' := pcrSimCompile cnf [] 0 [] π.steps
  have hlast' : (pcLines (pcrAxioms R cnf) steps').getLast? = some 1 := by
    dsimp only [pcLines, steps']
    dsimp only [List.length_nil] at hlast_eq
    rw [hlast_eq]
    change (pcLines (cnf.map (clausePoly R)) π.steps).getLast?.map (pcToPcrHom R n) = some 1
    rw [π.last_one]
    simp
  refine ⟨⟨steps', hlast'⟩, ?_⟩
  change ((pcLines (pcrAxioms R cnf) steps').map polySize).sum + 1 ≤ 17 * Z ^ 7
  have htail_pcr : pcLines (pcrAxioms R cnf) steps' = tailPcr := by
    dsimp only [pcLines, steps']; dsimp only [List.length_nil] at hpcr_eq; rw [hpcr_eq]; rfl
  have htail_pc : pcLines (cnf.map (clausePoly R)) π.steps = tailPc := by
    dsimp only [pcLines]; rw [hpc_eq]; rfl
  rw [htail_pcr]
  have hpc_sum : (tailPc.map polySize).sum ≤ Z := by
    rw [← htail_pc]
    dsimp only [Z, PCProof.size]
    omega
  have hK_bd : K ≤ 4 * Z ^ 2 := by
    have hπ : π.size ≤ Z := by dsimp only [Z]; omega
    have hc : cnfSize cnf + 1 ≤ Z := by dsimp only [Z]; omega
    calc K = 3 * π.size * (cnfSize cnf + 1) + 4 := rfl
      _ ≤ 3 * Z * Z + 4 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hπ) hc
          omega
      _ = 3 * Z ^ 2 + 4 := by ring
      _ ≤ 4 * Z ^ 2 := by
          have h2 : 2 ≤ Z := by dsimp only [Z]; omega
          have hZ2 : 4 ≤ Z ^ 2 := by nlinarith [h2]
          omega
  have hStep_bd : StepCap ≤ 4 * Z ^ 4 := by
    have hπ : π.size ≤ Z := by dsimp only [Z]; omega
    have hc0 : cnfSize cnf ≤ Z := by dsimp only [Z]; omega
    have hc1 : cnfSize cnf + 1 ≤ Z := by dsimp only [Z]; omega
    have hc2 : cnfSize cnf + 2 ≤ Z := by dsimp only [Z]; omega
    have hmul1 : π.size * (cnfSize cnf + 1) * (cnfSize cnf + 2) + 3 ≤ Z ^ 3 + 3 := by
      have h12 := Nat.mul_le_mul (Nat.mul_le_mul hπ hc1) hc2
      have : Z * Z * Z = Z ^ 3 := by ring
      omega
    have hmul2 : cnfSize cnf * (π.size * (cnfSize cnf + 1) * (cnfSize cnf + 2) + 3) + 2 ≤
        Z * (Z ^ 3 + 3) + 2 := by
      have := Nat.mul_le_mul hc0 hmul1
      omega
    have hZ4 : 3 * Z + 2 ≤ 3 * Z ^ 4 := by
      have h2 : 2 ≤ Z := by dsimp only [Z]; omega
      have h2Z4 : 2 * Z ≤ Z ^ 4 := by
        have h23 : 2 ≤ Z ^ 3 := by nlinarith [h2]
        nlinarith [h23, h2]
      omega
    calc StepCap ≤ Z * (Z ^ 3 + 3) + 2 := hmul2
      _ = Z ^ 4 + (3 * Z + 2) := by ring
      _ ≤ 4 * Z ^ 4 := by omega
  have htot : (tailPcr.map polySize).sum + 1 ≤ (4 * Z ^ 4) * (4 * Z ^ 2) * Z + 1 := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hStep_bd hK_bd) hpc_sum
    exact Nat.succ_le_succ (le_trans hsum_le h1)
  have hring : (4 * Z ^ 4) * (4 * Z ^ 2) * Z = 16 * Z ^ 7 := by ring
  have h1Z7 : 1 ≤ Z ^ 7 := Nat.one_le_pow 7 Z (by dsimp only [Z]; omega)
  omega

/-- **`PCR` `p`-simulates `NS` (`pcr_p_simulates_algNS`):**
Over any nontrivial commutative ring `R`, `pcrCNFSystem R` `p`-simulates `algNSCNFSystem R`. -/
theorem pcr_p_simulates_algNS (R : Type) [CommRing R] [Nontrivial R] :
    PSimulates (pcrCNFSystem R) (algNSCNFSystem R) := by
  obtain ⟨c1, k1, h1⟩ := pcr_p_simulates_pc R
  obtain ⟨c2, k2, h2⟩ := pc_p_simulates_algNS R
  let k2' := max k2 1
  refine ⟨c1 * (c2 + 1) ^ k1, k1 * k2', fun {n cnf} π => ?_⟩
  obtain ⟨π_pc, hπ_pc⟩ := h2 π
  obtain ⟨π_pcr, hπ_pcr⟩ := h1 π_pc
  refine ⟨π_pcr, le_trans hπ_pcr ?_⟩
  let Z := (algNSCNFSystem R).size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hZk : Z ^ k2 ≤ Z ^ k2' := Nat.pow_le_pow_right hZ1 (le_max_left _ _)
  have hZ1' : Z ≤ Z ^ k2' := Nat.le_self_pow (by dsimp only [k2']; omega) Z
  have hsum : (pcCNFSystem R).size π_pc + cnfSize cnf + n + 2 ≤ (c2 + 1) * Z ^ k2' := by
    have hcn : cnfSize cnf + n + 2 ≤ Z := by dsimp only [Z]; omega
    have hπ1 : (pcCNFSystem R).size π_pc ≤ c2 * Z ^ k2' :=
      le_trans hπ_pc (Nat.mul_le_mul_left c2 hZk)
    calc (pcCNFSystem R).size π_pc + cnfSize cnf + n + 2
        ≤ c2 * Z ^ k2' + Z := by omega
      _ ≤ c2 * Z ^ k2' + Z ^ k2' := Nat.add_le_add_left hZ1' _
      _ = (c2 + 1) * Z ^ k2' := by ring
  calc c1 * ((pcCNFSystem R).size π_pc + cnfSize cnf + n + 2) ^ k1
      ≤ c1 * ((c2 + 1) * Z ^ k2') ^ k1 :=
        Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left hsum k1)
    _ = (c1 * (c2 + 1) ^ k1) * Z ^ (k1 * k2') := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc, Nat.mul_comm k2' k1]

/-- Compile a `SparsePoly R n` into an `MvPolynomial (Fin n) R`. -/
noncomputable def sparseToMvPoly {R : Type} [CommRing R] {n : Nat} (p : SparsePoly R n) :
    MvPolynomial (Fin n) R :=
  (p.map fun (c, m) => MvPolynomial.C c * (m.map MvPolynomial.X).prod).sum

/-- Universal `R`-algebra evaluation of `sparseToMvPoly p` agrees with `SparsePoly.evalHom`. -/
theorem eval₂Hom_sparseToMvPoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (p : SparsePoly R n) :
    MvPolynomial.eval₂Hom ι x (sparseToMvPoly p) = p.evalHom ι x := by
  induction p with
  | nil => simp [sparseToMvPoly, SparsePoly.evalHom]
  | cons tm ts ih =>
      rcases tm with ⟨c, m⟩
      simp only [sparseToMvPoly, SparsePoly.evalHom, List.map_cons, List.sum_cons] at ih ⊢
      rw [map_add, ih]
      congr 1
      rw [map_mul, MvPolynomial.eval₂Hom_C, map_list_prod, List.map_map]
      congr 2
      apply List.map_congr_left
      intro v _
      simp

/-- Evaluation of `clauseToCircuit R c` inside `MvPolynomial (Fin n) R` equals `clausePoly R c`. -/
theorem evalHom_clauseToCircuit_mv {R : Type} [CommRing R] {n : Nat} (c : Clause n) :
    (clauseToCircuit R c).evalHom MvPolynomial.C MvPolynomial.X = clausePoly R c := by
  rw [evalHom_clauseToCircuit]
  rfl

/-- `polySize (sparseToMvPoly p) ≤ p.symbolSize`. -/
theorem polySize_sparseToMvPoly_le {R : Type} [CommRing R] {n : Nat} (p : SparsePoly R n) :
    polySize (sparseToMvPoly p) ≤ p.symbolSize := by
  induction p with
  | nil => simp [sparseToMvPoly, SparsePoly.symbolSize, polySize]
  | cons tm ts ih =>
      rcases tm with ⟨c, m⟩
      simp only [sparseToMvPoly, SparsePoly.symbolSize, List.map_cons, List.sum_cons] at ih ⊢
      refine le_trans (polySize_add_le _ _) ?_
      have hm : ∃ μ : Fin n →₀ Nat, (m.map MvPolynomial.X).prod = MvPolynomial.monomial μ (1 : R) := by
        induction m with
        | nil => exact ⟨0, by simp⟩
        | cons v vs ihv =>
            obtain ⟨μ, hμ⟩ := ihv
            refine ⟨Finsupp.single v 1 + μ, ?_⟩
            rw [List.map_cons, List.prod_cons, hμ,
              ← pow_one (MvPolynomial.X v : MvPolynomial (Fin n) R),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      obtain ⟨μ, hμ⟩ := hm
      have hterm_sz : polySize (MvPolynomial.C c * (m.map MvPolynomial.X).prod) ≤ 1 := by
        rw [hμ, MvPolynomial.C_mul_monomial, mul_one]
        exact verif_polySize_monomial_le μ c
      omega

/-- `polyDeg (sparseToMvPoly p)` is bounded by the maximum monomial length in `p`. -/
theorem polyDeg_sparseToMvPoly_le {R : Type} [CommRing R] {n : Nat} (p : SparsePoly R n)
    {D : Nat} (hD : ∀ t ∈ p, t.2.length ≤ D) :
    polyDeg (sparseToMvPoly p) ≤ D := by
  induction p with
  | nil => simp [sparseToMvPoly, polyDeg]
  | cons tm ts ih =>
      rcases tm with ⟨c, m⟩
      simp only [sparseToMvPoly, List.map_cons, List.sum_cons]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (verif_polyDeg_mul_le _ _) ?_
        have hC : polyDeg (MvPolynomial.C c : MvPolynomial (Fin n) R) = 0 :=
          MvPolynomial.totalDegree_C c
        have hm : polyDeg (m.map MvPolynomial.X : List (MvPolynomial (Fin n) R)).prod ≤ m.length := by
          clear hD ih
          induction m with
          | nil => simp [polyDeg]
          | cons v vs ihv =>
              rw [List.map_cons, List.prod_cons, List.length_cons]
              refine le_trans (verif_polyDeg_mul_le _ _) ?_
              have hX := polyDeg_X_le (R := R) (n := n) v
              omega
        have hmD : m.length ≤ D := hD (c, m) List.mem_cons_self
        rw [hC, zero_add]
        exact le_trans hm hmD
      · exact ih fun t ht => hD t (List.mem_cons_of_mem _ ht)

/-- Compile a `PNP.IdealProofSystem.NSProof` into `AlgNSRefutation R (cnf.map (clausePoly R))`. -/
noncomputable def ns_to_algNS {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : NSProof R (cnfToPolySystem R cnf)) :
    AlgNSRefutation R (cnf.map (clausePoly R)) where
  axPolys := π.axPolys.map sparseToMvPoly
  axLen := by simp [π.axLen, cnfToPolySystem]
  boolPolys i := sparseToMvPoly (π.boolPolys i)
  sum_eq_one := by
    have hsum := π.sum_eq_one MvPolynomial.C MvPolynomial.X
    have heval_id : ∀ p : MvPolynomial (Fin n) R,
        MvPolynomial.eval₂Hom MvPolynomial.C MvPolynomial.X p = p := by
      intro p
      have hhom : MvPolynomial.eval₂Hom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) MvPolynomial.X =
          RingHom.id _ := by
        apply MvPolynomial.ringHom_ext <;> simp
      exact RingHom.congr_fun hhom p
    rw [← hsum]
    congr 1
    · rw [Fin.sum_univ_def]
      dsimp only [cnfToPolySystem]
      have hlen_eq : (cnf.map (clausePoly R)).length = (cnf.map (clauseToCircuit R)).length := by
        simp
      have hfin_eq :
          (let ax := π.axPolys.map sparseToMvPoly
           let cnfPolys := cnf.map (clausePoly R)
           (List.finRange cnfPolys.length).map fun j : Fin cnfPolys.length =>
             ax[j.val]'(by
               have hj : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
               simp [ax, π.axLen, cnfToPolySystem, hj]) *
               cnfPolys[j.val]) =
          (let circPolys := cnf.map (clauseToCircuit R)
           (List.finRange circPolys.length).map fun j =>
             (π.axPolys[j.val]'(by
               have hj : j.val < cnf.length := by simpa [circPolys] using j.isLt
               simp [π.axLen, cnfToPolySystem, hj])).evalHom MvPolynomial.C MvPolynomial.X *
               circPolys[j.val].evalHom MvPolynomial.C MvPolynomial.X) := by
        refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
        have hk_c : k < cnf.length := by simp only [List.length_map, List.length_finRange] at hk1; exact hk1
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        rw [← eval₂Hom_sparseToMvPoly MvPolynomial.C MvPolynomial.X, heval_id, evalHom_clauseToCircuit_mv]
      exact congrArg List.sum hfin_eq

/-- Size bound for `ns_to_algNS`: if every clause of `cnf` has width at most `W`, then
`(ns_to_algNS π).size ≤ 2 ^ W * π.size + 2 * π.size` (with `polySize (clausePoly R c) ≤ 2 ^ c.length`). -/
theorem ns_to_algNS_size_le {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : NSProof R (cnfToPolySystem R cnf)) (W : Nat) (hW : ∀ c ∈ cnf, c.length ≤ W) :
    (ns_to_algNS π).size ≤ (2 ^ W + 2) * π.size := by
  dsimp only [AlgNSRefutation.size, ns_to_algNS]
  have hcl_sz : ∀ c : Clause n, polySize (clausePoly R c) ≤ 2 ^ c.length := by
    intro c
    induction c with
    | nil =>
        have h1 : polySize (1 : MvPolynomial (Fin n) R) ≤ 1 := by
          simpa using polySize_C_le (R := R) (n := n) (1 : R)
        simpa [clausePoly] using h1
    | cons l ls ih =>
        rw [clausePoly, List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ']
        have hl : polySize (litPoly R l) ≤ 2 := by
          dsimp only [litPoly]
          split_ifs
          · rw [sub_eq_add_neg]
            refine le_trans (polySize_add_le _ _) ?_
            have h1 := polySize_C_le (R := R) (n := n) (1 : R)
            have h2 := polySize_X_le (R := R) (n := n) l.var
            have h3 : polySize (-MvPolynomial.X l.var : MvPolynomial (Fin n) R) ≤ 1 := by
              dsimp only [polySize] at h2 ⊢
              have hs : (-MvPolynomial.X l.var : MvPolynomial (Fin n) R).support =
                  (MvPolynomial.X l.var : MvPolynomial (Fin n) R).support := by
                ext m; simp [MvPolynomial.mem_support_iff]
              rw [hs]; exact h2
            simp only [map_one] at h1
            omega
          · exact le_trans (polySize_X_le l.var) (by decide)
        calc polySize (litPoly R l * clausePoly R ls)
            ≤ polySize (litPoly R l) * polySize (clausePoly R ls) := polySize_mul_le _ _
          _ ≤ 2 * 2 ^ ls.length := Nat.mul_le_mul hl ih
  let ax := π.axPolys.map sparseToMvPoly
  let cnfPolys := cnf.map (clausePoly R)
  have hax_sum : (∑ j : Fin cnfPolys.length,
      polySize (ax[j.val]'(by
        have hj : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
        simp [ax, π.axLen, cnfToPolySystem, hj])) *
        polySize cnfPolys[j.val]) ≤
      2 ^ W * (π.axPolys.map SparsePoly.symbolSize).sum := by
    rw [Fin.sum_univ_def]
    have hsum_map :
        (π.axPolys.map SparsePoly.symbolSize).sum =
        ((List.finRange cnfPolys.length).map fun j : Fin cnfPolys.length =>
          (π.axPolys[j.val]'(by
            have hj : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
            simp [π.axLen, cnfToPolySystem, hj])).symbolSize).sum := by
      have heq_list : π.axPolys.map SparsePoly.symbolSize =
          (List.finRange cnfPolys.length).map fun j : Fin cnfPolys.length =>
            (π.axPolys[j.val]'(by
              have hj : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
              simp [π.axLen, cnfToPolySystem, hj])).symbolSize := by
        refine List.ext_getElem (by simp [cnfPolys, π.axLen, cnfToPolySystem]) fun k hk1 hk2 => ?_
        simp
      rw [heq_list]
    rw [hsum_map]
    have hmul_sum :
        2 ^ W * ((List.finRange cnfPolys.length).map fun j : Fin cnfPolys.length =>
          (π.axPolys[j.val]'(by
            have hj : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
            simp [π.axLen, cnfToPolySystem, hj])).symbolSize).sum =
        ((List.finRange cnfPolys.length).map fun j : Fin cnfPolys.length =>
          (π.axPolys[j.val]'(by
            have hj : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
            simp [π.axLen, cnfToPolySystem, hj])).symbolSize * 2 ^ W).sum := by
      clear * -
      induction List.finRange cnfPolys.length with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hmul_sum]
    have hgen_le : ∀ {α : Type} (xs : List α) (f g : α → Nat),
        (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
      intro α xs f g hfg
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfg x List.mem_cons_self)
            (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))
    refine hgen_le _ _ _ fun j _ => ?_
    have hj_c : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
    have hc_mem : cnf[j.val]'hj_c ∈ cnf := List.getElem_mem _
    have hcw : polySize (cnfPolys[j.val]'j.isLt) ≤ 2 ^ W := by
      dsimp only [cnfPolys]; rw [List.getElem_map]
      exact le_trans (hcl_sz _) (Nat.pow_le_pow_right (by decide) (hW _ hc_mem))
    have hax_j : polySize (ax[j.val]'(by simp [ax, π.axLen, cnfToPolySystem, hj_c])) ≤
        (π.axPolys[j.val]'(by simp [π.axLen, cnfToPolySystem, hj_c])).symbolSize := by
      dsimp only [ax]; rw [List.getElem_map]
      exact polySize_sparseToMvPoly_le _
    exact Nat.mul_le_mul hax_j hcw
  have hbool_sum : (∑ i : Fin n, polySize (sparseToMvPoly (π.boolPolys i)) * 2) ≤
      2 * ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum := by
    rw [Fin.sum_univ_def]
    have hmul_sum :
        2 * ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum =
        ((List.finRange n).map fun i => (π.boolPolys i).symbolSize * 2).sum := by
      clear * -
      induction List.finRange n with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hmul_sum]
    have hgen_le : ∀ {α : Type} (xs : List α) (f g : α → Nat),
        (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum := by
      intro α xs f g hfg
      induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfg x List.mem_cons_self)
            (ih fun y hy => hfg y (List.mem_cons_of_mem x hy))
    exact hgen_le _ _ _ fun i _ => Nat.mul_le_mul_right 2 (polySize_sparseToMvPoly_le _)
  dsimp only [NSProof.size] at *
  have h1 : 1 ≤ π.size := by dsimp only [NSProof.size]; omega
  have hax_bd : (π.axPolys.map SparsePoly.symbolSize).sum ≤ π.size := by dsimp only [NSProof.size]; omega
  have hbool_bd : ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum + 1 ≤ π.size := by
    dsimp only [NSProof.size]; omega
  have hmul_ax : 2 ^ W * (π.axPolys.map SparsePoly.symbolSize).sum ≤ 2 ^ W * π.size :=
    Nat.mul_le_mul_left (2 ^ W) hax_bd
  calc (∑ j : Fin cnfPolys.length,
        polySize (ax[j.val]'(by
          have hj : j.val < cnf.length := by simpa [cnfPolys] using j.isLt
          simp [ax, π.axLen, cnfToPolySystem, hj])) *
          polySize cnfPolys[j.val]) +
        (∑ i : Fin n, polySize (sparseToMvPoly (π.boolPolys i)) * 2) + 1
      ≤ 2 ^ W * (π.axPolys.map SparsePoly.symbolSize).sum +
        2 * ((List.finRange n).map fun i => (π.boolPolys i).symbolSize).sum + 1 := by omega
    _ ≤ 2 ^ W * π.size + 2 * π.size := by omega
    _ = (2 ^ W + 2) * π.size := by ring

/-- Clamp exponent of variable `v` in monomial `μ` down to at most `1`. -/
noncomputable def clampVarMono {n : Nat} (v : Fin n) (μ : Fin n →₀ Nat) : Fin n →₀ Nat :=
  μ - Finsupp.single v (μ v - 1)

private theorem clampVarMono_apply {n : Nat} (v u : Fin n) (μ : Fin n →₀ Nat) :
    clampVarMono v μ u = if u = v then min (μ u) 1 else μ u := by
  dsimp only [clampVarMono]
  simp only [Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases huv : u = v
  · subst huv; simp; omega
  · have hvu : v ≠ u := fun h => huv h.symm
    simp [huv, hvu]

/-- Replace every occurrence of `v^k` (`k ≥ 2`) in polynomial `p` by `v^1`. -/
noncomputable def clampVarPoly {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ μ ∈ p.support, MvPolynomial.monomial (clampVarMono v μ) (p.coeff μ)

private theorem clampVarPoly_add {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p q : MvPolynomial (Fin n) R) :
    clampVarPoly v (p + q) = clampVarPoly v p + clampVarPoly v q := by
  let U := p.support ∪ q.support
  have h1 : clampVarPoly v (p + q) =
      ∑ μ ∈ U, MvPolynomial.monomial (clampVarMono v μ) ((p + q).coeff μ) := by
    dsimp only [clampVarPoly]
    refine Finset.sum_subset MvPolynomial.support_add fun μ _ hnot => ?_
    rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
  have h2 : clampVarPoly v p = ∑ μ ∈ U, MvPolynomial.monomial (clampVarMono v μ) (p.coeff μ) := by
    dsimp only [clampVarPoly]
    refine Finset.sum_subset Finset.subset_union_left fun μ _ hnot => ?_
    rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
  have h3 : clampVarPoly v q = ∑ μ ∈ U, MvPolynomial.monomial (clampVarMono v μ) (q.coeff μ) := by
    dsimp only [clampVarPoly]
    refine Finset.sum_subset Finset.subset_union_right fun μ _ hnot => ?_
    rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

private theorem clampVarPoly_sum {R ι : Type} [CommRing R] {n : Nat} (v : Fin n)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) R) :
    clampVarPoly v (∑ i ∈ s, f i) = ∑ i ∈ s, clampVarPoly v (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [clampVarPoly]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, clampVarPoly_add, ih]

private theorem clampVarPoly_monomial {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (μ : Fin n →₀ Nat) (r : R) :
    clampVarPoly v (MvPolynomial.monomial μ r) = MvPolynomial.monomial (clampVarMono v μ) r := by
  by_cases hr : r = 0
  · subst hr; simp [clampVarPoly]
  · simp [clampVarPoly, MvPolynomial.support_monomial, hr]

/-- Monomial quotient `∑_{t < μ v - 1} X^{μ - v^(μ v - t)}` witnessing
`X^μ - X^{clampVarMono v μ} = q * (X v ^ 2 - X v)`. -/
noncomputable def clampVarQuotMono {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (μ : Fin n →₀ Nat) : MvPolynomial (Fin n) R :=
  ∑ t ∈ Finset.range (μ v - 1), MvPolynomial.monomial (μ - Finsupp.single v (μ v - t)) 1

/-- Polynomial quotient witnessing `p - clampVarPoly v p = clampVarQuot v p * (X v ^ 2 - X v)`. -/
noncomputable def clampVarQuot {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ μ ∈ p.support, p.coeff μ • clampVarQuotMono v μ

private theorem clampVarQuotMono_mul_boolAx {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (μ : Fin n →₀ Nat) :
    clampVarQuotMono (R := R) v μ * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
      MvPolynomial.monomial μ (1 : R) - MvPolynomial.monomial (clampVarMono v μ) 1 := by
  by_cases h1 : μ v ≤ 1
  · have hclamp : clampVarMono v μ = μ := by
      ext u; rw [clampVarMono_apply]; split_ifs with huv <;> [subst huv; rfl]
      exact Nat.min_eq_left h1
    have hrange : μ v - 1 = 0 := Nat.sub_eq_zero_of_le h1
    simp [clampVarQuotMono, hrange, hclamp]
  · have h2 : 2 ≤ μ v := by omega
    obtain ⟨d, hd⟩ : ∃ d, μ v = d + 2 := ⟨μ v - 2, by omega⟩
    dsimp only [clampVarQuotMono]
    rw [hd, show d + 2 - 1 = d + 1 by omega, Finset.sum_mul]
    have hX2 : (MvPolynomial.X v ^ 2 : MvPolynomial (Fin n) R) =
        MvPolynomial.monomial (Finsupp.single v 2) 1 := MvPolynomial.X_pow_eq_monomial
    have hX1 : (MvPolynomial.X v : MvPolynomial (Fin n) R) =
        MvPolynomial.monomial (Finsupp.single v 1) 1 := by
      rw [← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial]
    let f : Nat → MvPolynomial (Fin n) R := fun t =>
      MvPolynomial.monomial (μ - Finsupp.single v (d + 1 - t)) 1
    have hcongr : ∑ t ∈ Finset.range (d + 1),
        MvPolynomial.monomial (μ - Finsupp.single v (d + 2 - t)) (1 : R) *
          (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
        ∑ t ∈ Finset.range (d + 1), (f (t + 1) - f t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_le : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [hX2, hX1, mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      have ha2 : (μ - Finsupp.single v (d + 2 - t)) + Finsupp.single v 2 =
          μ - Finsupp.single v (d + 1 - (t + 1)) := by
        ext u
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with huv
        · subst huv; omega
        · omega
      have ha1 : (μ - Finsupp.single v (d + 2 - t)) + Finsupp.single v 1 =
          μ - Finsupp.single v (d + 1 - t) := by
        ext u
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with huv
        · subst huv; omega
        · omega
      rw [ha2, ha1]
    rw [hcongr, Finset.sum_range_sub]
    dsimp only [f]
    have hf_top : μ - Finsupp.single v (d + 1 - (d + 1)) = μ := by simp
    have hf_bot : μ - Finsupp.single v (d + 1 - 0) = clampVarMono v μ := by
      dsimp only [clampVarMono]; rw [hd, show d + 2 - 1 = d + 1 - 0 by omega]
    rw [hf_top, hf_bot]

/-- Exact variable-clamping decomposition identity for any `v : Fin n` and polynomial `p`. -/
theorem clampVar_sub_eq {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : MvPolynomial (Fin n) R) :
    p - clampVarPoly v p = clampVarQuot v p * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
  dsimp only [clampVarQuot, clampVarPoly]
  rw [Finset.sum_mul]
  nth_rw 1 [MvPolynomial.as_sum p]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_mul_assoc, clampVarQuotMono_mul_boolAx, smul_sub, MvPolynomial.smul_monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- `clampVarPoly` never increases `polySize` or `polyDeg`. -/
theorem clampVarPoly_bounds {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : MvPolynomial (Fin n) R) :
    polySize (clampVarPoly v p) ≤ polySize p ∧ polyDeg (clampVarPoly v p) ≤ polyDeg p := by
  refine ⟨?_, ?_⟩
  · dsimp only [polySize, clampVarPoly]
    have hsub : (∑ μ ∈ p.support, MvPolynomial.monomial (clampVarMono v μ) (p.coeff μ)).support ⊆
        p.support.image (clampVarMono v) := by
      intro τ hτ
      have hm := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ)
      rcases hm with ⟨μ, hμ, hτ'⟩
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')]
      exact Finset.mem_image.mpr ⟨μ, hμ, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  · dsimp only [polyDeg, MvPolynomial.totalDegree, clampVarPoly]
    apply Finset.sup_le
    intro τ hτ
    have hm := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ)
    rcases hm with ⟨μ, hμ, hτ'⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτ')]
    have hle_sum : (clampVarMono v μ).sum (fun _ k => k) ≤ μ.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [clampVarMono_apply]
      split_ifs <;> omega
    exact le_trans hle_sum (Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ k => k) hμ)

/-- `clampVarQuot` has `polySize ≤ polySize p * polyDeg p` and `polyDeg ≤ polyDeg p`. -/
theorem clampVarQuot_bounds {R : Type} [CommRing R] {n : Nat} (v : Fin n)
    (p : MvPolynomial (Fin n) R) :
    polySize (clampVarQuot v p) ≤ polySize p * polyDeg p ∧
    polyDeg (clampVarQuot v p) ≤ polyDeg p := by
  dsimp only [clampVarQuot]
  refine ⟨?_, ?_⟩
  · refine le_trans (polySize_sum_le p.support _) ?_
    have hterm : ∀ μ ∈ p.support, polySize (p.coeff μ • clampVarQuotMono (R := R) v μ) ≤ polyDeg p := by
      intro μ hμ
      refine le_trans (polySize_smul_le _ _) ?_
      dsimp only [clampVarQuotMono]
      refine le_trans (polySize_sum_le _ _) ?_
      calc (∑ _t ∈ Finset.range (μ v - 1),
              polySize (MvPolynomial.monomial (μ - Finsupp.single v (μ v - _t)) (1 : R)))
          ≤ ∑ _t ∈ Finset.range (μ v - 1), 1 :=
            Finset.sum_le_sum fun t _ => verif_polySize_monomial_le _ 1
        _ = μ v - 1 := by simp
        _ ≤ μ.sum (fun _ k => k) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            have hle : μ v ≤ ∑ i : Fin n, μ i :=
              Finset.single_le_sum (f := fun i => μ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            omega
        _ ≤ polyDeg p := Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ k => k) hμ
    calc ∑ μ ∈ p.support, polySize (p.coeff μ • clampVarQuotMono (R := R) v μ)
        ≤ ∑ _μ ∈ p.support, polyDeg p := Finset.sum_le_sum hterm
      _ = polySize p * polyDeg p := by simp [polySize]
  · dsimp only [polyDeg, MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro τ hτ
    have hm := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ)
    rcases hm with ⟨μ, hμ, hτ'⟩
    have hτ'' := Finset.mem_of_subset MvPolynomial.support_smul hτ'
    have ht := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ'')
    rcases ht with ⟨t, _, hτt⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hτt)]
    have hle_sum : (μ - Finsupp.single v (μ v - t)).sum (fun _ k => k) ≤ μ.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      refine Finset.sum_le_sum fun u _ => ?_
      simp [Finsupp.tsub_apply]
    exact le_trans hle_sum (Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ k => k) hμ)

private noncomputable def clampPrefixMono {n : Nat} : Nat → (Fin n →₀ Nat) → (Fin n →₀ Nat)
  | 0, μ => μ
  | k + 1, μ => if hk : k < n then clampVarMono ⟨k, hk⟩ (clampPrefixMono k μ) else clampPrefixMono k μ

private theorem clampPrefixMono_apply {n : Nat} (μ : Fin n →₀ Nat) :
    ∀ k (i : Fin n), clampPrefixMono k μ i = if i.val < k then min (μ i) 1 else μ i := by
  intro k
  induction k with
  | zero => intro i; simp [clampPrefixMono]
  | succ k ih =>
      intro i
      dsimp only [clampPrefixMono]
      by_cases hk : k < n
      · simp only [hk, ↓reduceDIte, clampVarMono_apply, ih i]
        by_cases hiv : i = ⟨k, hk⟩
        · have hval : i.val = k := congrArg Fin.val hiv
          simp [hiv]
        · have hval : i.val ≠ k := fun h => hiv (Fin.ext h)
          by_cases hilt : i.val < k
          · have hilt1 : i.val < k + 1 := by omega
            simp [hiv, hilt, hilt1]
          · have hnlt1 : ¬ (i.val < k + 1) := by omega
            simp [hiv, hilt, hnlt1]
      · simp only [hk, ↓reduceDIte, ih i]
        have hilt : i.val < k := by have := i.isLt; omega
        have hilt1 : i.val < k + 1 := by omega
        simp [hilt, hilt1]

private theorem clampPrefixMono_full {n : Nat} (μ : Fin n →₀ Nat) :
    clampPrefixMono n μ = clampMono μ := by
  ext i
  simp only [clampPrefixMono_apply, i.isLt, ↓reduceIte, clampMono_apply]
  split_ifs with h <;> omega

private noncomputable def clampPrefixAux {R : Type} [CommRing R] {n : Nat} :
    Nat → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R × (Fin n → MvPolynomial (Fin n) R)
  | 0, p => (p, fun _ => 0)
  | k + 1, p =>
      let prev := clampPrefixAux k p
      if hk : k < n then
        let v : Fin n := ⟨k, hk⟩
        (clampVarPoly v prev.1, fun i => if i = v then prev.2 i + clampVarQuot v prev.1 else prev.2 i)
      else prev

private theorem clampPrefixAux_spec {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    ∀ k ≤ n,
      let res := clampPrefixAux k p
      res.1 = (∑ μ ∈ p.support, MvPolynomial.monomial (clampPrefixMono k μ) (p.coeff μ)) ∧
      polySize res.1 ≤ polySize p ∧
      polyDeg res.1 ≤ polyDeg p ∧
      (∀ i : Fin n, polySize (res.2 i) ≤ polySize p * polyDeg p) ∧
      (∀ i : Fin n, polyDeg (res.2 i) ≤ polyDeg p) ∧
      (∀ i : Fin n, k ≤ i.val → res.2 i = 0) ∧
      p - res.1 = ∑ i : Fin n, res.2 i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  intro k
  induction k with
  | zero =>
      intro _
      have hz0 : ∀ μ : Fin n →₀ Nat, clampPrefixMono 0 μ = μ := fun μ => by
        ext i; simp [clampPrefixMono]
      refine ⟨?_, le_refl _, le_refl _, fun _ => by simp [clampPrefixAux, polySize],
        fun _ => by simp [clampPrefixAux, polyDeg], fun _ _ => rfl, ?_⟩
      · simp only [clampPrefixAux, hz0]
        exact MvPolynomial.as_sum p
      · simp [clampPrefixAux]
  | succ k ih =>
      intro hkn
      have hk : k < n := by omega
      obtain ⟨ih_sum, ih_sz, ih_deg, ih_qsz, ih_qdeg, ih_qz, ih_eq⟩ := ih (by omega)
      let prev := clampPrefixAux k p
      let v : Fin n := ⟨k, hk⟩
      have hres_eq : clampPrefixAux (k + 1) p =
          (clampVarPoly v prev.1, fun i => if i = v then prev.2 i + clampVarQuot v prev.1 else prev.2 i) := by
        dsimp only [clampPrefixAux]; simp only [hk, ↓reduceDIte]; rfl
      rw [hres_eq]
      dsimp only
      have hv_z : prev.2 v = 0 := ih_qz v (by dsimp only [v]; omega)
      have hcv_bds := clampVarPoly_bounds v prev.1
      have hcq_bds := clampVarQuot_bounds v prev.1
      refine ⟨?_, le_trans hcv_bds.1 ih_sz, le_trans hcv_bds.2 ih_deg, ?_, ?_, ?_, ?_⟩
      · rw [ih_sum, clampVarPoly_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [clampVarPoly_monomial]
        congr 1
        dsimp only [clampPrefixMono]; simp only [hk, ↓reduceDIte]; rfl
      · intro i
        by_cases hiv : i = v
        · subst hiv; simp only [↓reduceIte, hv_z, zero_add]
          exact le_trans hcq_bds.1 (Nat.mul_le_mul ih_sz ih_deg)
        · simp only [hiv, ↓reduceIte]; exact ih_qsz i
      · intro i
        by_cases hiv : i = v
        · subst hiv; simp only [↓reduceIte, hv_z, zero_add]
          exact le_trans hcq_bds.2 ih_deg
        · simp only [hiv, ↓reduceIte]; exact ih_qdeg i
      · intro i hi
        have hne : i ≠ v := fun h => by rw [h] at hi; dsimp only [v] at hi; omega
        simp only [hne, ↓reduceIte]; exact ih_qz i (by omega)
      · have hsplit := clampVar_sub_eq v prev.1
        have hsum_step :
            (∑ i : Fin n, (if i = v then prev.2 i + clampVarQuot v prev.1 else prev.2 i) *
              (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
            (∑ i : Fin n, prev.2 i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) +
              clampVarQuot v prev.1 * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) := by
          have hcond : ∀ i : Fin n,
              (if i = v then prev.2 i + clampVarQuot v prev.1 else prev.2 i) *
                (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
              prev.2 i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) +
                (if i = v then clampVarQuot v prev.1 * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) else 0) := by
            intro i
            by_cases hiv : i = v <;> simp [hiv, add_mul]
          simp only [hcond, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_step, ← ih_eq, ← hsplit]
        ring

/-- Full multilinearization ideal-membership decomposition over any `[CommRing R]`:
`p - mlPoly p = ∑ i : Fin n, q i * (X i ^ 2 - X i)` with bounded multiplier size and degree. -/
theorem mlPoly_sub_decomp {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    ∃ q : Fin n → MvPolynomial (Fin n) R,
      p - mlPoly p = ∑ i : Fin n, q i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) ∧
      (∀ i : Fin n, polySize (q i) ≤ polySize p * polyDeg p ∧ polyDeg (q i) ≤ polyDeg p) := by
  have h := clampPrefixAux_spec p n (le_refl n)
  refine ⟨(clampPrefixAux n p).2, ?_, fun i => ⟨h.2.2.2.1 i, h.2.2.2.2.1 i⟩⟩
  have hml : (clampPrefixAux n p).1 = mlPoly p := by
    rw [h.1, mlPoly_eq_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [clampPrefixMono_full]
  rw [← hml]
  exact h.2.2.2.2.2.2

/-- Convert `p : MvPolynomial (Fin n) R` into a `SparsePoly R n`. -/
noncomputable def mvToSparsePoly {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    SparsePoly R n :=
  p.support.toList.map fun μ => (p.coeff μ, algCore_monoVars μ)

/-- Evaluation of `mvToSparsePoly p` in any `R`-algebra `(S, ι)` agrees with `MvPolynomial.eval₂Hom ι x p`. -/
theorem evalHom_mvToSparsePoly {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (p : MvPolynomial (Fin n) R) :
    (mvToSparsePoly p).evalHom ι x = MvPolynomial.eval₂Hom ι x p := by
  dsimp only [mvToSparsePoly, SparsePoly.evalHom]
  rw [List.map_map]
  dsimp only [Function.comp_def]
  have htoList : (p.support.toList.map fun μ =>
      ι (p.coeff μ) * ((algCore_monoVars μ).map x).prod).sum =
      ∑ μ ∈ p.support, ι (p.coeff μ) * ((algCore_monoVars μ).map x).prod := by
    dsimp only [Finset.toList]; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
  rw [htoList]
  conv_rhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hprod : ((algCore_monoVars μ).map x).prod =
      MvPolynomial.eval₂Hom ι x (MvPolynomial.monomial μ (1 : R)) := by
    have hm := congrArg (MvPolynomial.eval₂Hom ι x) (algCore_mono_eq_vars_prod (R := R) μ)
    rw [map_list_prod, List.map_map] at hm
    convert hm.symm using 1
    congr 1; apply List.map_congr_left; intro v _; simp
  rw [hprod, ← MvPolynomial.eval₂Hom_C ι x (p.coeff μ), ← map_mul, MvPolynomial.C_mul_monomial, mul_one]

/-- Symbol size bound for `mvToSparsePoly p`: `symbolSize ≤ polySize p * (polyDeg p + 1)`. -/
theorem symbolSize_mvToSparsePoly_le {R : Type} [CommRing R] {n : Nat} (p : MvPolynomial (Fin n) R) :
    (mvToSparsePoly p).symbolSize ≤ polySize p * (polyDeg p + 1) := by
  dsimp only [mvToSparsePoly, SparsePoly.symbolSize]
  rw [List.map_map]
  dsimp only [Function.comp_def]
  have htoList : (p.support.toList.map fun μ => (algCore_monoVars μ).length + 1).sum =
      ∑ μ ∈ p.support, ((algCore_monoVars μ).length + 1) := by
    dsimp only [Finset.toList]; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
  rw [htoList]
  calc ∑ μ ∈ p.support, ((algCore_monoVars μ).length + 1)
      ≤ ∑ _μ ∈ p.support, (polyDeg p + 1) := by
        refine Finset.sum_le_sum fun μ hμ => ?_
        rw [algCore_monoVars_length]
        exact Nat.succ_le_succ (Finset.le_sup (f := fun ν : Fin n →₀ Nat => ν.sum fun _ k => k) hμ)
    _ = polySize p * (polyDeg p + 1) := by simp [polySize]

private theorem eval₂Hom_clausePoly_eq_clauseToCircuit {R S : Type} [CommRing R] [CommRing S]
    {n : Nat} (ι : R →+* S) (x : Fin n → S) (c : Clause n) :
    MvPolynomial.eval₂Hom ι x (clausePoly R c) = (clauseToCircuit R c).evalHom ι x := by
  rw [evalHom_clauseToCircuit]
  dsimp only [clausePoly]
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_def, litPoly]
  split_ifs
  · rw [map_sub, map_one]
    exact congrArg (1 - ·) (MvPolynomial.eval₂_X ι x l.var)
  · exact MvPolynomial.eval₂_X ι x l.var

section
open Classical

private noncomputable def algNSIdealAx {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) : List (MvPolynomial (Fin n) R) :=
  let axioms := cnf.map (clausePoly R)
  (List.finRange axioms.length).map fun j : Fin axioms.length =>
    if (axioms[j.val]'j.isLt) = 0 then 0 else mlPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))

private noncomputable def algNSIdealT {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) : MvPolynomial (Fin n) R :=
  let axioms := cnf.map (clausePoly R)
  ∑ j : Fin axioms.length,
    (if (axioms[j.val]'j.isLt) = 0 then 0 else mlPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))) *
      (axioms[j.val]'j.isLt)

private noncomputable def algNSIdealQ {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) : Fin n → MvPolynomial (Fin n) R :=
  Classical.choose (mlPoly_sub_decomp (algNSIdealT π))

private theorem algNSIdeal_sum_eq_one {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R)))
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S) :
    (let outAx := (algNSIdealAx π).map mvToSparsePoly
     let sys := cnfToPolySystem R cnf
     (List.finRange sys.length).map fun j : Fin sys.length =>
       (outAx[j.val]'(by
         have hj : j.val < cnf.length := by simpa [sys, cnfToPolySystem] using j.isLt
         simp [outAx, algNSIdealAx, hj])).evalHom ι x * sys[j.val].evalHom ι x).sum +
      ((List.finRange n).map fun i =>
        (mvToSparsePoly (-algNSIdealQ π i)).evalHom ι x * (x i ^ 2 - x i)).sum = 1 := by
  let axioms := cnf.map (clausePoly R)
  have hml_T : mlPoly (algNSIdealT π) = 1 := by
    have h1 := congrArg mlPoly π.sum_eq_one
    rw [mlPoly_one] at h1
    rw [mlPoly_add, mlPoly_sum, mlPoly_sum] at h1
    have h2 : (∑ i : Fin n, mlPoly (π.boolPolys i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i))) = 0 :=
      Finset.sum_eq_zero fun i _ => mlPoly_mul_boolAx (π.boolPolys i) i
    rw [h2, add_zero] at h1
    rw [← h1]
    dsimp only [algNSIdealT]
    rw [mlPoly_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h0
    · rw [h0, mul_zero]; simp
    · exact (mlPoly_mul_left _ _).symm
  have hml_sub : algNSIdealT π - 1 =
      ∑ i : Fin n, algNSIdealQ π i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
    rw [← hml_T]
    exact (Classical.choose_spec (mlPoly_sub_decomp (algNSIdealT π))).1
  have hmv_one : algNSIdealT π +
      ∑ i : Fin n, (-algNSIdealQ π i) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) = 1 := by
    have hneg : ∑ i : Fin n, (-algNSIdealQ π i) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
        -(∑ i : Fin n, algNSIdealQ π i * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hneg, ← hml_sub]; ring
  have hev := congrArg (MvPolynomial.eval₂Hom ι x) hmv_one
  rw [map_one, map_add, map_sum] at hev
  rw [← hev]
  congr 1
  · dsimp only [algNSIdealT]
    rw [map_sum, Fin.sum_univ_def]
    congr 1
    refine List.ext_getElem (by simp [cnfToPolySystem]) fun k hk1 hk2 => ?_
    have hk_c : k < cnf.length := by simp [cnfToPolySystem] at hk1; exact hk1
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, map_mul]
    congr 1
    · rw [evalHom_mvToSparsePoly]
      dsimp only [algNSIdealAx]
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
    · simpa [cnfToPolySystem] using (eval₂Hom_clausePoly_eq_clauseToCircuit ι x (cnf[k]'hk_c)).symm
  · rw [Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [evalHom_mvToSparsePoly, map_mul, map_sub, map_pow]
    rw [show MvPolynomial.eval₂Hom ι x (MvPolynomial.X i) = x i from MvPolynomial.eval₂_X ι x i]

/-- Compile any `AlgNSRefutation R (cnf.map (clausePoly R))` into an `IdealProofSystem.NSProof`
with polynomial size (`O((n + cnfSize cnf + 2)^3 * π.size)`). -/
noncomputable def algNS_to_idealNS {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) :
    NSProof R (cnfToPolySystem R cnf) where
  axPolys := (algNSIdealAx π).map mvToSparsePoly
  axLen := by simp [algNSIdealAx, cnfToPolySystem]
  boolPolys i := mvToSparsePoly (-algNSIdealQ π i)
  sum_eq_one := by
    intro S _ ι x
    simpa [Fin.sum_univ_def] using algNSIdeal_sum_eq_one π ι x

/-- Polynomial size bound for `algNS_to_idealNS`: `(algNS_to_idealNS π).size ≤ 4 * (n + cnfSize cnf + 2)^3 * π.size`. -/
theorem algNS_to_idealNS_size_le {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R (cnf.map (clausePoly R))) :
    (algNS_to_idealNS π).size ≤ 4 * (n + cnfSize cnf + 2) ^ 3 * π.size := by
  dsimp only [NSProof.size, algNS_to_idealNS]
  let axioms := cnf.map (clausePoly R)
  change ((algNSIdealAx π).map mvToSparsePoly |>.map SparsePoly.symbolSize).sum +
      ((List.finRange n).map fun i => (mvToSparsePoly (-algNSIdealQ π i)).symbolSize).sum +
      (cnfToPolySystem R cnf).length + n + 1 ≤
    4 * (n + cnfSize cnf + 2) ^ 3 * π.size
  let mlAx := algNSIdealAx π
  let T := algNSIdealT π
  let q := algNSIdealQ π
  have hj_sz : ∀ j : Fin axioms.length,
      polySize (if (axioms[j.val]'j.isLt) = 0 then 0 else
        mlPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))) ≤
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize (axioms[j.val]'j.isLt) := by
    intro j
    by_cases h0 : (axioms[j.val]'j.isLt) = 0
    · simp [h0, polySize]
    · simp only [h0, ↓reduceIte]
      have hpos : 1 ≤ polySize (axioms[j.val]'j.isLt) :=
        Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr h0)
      calc polySize (mlPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)))
          ≤ polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) := polySize_mlPoly_le _
        _ = polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * 1 := (Nat.mul_one _).symm
        _ ≤ polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize (axioms[j.val]'j.isLt) :=
            Nat.mul_le_mul_left _ hpos
  have hT_sz : polySize T ≤ π.size := by
    dsimp only [T, algNSIdealT]
    refine le_trans (polySize_sum_le Finset.univ _) ?_
    have hsum_le : (∑ j : Fin axioms.length,
        polySize ((if (axioms[j.val]'j.isLt) = 0 then 0 else
          mlPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))) * (axioms[j.val]'j.isLt))) ≤
        ∑ j : Fin axioms.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize (axioms[j.val]'j.isLt) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h0 : (axioms[j.val]'j.isLt) = 0
      · simp [h0, polySize]
      · simp only [h0, ↓reduceIte]
        exact le_trans (polySize_mul_le _ _) (Nat.mul_le_mul_right _ (polySize_mlPoly_le _))
    dsimp only [AlgNSRefutation.size, axioms] at *
    exact le_trans hsum_le (by omega)
  have hT_deg : polyDeg T ≤ n + cnfSize cnf := by
    dsimp only [T, algNSIdealT, polyDeg, MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro τ hτ
    have hm := Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hτ)
    rcases hm with ⟨j, _, hτj⟩
    have hj_c : j.val < cnf.length := by have := j.isLt; simp at this; exact this
    simp only [List.getElem_map] at hτj
    by_cases h0 : clausePoly R (cnf[j.val]'hj_c) = 0
    · simp [h0] at hτj
    · simp only [h0, ↓reduceIte] at hτj
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hτj) with ⟨μ, hμ, ν, hν, rfl⟩
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      have hd1 : μ.sum (fun _ k => k) ≤ n :=
        le_trans (Finset.le_sup (f := fun σ : Fin n →₀ Nat => σ.sum fun _ k => k) hμ)
          (mlPoly_support_deg_le _)
      have hd2 : ν.sum (fun _ k => k) ≤ cnfSize cnf := by
        have h1 := le_trans (Finset.le_sup (f := fun σ : Fin n →₀ Nat => σ.sum fun _ k => k) hν)
          (polyDeg_clausePoly_le R cnf[j.val])
        have h2 := length_lt_cnfSize (List.getElem_mem hj_c)
        omega
      omega
  have hq_spec : ∀ i : Fin n, polySize (q i) ≤ polySize T * polyDeg T ∧ polyDeg (q i) ≤ polyDeg T :=
    (Classical.choose_spec (mlPoly_sub_decomp (algNSIdealT π))).2
  let Z := n + cnfSize cnf + 2
  have hax_sym : ((mlAx.map mvToSparsePoly).map SparsePoly.symbolSize).sum ≤ Z * π.size := by
    rw [List.map_map]
    dsimp only [mlAx, algNSIdealAx]
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hsum_le :
        ((List.finRange axioms.length).map fun x : Fin axioms.length =>
          (mvToSparsePoly (if (axioms[x.val]'x.isLt) = 0 then 0 else
            mlPoly (π.axPolys[x.val]'(by rw [π.axLen]; exact x.isLt)))).symbolSize).sum ≤
        ((List.finRange axioms.length).map fun x : Fin axioms.length =>
          polySize (π.axPolys[x.val]'(by rw [π.axLen]; exact x.isLt)) * polySize (axioms[x.val]'x.isLt) *
            (n + 1)).sum := by
      clear * - hj_sz
      induction List.finRange axioms.length with
      | nil => simp
      | cons j js ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          apply Nat.add_le_add _ ih
          refine le_trans (symbolSize_mvToSparsePoly_le _) ?_
          have hdeg : polyDeg (if (axioms[j.val]'j.isLt) = 0 then (0 : MvPolynomial (Fin n) R) else
              mlPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))) ≤ n := by
            by_cases h0 : (axioms[j.val]'j.isLt) = 0
            · simp [h0, polyDeg]
            · simp only [h0, ↓reduceIte]; exact mlPoly_support_deg_le _
          exact Nat.mul_le_mul (hj_sz j) (Nat.succ_le_succ hdeg)
    have hmul_sum :
        ((List.finRange axioms.length).map fun x : Fin axioms.length =>
          polySize (π.axPolys[x.val]'(by rw [π.axLen]; exact x.isLt)) * polySize (axioms[x.val]'x.isLt) *
            (n + 1)).sum =
        (∑ j : Fin axioms.length,
          polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize (axioms[j.val]'j.isLt)) *
            (n + 1) := by
      rw [Fin.sum_univ_def]
      clear * -
      induction List.finRange axioms.length with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum_pi : (∑ j : Fin axioms.length,
        polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize (axioms[j.val]'j.isLt)) ≤
        π.size := by dsimp only [AlgNSRefutation.size, axioms]; omega
    calc ((List.finRange axioms.length).map fun x : Fin axioms.length =>
            (mvToSparsePoly (if (axioms[x.val]'x.isLt) = 0 then 0 else
              mlPoly (π.axPolys[x.val]'(by rw [π.axLen]; exact x.isLt)))).symbolSize).sum
        ≤ (∑ j : Fin axioms.length,
            polySize (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) * polySize (axioms[j.val]'j.isLt)) *
              (n + 1) := le_trans hsum_le (le_of_eq hmul_sum)
      _ ≤ π.size * Z := Nat.mul_le_mul hsum_pi (by dsimp only [Z]; omega)
      _ = Z * π.size := Nat.mul_comm _ _
  have hbool_sym : ((List.finRange n).map fun i => (mvToSparsePoly (-q i)).symbolSize).sum ≤
      Z ^ 3 * π.size := by
    have heach : ∀ i : Fin n, (mvToSparsePoly (-q i)).symbolSize ≤ π.size * Z * Z := by
      intro i
      refine le_trans (symbolSize_mvToSparsePoly_le _) ?_
      have hneg_sz : polySize (-q i) = polySize (q i) := by
        dsimp only [polySize]; congr 1; ext m; simp [MvPolynomial.mem_support_iff]
      have hneg_deg : polyDeg (-q i) = polyDeg (q i) := by
        dsimp only [polyDeg, MvPolynomial.totalDegree]; congr 1; ext m; simp [MvPolynomial.mem_support_iff]
      rw [hneg_sz, hneg_deg]
      have hqi := hq_spec i
      have hsz_i : polySize (q i) ≤ π.size * Z :=
        le_trans hqi.1 (Nat.mul_le_mul hT_sz (le_trans hT_deg (by dsimp only [Z]; omega)))
      have hdeg_i : polyDeg (q i) + 1 ≤ Z :=
        by have := le_trans hqi.2 hT_deg; dsimp only [Z]; omega
      exact Nat.mul_le_mul hsz_i hdeg_i
    have hsum_bd : ((List.finRange n).map fun i => (mvToSparsePoly (-q i)).symbolSize).sum ≤
        n * (π.size * Z * Z) := by
      have hgen : ∀ xs : List (Fin n),
          (∀ i ∈ xs, (mvToSparsePoly (-q i)).symbolSize ≤ π.size * Z * Z) →
          (xs.map fun i => (mvToSparsePoly (-q i)).symbolSize).sum ≤ xs.length * (π.size * Z * Z) := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul xs.length _,
              Nat.add_comm (xs.length * _)]
            exact Nat.add_le_add (hxs x List.mem_cons_self)
              (ih fun y hy => hxs y (List.mem_cons_of_mem x hy))
      calc ((List.finRange n).map fun i => (mvToSparsePoly (-q i)).symbolSize).sum
          ≤ (List.finRange n).length * (π.size * Z * Z) := hgen _ fun i _ => heach i
        _ = n * (π.size * Z * Z) := by rw [List.length_finRange]
    calc ((List.finRange n).map fun i => (mvToSparsePoly (-q i)).symbolSize).sum
        ≤ n * (π.size * Z * Z) := hsum_bd
      _ ≤ Z * (π.size * Z * Z) := Nat.mul_le_mul_right _ (by dsimp only [Z]; omega)
      _ = Z ^ 3 * π.size := by ring
  have hcnf_len : cnf.length ≤ cnfSize cnf := by
    clear * -
    induction cnf with
    | nil => simp [cnfSize]
    | cons c cs ih => simp only [List.length_cons, cnfSize]; omega
  have hpi1 : 1 ≤ π.size := π.one_le_size
  have hZ2 : 2 ≤ Z := by dsimp only [Z]; omega
  have hZ3_ge : Z ≤ Z ^ 3 := Nat.le_self_pow (by decide) Z
  have hrest : (cnfToPolySystem R cnf).length + n + 1 ≤ Z * π.size := by
    have hcl : (cnfToPolySystem R cnf).length ≤ cnfSize cnf := by simp [cnfToPolySystem, hcnf_len]
    calc (cnfToPolySystem R cnf).length + n + 1 ≤ Z := by dsimp only [Z]; omega
      _ = Z * 1 := (Nat.mul_one Z).symm
      _ ≤ Z * π.size := Nat.mul_le_mul_left Z hpi1
  have hZ_mul : Z * π.size ≤ Z ^ 3 * π.size := Nat.mul_le_mul_right _ hZ3_ge
  dsimp only [mlAx, q] at hax_sym hbool_sym
  change _ ≤ 4 * Z ^ 3 * π.size
  rw [Nat.mul_assoc 4 (Z ^ 3) π.size]
  omega

end

/-- Embedding of an `F2Monomial n` into `MvPolynomial (Fin n) (ZMod 2)`. -/
noncomputable def f2MonoToMv {n : Nat} (m : F2Monomial n) : MvPolynomial (Fin n) (ZMod 2) :=
  (m.map MvPolynomial.X).prod

/-- Embedding of an `F2Poly n` into `MvPolynomial (Fin n) (ZMod 2)`. -/
noncomputable def f2PolyToMv {n : Nat} (p : F2Poly n) : MvPolynomial (Fin n) (ZMod 2) :=
  (p.map f2MonoToMv).sum

private theorem polySize_f2PolyToMv_le {n : Nat} (p : F2Poly n) :
    polySize (f2PolyToMv p) ≤ p.length := by
  induction p with
  | nil => simp [f2PolyToMv, polySize]
  | cons m ms ih =>
      simp only [f2PolyToMv, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      refine le_trans (polySize_add_le _ _) ?_
      have hm : ∃ μ : Fin n →₀ Nat, f2MonoToMv m = MvPolynomial.monomial μ (1 : ZMod 2) := by
        induction m with
        | nil => exact ⟨0, by simp [f2MonoToMv]⟩
        | cons v vs ihv =>
            obtain ⟨μ, hμ⟩ := ihv
            refine ⟨Finsupp.single v 1 + μ, ?_⟩
            rw [f2MonoToMv, List.map_cons, List.prod_cons]
            change MvPolynomial.X v * f2MonoToMv vs = _
            rw [hμ, ← pow_one (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2)),
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
      obtain ⟨μ, hμ⟩ := hm
      have hmsz : polySize (f2MonoToMv m) ≤ 1 := by rw [hμ]; exact verif_polySize_monomial_le μ 1
      omega

private theorem polyDeg_f2PolyToMv_le {n : Nat} (p : F2Poly n) :
    polyDeg (f2PolyToMv p) ≤ p.deg := by
  have hlen : ∀ q : F2Poly n, ∀ m ∈ q, m.length ≤ q.deg := fun q m hm => by
    dsimp only [F2Poly.deg]
    suffices gen : ∀ (xs : F2Poly n) (acc : Nat),
        acc ≤ xs.foldl (fun a t => max a t.length) acc ∧
        ∀ t ∈ xs, t.length ≤ xs.foldl (fun a t => max a t.length) acc from
      (gen q 0).2 m hm
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons t xs ih =>
        intro acc
        obtain ⟨ih1, ih2⟩ := ih (max acc t.length)
        refine ⟨le_trans (Nat.le_max_left _ _) ih1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hr
        · exact le_trans (Nat.le_max_right _ _) ih1
        · exact ih2 x hr
  have hdeg_all : ∀ (q : F2Poly n) (D : Nat), (∀ m ∈ q, m.length ≤ D) → polyDeg (f2PolyToMv q) ≤ D := by
    intro q D hq
    induction q with
    | nil => simp [f2PolyToMv, polyDeg]
    | cons m ms ih =>
        rw [f2PolyToMv, List.map_cons, List.sum_cons]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (ih fun x hx => hq x (List.mem_cons_of_mem m hx)))
        have hm_deg : polyDeg (f2MonoToMv m) ≤ m.length := by
          clear * -
          induction m with
          | nil => simp [f2MonoToMv, polyDeg]
          | cons v vs ihv =>
              rw [f2MonoToMv, List.map_cons, List.prod_cons, List.length_cons]
              change polyDeg (MvPolynomial.X v * f2MonoToMv vs) ≤ _
              refine le_trans (verif_polyDeg_mul_le _ _) ?_
              have hX := polyDeg_X_le (R := ZMod 2) (n := n) v
              omega
        exact le_trans hm_deg (hq m List.mem_cons_self)
  exact hdeg_all p p.deg (hlen p)

private theorem eval_boolAssign_f2MonoToMv {n : Nat} (α : Fin n → Bool) (m : F2Monomial n) :
    MvPolynomial.eval (boolAssign (ZMod 2) α) (f2MonoToMv m) = if m.eval α then 1 else 0 := by
  induction m with
  | nil => simp [f2MonoToMv, F2Monomial.eval]
  | cons v vs ih =>
      rw [f2MonoToMv, List.map_cons, List.prod_cons, map_mul, MvPolynomial.eval_X]
      change boolAssign (ZMod 2) α v * MvPolynomial.eval (boolAssign (ZMod 2) α) (f2MonoToMv vs) =
        if (v :: vs).all α then 1 else 0
      rw [ih]
      dsimp only [F2Monomial.eval, boolAssign]
      conv_rhs => rw [List.all_cons]
      by_cases h1 : α v = true <;> by_cases h2 : vs.all α = true <;> simp [h1, h2]

private theorem eval_boolAssign_f2PolyToMv {n : Nat} (α : Fin n → Bool) (p : F2Poly n) :
    MvPolynomial.eval (boolAssign (ZMod 2) α) (f2PolyToMv p) = if p.eval α then 1 else 0 := by
  induction p with
  | nil => simp [f2PolyToMv, F2Poly.eval, DAGResolutionWidthSize.xorList]
  | cons m ms ih =>
      rw [f2PolyToMv, List.map_cons, List.sum_cons, map_add]
      change MvPolynomial.eval (boolAssign (ZMod 2) α) (f2MonoToMv m) +
        MvPolynomial.eval (boolAssign (ZMod 2) α) (f2PolyToMv ms) =
        if DAGResolutionWidthSize.xorList (F2Monomial.eval α) (m :: ms) then 1 else 0
      rw [eval_boolAssign_f2MonoToMv, ih]
      dsimp only [F2Poly.eval, DAGResolutionWidthSize.xorList]
      (by_cases h1 : m.eval α = true <;>
        by_cases h2 : DAGResolutionWidthSize.xorList (F2Monomial.eval α) ms = true <;>
        simp [h1, h2])
      decide

/-- Uniqueness of multilinear polynomials via Boolean evaluation on `{0, 1}^n`:
two multilinear polynomials over any nontrivial commutative ring `R` that agree on all
`boolAssign R α` (`α : Fin n → Bool`) are identically equal. -/
theorem mlPoly_eq_of_eval_bool {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (p q : MvPolynomial (Fin n) R)
    (hp : ∀ μ ∈ p.support, ∀ i : Fin n, μ i ≤ 1)
    (hq : ∀ μ ∈ q.support, ∀ i : Fin n, μ i ≤ 1)
    (heval : ∀ α : Fin n → Bool, MvPolynomial.eval (boolAssign R α) p = MvPolynomial.eval (boolAssign R α) q) :
    p = q := by
  apply eq_of_sub_eq_zero
  by_contra hnz
  let d := p - q
  have hne : d.support.Nonempty := MvPolynomial.support_nonempty.mpr hnz
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
    Finset.exists_min_image d.support (fun μ => μ.sum fun _ k => k) hne
  have hd_ml : ∀ μ ∈ d.support, ∀ i : Fin n, μ i ≤ 1 := by
    intro μ hμ i
    have hsub : μ ∈ p.support ∪ q.support := by
      dsimp only [d] at hμ
      rw [sub_eq_add_neg] at hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
      · exact Finset.mem_union_left _ h1
      · have hs : (-q).support = q.support := by ext m; simp [MvPolynomial.mem_support_iff]
        rw [hs] at h2
        exact Finset.mem_union_right _ h2
    rcases Finset.mem_union.mp hsub with h1 | h2
    · exact hp μ h1 i
    · exact hq μ h2 i
  let α : Fin n → Bool := fun i => decide (μ₀ i = 1)
  have hev0 : MvPolynomial.eval (boolAssign R α) d = 0 := by
    dsimp only [d]; rw [map_sub, heval α, sub_self]
  have hsum_ev : MvPolynomial.eval (boolAssign R α) d = d.coeff μ₀ := by
    calc MvPolynomial.eval (boolAssign R α) d
        = ∑ μ ∈ d.support, MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ (d.coeff μ)) := by
          nth_rw 1 [MvPolynomial.as_sum d]; rw [map_sum]
      _ = MvPolynomial.eval (boolAssign R α) (MvPolynomial.monomial μ₀ (d.coeff μ₀)) := by
          refine Finset.sum_eq_single μ₀ ?_ (fun h => absurd hμ₀_mem h)
          intro μ hμ hne_μ
          have hex : ∃ i : Fin n, μ i = 1 ∧ μ₀ i = 0 := by
            by_contra hall
            push Not at hall
            have hle_all : ∀ i : Fin n, μ i ≤ μ₀ i := by
              intro i
              have hm1 := hd_ml μ hμ i
              have hm0 := hd_ml μ₀ hμ₀_mem i
              have h01 : μ i = 0 ∨ μ i = 1 := by omega
              rcases h01 with h0 | h1
              · rw [h0]; exact Nat.zero_le _
              · have hne0 := hall i h1
                omega
            have hlt_ex : ∃ i ∈ (Finset.univ : Finset (Fin n)), μ i < μ₀ i := by
              by_contra hno
              push Not at hno
              exact hne_μ (Finsupp.ext fun i => Nat.le_antisymm (hle_all i) (hno i (Finset.mem_univ i)))
            have hlt_sum : μ.sum (fun _ k => k) < μ₀.sum (fun _ k => k) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
              exact Finset.sum_lt_sum (fun i _ => hle_all i) hlt_ex
            have hge_min := hμ₀_min μ hμ
            omega
          obtain ⟨i, hi1, hi0⟩ := hex
          rw [MvPolynomial.eval_monomial, Finsupp.prod]
          have hi_mem : i ∈ μ.support := Finsupp.mem_support_iff.mpr (by omega)
          have hzero_fac : boolAssign R α i ^ μ i = 0 := by
            simp [boolAssign, α, hi0, hi1]
          rw [Finset.prod_eq_zero hi_mem hzero_fac, mul_zero]
      _ = d.coeff μ₀ := by
          rw [MvPolynomial.eval_monomial, Finsupp.prod]
          have hprod_one : (∏ i ∈ μ₀.support, boolAssign R α i ^ μ₀ i) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            have hnz_i : μ₀ i ≠ 0 := Finsupp.mem_support_iff.mp hi
            have hle_i : μ₀ i ≤ 1 := hd_ml μ₀ hμ₀_mem i
            have heq1 : μ₀ i = 1 := by omega
            simp [boolAssign, α, heq1]
          rw [hprod_one, mul_one]
  rw [hsum_ev] at hev0
  exact (MvPolynomial.mem_support_iff.mp hμ₀_mem) hev0

private theorem mlPoly_support_le_one {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    ∀ μ ∈ (mlPoly p).support, ∀ i : Fin n, μ i ≤ 1 := by
  intro μ hμ i
  rw [mlPoly_eq_sum] at hμ
  rcases Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hμ) with ⟨τ, _, hμ'⟩
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ')]
  exact clampMono_le_one τ i

private theorem f2PolyToMv_canonical_support_le_one {n : Nat} (p : F2Poly n) :
    ∀ μ ∈ (f2PolyToMv (p.canonical n)).support, ∀ i : Fin n, μ i ≤ 1 := by
  intro μ hμ i
  have hnodup_all : ∀ q : F2Poly n, (∀ m ∈ q, m.Nodup) →
      ∀ ν ∈ (f2PolyToMv q).support, ∀ j : Fin n, ν j ≤ 1 := by
    intro q hq ν hν j
    induction q generalizing ν with
    | nil => simp [f2PolyToMv] at hν
    | cons m ms ih =>
        rw [f2PolyToMv, List.map_cons, List.sum_cons] at hν
        rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with hm | hms
        · have hm_nd : m.Nodup := hq m List.mem_cons_self
          have hm_deg : ∀ (xs : List (Fin n)), xs.Nodup →
              ∀ σ ∈ (f2MonoToMv xs).support, ∀ u : Fin n, σ u ≤ 1 := by
            intro xs hxs σ hσ u
            induction xs generalizing σ with
            | nil =>
                simp only [f2MonoToMv, List.map_nil, List.prod_nil] at hσ
                rw [mem_support_one_eq_zero hσ]; simp
            | cons x xs ihx =>
                rw [List.nodup_cons] at hxs
                rw [f2MonoToMv, List.map_cons, List.prod_cons] at hσ
                rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hσ) with ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
                rw [mem_support_X_eq_single hσ₁, Finsupp.add_apply, Finsupp.single_apply]
                by_cases hxu : x = u
                · subst hxu
                  have hσ₂0 : σ₂ x = 0 := by
                    have hsub : ∀ ys : List (Fin n), x ∉ ys →
                        ∀ τ ∈ (f2MonoToMv ys).support, τ x = 0 := by
                      intro ys hnot τ hτ
                      induction ys generalizing τ with
                      | nil =>
                          simp only [f2MonoToMv, List.map_nil, List.prod_nil] at hτ
                          rw [mem_support_one_eq_zero hτ]; rfl
                      | cons y ys ihy =>
                          rw [List.mem_cons, not_or] at hnot
                          rw [f2MonoToMv, List.map_cons, List.prod_cons] at hτ
                          rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hτ) with ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
                          rw [mem_support_X_eq_single hτ₁, Finsupp.add_apply,
                            Finsupp.single_eq_of_ne hnot.1, ihy hnot.2 τ₂ hτ₂]
                    exact hsub xs hxs.1 σ₂ hσ₂
                  simp [hσ₂0]
                · simp only [hxu, ↓reduceIte, zero_add]
                  exact ihx hxs.2 σ₂ hσ₂
          exact hm_deg m hm_nd ν hm j
        · exact ih (fun x hx => hq x (List.mem_cons_of_mem m hx)) ν hms
  refine hnodup_all (p.canonical n) ?_ μ hμ i
  intro m hm
  dsimp only [F2Poly.canonical] at hm
  have hm_mem := List.mem_filter.mp hm
  have hred := DAGResolutionWidthSize.mem_dedupLits.mp hm_mem.1
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hred
  exact (List.nodup_finRange n).filter _

/-- `f2PolyToMv (p.canonical n) = mlPoly (f2PolyToMv p)` over `ZMod 2`. -/
theorem f2PolyToMv_canonical_eq {n : Nat} (p : F2Poly n) :
    f2PolyToMv (p.canonical n) = mlPoly (f2PolyToMv p) := by
  refine mlPoly_eq_of_eval_bool _ _ (f2PolyToMv_canonical_support_le_one p)
    (mlPoly_support_le_one (f2PolyToMv p)) fun α => ?_
  have hcan_ev : MvPolynomial.eval (boolAssign (ZMod 2) α) (f2PolyToMv (p.canonical n)) =
      MvPolynomial.eval (boolAssign (ZMod 2) α) (f2PolyToMv p) := by
    let g : F2Monomial n → ZMod 2 := fun m => MvPolynomial.eval (boolAssign (ZMod 2) α) (f2MonoToMv m)
    have hred_g : ∀ m : F2Monomial n, g (F2Monomial.reduce n m) = g m := by
      intro m
      dsimp only [g]
      rw [eval_boolAssign_f2MonoToMv, eval_boolAssign_f2MonoToMv]
      congr 1
      rw [Bool.eq_iff_iff]
      dsimp only [F2Monomial.eval, F2Monomial.reduce]
      simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, iff_true]
    have hsum_eval_f2 : ∀ q : F2Poly n,
        MvPolynomial.eval (boolAssign (ZMod 2) α) (f2PolyToMv q) = (q.map g).sum := by
      intro q
      clear hred_g
      induction q with
      | nil => simp [f2PolyToMv]
      | cons m ms ih =>
          rw [f2PolyToMv, List.map_cons, List.sum_cons, map_add, List.map_cons, List.sum_cons]
          exact congrArg₂ (· + ·) rfl ih
    rw [hsum_eval_f2 (p.canonical n), hsum_eval_f2 p]
    let reds := p.map (F2Monomial.reduce n)
    have hreds_sum : (p.map g).sum = (reds.map g).sum := by
      dsimp only [reds]; rw [List.map_map]
      congr 1; apply List.map_congr_left; intro m _; exact (hred_g m).symm
    rw [hreds_sum]
    dsimp only [F2Poly.canonical]
    change (((DAGResolutionWidthSize.dedupLits reds).filter
      fun m => DAGResolutionWidthSize.countEq reds m % 2 == 1).map g).sum = (reds.map g).sum
    have hflt : ∀ (xs : List (F2Monomial n)) (pred : F2Monomial n → Bool),
        ((xs.filter pred).map g).sum =
          (xs.map fun m => (if pred m then (1 : ZMod 2) else 0) * g m).sum := by
      intro xs pred
      induction xs with
      | nil => simp
      | cons x xs ih =>
          rw [List.filter_cons]
          by_cases hx : pred x = true <;> simp [hx, ih]
    rw [hflt]
    have hmod2 : ∀ k : Nat, (if k % 2 == 1 then (1 : ZMod 2) else 0) = (k : ZMod 2) := by
      intro k
      have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      have hcast : (k : ZMod 2) = (k % 2 : Nat) := by
        conv_lhs => rw [hdiv]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      rw [hcast]
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm]
    have hmap_mod :
        (DAGResolutionWidthSize.dedupLits reds).map
          (fun m => (if DAGResolutionWidthSize.countEq reds m % 2 == 1 then (1 : ZMod 2) else 0) * g m) =
        (DAGResolutionWidthSize.dedupLits reds).map
          (fun m => (DAGResolutionWidthSize.countEq reds m : ZMod 2) * g m) := by
      apply List.map_congr_left
      intro m _
      rw [hmod2]
    rw [hmap_mod]
    have hcount_sum : ∀ (xs : List (F2Monomial n)) (rs : List (F2Monomial n)),
        xs.Nodup → (∀ r ∈ rs, r ∈ xs) →
        (xs.map fun m => (DAGResolutionWidthSize.countEq rs m : ZMod 2) * g m).sum = (rs.map g).sum := by
      intro xs rs hnd hrs
      induction rs with
      | nil =>
          simp only [List.map_nil, List.sum_nil]
          clear hrs hnd
          induction xs with
          | nil => rfl
          | cons x xs ih => simp [DAGResolutionWidthSize.countEq]
      | cons r rs ih =>
          rw [List.map_cons, List.sum_cons, ← ih (fun u hu => hrs u (List.mem_cons_of_mem _ hu))]
          have hr_mem : r ∈ xs := hrs r List.mem_cons_self
          have hadd_sum : ∀ (ys : List (F2Monomial n)) (f1 f2 : F2Monomial n → ZMod 2),
              (ys.map fun m => f1 m + f2 m).sum = (ys.map f1).sum + (ys.map f2).sum := by
            intro ys f1 f2
            induction ys with
            | nil => simp
            | cons y ys ihy => simp only [List.map_cons, List.sum_cons, ihy]; ring
          have hstep_map :
              xs.map (fun m => (DAGResolutionWidthSize.countEq (r :: rs) m : ZMod 2) * g m) =
              xs.map (fun m => (if r = m then (1 : ZMod 2) else 0) * g m +
                (DAGResolutionWidthSize.countEq rs m : ZMod 2) * g m) := by
            apply List.map_congr_left
            intro m _
            dsimp only [DAGResolutionWidthSize.countEq]
            push_cast
            by_cases hrm : r = m <;> simp [hrm, add_mul]
          rw [hstep_map, hadd_sum]
          congr 1
          clear ih hrs hstep_map hadd_sum
          induction xs with
          | nil => simp at hr_mem
          | cons x xs ihx =>
              rw [List.nodup_cons] at hnd
              rw [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hr_mem with rfl | hmem_tail
              · have hzero : (xs.map fun m => if r = m then g m else 0).sum = 0 := by
                  have hnot_mem : r ∉ xs := hnd.1
                  clear ihx hr_mem hnd
                  induction xs with
                  | nil => simp
                  | cons y ys ihy =>
                      have hne : r ≠ y := fun h => hnot_mem (h ▸ List.mem_cons_self)
                      simp only [List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]
                      exact ihy (fun h => hnot_mem (List.mem_cons_of_mem _ h))
                simp [ite_mul, one_mul, zero_mul, hzero]
              · have hne : r ≠ x := fun h => hnd.1 (h ▸ hmem_tail)
                have ih_tail := ihx hnd.2 hmem_tail
                simp only [hne, ↓reduceIte, zero_mul, zero_add]
                exact ih_tail
    exact hcount_sum (DAGResolutionWidthSize.dedupLits reds) reds
      (DAGResolutionWidthSize.nodup_dedupLits reds) fun m hm => DAGResolutionWidthSize.mem_dedupLits.mpr hm
  rw [hcan_ev]
  have hml_eval : ∀ q : MvPolynomial (Fin n) (ZMod 2),
      MvPolynomial.eval (boolAssign (ZMod 2) α) (mlPoly q) =
      MvPolynomial.eval (boolAssign (ZMod 2) α) q := by
    intro q
    rw [mlPoly_eq_sum, map_sum]
    conv_rhs => rw [MvPolynomial.as_sum q]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod]
    congr 1
    rw [Finset.prod_subset (Finset.subset_univ (clampMono μ).support) (fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]),
      Finset.prod_subset (Finset.subset_univ μ.support) (fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi])]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [clampMono_apply]
    cases hα : α i <;> by_cases hμ : μ i = 0 <;> simp [boolAssign, hα, hμ]
  exact (hml_eval (f2PolyToMv p)).symm

private theorem f2PolyToMv_add {n : Nat} (p q : F2Poly n) :
    f2PolyToMv (F2Poly.add p q) = f2PolyToMv p + f2PolyToMv q := by
  simp [f2PolyToMv, F2Poly.add]

private theorem f2PolyToMv_mulMono {n : Nat} (m : F2Monomial n) (p : F2Poly n) :
    f2PolyToMv (F2Poly.mulMono m p) = f2MonoToMv m * f2PolyToMv p := by
  induction p with
  | nil => simp [f2PolyToMv, F2Poly.mulMono]
  | cons t ts ih =>
      simp only [f2PolyToMv, F2Poly.mulMono, List.map_cons, List.sum_cons] at ih ⊢
      rw [mul_add, ih, f2MonoToMv, f2MonoToMv, f2MonoToMv, List.map_append, List.prod_append]

private theorem f2PolyToMv_mul {n : Nat} (p q : F2Poly n) :
    f2PolyToMv (F2Poly.mul p q) = f2PolyToMv p * f2PolyToMv q := by
  induction p with
  | nil => simp [f2PolyToMv, F2Poly.mul]
  | cons m ms ih =>
      rw [F2Poly.mul, List.flatMap_cons]
      change f2PolyToMv (F2Poly.add (F2Poly.mulMono m q) (F2Poly.mul ms q)) = _
      rw [f2PolyToMv_add, f2PolyToMv_mulMono, ih]
      dsimp only [f2PolyToMv]
      rw [List.map_cons, List.sum_cons, add_mul]

/-- `f2PolyToMv (clauseToF2Poly c) = clausePoly (ZMod 2) c`. -/
theorem f2PolyToMv_clauseToF2Poly {n : Nat} (c : Clause n) :
    f2PolyToMv (clauseToF2Poly c) = clausePoly (ZMod 2) c := by
  induction c with
  | nil => simp [clauseToF2Poly, f2PolyToMv, f2MonoToMv, clausePoly]
  | cons l ls ih =>
      rw [clauseToF2Poly, f2PolyToMv_mul, ih]
      dsimp only [clausePoly]
      rw [List.map_cons, List.prod_cons]
      congr 1
      dsimp only [litNegPoly, litPoly]
      cases hsign : l.sign
      · simp [f2PolyToMv, f2MonoToMv]
      · simp only [↓reduceIte, f2PolyToMv, f2MonoToMv, List.map_cons, List.map_nil,
          List.prod_nil, List.prod_cons, mul_one, List.sum_cons, List.sum_nil, add_zero]
        have hz2 : -(MvPolynomial.X l.var : MvPolynomial (Fin n) (ZMod 2)) = MvPolynomial.X l.var := by
          refine (eq_neg_of_add_eq_zero_left ?_).symm
          rw [← two_mul, show (2 : MvPolynomial (Fin n) (ZMod 2)) = MvPolynomial.C (2 : ZMod 2) by
            simp [map_ofNat], show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul]
        rw [sub_eq_add_neg, hz2]

private noncomputable def verif_pcEmitClampVar {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (P : MvPolynomial (Fin n) R) (curIdx nextIdx : Nat) :
    List (PCStep R n) × Nat :=
  let q := clampVarQuot v P
  let termRes := algCore_pcEmitTermList q nextIdx q.support.toList (nextIdx + 1) (nextIdx + 2)
  let nextCurIdx := nextIdx + 2 + termRes.1.length
  ([.boolStep v, .lincomb 0 0 0 0] ++ termRes.1 ++ [.lincomb 1 curIdx (-1) termRes.2], nextCurIdx)

private theorem verif_pcEmitClampVar_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (v : Fin n) (P : MvPolynomial (Fin n) R)
    (D M : Nat) (hdeg : polyDeg P ≤ D)
    (hM_bd : 3 * polySize P * D + 3 ≤ M)
    (acc : List (MvPolynomial (Fin n) R)) (curIdx : Nat)
    (hcur : curIdx < acc.length) (hacc : ∀ q ∈ acc, polySize q ≤ M)
    (hcur_eq : acc.getD curIdx 0 = P) :
    let res := verif_pcEmitClampVar v P curIdx acc.length
    let out := pcLinesAux axioms acc res.1
    out.length ≤ acc.length + polySize P * D * (D + 2) + 3 ∧
    (∀ q ∈ out, polySize q ≤ M) ∧
    res.2 < out.length ∧
    out.getD res.2 0 = clampVarPoly v P := by
  intro res out
  let q := clampVarQuot v P
  have hq_bds := clampVarQuot_bounds v P
  have hq_sz : polySize q ≤ polySize P * D :=
    le_trans hq_bds.1 (Nat.mul_le_mul_left _ hdeg)
  have hq_deg : polyDeg q ≤ D := le_trans hq_bds.2 hdeg
  let bAx : MvPolynomial (Fin n) R := MvPolynomial.X v ^ 2 - MvPolynomial.X v
  have hb_sz : polySize bAx ≤ 2 := by
    dsimp only [bAx]; rw [sub_eq_add_neg]
    refine le_trans (polySize_add_le _ _) ?_
    have h1 := polySize_X_le (R := R) (n := n) v
    have h2 : polySize (MvPolynomial.X v ^ 2 : MvPolynomial (Fin n) R) ≤ 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]; exact verif_polySize_monomial_le _ 1
    have h3 : polySize (-MvPolynomial.X v : MvPolynomial (Fin n) R) ≤ 1 := by
      dsimp only [polySize] at h1 ⊢
      have hs : (-MvPolynomial.X v : MvPolynomial (Fin n) R).support =
          (MvPolynomial.X v : MvPolynomial (Fin n) R).support := by ext m; simp [MvPolynomial.mem_support_iff]
      rw [hs]; exact h1
    omega
  let acc1 := acc ++ [bAx, 0]
  have hacc1_len : acc1.length = acc.length + 2 := by simp [acc1]
  have hacc1_bd : ∀ g ∈ acc1, polySize g ≤ M := by
    intro g hg; rcases List.mem_append.mp hg with h0 | h1
    · exact hacc g h0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl <;> [omega; simp [polySize]]
  have hax_lt : acc.length < acc1.length := by omega
  have hz_lt : acc.length + 1 < acc1.length := by omega
  have hax_eq : acc1.getD acc.length 0 = bAx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hz_eq : acc1.getD (acc.length + 1) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show acc.length + 1 - acc.length = 1 by omega]
    rfl
  let termRes := algCore_pcEmitTermList q acc.length q.support.toList (acc.length + 1) (acc.length + 2)
  have hterm := algCore_pcEmitTermList_spec axioms q bAx acc.length D hq_deg
    q.support.toList (fun μ hμ => Finset.mem_toList.mp hμ) acc1 (acc.length + 1) 0
    hax_lt hz_lt hax_eq hz_eq
  rw [hacc1_len] at hterm
  let acc2 := pcLinesAux axioms acc1 termRes.1
  have hacc2_len : acc2.length = acc.length + 2 + termRes.1.length := by
    rw [pcLinesAux_length_eq, hacc1_len, add_assoc]
  have hacc2_bd : ∀ g ∈ acc2, polySize g ≤ M := by
    intro g hg
    rcases hterm.2.1 g hg with h1 | ⟨t, hgt, ht_bd⟩
    · exact hacc1_bd g h1
    · have h0_sz : polySize (0 : MvPolynomial (Fin n) R) = 0 := by simp [polySize]
      rw [h0_sz, zero_add, Finset.length_toList] at ht_bd
      have ht2 : polySize t ≤ polySize q * 2 := le_trans ht_bd (Nat.mul_le_mul_left _ hb_sz)
      have hq_max : polySize g ≤ max 2 (polySize q * 2) := le_trans hgt (max_le_max hb_sz ht2)
      have hq3 : polySize q * 2 ≤ 3 * polySize P * D := by
        calc polySize q * 2 = 2 * polySize q := Nat.mul_comm _ _
          _ ≤ 3 * (polySize P * D) := Nat.mul_le_mul (by decide) hq_sz
          _ = 3 * polySize P * D := (Nat.mul_assoc ..).symm
      omega
  have hterm_val : acc2.getD termRes.2 0 = q * bAx := by
    have htoList : (q.support.toList.map fun μ => MvPolynomial.monomial μ (q.coeff μ) * bAx).sum =
        ∑ μ ∈ q.support, MvPolynomial.monomial μ (q.coeff μ) * bAx := by
      dsimp only [Finset.toList]; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]; rfl
    rw [hterm.2.2.2, zero_add, htoList, ← Finset.sum_mul, ← MvPolynomial.as_sum q]
  have hcur_pres : acc2.getD curIdx 0 = P := by
    have hcur1 : acc1.getD curIdx 0 = acc.getD curIdx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hcur, ← List.getD_eq_getElem?_getD]
    rw [pcLinesAux_getD_lt axioms acc1 termRes.1 curIdx (by omega), hcur1, hcur_eq]
  have hsub_eq : acc2.getD curIdx 0 + (-1 : R) • acc2.getD termRes.2 0 = clampVarPoly v P := by
    rw [hcur_pres, hterm_val, neg_one_smul]
    have hcl := clampVar_sub_eq v P
    dsimp only [q, bAx]
    rw [← hcl]; ring
  let nextPoly := clampVarPoly v P
  have hout_eq : out = acc2 ++ [nextPoly] := by
    dsimp only [out, res, verif_pcEmitClampVar]
    rw [pcLinesAux_append, pcLinesAux_append]
    have hs0 : pcLinesAux axioms acc [.boolStep v, .lincomb 0 0 0 0] = acc1 := by
      simp [pcLinesAux, pcEvalStep, bAx, acc1]
    rw [hs0]
    change pcLinesAux axioms acc2 [.lincomb 1 curIdx (-1) termRes.2] = acc2 ++ [nextPoly]
    simp only [pcLinesAux, pcEvalStep, one_smul, neg_one_smul]
    congr 1; congr 1
    simpa [List.getD_eq_getElem?_getD, nextPoly, neg_one_smul] using hsub_eq
  have hterm_len : termRes.1.length ≤ polySize P * D * (D + 2) := by
    have h1 := hterm.1
    change acc2.length ≤ acc.length + 2 + q.support.toList.length * (D + 2) at h1
    rw [hacc2_len, Finset.length_toList] at h1
    dsimp only [polySize] at hq_sz ⊢
    have hmul := Nat.mul_le_mul_right (D + 2) hq_sz
    omega
  refine ⟨by rw [hout_eq, List.length_append, List.length_singleton, hacc2_len]; omega, ?_, ?_, ?_⟩
  · intro g hg
    rw [hout_eq, List.mem_append, List.mem_singleton] at hg
    rcases hg with h2 | rfl
    · exact hacc2_bd g h2
    · have hP_acc : P ∈ acc := by
        rw [← hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur, Option.getD_some]
        exact List.getElem_mem hcur
      exact le_trans (clampVarPoly_bounds v P).1 (hacc P hP_acc)
  · have hres2 : res.2 = acc.length + 2 + termRes.1.length := rfl
    rw [hres2, hout_eq, List.length_append, List.length_singleton, hacc2_len]; omega
  · rw [hout_eq]; dsimp only [res, verif_pcEmitClampVar]
    rw [← hacc2_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private noncomputable def verif_pcEmitML {R : Type} [CommRing R] {n : Nat}
    (P : MvPolynomial (Fin n) R) : Nat → MvPolynomial (Fin n) R → Nat → Nat → List (PCStep R n) × Nat
  | 0, _, curIdx, _ => ([], curIdx)
  | r + 1, curPoly, curIdx, nextIdx =>
      let k := n - (r + 1)
      if hk : k < n then
        let v : Fin n := ⟨k, hk⟩
        let s1 := verif_pcEmitClampVar v curPoly curIdx nextIdx
        let s2 := verif_pcEmitML P r (clampVarPoly v curPoly) s1.2 (nextIdx + s1.1.length)
        (s1.1 ++ s2.1, s2.2)
      else
        verif_pcEmitML P r curPoly curIdx nextIdx

private theorem verif_pcEmitML_spec {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (P : MvPolynomial (Fin n) R) (D M : Nat)
    (hdeg : polyDeg P ≤ D) (hM_bd : 3 * polySize P * D + 3 ≤ M) :
    ∀ (r : Nat), r ≤ n →
      ∀ (acc : List (MvPolynomial (Fin n) R)) (curIdx : Nat),
      curIdx < acc.length →
      (∀ q ∈ acc, polySize q ≤ M) →
      acc.getD curIdx 0 = (clampPrefixAux (n - r) P).1 →
      let res := verif_pcEmitML P r (clampPrefixAux (n - r) P).1 curIdx acc.length
      let out := pcLinesAux axioms acc res.1
      out.length ≤ acc.length + r * (polySize P * D * (D + 2) + 3) ∧
      (∀ q ∈ out, polySize q ≤ M) ∧
      res.2 < out.length ∧
      out.getD res.2 0 = mlPoly P := by
  intro r
  induction r with
  | zero =>
      intro _ acc curIdx hcur hacc hcur_eq
      simp only [verif_pcEmitML, pcLinesAux, Nat.zero_mul, add_zero]
      have hspec := clampPrefixAux_spec P n (le_refl n)
      have hml : (clampPrefixAux (n - 0) P).1 = mlPoly P := by
        rw [Nat.sub_zero, hspec.1, mlPoly_eq_sum]
        exact Finset.sum_congr rfl fun μ _ => by rw [clampPrefixMono_full]
      rw [hml] at hcur_eq
      exact ⟨le_refl _, hacc, hcur, hcur_eq⟩
  | succ r ih =>
      intro hrn acc curIdx hcur hacc hcur_eq
      have hk : n - (r + 1) < n := by omega
      let v : Fin n := ⟨n - (r + 1), hk⟩
      let curPoly := (clampPrefixAux (n - (r + 1)) P).1
      have hcp_bds := clampPrefixAux_spec P (n - (r + 1)) (by omega)
      have hcur_deg : polyDeg curPoly ≤ D := le_trans hcp_bds.2.2.1 hdeg
      have hcur_sz : polySize curPoly ≤ polySize P := hcp_bds.2.1
      have hcur_M : 3 * polySize curPoly * D + 3 ≤ M := by
        have h1 := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 3 hcur_sz)
        omega
      have hs1 := verif_pcEmitClampVar_spec axioms v curPoly D M hcur_deg hcur_M acc curIdx hcur hacc hcur_eq
      let s1 := verif_pcEmitClampVar v curPoly curIdx acc.length
      let acc1 := pcLinesAux axioms acc s1.1
      have hacc1_len : acc1.length = acc.length + s1.1.length := pcLinesAux_length_eq _ _ _
      have hnext_poly : clampVarPoly v curPoly = (clampPrefixAux (n - r) P).1 := by
        have hsr : n - r = (n - (r + 1)) + 1 := by omega
        rw [hsr]
        dsimp only [clampPrefixAux]
        simp only [hk, ↓reduceDIte]
        rfl
      have hs1_get : acc1.getD s1.2 0 = (clampPrefixAux (n - r) P).1 := by
        rw [← hnext_poly]; exact hs1.2.2.2
      have hs2 := ih (by omega) acc1 s1.2 hs1.2.2.1 hs1.2.1 hs1_get
      have hres_eq : verif_pcEmitML P (r + 1) curPoly curIdx acc.length =
          let s2 := verif_pcEmitML P r (clampPrefixAux (n - r) P).1 s1.2 acc1.length
          (s1.1 ++ s2.1, s2.2) := by
        dsimp only [verif_pcEmitML]
        simp only [hk, ↓reduceDIte]
        rw [hnext_poly, hacc1_len]
      dsimp only
      rw [hres_eq, pcLinesAux_append]
      dsimp only
      have hs1_len_bd : acc1.length ≤ acc.length + polySize P * D * (D + 2) + 3 := by
        have h1 := hs1.1
        change acc1.length ≤ acc.length + (polySize curPoly * D * (D + 2) + 3) at h1
        have hmul := Nat.mul_le_mul_right (D + 2) (Nat.mul_le_mul_right D hcur_sz)
        omega
      have hs2_1 : (pcLinesAux axioms (pcLinesAux axioms acc s1.1)
          (verif_pcEmitML P r (clampPrefixAux (n - r) P).1 s1.2 acc1.length).1).length ≤
          acc1.length + r * (polySize P * D * (D + 2) + 3) := hs2.1
      have hr1 : (r + 1) * (polySize P * D * (D + 2) + 3) =
          r * (polySize P * D * (D + 2) + 3) + (polySize P * D * (D + 2) + 3) := by ring
      refine ⟨by rw [hr1]; exact le_trans hs2_1 (by omega), hs2.2.1, hs2.2.2.1, hs2.2.2.2⟩

private theorem f2Poly_length_le_symbolSize {n : Nat} (p : F2Poly n) :
    p.length ≤ f2PolySymbolSize p := by
  dsimp only [f2PolySymbolSize]
  suffices h : p.length ≤ (p.map fun m => m.length + 1).sum by omega
  induction p with
  | nil => simp
  | cons m ms ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem mem_f2PCRun_of_mem_prev {n : Nat} :
    ∀ (steps : List (F2PCStep n)) (prev : List (F2Poly n)) (q : F2Poly n),
      q ∈ prev → q ∈ f2PCRun prev steps
  | [], _, _, hq => hq
  | s :: ss, prev, q, hq =>
      mem_f2PCRun_of_mem_prev ss (prev ++ [s.poly prev]) q (List.mem_append_left _ hq)

private theorem idxOf_lt_and_map_getD {α β : Type} [BEq α] [LawfulBEq α]
    (f : α → β) (z : β) (a : α) :
    ∀ (xs : List α), a ∈ xs → xs.idxOf a < xs.length ∧ (xs.map f).getD (xs.idxOf a) z = f a
  | [], h => nomatch h
  | x :: xs, h => by
      by_cases hxa : (x == a) = true
      · have heq : x = a := beq_iff_eq.mp hxa
        subst heq
        simp [List.idxOf_cons_self]
      · have hne : (x == a) = false := Bool.eq_false_iff.mpr hxa
        have hne_eq : x ≠ a := fun h => hxa (beq_iff_eq.mpr h)
        have hmem : a ∈ xs := by
          rcases List.mem_cons.mp h with rfl | ht
          · exact absurd rfl hne_eq
          · exact ht
        have ih := idxOf_lt_and_map_getD f z a xs hmem
        have hidx : (x :: xs).idxOf a = xs.idxOf a + 1 := by
          simp [List.idxOf, List.findIdx_cons, hne]
        rw [hidx, List.length_cons, List.map_cons]
        exact ⟨Nat.succ_lt_succ ih.1, by simpa using ih.2⟩

private noncomputable def f2pcSimStep {n : Nat} (cnf : CNF n)
    (prev : List (F2Poly n)) (accLen : Nat) (idxMap : List Nat) :
    F2PCStep n → List (PCStep (ZMod 2) n) × Nat
  | .axiomClause c =>
      if _hc : c ∈ cnf then
        let j := cnf.idxOf c
        let res := verif_pcEmitML (clausePoly (ZMod 2) c) n (clausePoly (ZMod 2) c) accLen (accLen + 1)
        (.axiomStep j :: res.1, res.2)
      else ([.lincomb 0 0 0 0], accLen)
  | .add i j =>
      let i' := if i < prev.length then idxMap.getD i 0 else 0
      let j' := if j < prev.length then idxMap.getD j 0 else 0
      let a' : ZMod 2 := if i < prev.length then 1 else 0
      let b' : ZMod 2 := if j < prev.length then 1 else 0
      ([.lincomb a' i' b' j'], accLen)
  | .mulVar i v =>
      if i < prev.length then
        let P := mlPoly (f2PolyToMv (prev.getD i []))
        let res := verif_pcEmitML (MvPolynomial.X v * P) n (MvPolynomial.X v * P) accLen (accLen + 1)
        (.mulVar (idxMap.getD i 0) v :: res.1, res.2)
      else ([.lincomb 0 0 0 0], accLen)
  | .canonical i =>
      if i < prev.length then ([.lincomb 1 (idxMap.getD i 0) 0 0], accLen)
      else ([.lincomb 0 0 0 0], accLen)

private noncomputable def f2pcSimCompile {n : Nat} (cnf : CNF n) :
    List (F2Poly n) → Nat → List Nat → List (F2PCStep n) → List (PCStep (ZMod 2) n) × List Nat
  | _, _, idxMap, [] => ([], idxMap)
  | prev, accLen, idxMap, s :: ss =>
      let stepPair := f2pcSimStep cnf prev accLen idxMap s
      let newPoly := s.poly prev
      let rest := f2pcSimCompile cnf (prev ++ [newPoly]) (accLen + stepPair.1.length)
        (idxMap ++ [stepPair.2]) ss
      (stepPair.1 ++ rest.1, rest.2)

private theorem f2pcSimCompile_spec {n : Nat} (cnf : CNF n) (Pmax Dmax K StepCap : Nat)
    (hD_bd : n + cnfSize cnf + 1 ≤ Dmax)
    (hK_bd : 3 * Pmax * Dmax + 3 ≤ K)
    (hStep_bd : n * (Pmax * Dmax * (Dmax + 2) + 3) + 2 ≤ StepCap) :
    ∀ (steps : List (F2PCStep n)) (prev : List (F2Poly n))
      (acc : List (MvPolynomial (Fin n) (ZMod 2))) (idxMap : List Nat),
      f2PCStepsValid cnf prev steps = true →
      (∀ q ∈ f2PCRun prev steps, q.length ≤ Pmax) →
      idxMap.length = prev.length →
      (∀ k < prev.length, idxMap.getD k 0 < acc.length ∧
        acc.getD (idxMap.getD k 0) 0 = mlPoly (f2PolyToMv (prev.getD k []))) →
      (∀ g ∈ acc, polySize g ≤ K) →
      let sim := f2pcSimCompile cnf prev acc.length idxMap steps
      let out := pcLinesAux (cnf.map (clausePoly (ZMod 2))) acc sim.1
      out.length ≤ acc.length + steps.length * StepCap ∧
      (∀ g ∈ out, polySize g ≤ K) ∧
      sim.2.length = (f2PCRun prev steps).length ∧
      ∀ k < (f2PCRun prev steps).length,
        sim.2.getD k 0 < out.length ∧
        out.getD (sim.2.getD k 0) 0 = mlPoly (f2PolyToMv ((f2PCRun prev steps).getD k [])) := by
  intro steps
  induction steps with
  | nil =>
      intro prev acc idxMap _ _ hmap_len hinv hacc_bd
      simp only [f2pcSimCompile, pcLinesAux, f2PCRun, List.length_nil, Nat.zero_mul, add_zero]
      exact ⟨le_refl _, hacc_bd, hmap_len, hinv⟩
  | cons s ss ih =>
      intro prev acc idxMap hvalid hsz hmap_len hinv hacc_bd
      dsimp only [f2PCStepsValid] at hvalid
      rw [Bool.and_eq_true] at hvalid
      obtain ⟨hs_val, hss_val⟩ := hvalid
      let newPoly := s.poly prev
      let stepPair := f2pcSimStep cnf prev acc.length idxMap s
      let acc1 := pcLinesAux (cnf.map (clausePoly (ZMod 2))) acc stepPair.1
      have hacc1_len : acc1.length = acc.length + stepPair.1.length := pcLinesAux_length_eq _ _ _
      have hnew_mem : newPoly ∈ f2PCRun (prev ++ [newPoly]) ss :=
        mem_f2PCRun_of_mem_prev ss (prev ++ [newPoly]) newPoly (by simp)
      have hnew_sz : newPoly.length ≤ Pmax := hsz newPoly (by rw [f2PCRun]; exact hnew_mem)
      have hPmax_le_K : Pmax ≤ K := by
        have hD1 : 1 ≤ Dmax := by omega
        have h1 : Pmax ≤ 3 * Pmax * Dmax := by
          calc Pmax = 1 * Pmax * 1 := by ring
            _ ≤ 3 * Pmax * Dmax := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hD1
        omega
      have hstep : acc1.length ≤ acc.length + StepCap ∧ (∀ g ∈ acc1, polySize g ≤ K) ∧
          stepPair.2 < acc1.length ∧ acc1.getD stepPair.2 0 = mlPoly (f2PolyToMv newPoly) := by
        cases s with
        | axiomClause c =>
            dsimp only [F2PCStep.isValid] at hs_val
            have hc : c ∈ cnf := decide_eq_true_iff.mp hs_val
            let j := cnf.idxOf c
            let P := clausePoly (ZMod 2) c
            have hidx := idxOf_lt_and_map_getD (clausePoly (ZMod 2)) (0 : MvPolynomial (Fin n) (ZMod 2)) c cnf hc
            have hP_f2 : P = f2PolyToMv newPoly := by
              dsimp only [P, newPoly, F2PCStep.poly]
              exact (f2PolyToMv_clauseToF2Poly c).symm
            have hP_sz : polySize P ≤ Pmax := by
              rw [hP_f2]
              exact le_trans (polySize_f2PolyToMv_le newPoly) hnew_sz
            have hP_deg : polyDeg P ≤ Dmax := by
              have hlen : c.length < cnfSize cnf := length_lt_cnfSize hc
              have hpd := polyDeg_clausePoly_le (ZMod 2) c
              dsimp only [P]; omega
            have hK_P : 3 * polySize P * Dmax + 3 ≤ K := by
              have hm := Nat.mul_le_mul_right Dmax (Nat.mul_le_mul_left 3 hP_sz)
              omega
            let accA := acc ++ [P]
            have haccA_eq : pcLinesAux (cnf.map (clausePoly (ZMod 2))) acc [.axiomStep j] = accA := by
              simp only [pcLinesAux, pcEvalStep, accA]
              dsimp only [j, P]
              congr 1
              congr 1
              exact hidx.2
            have haccA_bd : ∀ g ∈ accA, polySize g ≤ K := by
              intro g hg
              rcases List.mem_append.mp hg with h1 | h2
              · exact hacc_bd g h1
              · rw [List.mem_singleton] at h2; subst h2; exact le_trans hP_sz hPmax_le_K
            have haccA_get : accA.getD acc.length 0 = (clampPrefixAux (n - n) P).1 := by
              rw [Nat.sub_self]
              simp only [clampPrefixAux, accA, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hml := verif_pcEmitML_spec (cnf.map (clausePoly (ZMod 2))) P Dmax K hP_deg hK_P n
              (le_refl n) accA acc.length (by simp [accA]) haccA_bd haccA_get
            simp only [Nat.sub_self, clampPrefixAux] at hml
            have hstep_eq : stepPair = (.axiomStep j :: (verif_pcEmitML P n P acc.length (acc.length + 1)).1,
                (verif_pcEmitML P n P acc.length (acc.length + 1)).2) := by
              dsimp only [stepPair, f2pcSimStep]
              simp only [hc, ↓reduceDIte, j, P]
            have hacc1_eq : acc1 = pcLinesAux (cnf.map (clausePoly (ZMod 2))) accA
                (verif_pcEmitML P n P acc.length accA.length).1 := by
              dsimp only [acc1]
              rw [hstep_eq]
              change pcLinesAux _ acc ([.axiomStep j] ++ _) = _
              rw [pcLinesAux_append, haccA_eq]
              simp [accA]
            have hs_len : acc1.length ≤ acc.length + StepCap := by
              rw [hacc1_eq]
              have h1 : (pcLinesAux (cnf.map (clausePoly (ZMod 2))) accA
                  (verif_pcEmitML P n P acc.length accA.length).1).length ≤
                  accA.length + n * (polySize P * Dmax * (Dmax + 2) + 3) := by
                simpa [accA] using hml.1
              have h2 : accA.length = acc.length + 1 := by simp [accA]
              have hm := Nat.mul_le_mul_left n (Nat.add_le_add_right
                (Nat.mul_le_mul_right (Dmax + 2) (Nat.mul_le_mul_right Dmax hP_sz)) 3)
              omega
            refine ⟨hs_len, ?_, ?_, ?_⟩
            · rw [hacc1_eq]; simpa [accA] using hml.2.1
            · rw [hacc1_eq, hstep_eq]; simpa [accA] using hml.2.2.1
            · rw [hacc1_eq, hstep_eq, ← hP_f2]; simpa [accA] using hml.2.2.2
        | add i j =>
            dsimp only [F2PCStep.isValid] at hs_val
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs_val
            obtain ⟨hi, hj⟩ := hs_val
            have hi_inv := hinv i hi
            have hj_inv := hinv j hj
            have hstep_eq : stepPair = ([.lincomb (1 : ZMod 2) (idxMap.getD i 0) (1 : ZMod 2) (idxMap.getD j 0)],
                acc.length) := by
              dsimp only [stepPair, f2pcSimStep]
              simp [hi, hj]
            have hsum_eq : (1 : ZMod 2) • acc.getD (idxMap.getD i 0) 0 +
                (1 : ZMod 2) • acc.getD (idxMap.getD j 0) 0 = mlPoly (f2PolyToMv newPoly) := by
              rw [one_smul, one_smul, hi_inv.2, hj_inv.2]
              dsimp only [newPoly, F2PCStep.poly]
              rw [f2PolyToMv_add, mlPoly_add]
            have hacc1_eq : acc1 = acc ++ [mlPoly (f2PolyToMv newPoly)] := by
              dsimp only [acc1]
              rw [hstep_eq]
              simp only [pcLinesAux, pcEvalStep]
              rw [hsum_eq]
            refine ⟨by rw [hacc1_eq, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
            · intro g hg
              rw [hacc1_eq, List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact hacc_bd g h1
              · exact le_trans (polySize_mlPoly_le _)
                  (le_trans (polySize_f2PolyToMv_le newPoly) (le_trans hnew_sz hPmax_le_K))
            · rw [hacc1_eq, hstep_eq]; simp
            · rw [hacc1_eq, hstep_eq]; simp
        | mulVar i v =>
            dsimp only [F2PCStep.isValid] at hs_val
            have hi : i < prev.length := decide_eq_true_iff.mp hs_val
            have hi_inv := hinv i hi
            let P := mlPoly (f2PolyToMv (prev.getD i []))
            let Q := MvPolynomial.X v * P
            have hi_mem : prev.getD i [] ∈ prev := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact List.getElem_mem hi
            have hi_sz : (prev.getD i []).length ≤ Pmax :=
              hsz (prev.getD i []) (by
                rw [f2PCRun]; exact mem_f2PCRun_of_mem_prev _ _ _ (List.mem_append_left _ hi_mem))
            have hQ_sz : polySize Q ≤ Pmax := by
              refine le_trans (polySize_mul_le _ _) ?_
              have hx := polySize_X_le (R := ZMod 2) (n := n) v
              have hP := le_trans (polySize_mlPoly_le _) (polySize_f2PolyToMv_le (prev.getD i []))
              calc polySize (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2)) * polySize P
                  ≤ 1 * (prev.getD i []).length := Nat.mul_le_mul hx hP
                _ ≤ Pmax := by omega
            have hQ_deg : polyDeg Q ≤ Dmax := by
              have hx := polyDeg_X_le (R := ZMod 2) (n := n) v
              have hP : polyDeg P ≤ n := mlPoly_support_deg_le _
              have hm := verif_polyDeg_mul_le (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2)) P
              dsimp only [Q] at hm ⊢; omega
            have hK_Q : 3 * polySize Q * Dmax + 3 ≤ K := by
              have hm := Nat.mul_le_mul_right Dmax (Nat.mul_le_mul_left 3 hQ_sz)
              omega
            let accA := acc ++ [Q]
            have haccA_eq : pcLinesAux (cnf.map (clausePoly (ZMod 2))) acc [.mulVar (idxMap.getD i 0) v] = accA := by
              simp only [pcLinesAux, pcEvalStep, accA]
              rw [hi_inv.2]
            have haccA_bd : ∀ g ∈ accA, polySize g ≤ K := by
              intro g hg
              rcases List.mem_append.mp hg with h1 | h2
              · exact hacc_bd g h1
              · rw [List.mem_singleton] at h2; subst h2; exact le_trans hQ_sz hPmax_le_K
            have haccA_get : accA.getD acc.length 0 = (clampPrefixAux (n - n) Q).1 := by
              rw [Nat.sub_self]
              simp only [clampPrefixAux, accA, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hml := verif_pcEmitML_spec (cnf.map (clausePoly (ZMod 2))) Q Dmax K hQ_deg hK_Q n
              (le_refl n) accA acc.length (by simp [accA]) haccA_bd haccA_get
            simp only [Nat.sub_self, clampPrefixAux] at hml
            have hstep_eq : stepPair = (.mulVar (idxMap.getD i 0) v ::
                  (verif_pcEmitML Q n Q acc.length (acc.length + 1)).1,
                (verif_pcEmitML Q n Q acc.length (acc.length + 1)).2) := by
              dsimp only [stepPair, f2pcSimStep]
              simp only [hi, ↓reduceIte, P, Q]
            have hacc1_eq : acc1 = pcLinesAux (cnf.map (clausePoly (ZMod 2))) accA
                (verif_pcEmitML Q n Q acc.length accA.length).1 := by
              dsimp only [acc1]
              rw [hstep_eq]
              change pcLinesAux _ acc ([.mulVar (idxMap.getD i 0) v] ++ _) = _
              rw [pcLinesAux_append, haccA_eq]
              simp [accA]
            have hs_len : acc1.length ≤ acc.length + StepCap := by
              rw [hacc1_eq]
              have h1 : (pcLinesAux (cnf.map (clausePoly (ZMod 2))) accA
                  (verif_pcEmitML Q n Q acc.length accA.length).1).length ≤
                  accA.length + n * (polySize Q * Dmax * (Dmax + 2) + 3) := by
                simpa [accA] using hml.1
              have h2 : accA.length = acc.length + 1 := by simp [accA]
              have hm := Nat.mul_le_mul_left n (Nat.add_le_add_right
                (Nat.mul_le_mul_right (Dmax + 2) (Nat.mul_le_mul_right Dmax hQ_sz)) 3)
              omega
            have hml_new : mlPoly Q = mlPoly (f2PolyToMv newPoly) := by
              dsimp only [newPoly, F2PCStep.poly, Q, P]
              rw [f2PolyToMv_mulMono]
              have hm1 : f2MonoToMv [v] = MvPolynomial.X v := by simp [f2MonoToMv]
              rw [hm1]
              conv_lhs => rw [mul_comm, ← mlPoly_mul_left, mul_comm]
            refine ⟨hs_len, ?_, ?_, ?_⟩
            · rw [hacc1_eq]; simpa [accA] using hml.2.1
            · rw [hacc1_eq, hstep_eq]; simpa [accA] using hml.2.2.1
            · rw [hacc1_eq, hstep_eq, ← hml_new]; simpa [accA] using hml.2.2.2
        | canonical i =>
            dsimp only [F2PCStep.isValid] at hs_val
            have hi : i < prev.length := decide_eq_true_iff.mp hs_val
            have hi_inv := hinv i hi
            have hstep_eq : stepPair = ([.lincomb (1 : ZMod 2) (idxMap.getD i 0) 0 0], acc.length) := by
              dsimp only [stepPair, f2pcSimStep]; simp [hi]
            have hml_idem : ∀ q : MvPolynomial (Fin n) (ZMod 2), mlPoly (mlPoly q) = mlPoly q := fun q => by
              conv_lhs => rw [← mul_one (mlPoly q), ← mlPoly_mul_left, mul_one]
            have hval_eq : (1 : ZMod 2) • acc.getD (idxMap.getD i 0) 0 + (0 : ZMod 2) • acc.getD 0 0 =
                mlPoly (f2PolyToMv newPoly) := by
              rw [one_smul, zero_smul, add_zero, hi_inv.2]
              dsimp only [newPoly, F2PCStep.poly]
              rw [f2PolyToMv_canonical_eq, hml_idem]
            have hacc1_eq : acc1 = acc ++ [mlPoly (f2PolyToMv newPoly)] := by
              dsimp only [acc1]; rw [hstep_eq]
              simp only [pcLinesAux, pcEvalStep]
              rw [hval_eq]
            refine ⟨by rw [hacc1_eq, List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩
            · intro g hg
              rw [hacc1_eq, List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact hacc_bd g h1
              · exact le_trans (polySize_mlPoly_le _)
                  (le_trans (polySize_f2PolyToMv_le newPoly) (le_trans hnew_sz hPmax_le_K))
            · rw [hacc1_eq, hstep_eq]; simp
            · rw [hacc1_eq, hstep_eq]; simp
      have hmap_len' : (idxMap ++ [stepPair.2]).length = (prev ++ [newPoly]).length := by
        simp [hmap_len]
      have hinv' : ∀ k < (prev ++ [newPoly]).length,
          (idxMap ++ [stepPair.2]).getD k 0 < acc1.length ∧
          acc1.getD ((idxMap ++ [stepPair.2]).getD k 0) 0 =
            mlPoly (f2PolyToMv ((prev ++ [newPoly]).getD k [])) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · have hk_inv := hinv k hlt
          have hk_map : (idxMap ++ [stepPair.2]).getD k 0 = idxMap.getD k 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          have hk_prev : (prev ++ [newPoly]).getD k [] = prev.getD k [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          rw [hk_map, hk_prev]
          have hk_lt1 : idxMap.getD k 0 < acc1.length := by omega
          exact ⟨hk_lt1, by rw [pcLinesAux_getD_lt _ _ _ _ hk_inv.1, hk_inv.2]⟩
        · have hkeq : k = prev.length := by omega
          subst hkeq
          have hk_map : (idxMap ++ [stepPair.2]).getD prev.length 0 = stepPair.2 := by
            rw [← hmap_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hk_prev : (prev ++ [newPoly]).getD prev.length [] = newPoly := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hk_map, hk_prev]
          exact ⟨hstep.2.2.1, hstep.2.2.2⟩
      have hrec := ih (prev ++ [newPoly]) acc1 (idxMap ++ [stepPair.2]) hss_val
        (by dsimp only [f2PCRun] at hsz; exact hsz) hmap_len' hinv' hstep.2.1
      dsimp only [f2pcSimCompile]
      rw [pcLinesAux_append, ← hacc1_len]
      have hss1 : (s :: ss).length * StepCap = StepCap + ss.length * StepCap := by
        rw [List.length_cons, Nat.succ_mul]; ring
      have hrec1 : (pcLinesAux (cnf.map (clausePoly (ZMod 2)))
          (pcLinesAux (cnf.map (clausePoly (ZMod 2))) acc (f2pcSimStep cnf prev acc.length idxMap s).1)
          (f2pcSimCompile cnf (prev ++ [s.poly prev]) acc1.length
            (idxMap ++ [(f2pcSimStep cnf prev acc.length idxMap s).2]) ss).1).length ≤
          acc1.length + ss.length * StepCap := hrec.1
      refine ⟨by have := hstep.1; rw [hss1]; omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

/-- **`PC` over `𝔽₂` `p`-simulates multilinear `𝔽₂`-`PC` (`f2pc_to_pc`):**
`pcCNFSystem (ZMod 2)` `p`-simulates `f2PCSystem`. -/
theorem f2pc_to_pc : PSimulates (pcCNFSystem (ZMod 2)) f2PCSystem := by
  refine ⟨60, 7, ?_⟩
  intro n cnf π
  let Pmax := f2pcSize π
  let Dmax := n + cnfSize cnf + 1
  let K := 3 * Pmax * Dmax + 3
  let StepCap := n * (Pmax * Dmax * (Dmax + 2) + 3) + 2
  have hrun_sz : ∀ q ∈ f2PCRun [] π.steps, q.length ≤ Pmax := by
    intro q hq
    refine le_trans (f2Poly_length_le_symbolSize q) ?_
    dsimp only [Pmax, f2pcSize]
    have hm : f2PolySymbolSize q ≤ ((f2PCRun [] π.steps).map f2PolySymbolSize).sum := by
      clear * - hq
      suffices hgen : ∀ xs : List (F2Poly n), q ∈ xs → f2PolySymbolSize q ≤ (xs.map f2PolySymbolSize).sum from
        hgen _ hq
      intro xs hqx
      induction xs with
      | nil => cases hqx
      | cons x xs ih =>
          rw [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hqx with rfl | ht
          · exact Nat.le_add_right _ _
          · exact le_trans (ih ht) (Nat.le_add_left _ _)
    omega
  have hspec := f2pcSimCompile_spec cnf Pmax Dmax K StepCap (le_refl _) (le_refl _) (le_refl _)
    π.steps [] [] [] π.valid hrun_sz rfl (fun k hk => by simp at hk) (fun g hg => by simp at hg)
  let sim := f2pcSimCompile cnf [] 0 [] π.steps
  let lastIdx := sim.2.getD (π.steps.length - 1) 0
  let axioms := cnf.map (clausePoly (ZMod 2))
  let out1 := pcLines axioms sim.1
  let finalSteps := sim.1 ++ [.lincomb 1 lastIdx 0 0]
  have hne : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlen_run_aux : ∀ (ss : List (F2PCStep n)) (prev : List (F2Poly n)),
      (f2PCRun prev ss).length = prev.length + ss.length := by
    intro ss
    induction ss with
    | nil => intro prev; rfl
    | cons s ss ih =>
        intro prev
        rw [f2PCRun, ih (prev ++ [s.poly prev]), List.length_append, List.length_singleton, List.length_cons]
        omega
  have hlen_run : (f2PCRun [] π.steps).length = π.steps.length := by
    rw [hlen_run_aux]; simp
  have hlast_inv := hspec.2.2.2 (π.steps.length - 1) (by rw [hlen_run]; omega)
  have hlast_one : out1.getD lastIdx 0 = 1 := by
    have h1 : (f2PCRun [] π.steps).getD (π.steps.length - 1) [] = [[]] := π.last_one
    have hml1 : mlPoly (f2PolyToMv ([[]] : F2Poly n)) = (1 : MvPolynomial (Fin n) (ZMod 2)) := by
      have hf : f2PolyToMv ([[]] : F2Poly n) = (1 : MvPolynomial (Fin n) (ZMod 2)) := by
        simp [f2PolyToMv, f2MonoToMv]
      rw [hf, mlPoly_one]
    have h0 : out1.getD lastIdx 0 = mlPoly (f2PolyToMv ((f2PCRun [] π.steps).getD (π.steps.length - 1) [])) :=
      hlast_inv.2
    rw [h0, h1, hml1]
  have hout_final : pcLines axioms finalSteps = out1 ++ [1] := by
    dsimp only [pcLines, finalSteps]
    rw [pcLinesAux_append]
    change pcLinesAux axioms out1 [.lincomb 1 lastIdx 0 0] = out1 ++ [1]
    simp only [pcLinesAux, pcEvalStep, one_smul, zero_smul, add_zero]
    rw [hlast_one]
  let π' : PCProof (ZMod 2) axioms :=
    { steps := finalSteps
      last_one := by rw [hout_final]; simp }
  refine ⟨π', ?_⟩
  change π'.size ≤ 60 * (f2pcSize π + cnfSize cnf + n + 2) ^ 7
  dsimp only [PCProof.size, π']
  rw [hout_final]
  let S := f2pcSize π + cnfSize cnf + n + 2
  have hlen1 : out1.length ≤ π.steps.length * StepCap := by
    simpa [out1, sim, axioms, pcLines] using hspec.1
  have hsteps_le : π.steps.length ≤ S := by dsimp only [S, f2pcSize]; omega
  have hPmax_le : Pmax ≤ S := by dsimp only [Pmax, S]; omega
  have hDmax_le : Dmax ≤ S := by dsimp only [Dmax, S]; omega
  have hn_le : n ≤ S := by dsimp only [S]; omega
  have hS_ge2 : 2 ≤ S := by dsimp only [S]; omega
  have hK_le : K ≤ 6 * S ^ 2 := by
    have h1 : 3 * Pmax * Dmax ≤ 3 * S * S := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hPmax_le) hDmax_le
    have h2 : 3 ≤ 3 * S ^ 2 := by nlinarith
    calc K = 3 * Pmax * Dmax + 3 := rfl
      _ ≤ 3 * S * S + 3 * S ^ 2 := by omega
      _ = 6 * S ^ 2 := by ring
  have hStep_le : StepCap ≤ 8 * S ^ 4 := by
    have hD2 : Dmax + 2 ≤ 2 * S := by omega
    have hinner : Pmax * Dmax * (Dmax + 2) ≤ S * S * (2 * S) :=
      Nat.mul_le_mul (Nat.mul_le_mul hPmax_le hDmax_le) hD2
    have hmul : n * (Pmax * Dmax * (Dmax + 2) + 3) ≤ S * (S * S * (2 * S) + 3) :=
      Nat.mul_le_mul hn_le (by omega)
    have hS4 : S ≤ S ^ 4 := Nat.le_self_pow (by decide) S
    have h1S4 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S (by omega)
    calc StepCap = n * (Pmax * Dmax * (Dmax + 2) + 3) + 2 := rfl
      _ ≤ S * (S * S * (2 * S) + 3) + 2 := by omega
      _ = 2 * S ^ 4 + 3 * S + 2 := by ring
      _ ≤ 8 * S ^ 4 := by omega
  have hlen_final : (out1 ++ [1]).length ≤ 9 * S ^ 5 := by
    rw [List.length_append, List.length_singleton]
    have hmul : π.steps.length * StepCap ≤ S * (8 * S ^ 4) := Nat.mul_le_mul hsteps_le hStep_le
    have h1 : 1 ≤ S ^ 5 := Nat.one_le_pow 5 S (by omega)
    calc out1.length + 1 ≤ π.steps.length * StepCap + 1 := Nat.add_le_add_right hlen1 1
      _ ≤ S * (8 * S ^ 4) + S ^ 5 := by omega
      _ = 9 * S ^ 5 := by ring
  have hbd_all : ∀ g ∈ out1 ++ [1], polySize g ≤ K := by
    intro g hg
    rw [List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact hspec.2.1 g h1
    · have hp1 : polySize (1 : MvPolynomial (Fin n) (ZMod 2)) ≤ 1 := by
        simpa using polySize_C_le (R := ZMod 2) (n := n) 1
      omega
  have hsum_le : ((out1 ++ [1]).map polySize).sum ≤ (out1 ++ [1]).length * K := by
    clear * - hbd_all
    suffices hgen : ∀ xs : List (MvPolynomial (Fin n) (ZMod 2)),
        (∀ g ∈ xs, polySize g ≤ K) → (xs.map polySize).sum ≤ xs.length * K from
      hgen _ hbd_all
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have hx := hxs x List.mem_cons_self
        have ihl := ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
        omega
  have hmul_SK : (out1 ++ [1]).length * K ≤ (9 * S ^ 5) * (6 * S ^ 2) :=
    Nat.mul_le_mul hlen_final hK_le
  have h1S : 1 ≤ S ^ 7 := Nat.one_le_pow 7 S (by omega)
  calc ((out1 ++ [1]).map polySize).sum + 1
      ≤ (out1 ++ [1]).length * K + 1 := by omega
    _ ≤ (9 * S ^ 5) * (6 * S ^ 2) + S ^ 7 := by omega
    _ = 55 * S ^ 7 := by ring
    _ ≤ 60 * S ^ 7 := by omega

end PCRSimulationAndBridges

end PNP.AlgebraicProofSimulations
