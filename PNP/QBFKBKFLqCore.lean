import PNP.QBFKBKFAndIRCalcBounds

/-!
# Structural `KBKF-lq` Clause Invariants for `LD-Q-Res` (`PNP.QBFKBKFLqCore`)

This module formalizes the exponential (`2 ^ n`) lower bound for long-distance Q-resolution
(`LD-Q-Res`) refutations of the leveled KBKF formula family `kbkflqPCNF n` (Beyersdorff–Chew–Janota
*STACS 2015* / *LMCS 2019*).
-/

namespace PNP.QBFKBKFLqCore

open PNP
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.LongDistanceQResCore
open PNP.QBFKBKFAndIRCalcBounds

/-- Bit `r` (0-indexed) of natural number `a`. -/
def bitAt (a r : Nat) : Bool :=
  (a / 2 ^ r) % 2 == 1

/-- Distinct `n`-bit natural numbers differ at some bit `r < n`. -/
theorem bitAt_inj : ∀ (n a b : Nat),
    a < 2 ^ n → b < 2 ^ n → (∀ r < n, bitAt a r = bitAt b r) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
      have hr0 : (a % 2 == 1) = (b % 2 == 1) := by simpa [bitAt] using h 0 (Nat.zero_lt_succ n)
      have hmod : a % 2 = b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;>
          rcases Nat.mod_two_eq_zero_or_one b with h1 | h1 <;>
          simp [h0, h1] at hr0 ⊢
      have hdiv : a / 2 = b / 2 := by
        apply bitAt_inj n (a / 2) (b / 2)
        · rw [Nat.pow_succ'] at ha; omega
        · rw [Nat.pow_succ'] at hb; omega
        · intro r hr
          have h1 := h (r + 1) (Nat.succ_lt_succ hr)
          dsimp only [bitAt] at h1 ⊢
          simp only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at h1
          exact h1
      omega

/-- Variable `v < 4 * n + 3` not equal to `u_r` or `z` is existential in `kbkflqPrefix n`. -/
theorem kbkflq_isExist_of_lt {n v : Nat} (hv : v < 4 * n + 3)
    (hnu : ¬(v < 3 * n ∧ v % 3 = 2) ∧ v ≠ 3 * n + 2) :
    isExistVar (kbkflqPrefix n) v = true := by
  have hc1 : (decide (v < 3 * n) && (v % 3 == 2)) = false := by
    cases h1 : decide (v < 3 * n) <;> cases h2 : (v % 3 == 2) <;> simp_all
  have hc2 : (v == 3 * n + 2) = false := beq_false_of_ne hnu.2
  simp only [isExistVar, quantOf_kbkflqPrefix_eq hv, hc1, hc2, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]; rfl

/-- Universal variable `3 * r + 2` (`r < n`) is universal in `kbkflqPrefix n`. -/
theorem kbkflq_isUniv_of_u {n r : Nat} (hr : r < n) :
    isUnivVar (kbkflqPrefix n) (3 * r + 2) = true := by
  have hv : 3 * r + 2 < 4 * n + 3 := by omega
  have hc1 : decide (3 * r + 2 < 3 * n) = true := decide_eq_true (by omega)
  have hc2 : ((3 * r + 2) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
  simp only [isUnivVar, quantOf_kbkflqPrefix_eq hv, hc1, hc2, Bool.and_self,
    Bool.true_or, ↓reduceIte]; rfl

/-- Splitting variable `3 * n + 2` is universal in `kbkflqPrefix n`. -/
theorem kbkflq_isUniv_z (n : Nat) :
    isUnivVar (kbkflqPrefix n) (3 * n + 2) = true := by
  have hv : 3 * n + 2 < 4 * n + 3 := by omega
  simp only [isUnivVar, quantOf_kbkflqPrefix_eq hv, beq_self_eq_true, Bool.or_true, ↓reduceIte]

/-- Universal variables are not existential in `P`. -/
theorem kbkflq_not_isExist_of_univ {P : Prefix} {v : Nat}
    (hu : isUnivVar P v = true) : isExistVar P v = false := by
  cases h : quantOf P v with
  | none => simp [isUnivVar, h] at hu
  | some q => cases q with
      | exist => simp [isUnivVar, h] at hu
      | univ => simp [isExistVar, h]

private theorem ldStepsValid_indexed_local {Φ : PCNF} :
    ∀ (steps : List LDStep) (prev : List LDClause),
      ldStepsValid Φ prev steps = true →
      (∀ c ∈ prev, (c.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix c = true ∧
        ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) →
      ∀ j (hj : j < steps.length),
        (steps[j]'hj).isValid Φ (prev ++ (steps.take j).map LDStep.clause) = true ∧
        ((steps[j]'hj).clause.map LDLit.var).Nodup ∧
        ldExistWellFormed Φ.qprefix (steps[j]'hj).clause = true ∧
        ∀ l ∈ (steps[j]'hj).clause, l.var ∈ prefixVars Φ.qprefix
  | [], _, _, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | s :: ss, prev, hval, hprev, 0, _ => by
      simp only [ldStepsValid, Bool.and_eq_true] at hval
      have hwf := ldStep_preserves_wf hprev hval.1
      exact ⟨by simpa using hval.1, hwf.1, hwf.2.1, hwf.2.2⟩
  | s :: ss, prev, hval, hprev, j + 1, hj => by
      simp only [ldStepsValid, Bool.and_eq_true] at hval
      have hwf := ldStep_preserves_wf hprev hval.1
      have hprev' : ∀ c ∈ prev ++ [s.clause], (c.map LDLit.var).Nodup ∧
          ldExistWellFormed Φ.qprefix c = true ∧ ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix := by
        intro c hc
        rcases List.mem_append.mp hc with hc0 | hcs
        · exact hprev c hc0
        · obtain rfl := List.mem_singleton.mp hcs; exact ⟨hwf.1, hwf.2.1, hwf.2.2⟩
      have ih := ldStepsValid_indexed_local ss (prev ++ [s.clause]) hval.2 hprev' j (by simpa using hj)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.append_assoc,
        List.singleton_append] using ih

/-- Well-formedness, nodup, and range bounds for every step `j` of an `LDQResProof (kbkflqPCNF n)`. -/
theorem kbkflq_proof_step_spec {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    {j : Nat} (hj : j < π.steps.length) :
    let prevJ := (π.steps.take j).map LDStep.clause
    let s := π.steps[j]'hj
    s.isValid (kbkflqPCNF n) prevJ = true ∧
    (s.clause.map LDLit.var).Nodup ∧
    ldExistWellFormed (kbkflqPrefix n) s.clause = true ∧
    (∀ l ∈ s.clause, l.var < 4 * n + 3) ∧
    (∀ l₁ ∈ s.clause, ∀ l₂ ∈ s.clause, l₁.var = l₂.var → l₁ = l₂) := by
  have hidx := ldStepsValid_indexed_local π.steps [] π.valid (fun _ h => by cases h) j hj
  simp only [List.nil_append] at hidx
  refine ⟨hidx.1, hidx.2.1, hidx.2.2.1, ?_, ?_⟩
  · intro l hl
    have hm : l.var ∈ prefixVars (kbkflqPrefix n) := hidx.2.2.2 l hl
    rw [kbkflqPrefix_vars_eq, List.mem_range] at hm
    exact hm
  · exact fun l₁ hl₁ l₂ hl₂ hv => eq_of_mem_ld_nodup hidx.2.1 hl₁ hl₂ hv

/-- Compatible resolution parents agree with non-star polarity on shared existential or
lower-level universal variables. -/
theorem kbkflq_ldResolveCompat_lt_agree {n piv : Nat} {cL cR : LDClause}
    (hcompat : ldResolveCompat (kbkflqPrefix n) piv cL cR = true)
    {a b : LDLit} (ha : a ∈ cL) (hb : b ∈ cR) (hveq : a.var = b.var) (hne : a.var ≠ piv)
    (hcond : isExistVar (kbkflqPrefix n) a.var = true ∨
      levelOf (kbkflqPrefix n) a.var < levelOf (kbkflqPrefix n) piv) :
    a.pol ≠ .star ∧ b.pol ≠ .star ∧ a.pol = b.pol := by
  dsimp only [ldResolveCompat] at hcompat
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcompat
  have hcc := List.all_eq_true.mp (List.all_eq_true.mp hcompat.1.1 a ha) b hb
  have h1 : (a.var != b.var) = false := by rw [hveq, bne_self_eq_false]
  have h2 : (a.var == piv) = false := beq_false_of_ne hne
  rw [h1, h2] at hcc
  simp only [Bool.false_eq_true, ↓reduceIte] at hcc
  by_cases hex : isExistVar (kbkflqPrefix n) a.var = true
  · simp only [hex, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcc
    exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩
  · have hlt : levelOf (kbkflqPrefix n) a.var < levelOf (kbkflqPrefix n) piv :=
      hcond.resolve_left hex
    have hexF : isExistVar (kbkflqPrefix n) a.var = false := Bool.eq_false_of_ne_true hex
    simp only [hexF, Bool.false_eq_true, ↓reduceIte, hlt, Bool.and_eq_true,
      bne_iff_ne, beq_iff_eq] at hcc
    exact ⟨hcc.1.1, hcc.1.2, hcc.2⟩

/-- Backward characterization of membership in `ldMergeClauses cL cR piv`. -/
theorem ldMerge_mem_back {cL cR : LDClause} {piv : Nat} {l : LDLit}
    (hm : l ∈ ldMergeClauses cL cR piv) :
    l.var ≠ piv ∧ (l.pol ≠ .star → l ∈ cL ∨ l ∈ cR) ∧
    (l.pol = .star → (⟨l.var, .star⟩ ∈ cL ∨ ⟨l.var, .star⟩ ∈ cR) ∨
      ∃ pL pR : LDPol, pL ≠ pR ∧
        ((⟨l.var, pL⟩ ∈ cL ∧ ⟨l.var, pR⟩ ∈ cR) ∨
         (⟨l.var, pL⟩ ∈ cL ∧ ⟨l.var, pR⟩ ∈ cL) ∨
         (⟨l.var, pL⟩ ∈ cR ∧ ⟨l.var, pR⟩ ∈ cR))) := by
  let comb := cL.filter (fun x => x.var != piv) ++ cR.filter (fun x => x.var != piv)
  obtain ⟨⟨a, ha, hav⟩, hns, hst⟩ := (normLDClause_spec comb).2.2 l hm
  have hcomb_ne : ∀ x ∈ comb, x.var ≠ piv ∧ (x ∈ cL ∨ x ∈ cR) := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1
      exact ⟨bne_iff_ne.mp h1b, Or.inl h1a⟩
    · obtain ⟨h2a, h2b⟩ := List.mem_filter.mp h2
      exact ⟨bne_iff_ne.mp h2b, Or.inr h2a⟩
  refine ⟨hav ▸ (hcomb_ne a ha).1, fun hpol => ?_, fun hpol => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := hns hpol
    exact (hcomb_ne b hb).2
  · rcases hst hpol with ⟨b, hb, hbv, hbs⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne⟩
    · have hbeq : b = ⟨l.var, .star⟩ := by cases b; dsimp at hbv hbs; subst hbv; subst hbs; rfl
      exact Or.inl (hbeq ▸ (hcomb_ne b hb).2)
    · refine Or.inr ?_
      have he₁ : a₁ = ⟨l.var, a₁.pol⟩ := by cases a₁; dsimp at hv₁; subst hv₁; rfl
      have he₂ : a₂ = ⟨l.var, a₂.pol⟩ := by cases a₂; dsimp at hv₂; subst hv₂; rfl
      rcases (hcomb_ne a₁ ha₁).2 with h1L | h1R <;> rcases (hcomb_ne a₂ ha₂).2 with h2L | h2R
      · exact ⟨a₁.pol, a₂.pol, hne, Or.inr (Or.inl ⟨he₁ ▸ h1L, he₂ ▸ h2L⟩)⟩
      · exact ⟨a₁.pol, a₂.pol, hne, Or.inl ⟨he₁ ▸ h1L, he₂ ▸ h2R⟩⟩
      · exact ⟨a₂.pol, a₁.pol, hne.symm, Or.inl ⟨he₂ ▸ h2L, he₁ ▸ h1R⟩⟩
      · exact ⟨a₁.pol, a₂.pol, hne, Or.inr (Or.inr ⟨he₁ ▸ h1R, he₂ ▸ h2R⟩)⟩

/-- Existing `.star` literals on non-pivot variables survive `ldMergeClauses`. -/
theorem ldMerge_star_keep {cL cR : LDClause} {piv v : Nat}
    (hne : v ≠ piv) (hm : ⟨v, .star⟩ ∈ cL ∨ ⟨v, .star⟩ ∈ cR) :
    ⟨v, .star⟩ ∈ ldMergeClauses cL cR piv := by
  let comb := cL.filter (fun x => x.var != piv) ++ cR.filter (fun x => x.var != piv)
  have hm_comb : ⟨v, .star⟩ ∈ comb := by
    rcases hm with hL | hR
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hL, bne_iff_ne.mpr hne⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hR, bne_iff_ne.mpr hne⟩)
  obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 ⟨v, .star⟩ hm_comb
  dsimp only at hvy hpy
  have hy_eq : y = ⟨v, .star⟩ := by
    cases y
    rcases hpy with h | h <;> simp_all
  rwa [← hy_eq]

/-- If all occurrences of `v` in `cL ++ cR` have non-star polarity `p`, `ldMergeClauses` preserves `p`. -/
theorem ldMerge_only_of_agree {cL cR : LDClause} {piv v : Nat} {p : LDPol}
    (hp : p ≠ .star)
    (hagree : ∀ l ∈ cL ++ cR, l.var = v → l.pol = p) :
    (∀ l ∈ ldMergeClauses cL cR piv, l.var = v → l.pol = p) ∧
    (v ≠ piv → (⟨v, p⟩ ∈ cL ∨ ⟨v, p⟩ ∈ cR) → ⟨v, p⟩ ∈ ldMergeClauses cL cR piv) := by
  let comb := cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)
  have hcomb_ag : ∀ l ∈ comb, l.var = v → l.pol = p := by
    intro l hl hlv
    rcases List.mem_append.mp hl with h1 | h2
    · exact hagree l (List.mem_append_left _ (List.mem_filter.mp h1).1) hlv
    · exact hagree l (List.mem_append_right _ (List.mem_filter.mp h2).1) hlv
  refine ⟨fun l hl hlv => ?_, fun hne hmem => ?_⟩
  · obtain ⟨⟨_, _, _⟩, hns, hst⟩ := (normLDClause_spec comb).2.2 l hl
    by_cases hls : l.pol = .star
    · rcases hst hls with ⟨b, hb, hbv, hbs⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne_ab⟩
      · exact False.elim (hp ((hcomb_ag b hb (hbv.trans hlv)).symm.trans hbs))
      · have h1 := hcomb_ag a₁ ha₁ (hv₁.trans hlv)
        have h2 := hcomb_ag a₂ ha₂ (hv₂.trans hlv)
        exact False.elim (hne_ab (h1.trans h2.symm))
    · obtain ⟨b, hb, rfl⟩ := hns hls
      exact hcomb_ag b hb hlv
  · have hmem_comb : ⟨v, p⟩ ∈ comb := by
      rcases hmem with hL | hR
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hL, bne_iff_ne.mpr hne⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hR, bne_iff_ne.mpr hne⟩)
    obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 ⟨v, p⟩ hmem_comb
    dsimp only at hvy hpy
    have hyp : y.pol = p := by
      obtain ⟨⟨_, _, _⟩, hns, hst⟩ := (normLDClause_spec comb).2.2 y hy_in
      by_cases hys : y.pol = .star
      · rcases hst hys with ⟨b, hb, hbv, hbs⟩ | ⟨a₁, ha₁, a₂, ha₂, hv₁, hv₂, hne_ab⟩
        · exact False.elim (hp ((hcomb_ag b hb (hbv.trans hvy.symm)).symm.trans hbs))
        · have h1 := hcomb_ag a₁ ha₁ (hv₁.trans hvy.symm)
          have h2 := hcomb_ag a₂ ha₂ (hv₂.trans hvy.symm)
          exact False.elim (hne_ab (h1.trans h2.symm))
      · obtain ⟨b, hb, rfl⟩ := hns hys
        exact hcomb_ag b hb hvy.symm
    have hy_eq : y = ⟨v, p⟩ := by cases y; simp_all
    rwa [← hy_eq]

/-- Every variable occurring in `ldMergeClauses cL cR piv` is non-pivot and comes from `cL ++ cR`. -/
theorem mem_ldMerge_var_in {cL cR : LDClause} {piv : Nat} {x : LDLit}
    (hx : x ∈ ldMergeClauses cL cR piv) :
    x.var ≠ piv ∧ ∃ y ∈ cL ++ cR, y.var = x.var := by
  let comb := cL.filter (fun z => z.var != piv) ++ cR.filter (fun z => z.var != piv)
  obtain ⟨⟨a, ha, hav⟩, _, _⟩ := (normLDClause_spec comb).2.2 x hx
  rcases List.mem_append.mp ha with h1 | h2
  · obtain ⟨h1a, h1b⟩ := List.mem_filter.mp h1
    exact ⟨hav ▸ bne_iff_ne.mp h1b, a, List.mem_append_left _ h1a, hav⟩
  · obtain ⟨h2a, h2b⟩ := List.mem_filter.mp h2
    exact ⟨hav ▸ bne_iff_ne.mp h2b, a, List.mem_append_right _ h2a, hav⟩

/-- Exact membership equivalence in `ldMergeClauses` for existential or lower-level universal variables. -/
theorem kbkflq_ldMerge_lt_mem_iff {n piv : Nat} {cL cR : LDClause}
    (huniqL : ∀ l₁ ∈ cL, ∀ l₂ ∈ cL, l₁.var = l₂.var → l₁ = l₂)
    (huniqR : ∀ l₁ ∈ cR, ∀ l₂ ∈ cR, l₁.var = l₂.var → l₁ = l₂)
    (hcompat : ldResolveCompat (kbkflqPrefix n) piv cL cR = true)
    {l : LDLit} (hne : l.var ≠ piv)
    (hcond : isExistVar (kbkflqPrefix n) l.var = true ∨
      levelOf (kbkflqPrefix n) l.var < levelOf (kbkflqPrefix n) piv) :
    (l ∈ ldMergeClauses cL cR piv ↔ l ∈ cL ∨ l ∈ cR) ∧
    (l.pol = .star → (⟨l.var, .star⟩ ∈ ldMergeClauses cL cR piv →
      ⟨l.var, .star⟩ ∈ cL ∨ ⟨l.var, .star⟩ ∈ cR)) := by
  have hstar_back : ⟨l.var, .star⟩ ∈ ldMergeClauses cL cR piv →
      ⟨l.var, .star⟩ ∈ cL ∨ ⟨l.var, .star⟩ ∈ cR := by
    intro hm
    rcases (ldMerge_mem_back hm).2.2 rfl with hor | ⟨pL, pR, hnep, hor⟩
    · exact hor
    · rcases hor with ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨hL, hR⟩
      · exact absurd (kbkflq_ldResolveCompat_lt_agree hcompat hL hR rfl hne hcond).2.2 hnep
      · exact absurd (congrArg LDLit.pol (huniqL _ hL _ hR rfl)) hnep
      · exact absurd (congrArg LDLit.pol (huniqR _ hL _ hR rfl)) hnep
  refine ⟨⟨fun hm => ?_, fun hor => ?_⟩, fun _ => hstar_back⟩
  · rcases (ldMerge_mem_back hm).2 with ⟨hns, hst⟩
    cases hp : l.pol with
    | pos | neg => exact hns (fun h => by rw [h] at hp; cases hp)
    | star =>
        have hleq : l = ⟨l.var, .star⟩ := by cases l; dsimp at hp; subst hp; rfl
        rw [hleq] at hm ⊢
        exact hstar_back hm
  · cases hp : l.pol with
    | star =>
        have hleq : ⟨l.var, .star⟩ = l := by cases l; dsimp at hp; subst hp; rfl
        have hm := ldMerge_star_keep hne (by rwa [hleq])
        rwa [← hleq]
    | pos | neg =>
        have hagg : ∀ x ∈ cL ++ cR, x.var = l.var → x.pol = l.pol := by
          intro x hx hxv
          rcases List.mem_append.mp hx with hL | hR <;> rcases hor with hlL | hlR
          · exact congrArg LDLit.pol (huniqL x hL l hlL hxv)
          · exact (kbkflq_ldResolveCompat_lt_agree hcompat hL hlR hxv (hxv ▸ hne)
              (hxv ▸ hcond)).2.2
          · exact (kbkflq_ldResolveCompat_lt_agree hcompat hlL hR hxv.symm hne hcond).2.2.symm
          · exact congrArg LDLit.pol (huniqR x hR l hlR hxv)
        have hns : l.pol ≠ .star := fun h => by rw [h] at hp; cases hp
        have hld := ldMerge_only_of_agree (cL := cL) (cR := cR) (piv := piv) (v := l.var)
          (p := l.pol) hns hagg
        have hl_eq : ⟨l.var, l.pol⟩ = l := by cases l; rfl
        exact hl_eq ▸ hld.2 hne (by rwa [hl_eq])

private theorem kbkflq_neg_f_only_axiom {n : Nat} (π : LDQResProof (kbkflqPCNF n)) :
    ∀ j (hj : j < π.steps.length), ∀ m < n,
      ⟨3 * n + 3 + m, .neg⟩ ∈ (π.steps[j]'hj).clause →
      ∃ bU bZ : Bool,
        (∀ l : LDLit, l ∈ (π.steps[j]'hj).clause ↔
          l = ⟨3 * m + 2, if bU then .pos else .neg⟩ ∨
          l = ⟨3 * n + 2, if bZ then .pos else .neg⟩ ∨
          l = ⟨3 * n + 3 + m, .neg⟩) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj m hm hmf
      obtain ⟨hvj, _, _, hvars, _⟩ := kbkflq_proof_step_spec π hj
      let prevJ := (π.steps.take j).map LDStep.clause
      change (π.steps[j]'hj).isValid (kbkflqPCNF n) prevJ = true at hvj
      cases hsj : π.steps[j]'hj with
      | axiomClause raw =>
          try rw [hsj] at hvj hmf
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hmf ⊢
          obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hc_in : raw ∈ kbkflqMatrix n := of_decide_eq_true hmem
          rw [mem_normLDClause_of_nonTaut hnt] at hmf
          have hmem_iff : ∀ l, l ∈ normLDClause (ldClauseFromQClause raw) ↔
              l ∈ ldClauseFromQClause raw := mem_normLDClause_of_nonTaut hnt
          dsimp only [kbkflqMatrix] at hc_in
          rcases List.mem_append.mp hc_in with h123 | hguard
          · rcases List.mem_append.mp h123 with h12 | htail
            · rcases List.mem_append.mp h12 with hroot | hstep
              · obtain rfl := List.mem_singleton.mp hroot
                simp [ldClauseFromQClause, ldLitFromQLit] at hmf
              · obtain ⟨i, hi, hic⟩ := List.mem_flatMap.mp hstep
                have := List.mem_range.mp hi
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hic
                rcases hic with rfl | rfl <;>
                  (rcases List.mem_map.mp hmf with ⟨ql, hql, heq⟩;
                   simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
                   rcases hql with rfl | rfl | rfl | rfl <;>
                   · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this
                     (try cases congrArg LDLit.pol heq); try omega)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
              rcases htail with rfl | rfl <;>
                (rcases List.mem_map.mp hmf with ⟨ql, hql, heq⟩;
                 rcases List.mem_cons.mp hql with rfl | hql1;
                 · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                 · rcases List.mem_cons.mp hql1 with rfl | hft
                   · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                   · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft
                     have := congrArg LDLit.pol heq; cases this)
          · obtain ⟨k, hk, hkc⟩ := List.mem_flatMap.mp hguard
            have hk_lt := List.mem_range.mp hk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkc
            have hk_eq : k = m := by
              rcases List.mem_map.mp hmf with ⟨ql, hql, heq⟩
              rcases hkc with rfl | rfl | rfl | rfl <;>
                (simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
                 rcases hql with rfl | rfl | rfl <;>
                 (have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega))
            subst hk_eq
            rcases hkc with rfl | rfl | rfl | rfl
            · refine ⟨true, true, fun l => ?_⟩
              rw [hmem_iff]; simp [ldClauseFromQClause, ldLitFromQLit]
            · refine ⟨true, false, fun l => ?_⟩
              rw [hmem_iff]; simp [ldClauseFromQClause, ldLitFromQLit]
            · refine ⟨false, true, fun l => ?_⟩
              rw [hmem_iff]; simp [ldLitFromQLit, ldClauseFromQClause]
            · refine ⟨false, false, fun l => ?_⟩
              rw [hmem_iff]; simp [ldClauseFromQClause, ldLitFromQLit]
      | univRed u idx c =>
          try rw [hsj] at hvj hmf
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hmf ⊢
          rcases hg : prevJ[idx]? with _ | c₀ <;> rw [hg] at hvj
          · cases hvj
          · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_true_eq] at hvj
            obtain ⟨⟨hu, hlev⟩, rfl⟩ := hvj
            have hmf₀ := (List.mem_filter.mp hmf).1
            have hi_lt : idx < j := by
              have := (List.getElem?_eq_some_iff.mp hg).1
              simp only [prevJ, List.length_map, List.length_take] at this; omega
            have hc₀_eq : (π.steps[idx]'(by omega)).clause = c₀ := by
              simpa only [prevJ, List.getElem_map, List.getElem_take] using
                (List.getElem?_eq_some_iff.mp hg).2
            have hu_lt : u < 4 * n + 3 := by
              dsimp only [kbkflqPCNF] at hu
              obtain ⟨q, hq⟩ : ∃ q, quantOf (kbkflqPrefix n) u = some q := by
                cases hq' : quantOf (kbkflqPrefix n) u
                · simp [isUnivVar, hq'] at hu
                · exact ⟨_, rfl⟩
              have hmem := mem_vars_of_quantOf_eq_some hq
              rw [kbkflqPrefix_vars_eq, List.mem_range] at hmem; exact hmem
            have hu_le : u ≤ 3 * n + 2 := by
              dsimp only [kbkflqPCNF] at hu
              rw [isUnivVar, quantOf_kbkflqPrefix_eq hu_lt] at hu
              cases hq1 : (decide (u < 3 * n) && (u % 3 == 2)) || (u == 3 * n + 2)
              · simp [hq1] at hu
              · rcases Bool.or_eq_true_iff.mp hq1 with h1 | h2
                · have := of_decide_eq_true (Bool.and_eq_true_iff.mp h1).1; omega
                · have := beq_iff_eq.mp h2; omega
            have hfm_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
              kbkflq_isExist_of_lt (by omega) ⟨fun h => by omega, by omega⟩
            rcases hlev _ hmf₀ with hnot | hlt_lev
            · exfalso; dsimp only [kbkflqPCNF] at hnot
              rw [hfm_ex] at hnot; cases hnot
            · exfalso; dsimp only [kbkflqPCNF] at hlt_lev
              rw [levelOf_kbkflqPrefix (by omega), levelOf_kbkflqPrefix hu_lt] at hlt_lev; omega
      | ldResolve piv iL iR c =>
          try rw [hsj] at hvj hmf
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hmf ⊢
          rcases hL : prevJ[iL]? with _ | cL <;> rw [hL] at hvj
          · cases hvj
          · rcases hR : prevJ[iR]? with _ | cR <;> rw [hR] at hvj
            · cases hvj
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hvj
              obtain ⟨⟨⟨⟨⟨⟨hpiv_ex, hmL⟩, hmR⟩, _⟩, _⟩, _⟩, rfl⟩ := hvj
              obtain ⟨hne, hns, _⟩ := ldMerge_mem_back hmf
              have hiL_lt : iL < j := by
                have := (List.getElem?_eq_some_iff.mp hL).1
                simp only [prevJ, List.length_map, List.length_take] at this; omega
              have hiR_lt : iR < j := by
                have := (List.getElem?_eq_some_iff.mp hR).1
                simp only [prevJ, List.length_map, List.length_take] at this; omega
              have hcL_eq : (π.steps[iL]'(by omega)).clause = cL := by
                simpa only [prevJ, List.getElem_map, List.getElem_take] using
                  (List.getElem?_eq_some_iff.mp hL).2
              have hcR_eq : (π.steps[iR]'(by omega)).clause = cR := by
                simpa only [prevJ, List.getElem_map, List.getElem_take] using
                  (List.getElem?_eq_some_iff.mp hR).2
              exfalso
              rcases hns (fun h => by cases h) with hcLm | hcRm
              · obtain ⟨_, _, hcL_spec⟩ := ih iL hiL_lt (by omega) m hm (hcL_eq.symm ▸ hcLm)
                rw [← hcL_eq] at hmL
                rcases (hcL_spec _).mp hmL with heq | heq | heq
                · have hv : piv = 3 * m + 2 := by simpa using congrArg LDLit.var heq
                  dsimp only [kbkflqPCNF] at hpiv_ex
                  rw [hv, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hm)] at hpiv_ex
                  cases hpiv_ex
                · have hv : piv = 3 * n + 2 := by simpa using congrArg LDLit.var heq
                  dsimp only [kbkflqPCNF] at hpiv_ex
                  rw [hv, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex
                  cases hpiv_ex
                · exact hne (congrArg LDLit.var heq).symm
              · obtain ⟨_, _, hcR_spec⟩ := ih iR hiR_lt (by omega) m hm (hcR_eq.symm ▸ hcRm)
                rw [← hcR_eq] at hmR
                rcases (hcR_spec _).mp hmR with heq | heq | heq
                · have hv : piv = 3 * m + 2 := by simpa using congrArg LDLit.var heq
                  dsimp only [kbkflqPCNF] at hpiv_ex
                  rw [hv, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hm)] at hpiv_ex
                  cases hpiv_ex
                · have hv : piv = 3 * n + 2 := by simpa using congrArg LDLit.var heq
                  dsimp only [kbkflqPCNF] at hpiv_ex
                  rw [hv, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex
                  cases hpiv_ex
                · exact hne (congrArg LDLit.var heq).symm

/-- Unpack step validity data for a `.univRed` step in `kbkflqPCNF n`. -/
theorem kbkflq_univRed_unpack {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    {j u idx : Nat} {c : LDClause} (hj : j < π.steps.length)
    (hsj : π.steps[j]'hj = .univRed u idx c) :
    ∃ (hi : idx < j),
      let c₀ := (π.steps[idx]'(by omega)).clause
      u < 4 * n + 3 ∧ isUnivVar (kbkflqPrefix n) u = true ∧
      ((u < 3 * n ∧ u % 3 = 2) ∨ u = 3 * n + 2) ∧
      c = c₀.filter (fun l => l.var != u) ∧
      (∀ l ∈ c₀, isExistVar (kbkflqPrefix n) l.var = true → l.var < u) := by
  obtain ⟨hvj, _, _, _⟩ := kbkflq_proof_step_spec π hj
  let prevJ := (π.steps.take j).map LDStep.clause
  change (π.steps[j]'hj).isValid (kbkflqPCNF n) prevJ = true at hvj
  rw [hsj] at hvj
  dsimp only [LDStep.isValid] at hvj
  rcases hg : prevJ[idx]? with _ | c₀ <;> rw [hg] at hvj
  · cases hvj
  · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hvj
    obtain ⟨⟨hu, hlev⟩, rfl⟩ := hvj
    dsimp only [kbkflqPCNF] at hu hlev
    have hi_lt : idx < j := by
      have := (List.getElem?_eq_some_iff.mp hg).1
      simp only [prevJ, List.length_map, List.length_take] at this; omega
    have hc₀_eq : (π.steps[idx]'(by omega)).clause = c₀ := by
      simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hg).2
    have hu_lt : u < 4 * n + 3 := by
      obtain ⟨q, hq⟩ : ∃ q, quantOf (kbkflqPrefix n) u = some q := by
        cases hq' : quantOf (kbkflqPrefix n) u
        · simp [isUnivVar, hq'] at hu
        · exact ⟨_, rfl⟩
      have hmem := mem_vars_of_quantOf_eq_some hq
      rw [kbkflqPrefix_vars_eq, List.mem_range] at hmem; exact hmem
    have hu_disj : (u < 3 * n ∧ u % 3 = 2) ∨ u = 3 * n + 2 := by
      rw [isUnivVar, quantOf_kbkflqPrefix_eq hu_lt] at hu
      cases hq1 : (decide (u < 3 * n) && (u % 3 == 2)) || (u == 3 * n + 2)
      · simp [hq1] at hu
      · rcases Bool.or_eq_true_iff.mp hq1 with h1 | h2
        · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
          exact Or.inl ⟨of_decide_eq_true ha, beq_iff_eq.mp hb⟩
        · exact Or.inr (beq_iff_eq.mp h2)
    refine ⟨hi_lt, hu_lt, hu, hu_disj, ?_, fun l hl hex => ?_⟩
    · subst hc₀_eq; rfl
    · subst hc₀_eq
      rcases hlev l hl with hnot | hlt_lev
      · rw [hex] at hnot; cases hnot
      · have hlv := (kbkflq_proof_step_spec π (by omega)).2.2.2.1 l hl
        rwa [levelOf_kbkflqPrefix hlv, levelOf_kbkflqPrefix hu_lt] at hlt_lev

/-- Unpack step validity data for a `.ldResolve` step in `kbkflqPCNF n`. -/
theorem kbkflq_ldResolve_unpack {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    {j piv iL iR : Nat} {c : LDClause} (hj : j < π.steps.length)
    (hsj : π.steps[j]'hj = .ldResolve piv iL iR c) :
    ∃ (hL : iL < j) (hR : iR < j),
      let cL := (π.steps[iL]'(by omega)).clause
      let cR := (π.steps[iR]'(by omega)).clause
      piv < 4 * n + 3 ∧ isExistVar (kbkflqPrefix n) piv = true ∧
      ⟨piv, .pos⟩ ∈ cL ∧ ⟨piv, .neg⟩ ∈ cR ∧
      ldResolveCompat (kbkflqPrefix n) piv cL cR = true ∧
      c = ldMergeClauses cL cR piv := by
  obtain ⟨hvj, _⟩ := kbkflq_proof_step_spec π hj
  let prevJ := (π.steps.take j).map LDStep.clause
  change (π.steps[j]'hj).isValid (kbkflqPCNF n) prevJ = true at hvj
  rw [hsj] at hvj
  dsimp only [LDStep.isValid] at hvj
  rcases hL : prevJ[iL]? with _ | cL <;> rw [hL] at hvj
  · cases hvj
  · rcases hR : prevJ[iR]? with _ | cR <;> rw [hR] at hvj
    · cases hvj
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hvj
      obtain ⟨⟨⟨⟨⟨⟨hpiv_ex, hmL⟩, hmR⟩, _⟩, _⟩, hcompat⟩, rfl⟩ := hvj
      dsimp only [kbkflqPCNF] at hpiv_ex hcompat
      have hiL_lt : iL < j := by
        have := (List.getElem?_eq_some_iff.mp hL).1
        simp only [prevJ, List.length_map, List.length_take] at this; omega
      have hiR_lt : iR < j := by
        have := (List.getElem?_eq_some_iff.mp hR).1
        simp only [prevJ, List.length_map, List.length_take] at this; omega
      have hcL_eq : (π.steps[iL]'(by omega)).clause = cL := by
        simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hL).2
      have hcR_eq : (π.steps[iR]'(by omega)).clause = cR := by
        simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hR).2
      have hpiv_lt : piv < 4 * n + 3 := by
        obtain ⟨q, hq⟩ : ∃ q, quantOf (kbkflqPrefix n) piv = some q := by
          cases hq' : quantOf (kbkflqPrefix n) piv
          · simp [isExistVar, hq'] at hpiv_ex
          · exact ⟨_, rfl⟩
        have hmem := mem_vars_of_quantOf_eq_some hq
        rw [kbkflqPrefix_vars_eq, List.mem_range] at hmem; exact hmem
      refine ⟨hiL_lt, hiR_lt, hpiv_lt, hpiv_ex, ?_, ?_, ?_, ?_⟩
      · rwa [hcL_eq]
      · rwa [hcR_eq]
      · rwa [hcL_eq, hcR_eq]
      · subst hcL_eq; subst hcR_eq; rfl

/-- Every clause containing `¬f_m` contains non-star literals on `u_m` and `z`. -/
theorem kbkflq_neg_f_only_vars {n : Nat} (π : LDQResProof (kbkflqPCNF n))
    {j : Nat} (hj : j < π.steps.length) {m : Nat} (hm : m < n)
    (hmf : ⟨3 * n + 3 + m, .neg⟩ ∈ (π.steps[j]'hj).clause) :
    (∃ pU, pU ≠ .star ∧ ⟨3 * m + 2, pU⟩ ∈ (π.steps[j]'hj).clause) ∧
    (∃ pZ, pZ ≠ .star ∧ ⟨3 * n + 2, pZ⟩ ∈ (π.steps[j]'hj).clause) ∧
    (∀ l ∈ (π.steps[j]'hj).clause,
      l.var = 3 * m + 2 ∨ l.var = 3 * n + 2 ∨ l = ⟨3 * n + 3 + m, .neg⟩) := by
  obtain ⟨bU, bZ, hspec⟩ := kbkflq_neg_f_only_axiom π j hj m hm hmf
  refine ⟨⟨if bU then .pos else .neg, by cases bU <;> simp, (hspec _).mpr (Or.inl rfl)⟩,
    ⟨if bZ then .pos else .neg, by cases bZ <;> simp, (hspec _).mpr (Or.inr (Or.inl rfl))⟩,
    fun l hl => ?_⟩
  rcases (hspec l).mp hl with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Any occurrence of `v ≠ piv` in `cL` or `cR` leaves some polarity of `v` in `ldMergeClauses`. -/
theorem ldMerge_preserves_any_pol {cL cR : LDClause} {piv v : Nat} {p : LDPol}
    (hne : v ≠ piv) (hm : ⟨v, p⟩ ∈ cL ∨ ⟨v, p⟩ ∈ cR) :
    ∃ p', ⟨v, p'⟩ ∈ ldMergeClauses cL cR piv := by
  have hfilt : ⟨v, p⟩ ∈ cL.filter (fun l => l.var != piv) ++
      cR.filter (fun l => l.var != piv) := by
    rcases hm with h | h
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hne⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hne⟩)
  obtain ⟨y, hy, hy_sub⟩ := (normLDClause_spec _).2.1 ⟨v, p⟩ hfilt
  refine ⟨y.pol, ?_⟩
  have hy_eq : ⟨v, y.pol⟩ = y := by
    cases y
    obtain ⟨hv_eq, _⟩ := hy_sub
    dsimp only at hv_eq
    subst hv_eq
    rfl
  simpa only [ldMergeClauses, hy_eq] using hy

/-- Every clause containing `¬d_n` or `¬e_n` covers every index `r < n` with `f_r` or some `u_r` literal. -/
theorem kbkflq_neg_dn_en_cover {n : Nat} (π : LDQResProof (kbkflqPCNF n)) :
    ∀ j (hj : j < π.steps.length),
      (⟨3 * n, .neg⟩ ∈ (π.steps[j]'hj).clause ∨ ⟨3 * n + 1, .neg⟩ ∈ (π.steps[j]'hj).clause) →
      ∀ m < n, ⟨3 * n + 3 + m, .pos⟩ ∈ (π.steps[j]'hj).clause ∨
        ∃ p, ⟨3 * m + 2, p⟩ ∈ (π.steps[j]'hj).clause := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj hde m hm
      obtain ⟨hvj, _⟩ := kbkflq_proof_step_spec π hj
      cases hsj : π.steps[j]'hj with
      | axiomClause raw =>
          try rw [hsj] at hvj hde
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hde ⊢
          obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hc_in : raw ∈ kbkflqMatrix n := of_decide_eq_true hmem
          have hmem_iff := mem_normLDClause_of_nonTaut hnt
          rcases hde with hd | hd <;> rw [hmem_iff] at hd
          · dsimp only [kbkflqMatrix] at hc_in
            rcases List.mem_append.mp hc_in with h123 | hguard
            · rcases List.mem_append.mp h123 with h12 | htail
              · rcases List.mem_append.mp h12 with hroot | hstep
                · obtain rfl := List.mem_singleton.mp hroot
                  simp [ldClauseFromQClause, ldLitFromQLit] at hd
                · obtain ⟨i, hi, hic⟩ := List.mem_flatMap.mp hstep
                  have := List.mem_range.mp hi
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hic
                  rcases hic with rfl | rfl <;>
                    (rcases List.mem_map.mp hd with ⟨ql, hql, heq⟩;
                     simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
                     rcases hql with rfl | rfl | rfl | rfl <;>
                     · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this
                       (try cases congrArg LDLit.pol heq); try omega)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
                rcases htail with rfl | rfl
                · refine Or.inl ((hmem_iff _).mpr (List.mem_map.mpr
                    ⟨⟨3 * n + 3 + m, true⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)), rfl⟩))
                · exfalso
                  rcases List.mem_map.mp hd with ⟨ql, hql, heq⟩
                  rcases List.mem_cons.mp hql with rfl | hql1
                  · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                  · rcases List.mem_cons.mp hql1 with rfl | hft
                    · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
            · obtain ⟨k, _, hkc⟩ := List.mem_flatMap.mp hguard
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hkc
              exfalso
              rcases hkc with rfl | rfl | rfl | rfl <;>
                (rcases List.mem_map.mp hd with ⟨ql, hql, heq⟩;
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
                 rcases hql with rfl | rfl | rfl <;>
                   (have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega))
          · dsimp only [kbkflqMatrix] at hc_in
            rcases List.mem_append.mp hc_in with h123 | hguard
            · rcases List.mem_append.mp h123 with h12 | htail
              · rcases List.mem_append.mp h12 with hroot | hstep
                · obtain rfl := List.mem_singleton.mp hroot
                  simp [ldClauseFromQClause, ldLitFromQLit] at hd
                · obtain ⟨i, hi, hic⟩ := List.mem_flatMap.mp hstep
                  have := List.mem_range.mp hi
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hic
                  rcases hic with rfl | rfl <;>
                    (rcases List.mem_map.mp hd with ⟨ql, hql, heq⟩;
                     simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
                     rcases hql with rfl | rfl | rfl | rfl <;>
                     · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this
                       (try cases congrArg LDLit.pol heq); try omega)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
                rcases htail with rfl | rfl
                · exfalso
                  rcases List.mem_map.mp hd with ⟨ql, hql, heq⟩
                  rcases List.mem_cons.mp hql with rfl | hql1
                  · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                  · rcases List.mem_cons.mp hql1 with rfl | hft
                    · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
                · refine Or.inl ((hmem_iff _).mpr (List.mem_map.mpr
                    ⟨⟨3 * n + 3 + m, true⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)), rfl⟩))
            · obtain ⟨k, _, hkc⟩ := List.mem_flatMap.mp hguard
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hkc
              exfalso
              rcases hkc with rfl | rfl | rfl | rfl <;>
                (rcases List.mem_map.mp hd with ⟨ql, hql, heq⟩;
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
                 rcases hql with rfl | rfl | rfl <;>
                   (have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega))
      | univRed u idx c =>
          obtain ⟨hi, hu_lt, _, hu_disj, hcf, hlev⟩ := kbkflq_univRed_unpack π hj hsj
          rw [hsj] at hde; dsimp only [LDStep.clause] at hde ⊢; rw [hcf] at hde ⊢
          have hde₀ : ⟨3 * n, .neg⟩ ∈ (π.steps[idx]'(by omega)).clause ∨
              ⟨3 * n + 1, .neg⟩ ∈ (π.steps[idx]'(by omega)).clause := by
            rcases hde with h | h
            · exact Or.inl (List.mem_filter.mp h).1
            · exact Or.inr (List.mem_filter.mp h).1
          have hu_gt : 3 * n ≤ u := by
            rcases hde₀ with h | h
            · have hlt := hlev _ h (kbkflq_isExist_of_lt (v := 3 * n) (by omega)
                ⟨fun h => by omega, by omega⟩)
              dsimp only at hlt; omega
            · have hlt := hlev _ h (kbkflq_isExist_of_lt (v := 3 * n + 1) (by omega)
                ⟨fun h => by omega, by omega⟩)
              dsimp only at hlt; omega
          have hu_eq : u = 3 * n + 2 := by
            rcases hu_disj with ⟨hu3, _⟩ | rfl <;> omega
          rcases ih idx hi (by omega) hde₀ m hm with hf | ⟨p, hu⟩
          · exact Or.inl (List.mem_filter.mpr ⟨hf, bne_iff_ne.mpr (by dsimp; omega)⟩)
          · exact Or.inr ⟨p, List.mem_filter.mpr ⟨hu, bne_iff_ne.mpr (by dsimp; omega)⟩⟩
      | ldResolve piv iL iR c =>
          obtain ⟨hL, hR, hpiv_lt, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hj hsj
          rw [hsj] at hde; dsimp only [LDStep.clause] at hde ⊢; rw [hcm] at hde ⊢
          have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
          have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
          have hde_lr : (⟨3 * n, .neg⟩ ∈ (π.steps[iL]'(by omega)).clause ∨
              ⟨3 * n + 1, .neg⟩ ∈ (π.steps[iL]'(by omega)).clause) ∨
              (⟨3 * n, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause ∨
              ⟨3 * n + 1, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause) := by
            rcases hde with hd | he
            · rcases (ldMerge_mem_back hd).2.1 (fun h => by cases h) with h1 | h2
              · exact Or.inl (Or.inl h1)
              · exact Or.inr (Or.inl h2)
            · rcases (ldMerge_mem_back he).2.1 (fun h => by cases h) with h1 | h2
              · exact Or.inl (Or.inr h1)
              · exact Or.inr (Or.inr h2)
          have hpiv_ne_u : 3 * m + 2 ≠ piv := fun heq => by
            have hu := kbkflq_isUniv_of_u hm
            rw [← heq, kbkflq_not_isExist_of_univ hu] at hpiv_ex; cases hpiv_ex
          have hfm_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
            kbkflq_isExist_of_lt (by omega) ⟨fun h => by omega, by omega⟩
          rcases hde_lr with hdeL | hdeR
          · rcases ih iL hL (by omega) hdeL m hm with hf | ⟨p, hu⟩
            · by_cases hpiv_f : piv = 3 * n + 3 + m
              · obtain ⟨⟨pU, _, huR⟩, _⟩ := kbkflq_neg_f_only_vars π (by omega) hm (hpiv_f ▸ hmR)
                exact Or.inr (ldMerge_preserves_any_pol hpiv_ne_u (Or.inr huR))
              · have hne_f : (⟨3 * n + 3 + m, .pos⟩ : LDLit).var ≠ piv := by
                  dsimp; exact fun h => hpiv_f h.symm
                exact Or.inl ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (l := ⟨3 * n + 3 + m, .pos⟩)
                  hne_f (Or.inl hfm_ex)).1.mpr (Or.inl hf))
            · exact Or.inr (ldMerge_preserves_any_pol hpiv_ne_u (Or.inl hu))
          · rcases ih iR hR (by omega) hdeR m hm with hf | ⟨p, hu⟩
            · have hpiv_ne_f : piv ≠ 3 * n + 3 + m := fun hpiv_f => by
                have := congrArg LDLit.pol (huniqR _ hf ⟨3 * n + 3 + m, .neg⟩ (hpiv_f ▸ hmR) rfl); cases this
              have hne_f : (⟨3 * n + 3 + m, .pos⟩ : LDLit).var ≠ piv := by
                dsimp; exact fun h => hpiv_ne_f h.symm
              exact Or.inl ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (l := ⟨3 * n + 3 + m, .pos⟩)
                hne_f (Or.inl hfm_ex)).1.mpr (Or.inr hf))
            · exact Or.inr (ldMerge_preserves_any_pol hpiv_ne_u (Or.inr hu))

/-- Case split on raw matrix clauses of `kbkflqMatrix n`. -/
theorem kbkflq_matrix_cases {n : Nat} {raw : QClause}
    (hmem : raw ∈ kbkflqMatrix n) :
    raw = [⟨0, true⟩, ⟨1, true⟩] ∨
    (∃ i < n,
      raw = [⟨3 * i, false⟩, ⟨3 * i + 2, true⟩, ⟨3 * i + 3, true⟩, ⟨3 * i + 4, true⟩] ∨
      raw = [⟨3 * i + 1, false⟩, ⟨3 * i + 2, false⟩, ⟨3 * i + 3, true⟩, ⟨3 * i + 4, true⟩]) ∨
    (raw = ⟨3 * n, false⟩ :: ⟨3 * n + 2, true⟩ ::
        (List.range n).map (fun m => ⟨3 * n + 3 + m, true⟩) ∨
      raw = ⟨3 * n + 1, false⟩ :: ⟨3 * n + 2, false⟩ ::
        (List.range n).map (fun m => ⟨3 * n + 3 + m, true⟩)) ∨
    (∃ m < n, ∃ bU bZ : Bool, raw = [⟨3 * m + 2, bU⟩, ⟨3 * n + 2, bZ⟩, ⟨3 * n + 3 + m, false⟩]) := by
  dsimp only [kbkflqMatrix] at hmem
  rcases List.mem_append.mp hmem with h123 | hguard
  · rcases List.mem_append.mp h123 with h12 | htail
    · rcases List.mem_append.mp h12 with hroot | hstep
      · exact Or.inl (List.mem_singleton.mp hroot)
      · obtain ⟨i, hi, hic⟩ := List.mem_flatMap.mp hstep
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hic
        exact Or.inr (Or.inl ⟨i, List.mem_range.mp hi, hic⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      exact Or.inr (Or.inr (Or.inl htail))
  · obtain ⟨m, hm, hmc⟩ := List.mem_flatMap.mp hguard
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
    rcases hmc with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨m, List.mem_range.mp hm, true, true, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, List.mem_range.mp hm, true, false, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, List.mem_range.mp hm, false, true, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, List.mem_range.mp hm, false, false, rfl⟩))

/-- Primary `d_s`/`e_s` variable index (`3 * s` or `3 * s + 1`). -/
def lqMainV (s : Nat) (isE : Bool) : Nat :=
  3 * s + if isE then 1 else 0

/-- Partner `e_s`/`d_s` variable index (`3 * s + 1` or `3 * s`). -/
def lqOtherV (s : Nat) (isE : Bool) : Nat :=
  3 * s + if isE then 0 else 1

/-- Structural invariant for clauses containing `¬d_s` or `¬e_s`. -/
theorem kbkflq_neg_de_inv {n : Nat} (π : LDQResProof (kbkflqPCNF n)) :
    ∀ j (hj : j < π.steps.length), ∀ s ≤ n, ∀ isE : Bool,
      ⟨lqMainV s isE, .neg⟩ ∈ (π.steps[j]'hj).clause →
      (∀ s' ≤ n, s' ≠ s →
        ⟨3 * s', .neg⟩ ∉ (π.steps[j]'hj).clause ∧
        ⟨3 * s' + 1, .neg⟩ ∉ (π.steps[j]'hj).clause) ∧
      (∀ l ∈ (π.steps[j]'hj).clause, l.var ≠ lqOtherV s isE) ∧
      (∀ l ∈ (π.steps[j]'hj).clause, l.var < 3 * s →
        ∃ r < s, l.var = 3 * r + 2 ∧ l.pol ≠ .star) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj s hs isE hmain
      obtain ⟨hvj, _⟩ := kbkflq_proof_step_spec π hj
      cases hsj : π.steps[j]'hj with
      | axiomClause raw =>
          try rw [hsj] at hvj hmain
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hmain ⊢
          obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hmem_iff := mem_normLDClause_of_nonTaut hnt
          rw [hmem_iff] at hmain
          have hns_ax : ∀ l ∈ normLDClause (ldClauseFromQClause raw), l.pol ≠ .star := by
            intro l hl
            rcases List.mem_map.mp ((hmem_iff l).mp hl) with ⟨ql, _, rfl⟩
            exact ldLitFromQLit_ne_star ql
          rcases kbkflq_matrix_cases (of_decide_eq_true hmem) with
              rfl | ⟨i, hi, hic⟩ | htail | ⟨m, _, bU, bZ, rfl⟩
          · simp [ldClauseFromQClause, ldLitFromQLit] at hmain
          · rcases hic with rfl | rfl
            · rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
              rcases hql with rfl | rfl | rfl | rfl
              · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                have hsi : s = i ∧ isE = false := by
                  cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                obtain ⟨rfl, rfl⟩ := hsi
                refine ⟨fun s' _ hne => ⟨fun h1 => ?_, fun h2 => ?_⟩, fun l hl hlv => ?_,
                  fun l hl hlt => ?_⟩
                · rw [hmem_iff] at h1; rcases List.mem_map.mp h1 with ⟨ql1, hql1, heq1⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql1
                  rcases hql1 with rfl | rfl | rfl | rfl
                  · have := congrArg LDLit.var heq1; dsimp [ldLitFromQLit] at this; omega
                  · cases congrArg LDLit.pol heq1
                  · cases congrArg LDLit.pol heq1
                  · cases congrArg LDLit.pol heq1
                · rw [hmem_iff] at h2; rcases List.mem_map.mp h2 with ⟨ql2, hql2, heq2⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql2
                  rcases hql2 with rfl | rfl | rfl | rfl <;>
                    (have := congrArg LDLit.var heq2; dsimp [ldLitFromQLit] at this;
                     (try cases congrArg LDLit.pol heq2); try omega)
                · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql3, hql3, rfl⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql3
                  rcases hql3 with rfl | rfl | rfl | rfl <;>
                    (dsimp [ldLitFromQLit, lqOtherV] at hlv; omega)
                · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql4, hql4, rfl⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql4
                  rcases hql4 with rfl | rfl | rfl | rfl <;> (dsimp [ldLitFromQLit] at hlt; omega)
              · cases congrArg LDLit.pol heq
              · cases congrArg LDLit.pol heq
              · cases congrArg LDLit.pol heq
            · rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
              rcases hql with rfl | rfl | rfl | rfl
              · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                have hsi : s = i ∧ isE = true := by
                  cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                obtain ⟨rfl, rfl⟩ := hsi
                refine ⟨fun s' _ hne => ⟨fun h1 => ?_, fun h2 => ?_⟩, fun l hl hlv => ?_,
                  fun l hl hlt => ?_⟩
                · rw [hmem_iff] at h1; rcases List.mem_map.mp h1 with ⟨ql1, hql1, heq1⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql1
                  rcases hql1 with rfl | rfl | rfl | rfl <;>
                    (have := congrArg LDLit.var heq1; dsimp [ldLitFromQLit] at this;
                     (try cases congrArg LDLit.pol heq1); try omega)
                · rw [hmem_iff] at h2; rcases List.mem_map.mp h2 with ⟨ql2, hql2, heq2⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql2
                  rcases hql2 with rfl | rfl | rfl | rfl <;>
                    (have := congrArg LDLit.var heq2; dsimp [ldLitFromQLit] at this;
                     (try cases congrArg LDLit.pol heq2); try omega)
                · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql3, hql3, rfl⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql3
                  rcases hql3 with rfl | rfl | rfl | rfl <;>
                    (dsimp [ldLitFromQLit, lqOtherV] at hlv; omega)
                · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql4, hql4, rfl⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hql4
                  rcases hql4 with rfl | rfl | rfl | rfl <;> (dsimp [ldLitFromQLit] at hlt; omega)
              · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at this
                cases isE <;> simp at this <;> omega
              · cases congrArg LDLit.pol heq
              · cases congrArg LDLit.pol heq
          · rcases htail with rfl | rfl
            · have hs_eq : s = n ∧ isE = false := by
                rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq
                  dsimp [ldLitFromQLit, lqMainV] at hv
                  cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · cases congrArg LDLit.pol heq
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              obtain ⟨rfl, rfl⟩ := hs_eq
              refine ⟨fun s' hs' hne => ⟨fun h1 => ?_, fun h2 => ?_⟩, fun l hl hlv => ?_,
                fun l hl hlt => ?_⟩
              · rw [hmem_iff] at h1; rcases List.mem_map.mp h1 with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at hv; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · cases congrArg LDLit.pol heq
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              · rw [hmem_iff] at h2; rcases List.mem_map.mp h2 with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at hv; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · cases congrArg LDLit.pol heq
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · dsimp [ldLitFromQLit, lqOtherV] at hlv; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · dsimp [ldLitFromQLit, lqOtherV] at hlv; omega
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft
                    dsimp [ldLitFromQLit, lqOtherV] at hlv; omega
              · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · dsimp [ldLitFromQLit] at hlt; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · dsimp [ldLitFromQLit] at hlt; omega
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; dsimp [ldLitFromQLit] at hlt; omega
            · have hs_eq : s = n ∧ isE = true := by
                rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq
                  dsimp [ldLitFromQLit, lqMainV] at hv
                  cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · have hv := congrArg LDLit.var heq
                    dsimp [ldLitFromQLit, lqMainV] at hv
                    cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              obtain ⟨rfl, rfl⟩ := hs_eq
              refine ⟨fun s' hs' hne => ⟨fun h1 => ?_, fun h2 => ?_⟩, fun l hl hlv => ?_,
                fun l hl hlt => ?_⟩
              · rw [hmem_iff] at h1; rcases List.mem_map.mp h1 with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at hv; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at hv; omega
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              · rw [hmem_iff] at h2; rcases List.mem_map.mp h2 with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at hv; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at hv; omega
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · dsimp [ldLitFromQLit, lqOtherV] at hlv; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · dsimp [ldLitFromQLit, lqOtherV] at hlv; omega
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft
                    dsimp [ldLitFromQLit, lqOtherV] at hlv; omega
              · rw [hmem_iff] at hl; rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · dsimp [ldLitFromQLit] at hlt; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · dsimp [ldLitFromQLit] at hlt; omega
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; dsimp [ldLitFromQLit] at hlt; omega
          · rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
            rcases hql with rfl | rfl | rfl <;>
              (have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv;
               cases isE <;> dsimp at hv <;> omega)
      | univRed u idx c =>
          obtain ⟨hi, _, _, _, hcf, _⟩ := kbkflq_univRed_unpack π hj hsj
          rw [hsj] at hmain; dsimp only [LDStep.clause] at hmain ⊢; rw [hcf] at hmain ⊢
          have hmain₀ := (List.mem_filter.mp hmain).1
          obtain ⟨ih1, ih2, ih3⟩ := ih idx hi (by omega) s hs isE hmain₀
          refine ⟨fun s' hs' hne => ?_, fun l hl => ih2 l (List.mem_filter.mp hl).1,
            fun l hl => ih3 l (List.mem_filter.mp hl).1⟩
          obtain ⟨ha, hb⟩ := ih1 s' hs' hne
          exact ⟨fun h => ha (List.mem_filter.mp h).1, fun h => hb (List.mem_filter.mp h).1⟩
      | ldResolve piv iL iR c =>
          obtain ⟨hL, hR, hpiv_lt, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hj hsj
          rw [hsj] at hmain; dsimp only [LDStep.clause] at hmain ⊢; rw [hcm] at hmain ⊢
          have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
          have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
          have hmain_lr := (ldMerge_mem_back hmain).2.1 (fun h => by cases h)
          have hmain_L : ⟨lqMainV s isE, .neg⟩ ∈ (π.steps[iL]'(by omega)).clause := by
            rcases hmain_lr with h | h
            · exact h
            · exfalso
              obtain ⟨ihR1, ihR2, ihR3⟩ := ih iR hR (by omega) s hs isE h
              by_cases hpiv_lt_s : piv < 3 * s
              · obtain ⟨r, _, hr_eq, _⟩ := ihR3 _ hmR hpiv_lt_s
                have hu := kbkflq_isUniv_of_u (by omega : r < n)
                have hpe : piv = 3 * r + 2 := hr_eq
                rw [hpe, kbkflq_not_isExist_of_univ hu] at hpiv_ex; cases hpiv_ex
              · by_cases hpiv_eq_m : piv = lqMainV s isE
                · exact (mem_ldMerge_var_in hmain).1 hpiv_eq_m.symm
                · by_cases hpiv_eq_o : piv = lqOtherV s isE
                  · exact ihR2 _ hmR hpiv_eq_o
                  · by_cases hpiv_u : piv = 3 * s + 2
                    · have hu : isUnivVar (kbkflqPrefix n) piv = true := by
                        by_cases hs_lt : s < n
                        · simpa [hpiv_u] using kbkflq_isUniv_of_u hs_lt
                        · have hsn : s = n := by omega
                          rw [hsn] at hpiv_u; simpa [hpiv_u] using kbkflq_isUniv_z n
                      rw [kbkflq_not_isExist_of_univ hu] at hpiv_ex; cases hpiv_ex
                    · by_cases hpiv_f : 3 * n + 3 ≤ piv
                      · have hm_lt : piv - (3 * n + 3) < n := by omega
                        have heq_f : piv = 3 * n + 3 + (piv - (3 * n + 3)) := by omega
                        obtain ⟨_, _, hvars⟩ := kbkflq_neg_f_only_vars π (by omega) hm_lt (heq_f ▸ hmR)
                        rcases hvars _ h with hv | hv | hv
                        · dsimp [lqMainV] at hv; cases isE <;> simp at hv <;> omega
                        · dsimp [lqMainV] at hv; cases isE <;> simp at hv <;> omega
                        · have hv' := congrArg LDLit.var hv; dsimp [lqMainV] at hv'
                          cases isE <;> simp at hv' <;> omega
                      · have hpiv_lo : 3 * s + 3 ≤ piv := by
                          dsimp [lqMainV, lqOtherV] at hpiv_eq_m hpiv_eq_o
                          cases isE <;> simp at hpiv_eq_m hpiv_eq_o <;> omega
                        have hs0_le : piv / 3 ≤ n := by omega
                        have hs0_ne : piv / 3 ≠ s := by omega
                        have hnot := ihR1 (piv / 3) hs0_le hs0_ne
                        rcases (by omega : piv = 3 * (piv / 3) ∨ piv = 3 * (piv / 3) + 1 ∨
                            piv = 3 * (piv / 3) + 2) with h0 | h1 | h2
                        · exact hnot.1 (h0 ▸ hmR)
                        · exact hnot.2 (h1 ▸ hmR)
                        · have hu : isUnivVar (kbkflqPrefix n) piv = true := by
                            by_cases hpz : piv / 3 < n
                            · rw [h2]; exact kbkflq_isUniv_of_u hpz
                            · have hpe : piv = 3 * n + 2 := by omega
                              rw [hpe]; exact kbkflq_isUniv_z n
                          rw [kbkflq_not_isExist_of_univ hu] at hpiv_ex; cases hpiv_ex
          obtain ⟨ihL1, ihL2, ihL3⟩ := ih iL hL (by omega) s hs isE hmain_L
          have hpiv_ge : 3 * s + 3 ≤ piv := by
            by_contra hlt_p
            have hlt' : piv < 3 * s + 3 := by omega
            by_cases hp1 : piv < 3 * s
            · obtain ⟨r, _, hr_eq, _⟩ := ihL3 _ hmL hp1
              have hu := kbkflq_isUniv_of_u (by omega : r < n)
              have hpe : piv = 3 * r + 2 := hr_eq
              rw [hpe, kbkflq_not_isExist_of_univ hu] at hpiv_ex; cases hpiv_ex
            · by_cases hpm : piv = lqMainV s isE
              · exact (mem_ldMerge_var_in hmain).1 hpm.symm
              · by_cases hpo : piv = lqOtherV s isE
                · exact ihL2 _ hmL hpo
                · have hpu : piv = 3 * s + 2 := by
                    dsimp [lqMainV, lqOtherV] at hpm hpo
                    cases isE <;> simp at hpm hpo <;> omega
                  have hu : isUnivVar (kbkflqPrefix n) piv = true := by
                    by_cases hsn : s < n
                    · simpa [hpu] using kbkflq_isUniv_of_u hsn
                    · have hsn' : s = n := by omega
                      rw [hsn'] at hpu; simpa [hpu] using kbkflq_isUniv_z n
                  rw [kbkflq_not_isExist_of_univ hu] at hpiv_ex; cases hpiv_ex
          have hpiv_mod2 : ¬(3 * n + 3 ≤ piv) → piv % 3 ≠ 2 := fun hnf hm2 => by
            have hu : isUnivVar (kbkflqPrefix n) piv = true := by
              by_cases hpz : piv / 3 < n
              · have hpe : piv = 3 * (piv / 3) + 2 := by omega
                rw [hpe]; exact kbkflq_isUniv_of_u hpz
              · have hpe : piv = 3 * n + 2 := by omega
                rw [hpe]; exact kbkflq_isUniv_z n
            rw [kbkflq_not_isExist_of_univ hu] at hpiv_ex; cases hpiv_ex
          refine ⟨fun s' hs' hne => ⟨fun h1 => ?_, fun h2 => ?_⟩, fun l hl => ?_, fun l hl hlt => ?_⟩
          · rcases (ldMerge_mem_back h1).2.1 (fun h => by cases h) with hL1 | hR1
            · exact (ihL1 s' hs' hne).1 hL1
            · by_cases hpiv_f : 3 * n + 3 ≤ piv
              · have hm_lt : piv - (3 * n + 3) < n := by omega
                have heq_f : piv = 3 * n + 3 + (piv - (3 * n + 3)) := by omega
                obtain ⟨_, _, hvars⟩ := kbkflq_neg_f_only_vars π (by omega) hm_lt (heq_f ▸ hmR)
                rcases hvars _ hR1 with hv | hv | hv
                · dsimp at hv; omega
                · dsimp at hv; omega
                · have hv' := congrArg LDLit.var hv; dsimp only at hv'; omega
              · have hpiv_m2 := hpiv_mod2 hpiv_f
                have hs0_le : piv / 3 ≤ n := by omega
                have hs0_main : piv = lqMainV (piv / 3) (piv % 3 == 1) := by
                  dsimp [lqMainV]; cases hpm : (piv % 3 == 1)
                  · have : piv % 3 = 0 := by have := ne_of_beq_false hpm; omega
                    simp; omega
                  · have : piv % 3 = 1 := beq_iff_eq.mp hpm
                    simp; omega
                obtain ⟨ihR1, ihR2, _⟩ := ih iR hR (by omega) (piv / 3) hs0_le (piv % 3 == 1)
                  (hs0_main ▸ hmR)
                by_cases hss0 : s' = piv / 3
                · subst hss0
                  by_cases hm3 : piv % 3 = 0
                  · exact (mem_ldMerge_var_in h1).1 (by dsimp; omega)
                  · have ht : (piv % 3 == 1) = true := beq_iff_eq.mpr (by omega)
                    rw [ht] at ihR2; exact ihR2 _ hR1 (by dsimp [lqOtherV])
                · exact (ihR1 s' hs' hss0).1 hR1
          · rcases (ldMerge_mem_back h2).2.1 (fun h => by cases h) with hL2 | hR2
            · exact (ihL1 s' hs' hne).2 hL2
            · by_cases hpiv_f : 3 * n + 3 ≤ piv
              · have hm_lt : piv - (3 * n + 3) < n := by omega
                have heq_f : piv = 3 * n + 3 + (piv - (3 * n + 3)) := by omega
                obtain ⟨_, _, hvars⟩ := kbkflq_neg_f_only_vars π (by omega) hm_lt (heq_f ▸ hmR)
                rcases hvars _ hR2 with hv | hv | hv
                · dsimp at hv; omega
                · dsimp at hv; omega
                · have hv' := congrArg LDLit.var hv; dsimp only at hv'; omega
              · have hpiv_m2 := hpiv_mod2 hpiv_f
                have hs0_le : piv / 3 ≤ n := by omega
                have hs0_main : piv = lqMainV (piv / 3) (piv % 3 == 1) := by
                  dsimp [lqMainV]; cases hpm : (piv % 3 == 1)
                  · have : piv % 3 = 0 := by have := ne_of_beq_false hpm; omega
                    simp; omega
                  · have : piv % 3 = 1 := beq_iff_eq.mp hpm
                    simp; omega
                obtain ⟨ihR1, ihR2, _⟩ := ih iR hR (by omega) (piv / 3) hs0_le (piv % 3 == 1)
                  (hs0_main ▸ hmR)
                by_cases hss0 : s' = piv / 3
                · subst hss0
                  by_cases hm3 : piv % 3 = 1
                  · exact (mem_ldMerge_var_in h2).1 (by dsimp; omega)
                  · have ht : (piv % 3 == 1) = false := beq_false_of_ne hm3
                    rw [ht] at ihR2; exact ihR2 _ hR2 (by dsimp [lqOtherV])
                · exact (ihR1 s' hs' hss0).2 hR2
          · intro hlo
            have hne_p : l.var ≠ piv := by
              rw [hlo]; dsimp [lqOtherV]; cases isE <;> simp <;> omega
            have hlv_lt : l.var < 4 * n + 3 := (kbkflq_proof_step_spec π hj).2.2.2.1 l (by rw [hsj, hcm]; exact hl)
            have hcond : levelOf (kbkflqPrefix n) l.var < levelOf (kbkflqPrefix n) piv := by
              rw [levelOf_kbkflqPrefix hlv_lt, levelOf_kbkflqPrefix hpiv_lt]
              dsimp [lqOtherV] at hlo; cases isE <;> simp at hlo <;> omega
            have hl_lr := (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_p (Or.inr hcond)).1.mp hl
            rcases hl_lr with hL1 | hR1
            · exact ihL2 l hL1 hlo
            · by_cases hpiv_f : 3 * n + 3 ≤ piv
              · have hm_lt : piv - (3 * n + 3) < n := by omega
                have heq_f : piv = 3 * n + 3 + (piv - (3 * n + 3)) := by omega
                obtain ⟨_, _, hvars⟩ := kbkflq_neg_f_only_vars π (by omega) hm_lt (heq_f ▸ hmR)
                rcases hvars l hR1 with hv | hv | hv
                · dsimp [lqOtherV] at hlo; cases isE <;> simp at hlo <;> omega
                · dsimp [lqOtherV] at hlo; cases isE <;> simp at hlo <;> omega
                · have hv' := congrArg LDLit.var hv; dsimp only at hv'
                  dsimp [lqOtherV] at hlo; cases isE <;> simp at hlo <;> omega
              · have hpiv_m2 := hpiv_mod2 hpiv_f
                have hs0_le : piv / 3 ≤ n := by omega
                have hs0_main : piv = lqMainV (piv / 3) (piv % 3 == 1) := by
                  dsimp [lqMainV]; cases hpm : (piv % 3 == 1)
                  · have : piv % 3 = 0 := by have := ne_of_beq_false hpm; omega
                    simp; omega
                  · have : piv % 3 = 1 := beq_iff_eq.mp hpm
                    simp; omega
                obtain ⟨_, _, ihR3⟩ := ih iR hR (by omega) (piv / 3) hs0_le (piv % 3 == 1)
                  (hs0_main ▸ hmR)
                have hlt_s0 : l.var < 3 * (piv / 3) := by
                  dsimp [lqOtherV] at hlo; cases isE <;> simp at hlo <;> omega
                obtain ⟨r, _, hr_eq, _⟩ := ihR3 l hR1 hlt_s0
                dsimp [lqOtherV] at hlo; cases isE <;> simp at hlo <;> omega
          · have hne_p : l.var ≠ piv := by omega
            have hlv_lt : l.var < 4 * n + 3 := (kbkflq_proof_step_spec π hj).2.2.2.1 l (by rw [hsj, hcm]; exact hl)
            have hcond : levelOf (kbkflqPrefix n) l.var < levelOf (kbkflqPrefix n) piv := by
              rw [levelOf_kbkflqPrefix hlv_lt, levelOf_kbkflqPrefix hpiv_lt]; omega
            have hl_lr := (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_p (Or.inr hcond)).1.mp hl
            rcases hl_lr with hL1 | hR1
            · exact ihL3 l hL1 hlt
            · by_cases hpiv_f : 3 * n + 3 ≤ piv
              · have hm_lt : piv - (3 * n + 3) < n := by omega
                have heq_f : piv = 3 * n + 3 + (piv - (3 * n + 3)) := by omega
                obtain ⟨⟨pU, hpU_ns, hpU_mem⟩, ⟨pZ, _, _⟩, hvars⟩ :=
                  kbkflq_neg_f_only_vars π (by omega) hm_lt (heq_f ▸ hmR)
                rcases hvars l hR1 with hv | hv | hv
                · have hr_lt : piv - (3 * n + 3) < s := by omega
                  refine ⟨piv - (3 * n + 3), hr_lt, hv, ?_⟩
                  intro hst
                  have heq_u := huniqR l hR1 _ hpU_mem hv
                  rw [heq_u] at hst; exact hpU_ns hst
                · omega
                · have hv' := congrArg LDLit.var hv; dsimp only at hv'; omega
              · have hpiv_m2 := hpiv_mod2 hpiv_f
                have hs0_le : piv / 3 ≤ n := by omega
                have hs0_main : piv = lqMainV (piv / 3) (piv % 3 == 1) := by
                  dsimp [lqMainV]; cases hpm : (piv % 3 == 1)
                  · have : piv % 3 = 0 := by have := ne_of_beq_false hpm; omega
                    simp; omega
                  · have : piv % 3 = 1 := beq_iff_eq.mp hpm
                    simp; omega
                obtain ⟨_, _, ihR3⟩ := ih iR hR (by omega) (piv / 3) hs0_le (piv % 3 == 1)
                  (hs0_main ▸ hmR)
                have hlt_s0 : l.var < 3 * (piv / 3) := by omega
                obtain ⟨r, _, hr_eq, hns⟩ := ihR3 l hR1 hlt_s0
                exact ⟨r, by omega, hr_eq, hns⟩

/-- Clauses containing `¬d_n` or `¬e_n` carry non-star `z` whenever an `f_r` literal is present. -/
theorem kbkflq_neg_dn_en_has_z {n : Nat} (π : LDQResProof (kbkflqPCNF n)) :
    ∀ j (hj : j < π.steps.length), ∀ isE : Bool,
      let zPol : LDPol := if isE then .neg else .pos
      ⟨lqMainV n isE, .neg⟩ ∈ (π.steps[j]'hj).clause →
      (∀ p, ⟨3 * n + 2, p⟩ ∈ (π.steps[j]'hj).clause → p = zPol) ∧
      ((∃ m < n, ⟨3 * n + 3 + m, .pos⟩ ∈ (π.steps[j]'hj).clause) →
        ⟨3 * n + 2, zPol⟩ ∈ (π.steps[j]'hj).clause) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj isE zPol hmain
      obtain ⟨hvj, _⟩ := kbkflq_proof_step_spec π hj
      cases hsj : π.steps[j]'hj with
      | axiomClause raw =>
          try rw [hsj] at hvj hmain
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hmain ⊢
          obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hmem_iff := mem_normLDClause_of_nonTaut hnt
          rw [hmem_iff] at hmain
          rcases kbkflq_matrix_cases (of_decide_eq_true hmem) with
              rfl | ⟨i, hi, hic⟩ | htail | ⟨m, _, bU, bZ, rfl⟩
          · simp [ldClauseFromQClause, ldLitFromQLit] at hmain
          · rcases hic with rfl | rfl <;>
              (rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩;
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
               rcases hql with rfl | rfl | rfl | rfl <;>
                 (have := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at this;
                  (try cases congrArg LDLit.pol heq); (try (cases isE <;> simp at this <;> omega))))
          · rcases htail with rfl | rfl
            · have hisE : isE = false := by
                rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                  cases isE
                  · simp at hv; rfl
                  · simp at hv
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · cases congrArg LDLit.pol heq
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              subst hisE
              refine ⟨fun p hp => ?_, fun _ => ?_⟩
              · rw [hmem_iff] at hp; rcases List.mem_map.mp hp with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · exact (congrArg LDLit.pol heq).symm
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft
                    have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
              · exact (hmem_iff _).mpr (List.mem_map.mpr
                  ⟨⟨3 * n + 2, true⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
            · have hisE : isE = true := by
                rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                  cases isE
                  · simp at hv
                  · simp at hv; rfl
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at this
                    cases isE <;> simp at this
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases congrArg LDLit.pol heq
              subst hisE
              refine ⟨fun p hp => ?_, fun _ => ?_⟩
              · rw [hmem_iff] at hp; rcases List.mem_map.mp hp with ⟨ql, hql, heq⟩
                rcases List.mem_cons.mp hql with rfl | hql1
                · have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
                · rcases List.mem_cons.mp hql1 with rfl | hft
                  · exact (congrArg LDLit.pol heq).symm
                  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft
                    have := congrArg LDLit.var heq; dsimp [ldLitFromQLit] at this; omega
              · exact (hmem_iff _).mpr (List.mem_map.mpr
                  ⟨⟨3 * n + 2, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
          · rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
            rcases hql with rfl | rfl | rfl <;>
              (have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv;
               cases isE <;> simp at hv <;> omega)
      | univRed u idx c =>
          obtain ⟨hi, _, _, hu_disj, hcf, hlev⟩ := kbkflq_univRed_unpack π hj hsj
          rw [hsj] at hmain; dsimp only [LDStep.clause] at hmain ⊢; rw [hcf] at hmain ⊢
          have hmain₀ := (List.mem_filter.mp hmain).1
          obtain ⟨ih1, _⟩ := ih idx hi (by omega) isE hmain₀
          refine ⟨fun p hp => ih1 p (List.mem_filter.mp hp).1, fun ⟨m, hm, hfm⟩ => ?_⟩
          exfalso
          have hfm₀ := (List.mem_filter.mp hfm).1
          have hex_fm := kbkflq_isExist_of_lt (by omega : 3 * n + 3 + m < 4 * n + 3)
            ⟨fun h => by omega, by omega⟩
          have hlt := hlev _ hfm₀ hex_fm
          dsimp only at hlt
          rcases hu_disj with ⟨hu3, _⟩ | rfl <;> omega
      | ldResolve piv iL iR c =>
          obtain ⟨hL, hR, hpiv_lt, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hj hsj
          rw [hsj] at hmain; dsimp only [LDStep.clause] at hmain ⊢; rw [hcm] at hmain ⊢
          have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
          have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
          have hmain_lr := (ldMerge_mem_back hmain).2.1 (fun h => by cases h)
          have hmain_L : ⟨lqMainV n isE, .neg⟩ ∈ (π.steps[iL]'(by omega)).clause := by
            rcases hmain_lr with h | h
            · exact h
            · exfalso
              obtain ⟨ihR1, ihR2, ihR3⟩ := kbkflq_neg_de_inv π iR (by omega) n (Nat.le_refl _) isE h
              by_cases hpiv_lt_n : piv < 3 * n
              · obtain ⟨r, _, hr_eq, _⟩ := ihR3 _ hmR hpiv_lt_n
                have hpe : piv = 3 * r + 2 := hr_eq
                rw [hpe, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u (by omega : r < n))] at hpiv_ex
                cases hpiv_ex
              · by_cases hpiv_m : piv = lqMainV n isE
                · exact (mem_ldMerge_var_in hmain).1 hpiv_m.symm
                · by_cases hpiv_o : piv = lqOtherV n isE
                  · exact ihR2 _ hmR hpiv_o
                  · by_cases hpiv_z : piv = 3 * n + 2
                    · rw [hpiv_z, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex
                      cases hpiv_ex
                    · have hpiv_f : 3 * n + 3 ≤ piv := by
                        dsimp [lqMainV, lqOtherV] at hpiv_m hpiv_o
                        cases isE <;> simp at hpiv_m hpiv_o <;> omega
                      have hm_lt : piv - (3 * n + 3) < n := by omega
                      have heq_f : piv = 3 * n + 3 + (piv - (3 * n + 3)) := by omega
                      obtain ⟨_, _, hvars⟩ := kbkflq_neg_f_only_vars π (by omega) hm_lt (heq_f ▸ hmR)
                      rcases hvars _ h with hv | hv | hv
                      · dsimp [lqMainV] at hv; cases isE <;> simp at hv <;> omega
                      · dsimp [lqMainV] at hv; cases isE <;> simp at hv
                      · have hv' := congrArg LDLit.var hv; dsimp [lqMainV] at hv'
                        cases isE <;> simp at hv' <;> omega
          obtain ⟨ihL1, ihL2, ihL3⟩ := kbkflq_neg_de_inv π iL (by omega) n (Nat.le_refl _) isE hmain_L
          have hpiv_f : 3 * n + 3 ≤ piv := by
            by_contra hlt_p
            by_cases hp1 : piv < 3 * n
            · obtain ⟨r, _, hr_eq, _⟩ := ihL3 _ hmL hp1
              have hpe : piv = 3 * r + 2 := hr_eq
              rw [hpe, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u (by omega : r < n))] at hpiv_ex
              cases hpiv_ex
            · by_cases hpm : piv = lqMainV n isE
              · exact (mem_ldMerge_var_in hmain).1 hpm.symm
              · by_cases hpo : piv = lqOtherV n isE
                · exact ihL2 _ hmL hpo
                · have hpz : piv = 3 * n + 2 := by
                    dsimp [lqMainV, lqOtherV] at hpm hpo
                    cases isE <;> simp at hpm hpo <;> omega
                  rw [hpz, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex
                  cases hpiv_ex
          have hm0_lt : piv - (3 * n + 3) < n := by omega
          have hz_inL : ⟨3 * n + 2, zPol⟩ ∈ (π.steps[iL]'(by omega)).clause :=
            (ih iL hL (by omega) isE hmain_L).2 ⟨piv - (3 * n + 3), hm0_lt, by
              have : 3 * n + 3 + (piv - (3 * n + 3)) = piv := by omega
              rw [this]; exact hmL⟩
          have hne_z : (⟨3 * n + 2, zPol⟩ : LDLit).var ≠ piv := by dsimp; omega
          have hcond_z : levelOf (kbkflqPrefix n) (3 * n + 2) < levelOf (kbkflqPrefix n) piv := by
            rw [levelOf_kbkflqPrefix (by omega), levelOf_kbkflqPrefix hpiv_lt]; omega
          have hz_in : ⟨3 * n + 2, zPol⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
              (π.steps[iR]'(by omega)).clause piv :=
            (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_z
              (Or.inr (by simpa using hcond_z))).1.mpr (Or.inl hz_inL)
          refine ⟨fun p hp => ?_, fun _ => hz_in⟩
          have hp_lr := (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (by dsimp; omega)
            (Or.inr (by simpa using hcond_z))).1.mp hp
          rcases hp_lr with hpL | hpR
          · exact (ih iL hL (by omega) isE hmain_L).1 p hpL
          · exact (kbkflq_ldResolveCompat_lt_agree hcompat hz_inL hpR rfl (by dsimp; omega)
              (Or.inr (by simpa using hcond_z))).2.2.symm

private theorem kbkflq_pos_dn_en_cover {n : Nat} (π : LDQResProof (kbkflqPCNF n)) :
    ∀ j (hj : j < π.steps.length), ∀ isE : Bool,
      ⟨lqMainV n isE, .pos⟩ ∈ (π.steps[j]'hj).clause →
      ⟨lqOtherV n isE, .pos⟩ ∉ (π.steps[j]'hj).clause →
      ∀ m < n, (∃ p, ⟨3 * m + 2, p⟩ ∈ (π.steps[j]'hj).clause) ∨
        ⟨3 * n + 3 + m, .pos⟩ ∈ (π.steps[j]'hj).clause := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj isE hmain hno_other m hm
      obtain ⟨hvj, _⟩ := kbkflq_proof_step_spec π hj
      cases hsj : π.steps[j]'hj with
      | axiomClause raw =>
          try rw [hsj] at hvj hmain hno_other
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hmain hno_other
          obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hmem_iff := mem_normLDClause_of_nonTaut hnt
          rw [hmem_iff] at hmain hno_other
          rcases kbkflq_matrix_cases (of_decide_eq_true hmem) with
              rfl | ⟨i, hi, hic⟩ | htail | ⟨k, _, bU, bZ, rfl⟩
          · exfalso; rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
            rcases hql with rfl | rfl <;>
              (have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv;
               cases isE <;> dsimp at hv <;> omega)
          · exfalso; rcases hic with rfl | rfl <;>
              (rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩;
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
               rcases hql with rfl | rfl | rfl | rfl
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 cases isE <;> simp at hv <;> omega
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 (try cases congrArg LDLit.pol heq); (try (cases isE <;> simp at hv <;> omega))
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 have hsi : i + 1 = n ∧ isE = false := by
                   cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                 obtain ⟨hn_eq, rfl⟩ := hsi
                 exact hno_other (List.mem_map.mpr
                   ⟨⟨3 * (i + 1) + 1, true⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                     (List.mem_cons_of_mem _ List.mem_cons_self)), by
                     simp [ldLitFromQLit, lqOtherV, hn_eq]⟩)
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 have hsi : i + 1 = n ∧ isE = true := by
                   cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                 obtain ⟨hn_eq, rfl⟩ := hsi
                 exact hno_other (List.mem_map.mpr
                   ⟨⟨3 * (i + 1), true⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                     List.mem_cons_self), by simp [ldLitFromQLit, lqOtherV, hn_eq]⟩))
          · exfalso; rcases htail with rfl | rfl <;>
              (rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩;
               rcases List.mem_cons.mp hql with rfl | hql1;
               · cases congrArg LDLit.pol heq
               · rcases List.mem_cons.mp hql1 with rfl | hft;
                 · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                   cases isE <;> simp at hv
                 · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft
                   have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                   cases isE <;> simp at hv <;> omega)
          · exfalso; rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
            rcases hql with rfl | rfl | rfl <;>
              (have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv;
               cases isE <;> simp at hv <;> omega)
      | univRed u idx c =>
          obtain ⟨hi, _, _, hu_disj, hcf, hlev⟩ := kbkflq_univRed_unpack π hj hsj
          rw [hsj] at hmain hno_other
          dsimp only [LDStep.clause] at hmain hno_other ⊢
          rw [hcf] at hmain hno_other ⊢
          have hmain₀ := (List.mem_filter.mp hmain).1
          have hex_m := kbkflq_isExist_of_lt (n := n) (v := lqMainV n isE) (by
              dsimp [lqMainV]; cases isE <;> simp <;> omega)
            ⟨fun h => by dsimp [lqMainV] at h; cases isE <;> simp at h,
             by dsimp [lqMainV]; cases isE <;> simp⟩
          have hu_gt := hlev _ hmain₀ hex_m
          have hu_eq : u = 3 * n + 2 := by
            rcases hu_disj with ⟨hu3, _⟩ | rfl
            · simp [lqMainV] at hu_gt; cases isE <;> simp at hu_gt <;> omega
            · rfl
          have hno_other₀ : ⟨lqOtherV n isE, .pos⟩ ∉ (π.steps[idx]'(by omega)).clause := fun ho =>
            hno_other (List.mem_filter.mpr ⟨ho, bne_iff_ne.mpr (by
              dsimp [lqOtherV]; rw [hu_eq]; cases isE <;> simp)⟩)
          rcases ih idx hi (by omega) isE hmain₀ hno_other₀ m hm with ⟨p, hu⟩ | hf
          · exact Or.inl ⟨p, List.mem_filter.mpr ⟨hu, bne_iff_ne.mpr (by
              dsimp; rw [hu_eq]; omega)⟩⟩
          · exact Or.inr (List.mem_filter.mpr ⟨hf, bne_iff_ne.mpr (by
              dsimp; rw [hu_eq]; omega)⟩)
      | ldResolve piv iL iR c =>
          obtain ⟨hL, hR, hpiv_lt, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hj hsj
          rw [hsj] at hmain hno_other
          dsimp only [LDStep.clause] at hmain hno_other ⊢
          rw [hcm] at hmain hno_other ⊢
          have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
          have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
          have hpiv_ne_u : 3 * m + 2 ≠ piv := fun heq => by
            rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hm)] at hpiv_ex; cases hpiv_ex
          have hfm_ex : isExistVar (kbkflqPrefix n) (3 * n + 3 + m) = true :=
            kbkflq_isExist_of_lt (by omega) ⟨fun h => by omega, by omega⟩
          have ho_ex : isExistVar (kbkflqPrefix n) (lqOtherV n isE) = true :=
            kbkflq_isExist_of_lt (by dsimp [lqOtherV]; cases isE <;> simp <;> omega)
              ⟨fun h => by dsimp [lqOtherV] at h; cases isE <;> simp at h,
               by dsimp [lqOtherV]; cases isE <;> simp⟩
          have transferSide : ∀ {side : Bool}
              (hside : ⟨lqMainV n isE, .pos⟩ ∈
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause)
              (hno_side_other : ⟨lqOtherV n isE, .pos⟩ ∉
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause),
              (∃ p, ⟨3 * m + 2, p⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
                (π.steps[iR]'(by omega)).clause piv) ∨
              ⟨3 * n + 3 + m, .pos⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
                (π.steps[iR]'(by omega)).clause piv := by
            intro side hside hno_side_other
            have hih : (∃ p, ⟨3 * m + 2, p⟩ ∈
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause) ∨
                ⟨3 * n + 3 + m, .pos⟩ ∈
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause := by
              cases side
              · exact ih iL hL (by omega) isE hside hno_side_other m hm
              · exact ih iR hR (by omega) isE hside hno_side_other m hm
            rcases hih with ⟨p, hu⟩ | hf
            · refine Or.inl (ldMerge_preserves_any_pol (p := p) hpiv_ne_u ?_)
              cases side <;> [exact Or.inl hu; exact Or.inr hu]
            · by_cases hpiv_f : piv = 3 * n + 3 + m
              · obtain ⟨⟨pU, _, huR⟩, _⟩ := kbkflq_neg_f_only_vars π (by omega) hm (hpiv_f ▸ hmR)
                exact Or.inl (ldMerge_preserves_any_pol hpiv_ne_u (Or.inr huR))
              · have hne_f : (⟨3 * n + 3 + m, .pos⟩ : LDLit).var ≠ piv := by
                  dsimp; exact fun h => hpiv_f h.symm
                refine Or.inr ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_f
                  (Or.inl hfm_ex)).1.mpr ?_)
                cases side <;> [exact Or.inl hf; exact Or.inr hf]
          have transferNegDE :
              (⟨lqOtherV n isE, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause →
                piv = lqOtherV n isE) →
              (piv = lqOtherV n isE →
                (∃ p, ⟨3 * m + 2, p⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
                  (π.steps[iR]'(by omega)).clause piv) ∨
                ⟨3 * n + 3 + m, .pos⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
                  (π.steps[iR]'(by omega)).clause piv) := by
            intro _ hpiv_o
            have hdeR : ⟨3 * n, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause ∨
                ⟨3 * n + 1, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause := by
              cases isE
              · exact Or.inr (by simpa [lqOtherV, hpiv_o] using hmR)
              · exact Or.inl (by simpa [lqOtherV, hpiv_o] using hmR)
            rcases kbkflq_neg_dn_en_cover π iR (by omega) hdeR m hm with hf | ⟨p, hu⟩
            · have hne_f : (⟨3 * n + 3 + m, .pos⟩ : LDLit).var ≠ piv := by
                dsimp; rw [hpiv_o]; dsimp [lqOtherV]; cases isE <;> dsimp <;> omega
              exact Or.inr ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat hne_f
                (Or.inl hfm_ex)).1.mpr (Or.inr hf))
            · exact Or.inl (ldMerge_preserves_any_pol hpiv_ne_u (Or.inr hu))
          rcases (ldMerge_mem_back hmain).2.1 (fun h => by cases h) with hL_m | hR_m
          · by_cases hoL : ⟨lqOtherV n isE, .pos⟩ ∈ (π.steps[iL]'(by omega)).clause
            · have hpiv_o : piv = lqOtherV n isE := by
                by_contra hne_o
                exact hno_other ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat
                  (by dsimp; exact Ne.symm hne_o) (Or.inl ho_ex)).1.mpr (Or.inl hoL))
              exact transferNegDE (fun _ => hpiv_o) hpiv_o
            · exact transferSide (side := false) hL_m hoL
          · by_cases hoR : ⟨lqOtherV n isE, .pos⟩ ∈ (π.steps[iR]'(by omega)).clause
            · have hpiv_o : piv = lqOtherV n isE := by
                by_contra hne_o
                exact hno_other ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat
                  (by dsimp; exact Ne.symm hne_o) (Or.inl ho_ex)).1.mpr (Or.inr hoR))
              exfalso
              have := congrArg LDLit.pol (huniqR _ hoR ⟨lqOtherV n isE, .neg⟩ (hpiv_o ▸ hmR) rfl); cases this
            · exact transferSide (side := true) hR_m hoR

/-- Clauses containing `+d_n` or `+e_n` without `¬e_n`/`¬d_n` and without opposing/star `z` cover all `u_r`. -/
theorem kbkflq_pos_dn_en_without_opp_z_has_all_u {n : Nat}
    (π : LDQResProof (kbkflqPCNF n)) :
    ∀ j (hj : j < π.steps.length), ∀ isE : Bool,
      let oppZ : LDPol := if isE then .pos else .neg
      ⟨lqMainV n isE, .pos⟩ ∈ (π.steps[j]'hj).clause →
      ⟨lqOtherV n isE, .pos⟩ ∉ (π.steps[j]'hj).clause →
      ⟨3 * n + 2, oppZ⟩ ∉ (π.steps[j]'hj).clause →
      ⟨3 * n + 2, .star⟩ ∉ (π.steps[j]'hj).clause →
      ∀ m < n, ∃ p, ⟨3 * m + 2, p⟩ ∈ (π.steps[j]'hj).clause := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj isE oppZ hmain hno_other hno_oz hno_zs m hm
      obtain ⟨hvj, _⟩ := kbkflq_proof_step_spec π hj
      cases hsj : π.steps[j]'hj with
      | axiomClause raw =>
          try rw [hsj] at hvj hmain hno_other
          dsimp only [LDStep.isValid, LDStep.clause] at hvj hmain hno_other
          obtain ⟨hmem, hnt⟩ := Bool.and_eq_true_iff.mp hvj
          have hmem_iff := mem_normLDClause_of_nonTaut hnt
          rw [hmem_iff] at hmain hno_other
          exfalso
          rcases kbkflq_matrix_cases (of_decide_eq_true hmem) with
              rfl | ⟨i, _, hic⟩ | htail | ⟨k, _, bU, bZ, rfl⟩
          · rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
            rcases hql with rfl | rfl <;>
              (have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv;
               cases isE <;> dsimp at hv <;> omega)
          · rcases hic with rfl | rfl <;>
              (rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩;
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hql;
               rcases hql with rfl | rfl | rfl | rfl
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 cases isE <;> simp at hv <;> omega
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 (try cases congrArg LDLit.pol heq); (try (cases isE <;> simp at hv <;> omega))
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 have hsi : i + 1 = n ∧ isE = false := by
                   cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                 obtain ⟨hn_eq, rfl⟩ := hsi
                 exact hno_other (List.mem_map.mpr
                   ⟨⟨3 * (i + 1) + 1, true⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                     (List.mem_cons_of_mem _ List.mem_cons_self)), by
                     simp [ldLitFromQLit, lqOtherV, hn_eq]⟩)
               · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                 have hsi : i + 1 = n ∧ isE = true := by
                   cases isE <;> simp at hv <;> first | exact ⟨by omega, rfl⟩ | omega
                 obtain ⟨hn_eq, rfl⟩ := hsi
                 exact hno_other (List.mem_map.mpr
                   ⟨⟨3 * (i + 1), true⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                     List.mem_cons_self), by simp [ldLitFromQLit, lqOtherV, hn_eq]⟩))
          · rcases htail with rfl | rfl <;>
              (rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩;
               rcases List.mem_cons.mp hql with rfl | hql1;
               · cases congrArg LDLit.pol heq
               · rcases List.mem_cons.mp hql1 with rfl | hft;
                 · have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                   cases isE <;> simp at hv
                 · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft
                   have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv
                   cases isE <;> simp at hv <;> omega)
          · rcases List.mem_map.mp hmain with ⟨ql, hql, heq⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
            rcases hql with rfl | rfl | rfl <;>
              (have hv := congrArg LDLit.var heq; dsimp [ldLitFromQLit, lqMainV] at hv;
               cases isE <;> simp at hv <;> omega)
      | univRed u idx c =>
          obtain ⟨hi, _, _, hu_disj, hcf, hlev⟩ := kbkflq_univRed_unpack π hj hsj
          rw [hsj] at hmain hno_other
          dsimp only [LDStep.clause] at hmain hno_other ⊢
          rw [hcf] at hmain hno_other ⊢
          have hmain₀ := (List.mem_filter.mp hmain).1
          have hex_m := kbkflq_isExist_of_lt (n := n) (v := lqMainV n isE) (by
              dsimp [lqMainV]; cases isE <;> simp <;> omega)
            ⟨fun h => by dsimp [lqMainV] at h; cases isE <;> simp at h,
             by dsimp [lqMainV]; cases isE <;> simp⟩
          have hu_gt := hlev _ hmain₀ hex_m
          have hu_eq : u = 3 * n + 2 := by
            rcases hu_disj with ⟨hu3, _⟩ | rfl
            · simp [lqMainV] at hu_gt; cases isE <;> simp at hu_gt <;> omega
            · rfl
          have hno_other₀ : ⟨lqOtherV n isE, .pos⟩ ∉ (π.steps[idx]'(by omega)).clause := fun ho =>
            hno_other (List.mem_filter.mpr ⟨ho, bne_iff_ne.mpr (by
              dsimp [lqOtherV]; rw [hu_eq]; cases isE <;> simp)⟩)
          rcases kbkflq_pos_dn_en_cover π idx (by omega) isE hmain₀ hno_other₀ m hm with ⟨p, hu⟩ | hf
          · exact ⟨p, List.mem_filter.mpr ⟨hu, bne_iff_ne.mpr (by dsimp; rw [hu_eq]; omega)⟩⟩
          · exfalso
            have hex_f := kbkflq_isExist_of_lt (by omega : 3 * n + 3 + m < 4 * n + 3)
              ⟨fun h => by omega, by omega⟩
            have hlt := hlev _ hf hex_f; dsimp only at hlt; omega
      | ldResolve piv iL iR c =>
          obtain ⟨hL, hR, hpiv_lt, hpiv_ex, hmL, hmR, hcompat, hcm⟩ := kbkflq_ldResolve_unpack π hj hsj
          rw [hsj] at hmain hno_other hno_oz hno_zs
          dsimp only [LDStep.clause] at hmain hno_other hno_oz hno_zs ⊢
          rw [hcm] at hmain hno_other hno_oz hno_zs ⊢
          have huniqL := (kbkflq_proof_step_spec π (j := iL) (by omega)).2.2.2.2
          have huniqR := (kbkflq_proof_step_spec π (j := iR) (by omega)).2.2.2.2
          have hpiv_ne_u : 3 * m + 2 ≠ piv := fun heq => by
            rw [← heq, kbkflq_not_isExist_of_univ (kbkflq_isUniv_of_u hm)] at hpiv_ex; cases hpiv_ex
          have ho_ex : isExistVar (kbkflqPrefix n) (lqOtherV n isE) = true :=
            kbkflq_isExist_of_lt (by dsimp [lqOtherV]; cases isE <;> simp <;> omega)
              ⟨fun h => by dsimp [lqOtherV] at h; cases isE <;> simp at h,
               by dsimp [lqOtherV]; cases isE <;> simp⟩
          have hz_no_merge : ∀ {side : Bool} (hz_in : ⟨3 * n + 2, oppZ⟩ ∈
              (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause),
              False := by
            intro side hz_in
            by_cases hpiv_lt_z : piv < 3 * n + 2
            · have hz_star_or_oz : ⟨3 * n + 2, oppZ⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
                  (π.steps[iR]'(by omega)).clause piv ∨
                  ⟨3 * n + 2, .star⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
                  (π.steps[iR]'(by omega)).clause piv := by
                have hfilt : ⟨3 * n + 2, oppZ⟩ ∈
                    (π.steps[iL]'(by omega)).clause.filter (·.var != piv) ++
                    (π.steps[iR]'(by omega)).clause.filter (·.var != piv) := by
                  cases side
                  · exact List.mem_append_left _ (List.mem_filter.mpr
                      ⟨hz_in, bne_iff_ne.mpr (by dsimp; omega)⟩)
                  · exact List.mem_append_right _ (List.mem_filter.mpr
                      ⟨hz_in, bne_iff_ne.mpr (by dsimp; omega)⟩)
                obtain ⟨y, hy, hsub⟩ := (normLDClause_spec _).2.1 ⟨3 * n + 2, oppZ⟩ hfilt
                have hy_v : y.var = 3 * n + 2 := hsub.1.symm
                rcases hsub.2 with hp | hp
                · exact Or.inl (by cases y; dsimp at hy_v hp; subst hy_v hp; exact hy)
                · exact Or.inr (by cases y; dsimp at hy_v hp; subst hy_v hp; exact hy)
              rcases hz_star_or_oz with h1 | h2
              · exact hno_oz h1
              · exact hno_zs h2
            · have hpiv_f : 3 * n + 3 ≤ piv := by
                by_contra hlt_p
                have : piv = 3 * n + 2 := by omega
                rw [this, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex; cases hpiv_ex
              have hcond : levelOf (kbkflqPrefix n) (3 * n + 2) < levelOf (kbkflqPrefix n) piv := by
                rw [levelOf_kbkflqPrefix (by omega), levelOf_kbkflqPrefix hpiv_lt]; omega
              have hmem_z := (kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (l := ⟨3 * n + 2, oppZ⟩)
                (by dsimp; omega) (Or.inr (by simpa using hcond))).1.mpr (by
                  cases side <;> [exact Or.inl hz_in; exact Or.inr hz_in])
              exact hno_oz hmem_z
          have hzs_no_side : ∀ {side : Bool} (hz_in : ⟨3 * n + 2, .star⟩ ∈
              (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause),
              False := by
            intro side hz_in
            by_cases hpiv_lt_z : piv < 3 * n + 2
            · apply hno_zs
              apply ldMerge_star_keep (by dsimp; omega)
              cases side <;> [exact Or.inl hz_in; exact Or.inr hz_in]
            · have hpiv_f : 3 * n + 3 ≤ piv := by
                by_contra hlt_p
                have : piv = 3 * n + 2 := by omega
                rw [this, kbkflq_not_isExist_of_univ (kbkflq_isUniv_z n)] at hpiv_ex; cases hpiv_ex
              have hcond : levelOf (kbkflqPrefix n) (3 * n + 2) < levelOf (kbkflqPrefix n) piv := by
                rw [levelOf_kbkflqPrefix (by omega), levelOf_kbkflqPrefix hpiv_lt]; omega
              exact hno_zs ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat (l := ⟨3 * n + 2, .star⟩)
                (by dsimp; omega) (Or.inr (by simpa using hcond))).1.mpr (by
                  cases side <;> [exact Or.inl hz_in; exact Or.inr hz_in]))
          have onSide : ∀ {side : Bool}
              (hside : ⟨lqMainV n isE, .pos⟩ ∈
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause)
              (hno_side_other : ⟨lqOtherV n isE, .pos⟩ ∉
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause),
              ∃ p, ⟨3 * m + 2, p⟩ ∈ ldMergeClauses (π.steps[iL]'(by omega)).clause
                (π.steps[iR]'(by omega)).clause piv := by
            intro side hside hno_side_other
            have hih : ∃ p, ⟨3 * m + 2, p⟩ ∈
                (π.steps[if side then iR else iL]'(by cases side <;> dsimp <;> omega)).clause := by
              cases side
              · exact ih iL hL (by omega) isE hside hno_side_other
                  (fun h => hz_no_merge (side := false) h) (fun h => hzs_no_side (side := false) h) m hm
              · exact ih iR hR (by omega) isE hside hno_side_other
                  (fun h => hz_no_merge (side := true) h) (fun h => hzs_no_side (side := true) h) m hm
            obtain ⟨p, hu⟩ := hih
            refine ldMerge_preserves_any_pol (p := p) hpiv_ne_u ?_
            cases side <;> [exact Or.inl hu; exact Or.inr hu]
          rcases (ldMerge_mem_back hmain).2.1 (fun h => by cases h) with hL_m | hR_m
          · by_cases hoL : ⟨lqOtherV n isE, .pos⟩ ∈ (π.steps[iL]'(by omega)).clause
            · have hpiv_o : piv = lqOtherV n isE := by
                by_contra hne_o
                exact hno_other ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat
                  (l := ⟨lqOtherV n isE, .pos⟩) (by dsimp; exact Ne.symm hne_o)
                  (Or.inl ho_ex)).1.mpr (Or.inl hoL))
              have hdeR : ⟨lqMainV n (!isE), .neg⟩ ∈ (π.steps[iR]'(by omega)).clause := by
                cases isE <;> simpa [lqMainV, lqOtherV, hpiv_o] using hmR
              have hz_req := (kbkflq_neg_dn_en_has_z π iR (by omega) (!isE) hdeR).2
              by_cases hfR : ∃ k < n, ⟨3 * n + 3 + k, .pos⟩ ∈ (π.steps[iR]'(by omega)).clause
              · exfalso
                have hzR := hz_req hfR
                have hzz : oppZ = if !isE then .neg else .pos := by cases isE <;> rfl
                exact hz_no_merge (side := true) (hzz ▸ hzR)
              · push Not at hfR
                have hdeR' : ⟨3 * n, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause ∨
                    ⟨3 * n + 1, .neg⟩ ∈ (π.steps[iR]'(by omega)).clause := by
                  cases isE <;> [exact Or.inr hdeR; exact Or.inl hdeR]
                rcases kbkflq_neg_dn_en_cover π iR (by omega) hdeR' m hm with hbad | ⟨p, hu⟩
                · exact False.elim (hfR m hm hbad)
                · exact ldMerge_preserves_any_pol hpiv_ne_u (Or.inr hu)
            · exact onSide (side := false) hL_m hoL
          · by_cases hoR : ⟨lqOtherV n isE, .pos⟩ ∈ (π.steps[iR]'(by omega)).clause
            · have hpiv_o : piv = lqOtherV n isE := by
                by_contra hne_o
                exact hno_other ((kbkflq_ldMerge_lt_mem_iff huniqL huniqR hcompat
                  (l := ⟨lqOtherV n isE, .pos⟩) (by dsimp; exact Ne.symm hne_o)
                  (Or.inl ho_ex)).1.mpr (Or.inr hoR))
              exfalso
              have := congrArg LDLit.pol (huniqR _ hoR ⟨lqOtherV n isE, .neg⟩ (hpiv_o ▸ hmR) rfl); cases this
            · exact onSide (side := true) hR_m hoR

/-- A literal `⟨v, p⟩` survives `ldMergeClauses` whenever `v` does not become `.star`. -/
theorem ldMerge_nonstar_of_no_star {cL cR : LDClause} {piv v : Nat} {p : LDPol}
    (hne : v ≠ piv) (hm : ⟨v, p⟩ ∈ cL ∨ ⟨v, p⟩ ∈ cR)
    (hno_star : ∀ y ∈ ldMergeClauses cL cR piv, y.var = v → y.pol ≠ .star) :
    ⟨v, p⟩ ∈ ldMergeClauses cL cR piv := by
  let comb := cL.filter (·.var != piv) ++ cR.filter (·.var != piv)
  have hmem_comb : ⟨v, p⟩ ∈ comb := by
    rcases hm with h | h
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hne⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hne⟩)
  obtain ⟨y, hy_in, hvy, hpy⟩ := (normLDClause_spec comb).2.1 ⟨v, p⟩ hmem_comb
  rcases hpy with hp | hst
  · have hy_eq : y = ⟨v, p⟩ := by cases y; cases hvy; cases hp; rfl
    exact hy_eq ▸ hy_in
  · exact False.elim (hno_star y hy_in hvy.symm hst)

/-- Length of `kbkflqPrefix n` (`4 * n + 3`). -/
theorem kbkflqPrefix_length (n : Nat) :
    (kbkflqPrefix n).length = 4 * n + 3 := by
  have h := congrArg List.length (kbkflqPrefix_vars_eq n)
  simpa [prefixVars] using h

/-- Variable at prefix position `t` in `kbkflqPCNF n` is `t`. -/
theorem kbkflqPrefix_var_at (n t : Nat) (ht : t < (kbkflqPCNF n).qprefix.length) :
    ((kbkflqPCNF n).qprefix[t]'ht).2 = t := by
  let P := kbkflqPrefix n
  let pv := prefixVars P
  let rng := List.range (4 * n + 3)
  have ht_p : t < P.length := ht
  have hmem : pv[t]? = some (P[t]'ht_p).2 := by
    dsimp [pv, prefixVars]
    rw [List.getElem?_map, List.getElem?_eq_getElem ht_p]
    rfl
  have hlt : t < 4 * n + 3 := by
    have hl : P.length = 4 * n + 3 := kbkflqPrefix_length n
    exact hl ▸ ht_p
  have hrng : rng[t]? = some t := by
    simp [rng, List.getElem?_range hlt]
  have heq : pv = rng := kbkflqPrefix_vars_eq n
  rw [heq, hrng] at hmem
  exact Option.some.inj hmem.symm

/-- Least-witness principle on `Nat`. -/
theorem exists_min_nat (P : Nat → Prop) : (∃ m, P m) → ∃ m, P m ∧ ∀ j < m, ¬ P j
  | ⟨m, hm⟩ => by
      induction m using Nat.strong_induction_on with
      | h m ih =>
          by_cases hex : ∃ j < m, P j
          · obtain ⟨j, hj, hpj⟩ := hex
            exact ih j hj hpj
          · exact ⟨m, hm, fun j hj h => hex ⟨j, hj, h⟩⟩


end PNP.QBFKBKFLqCore
