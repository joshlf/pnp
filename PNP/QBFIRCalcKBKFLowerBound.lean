import PNP.QBFKBKFLqCore

/-!
# Exponential `IR-calc` Lower Bound for `KBKF_n` (`kbkfPCNF`)

This module formalizes Beyersdorff–Chew–Janota's exponential (`2 ^ n ≤ π.size`) lower bound for
`IR-calc` refutations of `KBKF_n` (`kbkfPCNF n`):
- `kbkf_ir_neg_f_has_u`: every negative `f_m` literal (`3 * n + 2 + m`) carries universal variable
  `u_m = 3 * m + 2` in its annotation.
- `kbkf_ir_dom_inv`: annotation-domain uniformity above `u_r` and crossing-fill invariants across
  all steps of any `IRCalcProof (kbkfPCNF n)`.
- `kbkf_ir_missing_u_truth`: missing-`u_r` witness invariant forcing annotations on all-positive
  clauses at the `f`-layer.
- `irCalc_kbkf_exp_lower_bound`: every `IRCalcProof (kbkfPCNF n)` has size at least `2 ^ n`.
-/

namespace PNP.QBFIRCalcKBKFLowerBound

open PNP
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.QBFKBKFAndIRCalcBounds
open PNP.IRMCalcCore
open PNP.QBFKBKFLqCore

/-! ## Section 1: `kbkfPCNF` Prefix, Assignment, and `IRStep` Unpacking Helpers -/

private theorem irStepsValid_indexed_kbkf {Φ : PCNF} {steps : List IRStep}
    (hv : irStepsValid Φ [] steps = true) :
    ∀ j (hj : j < steps.length),
      (steps[j]'hj).isValid Φ ((steps.take j).map IRStep.clause) = true := by
  suffices h : ∀ (prev : List IRClause) (ss : List IRStep),
      irStepsValid Φ prev ss = true →
      ∀ j (hj : j < ss.length),
        (ss[j]'hj).isValid Φ (prev ++ (ss.take j).map IRStep.clause) = true by
    intro j hj
    simpa using h [] steps hv j hj
  intro prev ss
  induction ss generalizing prev with
  | nil => intro _ j hj; cases hj
  | cons s rest ih =>
      intro hval j hj
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      cases j with
      | zero => simpa using hs
      | succ j' =>
          have h1 := ih (prev ++ [s.clause]) hrest j' (Nat.lt_of_succ_lt_succ hj)
          simpa [List.append_assoc] using h1

private theorem irClauseEq_mem_iff {c₁ c₂ : IRClause} (heq : irClauseEq c₁ c₂ = true)
    (l : IRLit) : l ∈ c₁ ↔ l ∈ c₂ := by
  simp only [irClauseEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at heq
  exact ⟨fun h => heq.1 l h, fun h => heq.2 l h⟩

private theorem irLookup_append_kbkf (τ₁ τ₂ : List (Nat × Bool)) (u : Nat) :
    irLookup (τ₁ ++ τ₂) u =
      match irLookup τ₁ u with
      | some b => some b
      | none => irLookup τ₂ u := by
  induction τ₁ with
  | nil => simp [irLookup]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      dsimp only [irLookup, List.cons_append, List.find?]
      by_cases hvu : v = u
      · have hbeq : (v == u) = true := beq_iff_eq.mpr hvu
        simp [hbeq]
      · have hbeq : (v == u) = false := beq_false_of_ne hvu
        simp only [hbeq]
        exact ih

private theorem quantOf_mem_prefix_kbkf {P : Prefix} (hnd : (prefixVars P).Nodup)
    {q : Quant} {u : Nat} (hmem : (q, u) ∈ P) : quantOf P u = some q := by
  induction P with
  | nil => cases hmem
  | cons hd tl ih =>
      obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q0, w0⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · cases hhead; simp [quantOf]
      · have hne : u ≠ w0 := fun heq => hnin (heq ▸ List.mem_map.mpr ⟨(q, u), htail, rfl⟩)
        simpa [quantOf, hne] using ih htl htail

private theorem irLookup_filterMap_kbkf (P : Prefix) (hnd : (prefixVars P).Nodup)
    (p : Quant × Nat → Bool) (f : Quant × Nat → Option Bool) (u : Nat) :
    irLookup (P.filterMap fun qv => if p qv then (f qv).map (qv.2, ·) else none) u =
      match P.find? (fun qv => qv.2 == u) with
      | some qv => if p qv then f qv else none
      | none => none := by
  induction P with
  | nil => simp [irLookup]
  | cons hd rest ih =>
      obtain ⟨hnotin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q, w⟩
      dsimp only [prefixVars, List.map_cons] at hnotin hrest_nd
      dsimp only [List.filterMap, List.find?]
      by_cases hwu : w = u
      · subst hwu
        simp only [beq_self_eq_true]
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none =>
              simp only [Option.map_none]
              rw [ih hrest_nd]
              have hfind_none : rest.find? (fun qv => qv.2 == w) = none := by
                rw [List.find?_eq_none]
                intro ⟨q', w'⟩ hmem hbeq
                exact hnotin ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩)
              rw [hfind_none]
          | some b => simp [Option.map, irLookup]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [ih hrest_nd]
          have hfind_none : rest.find? (fun qv => qv.2 == w) = none := by
            rw [List.find?_eq_none]
            intro ⟨q', w'⟩ hmem hbeq
            exact hnotin ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩)
          rw [hfind_none]
      · have hne : (w == u) = false := beq_false_of_ne hwu
        simp only [hne]
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none => exact ih hrest_nd
          | some b =>
              dsimp only [Option.map, irLookup, List.find?] at ih ⊢
              simp only [hne]
              exact ih hrest_nd
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest_nd

private theorem irLookup_canonAnnot_kbkf {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ : List (Nat × Bool)) (u : Nat) :
    irLookup (canonAnnot P x τ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then irLookup τ u else none := by
  dsimp only [canonAnnot]
  rw [irLookup_filterMap_kbkf P hnd]
  cases hf : P.find? (fun qv => qv.2 == u) with
  | none =>
      have hqu : quantOf P u = none := by
        rw [quantOf_eq_none_iff_not_mem]
        intro hm
        rcases List.mem_map.mp hm with ⟨⟨q', w'⟩, hmem_p, rfl⟩
        have hnone := (List.find?_eq_none.mp hf) (q', w') hmem_p
        simp at hnone
      simp [isUnivVar, hqu]
  | some qv =>
      rcases qv with ⟨q, w⟩
      have hwu : w = u := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf).1
      subst hwu
      have hqu : quantOf P w = some q := quantOf_mem_prefix_kbkf hnd (List.mem_of_find?_eq_some hf)
      cases q <;> simp [isUnivVar, hqu]

private theorem univLitsFalsifying_spec_kbkf {P : Prefix} :
    ∀ (raw : QClause) (ξ : List (Nat × Bool)),
      univLitsFalsifying P raw = some ξ →
      ∀ u b, irLookup ξ u = some b ↔ isUnivVar P u = true ∧ ⟨u, !b⟩ ∈ raw
  | [], ξ, hξ, u, b => by
      simp only [univLitsFalsifying, Option.some.injEq] at hξ
      subst hξ
      simp [irLookup]
  | ⟨hv, hs⟩ :: tl, ξ, hξ, u, b => by
      dsimp only [univLitsFalsifying] at hξ
      cases htl : univLitsFalsifying P tl with
      | none => rw [htl] at hξ; cases hξ
      | some acc =>
          rw [htl] at hξ
          have ih := univLitsFalsifying_spec_kbkf tl acc htl
          by_cases hvu : isUnivVar P hv = true
          · simp only [hvu, ↓reduceIte] at hξ
            cases hlkp : irLookup acc hv with
            | some b0 =>
                rw [hlkp] at hξ
                by_cases hbeq : b0 == !hs
                · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hξ
                  subst hξ
                  rw [ih u b]
                  constructor
                  · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
                  · rintro ⟨hu, hm⟩
                    rcases List.mem_cons.mp hm with hhead | htail
                    · injection hhead with h1 h2
                      subst h1
                      have hb0 : b0 = b := by cases b0 <;> cases b <;> cases hs <;> simp_all
                      rw [← hb0]
                      exact (ih u b0).mp hlkp
                    · exact ⟨hu, htail⟩
                · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hξ; cases hξ
            | none =>
                rw [hlkp] at hξ
                injection hξ with hξ_eq
                subst hξ_eq
                dsimp only [irLookup, List.find?]
                by_cases heq : hv = u
                · subst heq
                  simp only [beq_self_eq_true, Option.map_some, Option.some.injEq]
                  constructor
                  · intro hb; subst hb; rw [Bool.not_not]; exact ⟨hvu, List.mem_cons_self⟩
                  · rintro ⟨_, hm⟩
                    rcases List.mem_cons.mp hm with hhead | htail
                    · injection hhead with _ h2; cases b <;> cases hs <;> simp_all
                    · exfalso
                      have hsome := (ih hv b).mpr ⟨hvu, htail⟩
                      rw [hlkp] at hsome; cases hsome
                · have hne : (hv == u) = false := beq_false_of_ne heq
                  simp only [hne]
                  change irLookup acc u = some b ↔ _
                  rw [ih u b]
                  constructor
                  · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
                  · rintro ⟨hu, hm⟩
                    rcases List.mem_cons.mp hm with hhead | htail
                    · injection hhead with h1 _; exact absurd h1.symm heq
                    · exact ⟨hu, htail⟩
          · have hvf : isUnivVar P hv = false := Bool.eq_false_iff.mpr hvu
            simp only [hvf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hξ
            subst hξ
            rw [ih u b]
            constructor
            · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
            · rintro ⟨hu, hm⟩
              rcases List.mem_cons.mp hm with hhead | htail
              · injection hhead with h1 _; subst h1; rw [hu] at hvf; cases hvf
              · exact ⟨hu, htail⟩

private theorem kbkf_prefix_nodup (n : Nat) : (prefixVars (kbkfPrefix n)).Nodup := by
  rw [kbkfPrefix_vars_eq n]; exact List.nodup_range

private theorem kbkf_isExist_of_lt {n v : Nat} (hv : v < 4 * n + 2)
    (hne : ¬(v < 3 * n ∧ v % 3 = 2)) :
    isExistVar (kbkfPrefix n) v = true := by
  have hcond : (decide (v < 3 * n) && (v % 3 == 2)) = false := by
    cases h1 : decide (v < 3 * n) <;> cases h2 : (v % 3 == 2) <;> simp_all
  simp only [isExistVar, quantOf_kbkfPrefix_eq hv, hcond, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem kbkf_isUniv_of_lt {n r : Nat} (hr : r < n) :
    isUnivVar (kbkfPrefix n) (3 * r + 2) = true := by
  have hv : 3 * r + 2 < 4 * n + 2 := by omega
  have h1 : decide (3 * r + 2 < 3 * n) = true := decide_eq_true (by omega)
  have h2 : ((3 * r + 2) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
  simp only [isUnivVar, quantOf_kbkfPrefix_eq hv, h1, h2, Bool.and_self, ↓reduceIte]; rfl

private theorem kbkf_isExist_bounds {n v : Nat} (hex : isExistVar (kbkfPrefix n) v = true) :
    v < 4 * n + 2 ∧ ¬(v < 3 * n ∧ v % 3 = 2) := by
  have hmem := mem_vars_of_quantOf_eq_some (by
    cases hq : quantOf (kbkfPrefix n) v with
    | none => simp [isExistVar, hq] at hex
    | some q =>
        cases q
        · rfl
        · simp [isExistVar, hq] at hex)
  rw [kbkfPrefix_vars_eq, List.mem_range] at hmem
  refine ⟨hmem, fun ⟨h1, h2⟩ => ?_⟩
  have hc1 : decide (v < 3 * n) = true := decide_eq_true h1
  have hc2 : (v % 3 == 2) = true := beq_iff_eq.mpr h2
  simp [isExistVar, quantOf_kbkfPrefix_eq hmem, hc1, hc2] at hex

private theorem kbkf_not_isExist_u {n r : Nat} (hr : r < n) :
    isExistVar (kbkfPrefix n) (3 * r + 2) = false := by
  have hv : 3 * r + 2 < 4 * n + 2 := by omega
  have h1 : decide (3 * r + 2 < 3 * n) = true := decide_eq_true (by omega)
  have h2 : ((3 * r + 2) % 3 == 2) = true := beq_iff_eq.mpr (by omega)
  simp only [isExistVar, quantOf_kbkfPrefix_eq hv, h1, h2, Bool.and_self, ↓reduceIte]; rfl

private theorem kbkf_irClauseWF_spec {n : Nat} {c : IRClause}
    (hwf : irClauseWF (kbkfPrefix n) c = true) :
    ∀ l ∈ c,
      isExistVar (kbkfPrefix n) l.var = true ∧
      l.var < 4 * n + 2 ∧
      ¬(l.var < 3 * n ∧ l.var % 3 = 2) ∧
      l.annot = canonAnnot (kbkfPrefix n) l.var l.annot := by
  intro l hl
  have h1 := (List.all_eq_true.mp hwf) l hl
  obtain ⟨hex, hcan⟩ := Bool.and_eq_true_iff.mp h1
  have hb := kbkf_isExist_bounds hex
  exact ⟨hex, hb.1, hb.2, of_decide_eq_true hcan⟩

private theorem kbkf_exist_gt_u_iff {n r v : Nat} (_hr : r < n)
    (hex : isExistVar (kbkfPrefix n) v = true) :
    3 * r + 2 < v ↔ 3 * (r + 1) ≤ v := by
  have hb := kbkf_isExist_bounds hex
  constructor
  · intro hlt; omega
  · intro hle; omega

private theorem kbkf_irLookup_canonAnnot_gt {n r x : Nat} (hr : r < n) (hx : x < 4 * n + 2)
    (hgt : 3 * r + 2 < x) (τ : List (Nat × Bool)) :
    irLookup (canonAnnot (kbkfPrefix n) x τ) (3 * r + 2) = irLookup τ (3 * r + 2) := by
  rw [irLookup_canonAnnot_kbkf (kbkf_prefix_nodup n), kbkf_isUniv_of_lt hr,
    levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix hx, decide_eq_true hgt, Bool.and_self]
  simp only [↓reduceIte]

private theorem kbkf_irLookup_of_wf_lt {n r : Nat} (hr : r < n) {l : IRLit}
    (hex : isExistVar (kbkfPrefix n) l.var = true)
    (hcan : l.annot = canonAnnot (kbkfPrefix n) l.var l.annot)
    (hlt : l.var < 3 * r + 2) :
    irLookup l.annot (3 * r + 2) = none := by
  have hv := (kbkf_isExist_bounds hex).1
  rw [hcan, irLookup_canonAnnot_kbkf (kbkf_prefix_nodup n)]
  have hlev_f : decide (levelOf (kbkfPrefix n) (3 * r + 2) < levelOf (kbkfPrefix n) l.var) = false := by
    rw [levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix hv]
    exact decide_eq_false (by omega)
  simp [hlev_f]

private theorem kbkf_irLookup_inst_gt {n r : Nat} (hr : r < n)
    (x : Nat) (hx : x < 4 * n + 2) (hgt : 3 * r + 2 < x)
    (τ ξ : List (Nat × Bool)) :
    irLookup (irInstAnnot (kbkfPrefix n) x τ ξ) (3 * r + 2) =
      match irLookup τ (3 * r + 2) with
      | some b => some b
      | none => irLookup ξ (3 * r + 2) := by
  dsimp only [irInstAnnot]
  rw [kbkf_irLookup_canonAnnot_gt hr hx hgt, irLookup_append_kbkf]

private theorem kbkf_matrix_cases {n : Nat} {raw : QClause} (hc : raw ∈ kbkfMatrix n) :
    raw = [⟨0, true⟩, ⟨1, true⟩] ∨
    (∃ i < n,
      raw = [⟨3 * i, false⟩, ⟨3 * i + 2, true⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩] ∨
      raw = [⟨3 * i + 1, false⟩, ⟨3 * i + 2, false⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩]) ∨
    (raw = ⟨3 * n, false⟩ :: kbkfFTail n n ∨ raw = ⟨3 * n + 1, false⟩ :: kbkfFTail n n) ∨
    (∃ k < n,
      raw = [⟨3 * k + 2, true⟩, ⟨3 * n + 2 + k, false⟩] ∨
      raw = [⟨3 * k + 2, false⟩, ⟨3 * n + 2 + k, false⟩]) := by
  dsimp only [kbkfMatrix] at hc
  rcases List.mem_append.mp hc with h123 | hguard
  · rcases List.mem_append.mp h123 with h12 | htail
    · rcases List.mem_append.mp h12 with hroot | hstep
      · exact Or.inl (List.mem_singleton.mp hroot)
      · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hstep
        have hi := List.mem_range.mp hi_r
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
        exact Or.inr (Or.inl ⟨i, hi, hi_c⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      exact Or.inr (Or.inr (Or.inl htail))
  · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hguard
    have hk := List.mem_range.mp hk_r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_c
    exact Or.inr (Or.inr (Or.inr ⟨k, hk, hk_c⟩))

private theorem kbkf_step_spec {n : Nat} (π : IRCalcProof (kbkfPCNF n))
    {j : Nat} (hj : j < π.steps.length) :
    let prevJ := (π.steps.take j).map IRStep.clause
    (π.steps[j]'hj).isValid (kbkfPCNF n) prevJ = true ∧
    irClauseWF (kbkfPrefix n) (π.steps[j]'hj).clause = true := by
  have hv := irStepsValid_indexed_kbkf π.valid j hj
  refine ⟨hv, ?_⟩
  cases hs : π.steps[j]'hj with
  | axiomClause raw c =>
      rw [hs] at hv; dsimp only [IRStep.isValid] at hv
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2
  | inst idx ξ c =>
      rw [hs] at hv; dsimp only [IRStep.isValid] at hv
      exact (Bool.and_eq_true_iff.mp hv).1
  | resolve v τ iL iR c =>
      rw [hs] at hv; dsimp only [IRStep.isValid] at hv
      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2

private theorem kbkf_irAxiom_unpack {n j : Nat} {π : IRCalcProof (kbkfPCNF n)}
    (hj : j < π.steps.length) {raw : QClause} {c : IRClause}
    (hs : π.steps[j]'hj = .axiomClause raw c) :
    raw ∈ kbkfMatrix n ∧
    ∃ ξ, univLitsFalsifying (kbkfPrefix n) raw = some ξ ∧
      ∀ l, l ∈ c ↔ l ∈ irAxiomClause (kbkfPrefix n) raw ξ := by
  have hv := (kbkf_step_spec π hj).1; rw [hs] at hv
  simp only [IRStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hraw, _⟩, hu⟩ := hv
  refine ⟨hraw, ?_⟩
  clear hraw
  have hu' : (match univLitsFalsifying (kbkfPrefix n) raw with
      | none => false | some ξ => irClauseEq c (irAxiomClause (kbkfPrefix n) raw ξ)) = true := hu
  clear hu
  cases hξ : univLitsFalsifying (kbkfPrefix n) raw with
  | none => rw [hξ] at hu'; cases hu'
  | some ξ => rw [hξ] at hu'; exact ⟨ξ, rfl, irClauseEq_mem_iff hu'⟩

private theorem kbkf_irInst_idx_lt {n j idx : Nat} {π : IRCalcProof (kbkfPCNF n)}
    (hj : j < π.steps.length) {ξ : List (Nat × Bool)} {c : IRClause}
    (hs : π.steps[j]'hj = .inst idx ξ c) : idx < j := by
  have hv := (kbkf_step_spec π hj).1; rw [hs] at hv
  simp only [IRStep.isValid, Bool.and_eq_true] at hv
  let prevJ := (π.steps.take j).map IRStep.clause
  have hm : (match prevJ[idx]? with
      | none => false | some c₀ => irClauseEq c (irInstClause (kbkfPrefix n) ξ c₀)) = true := hv.2
  cases hg : prevJ[idx]? with
  | none => rw [hg] at hm; cases hm
  | some _ =>
      have hlt := (List.getElem?_eq_some_iff.mp hg).1
      simp only [prevJ, List.length_map, List.length_take] at hlt; omega

private theorem kbkf_irInst_unpack {n j idx : Nat} {π : IRCalcProof (kbkfPCNF n)}
    (hj : j < π.steps.length) {ξ : List (Nat × Bool)} {c : IRClause}
    (hs : π.steps[j]'hj = .inst idx ξ c) :
    ∃ hidx : idx < j,
      (∀ l ∈ c, ∃ l₀ ∈ (π.steps[idx]'(Nat.lt_trans hidx hj)).clause,
        l = irInstLit (kbkfPrefix n) ξ l₀) ∧
      (∀ l₀ ∈ (π.steps[idx]'(Nat.lt_trans hidx hj)).clause,
        irInstLit (kbkfPrefix n) ξ l₀ ∈ c) := by
  have hidx := kbkf_irInst_idx_lt hj hs
  have hv := (kbkf_step_spec π hj).1; rw [hs] at hv
  simp only [IRStep.isValid, Bool.and_eq_true] at hv
  let prevJ := (π.steps.take j).map IRStep.clause
  have hm : (match prevJ[idx]? with
      | none => false | some c₀ => irClauseEq c (irInstClause (kbkfPrefix n) ξ c₀)) = true := hv.2
  cases hg : prevJ[idx]? with
  | none => rw [hg] at hm; cases hm
  | some c₀ =>
      rw [hg] at hm
      have hc₀ : (π.steps[idx]'(Nat.lt_trans hidx hj)).clause = c₀ := by
        simpa only [prevJ, List.getElem_map, List.getElem_take] using
          (List.getElem?_eq_some_iff.mp hg).2
      refine ⟨hidx, fun l hl => ?_, fun l₀ hl₀ => ?_⟩
      · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp ((irClauseEq_mem_iff hm l).mp hl)
        exact ⟨l₀, hc₀.symm ▸ hl₀, rfl⟩
      · exact (irClauseEq_mem_iff hm _).mpr (List.mem_map.mpr ⟨l₀, hc₀ ▸ hl₀, rfl⟩)

private theorem kbkf_irResolve_unpack {n j v iL iR : Nat} {π : IRCalcProof (kbkfPCNF n)}
    (hj : j < π.steps.length) {τ : List (Nat × Bool)} {c : IRClause}
    (hs : π.steps[j]'hj = .resolve v τ iL iR c) :
    ∃ (hL : iL < j) (hR : iR < j),
      isExistVar (kbkfPrefix n) v = true ∧
      v < 4 * n + 2 ∧
      τ = canonAnnot (kbkfPrefix n) v τ ∧
      ⟨v, true, τ⟩ ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause ∧
      ⟨v, false, τ⟩ ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause ∧
      (∀ l ∈ c, (l ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause ∧ l ≠ ⟨v, true, τ⟩) ∨
        (l ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause ∧ l ≠ ⟨v, false, τ⟩)) ∧
      ((∀ l ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause, l ≠ ⟨v, true, τ⟩ → l ∈ c) ∧
       (∀ l ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause, l ≠ ⟨v, false, τ⟩ → l ∈ c)) := by
  have hv := (kbkf_step_spec π hj).1; rw [hs] at hv
  simp only [IRStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  let prevJ := (π.steps.take j).map IRStep.clause
  obtain ⟨⟨⟨hv_ex, hτ_can⟩, _⟩, hmatch⟩ := hv
  have hm' : (match prevJ[iL]?, prevJ[iR]? with
      | some cL, some cR =>
          decide (⟨v, true, τ⟩ ∈ cL) && decide (⟨v, false, τ⟩ ∈ cR) &&
          irClauseEq c (cL.filter (· != ⟨v, true, τ⟩) ++ cR.filter (· != ⟨v, false, τ⟩))
      | _, _ => false) = true := hmatch
  clear hmatch
  cases hL : prevJ[iL]? with
  | none => rw [hL] at hm'; cases hm'
  | some cL =>
      cases hR : prevJ[iR]? with
      | none => rw [hL, hR] at hm'; cases hm'
      | some cR =>
          rw [hL, hR] at hm'
          have hiL : iL < j := by
            have := (List.getElem?_eq_some_iff.mp hL).1
            simp only [prevJ, List.length_map, List.length_take] at this; omega
          have hiR : iR < j := by
            have := (List.getElem?_eq_some_iff.mp hR).1
            simp only [prevJ, List.length_map, List.length_take] at this; omega
          have hcL : (π.steps[iL]'(Nat.lt_trans hiL hj)).clause = cL := by
            simpa only [prevJ, List.getElem_map, List.getElem_take] using
              (List.getElem?_eq_some_iff.mp hL).2
          have hcR : (π.steps[iR]'(Nat.lt_trans hiR hj)).clause = cR := by
            simpa only [prevJ, List.getElem_map, List.getElem_take] using
              (List.getElem?_eq_some_iff.mp hR).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
          obtain ⟨⟨hpL, hpR⟩, hceq⟩ := hm'
          refine ⟨hiL, hiR, hv_ex, (kbkf_isExist_bounds hv_ex).1, hτ_can,
            hcL ▸ hpL, hcR ▸ hpR, ?_, ?_⟩
          · intro l hl
            have hm := (irClauseEq_mem_iff hceq l).mp hl
            rcases List.mem_append.mp hm with h1 | h2
            · obtain ⟨hmem, hne⟩ := List.mem_filter.mp h1
              exact Or.inl ⟨hcL ▸ hmem, bne_iff_ne.mp hne⟩
            · obtain ⟨hmem, hne⟩ := List.mem_filter.mp h2
              exact Or.inr ⟨hcR ▸ hmem, bne_iff_ne.mp hne⟩
          · constructor
            · intro l hl hne
              rw [← hcL] at hceq
              refine (irClauseEq_mem_iff hceq l).mpr (List.mem_append_left _ ?_)
              exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩
            · intro l hl hne
              rw [← hcR] at hceq
              refine (irClauseEq_mem_iff hceq l).mpr (List.mem_append_right _ ?_)
              exact List.mem_filter.mpr ⟨hl, bne_iff_ne.mpr hne⟩

/-! ## Section 2: Negative `f_m` Annotation, Domain Uniformity, and Missing-`u` Truth Invariants -/

private theorem kbkf_ir_neg_f_has_u {n : Nat} (π : IRCalcProof (kbkfPCNF n)) :
    ∀ j (hj : j < π.steps.length),
      ∀ l ∈ (π.steps[j]'hj).clause, ∀ m < n,
        l.var = 3 * n + 2 + m → l.sign = false →
        (irLookup l.annot (3 * m + 2)).isSome = true := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj l hl m hm hlv hls
      obtain ⟨hv, hwf⟩ := kbkf_step_spec π hj
      cases hs : π.steps[j]'hj with
      | axiomClause raw c =>
          obtain ⟨hraw_in, ξ, hξ, hiff⟩ := kbkf_irAxiom_unpack hj hs
          have hcl : (π.steps[j]'hj).clause = c := by rw [hs]; rfl
          have hm_ax := (hiff l).mp (hcl ▸ hl)
          obtain ⟨ql, hql_flt, rfl⟩ := List.mem_map.mp hm_ax
          obtain ⟨hql_in, _⟩ := List.mem_filter.mp hql_flt
          dsimp only at hlv hls
          have hξ_spec := univLitsFalsifying_spec_kbkf raw ξ hξ
          rcases kbkf_matrix_cases hraw_in with rfl | ⟨i, _, hst | hst⟩ | htail | ⟨k, hk, hgd | hgd⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hql_in
            rcases hql_in with rfl | rfl <;> dsimp at hlv <;> omega
          · subst hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hql_in
            rcases hql_in with rfl | rfl | rfl | rfl <;> dsimp at hlv <;> omega
          · subst hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hql_in
            rcases hql_in with rfl | rfl | rfl | rfl <;> dsimp at hlv <;> omega
          · rcases htail with rfl | rfl <;>
              (rcases List.mem_cons.mp hql_in with rfl | hft;
               · dsimp at hlv; omega
               · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hft; cases hls)
          · subst hgd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hql_in
            rcases hql_in with rfl | rfl
            · dsimp at hlv; omega
            · have hkm : k = m := by dsimp at hlv; omega
              subst hkm
              have hlkp := (hξ_spec (3 * k + 2) false).mpr ⟨kbkf_isUniv_of_lt hm, List.mem_cons_self⟩
              dsimp only
              rw [kbkf_irLookup_canonAnnot_gt hm (by omega) (by omega), hlkp]
              rfl
          · subst hgd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hql_in
            rcases hql_in with rfl | rfl
            · dsimp at hlv; omega
            · have hkm : k = m := by dsimp at hlv; omega
              subst hkm
              have hlkp := (hξ_spec (3 * k + 2) true).mpr ⟨kbkf_isUniv_of_lt hm, List.mem_cons_self⟩
              dsimp only
              rw [kbkf_irLookup_canonAnnot_gt hm (by omega) (by omega), hlkp]
              rfl
      | inst idx ξ c =>
          obtain ⟨hidx, hinst, _⟩ := kbkf_irInst_unpack hj hs
          have hcl : (π.steps[j]'hj).clause = c := by rw [hs]; rfl
          obtain ⟨l₀, hl₀, rfl⟩ := hinst l (hcl ▸ hl)
          have hwf₀ := kbkf_irClauseWF_spec (kbkf_step_spec π (Nat.lt_trans hidx hj)).2 l₀ hl₀
          dsimp only [irInstLit] at hlv hls ⊢
          have ih₀ := ih idx hidx (Nat.lt_trans hidx hj) l₀ hl₀ m hm hlv hls
          rw [kbkf_irLookup_inst_gt hm l₀.var hwf₀.2.1 (by omega)]
          cases hlkp : irLookup l₀.annot (3 * m + 2) with
          | none => rw [hlkp] at ih₀; cases ih₀
          | some b => rfl
      | resolve v τ iL iR c =>
          obtain ⟨hL, hR, _, _, _, _, _, hlr, _⟩ := kbkf_irResolve_unpack hj hs
          have hcl : (π.steps[j]'hj).clause = c := by rw [hs]; rfl
          rcases hlr l (hcl ▸ hl) with ⟨hlL, _⟩ | ⟨hlR, _⟩
          · exact ih iL hL (Nat.lt_trans hL hj) l hlL m hm hlv hls
          · exact ih iR hR (Nat.lt_trans hR hj) l hlR m hm hlv hls

private def UniformAbove (_n r : Nat) (C : IRClause) : Prop :=
  (∀ l ∈ C, 3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true) ∨
  (∀ l ∈ C, 3 * r + 2 < l.var → irLookup l.annot (3 * r + 2) = none)

private def CrossingFilled (_n r : Nat) (C : IRClause) : Prop :=
  (∃ l₁ ∈ C, l₁.var < 3 * r + 2) →
  (∃ l₂ ∈ C, 3 * r + 2 < l₂.var) →
  ∀ l ∈ C, 3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true

private theorem uniform_and_crossing_ax_aux {n r : Nat} (hr : r < n) {raw : QClause}
    (hraw : raw ∈ kbkfMatrix n) {ξ : List (Nat × Bool)}
    (hξ : univLitsFalsifying (kbkfPrefix n) raw = some ξ) :
    UniformAbove n r (irAxiomClause (kbkfPrefix n) raw ξ) ∧
    CrossingFilled n r (irAxiomClause (kbkfPrefix n) raw ξ) := by
  have hax := (irAxiomClause (kbkfPrefix n) raw ξ)
  have hξ_spec := univLitsFalsifying_spec_kbkf raw ξ hξ
  have ofAllSome :
      (∀ l ∈ irAxiomClause (kbkfPrefix n) raw ξ,
        3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true) →
      UniformAbove n r (irAxiomClause (kbkfPrefix n) raw ξ) ∧
      CrossingFilled n r (irAxiomClause (kbkfPrefix n) raw ξ) := fun h =>
    ⟨Or.inl h, fun _ _ => h⟩
  have ofAllNoneAndNoCross :
      (∀ l ∈ irAxiomClause (kbkfPrefix n) raw ξ,
        3 * r + 2 < l.var → irLookup l.annot (3 * r + 2) = none) →
      ((∃ l₁ ∈ irAxiomClause (kbkfPrefix n) raw ξ, l₁.var < 3 * r + 2) →
       (∃ l₂ ∈ irAxiomClause (kbkfPrefix n) raw ξ, 3 * r + 2 < l₂.var) → False) →
      UniformAbove n r (irAxiomClause (kbkfPrefix n) raw ξ) ∧
      CrossingFilled n r (irAxiomClause (kbkfPrefix n) raw ξ) := fun h1 h2 =>
    ⟨Or.inr h1, fun ex1 ex2 => False.elim (h2 ex1 ex2)⟩
  rcases kbkf_matrix_cases hraw with rfl | ⟨i, hi, rfl | rfl⟩ | (rfl | rfl) | ⟨k, hk, rfl | rfl⟩
  · refine ofAllSome fun l hl hgt => ?_
    obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
    have hqin := (List.mem_filter.mp hqf).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
    rcases hqin with rfl | rfl <;> dsimp at hgt <;> omega
  · by_cases hir : i = r
    · subst hir
      refine ofAllSome fun l hl hgt => ?_
      obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
      have hqin := (List.mem_filter.mp hqf).1
      have hex := (List.mem_filter.mp hqf).2
      have hqlv := (kbkf_isExist_bounds hex).1
      have hlkp := (hξ_spec (3 * i + 2) false).mpr
        ⟨kbkf_isUniv_of_lt hr, List.mem_cons_of_mem _ List.mem_cons_self⟩
      dsimp only at hgt ⊢
      rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt, hlkp]
      rfl
    · refine ofAllNoneAndNoCross ?_ ?_
      · intro l hl hgt
        obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
        have hex := (List.mem_filter.mp hqf).2
        have hqlv := (kbkf_isExist_bounds hex).1
        rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt]
        cases hb : irLookup ξ (3 * r + 2) with
        | none => rfl
        | some b =>
            have hmem := ((hξ_spec (3 * r + 2) b).mp hb).2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h <;> (have hv := congrArg QLit.var h; dsimp at hv; omega)
      · intro ⟨l₁, hl₁, hlt₁⟩ ⟨l₂, hl₂, hgt₂⟩
        obtain ⟨ql₁, hqf₁, rfl⟩ := List.mem_map.mp hl₁
        obtain ⟨ql₂, hqf₂, rfl⟩ := List.mem_map.mp hl₂
        have h1 := (List.mem_filter.mp hqf₁).1
        have h2 := (List.mem_filter.mp hqf₂).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        dsimp at hlt₁ hgt₂
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
          dsimp at hlt₁ hgt₂ <;> omega
  · by_cases hir : i = r
    · subst hir
      refine ofAllSome fun l hl hgt => ?_
      obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
      have hex := (List.mem_filter.mp hqf).2
      have hqlv := (kbkf_isExist_bounds hex).1
      have hlkp := (hξ_spec (3 * i + 2) true).mpr
        ⟨kbkf_isUniv_of_lt hr, List.mem_cons_of_mem _ List.mem_cons_self⟩
      dsimp only at hgt ⊢
      rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt, hlkp]
      rfl
    · refine ofAllNoneAndNoCross ?_ ?_
      · intro l hl hgt
        obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
        have hex := (List.mem_filter.mp hqf).2
        have hqlv := (kbkf_isExist_bounds hex).1
        rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt]
        cases hb : irLookup ξ (3 * r + 2) with
        | none => rfl
        | some b =>
            have hmem := ((hξ_spec (3 * r + 2) b).mp hb).2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h <;> (have hv := congrArg QLit.var h; dsimp at hv; omega)
      · intro ⟨l₁, hl₁, hlt₁⟩ ⟨l₂, hl₂, hgt₂⟩
        obtain ⟨ql₁, hqf₁, rfl⟩ := List.mem_map.mp hl₁
        obtain ⟨ql₂, hqf₂, rfl⟩ := List.mem_map.mp hl₂
        have h1 := (List.mem_filter.mp hqf₁).1
        have h2 := (List.mem_filter.mp hqf₂).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        dsimp at hlt₁ hgt₂
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
          dsimp at hlt₁ hgt₂ <;> omega
  · refine ofAllNoneAndNoCross ?_ ?_
    · intro l hl hgt
      obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
      have hqlv := (kbkf_isExist_bounds (List.mem_filter.mp hqf).2).1
      rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt]
      cases hb : irLookup ξ (3 * r + 2) with
      | none => rfl
      | some b =>
          have hmem := ((hξ_spec (3 * r + 2) b).mp hb).2
          rcases List.mem_cons.mp hmem with h | hft
          · have hv := congrArg QLit.var h; dsimp at hv; omega
          · obtain ⟨m, _, hft_eq⟩ := List.mem_map.mp hft
            have hv := congrArg QLit.var hft_eq; dsimp at hv; omega
    · intro ⟨l₁, hl₁, hlt₁⟩ _
      obtain ⟨ql₁, hqf₁, rfl⟩ := List.mem_map.mp hl₁
      have h1 := (List.mem_filter.mp hqf₁).1
      rcases List.mem_cons.mp h1 with rfl | hft
      · dsimp at hlt₁; omega
      · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hft; dsimp at hlt₁; omega
  · refine ofAllNoneAndNoCross ?_ ?_
    · intro l hl hgt
      obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
      have hqlv := (kbkf_isExist_bounds (List.mem_filter.mp hqf).2).1
      rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt]
      cases hb : irLookup ξ (3 * r + 2) with
      | none => rfl
      | some b =>
          have hmem := ((hξ_spec (3 * r + 2) b).mp hb).2
          rcases List.mem_cons.mp hmem with h | hft
          · have hv := congrArg QLit.var h; dsimp at hv; omega
          · obtain ⟨m, _, hft_eq⟩ := List.mem_map.mp hft
            have hv := congrArg QLit.var hft_eq; dsimp at hv; omega
    · intro ⟨l₁, hl₁, hlt₁⟩ _
      obtain ⟨ql₁, hqf₁, rfl⟩ := List.mem_map.mp hl₁
      have h1 := (List.mem_filter.mp hqf₁).1
      rcases List.mem_cons.mp h1 with rfl | hft
      · dsimp at hlt₁; omega
      · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hft; dsimp at hlt₁; omega
  · refine ⟨?_, fun ⟨l₁, hl₁, hlt₁⟩ => ?_⟩
    · by_cases hkr : k = r
      · subst hkr; left; intro l hl _
        obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
        have hqin := (List.mem_filter.mp hqf).1
        have hex := (List.mem_filter.mp hqf).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
        rcases hqin with rfl | rfl
        · dsimp at hex; rw [kbkf_not_isExist_u hr] at hex; cases hex
        · have hlkp := (hξ_spec (3 * k + 2) false).mpr ⟨kbkf_isUniv_of_lt hr, List.mem_cons_self⟩
          dsimp only
          rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega), hlkp]
          rfl
      · right; intro l hl _
        obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
        have hqin := (List.mem_filter.mp hqf).1
        have hex := (List.mem_filter.mp hqf).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
        rcases hqin with rfl | rfl
        · dsimp at hex; rw [kbkf_not_isExist_u hk] at hex; cases hex
        · dsimp only
          rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega)]
          cases hb : irLookup ξ (3 * r + 2) with
          | none => rfl
          | some b =>
              have hmem := ((hξ_spec (3 * r + 2) b).mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h <;> (have hv := congrArg QLit.var h; dsimp at hv; omega)
    · exfalso
      obtain ⟨ql₁, hqf₁, rfl⟩ := List.mem_map.mp hl₁
      have hqin := (List.mem_filter.mp hqf₁).1
      have hex := (List.mem_filter.mp hqf₁).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
      rcases hqin with rfl | rfl
      · dsimp at hex; rw [kbkf_not_isExist_u hk] at hex; cases hex
      · dsimp at hlt₁; omega
  · refine ⟨?_, fun ⟨l₁, hl₁, hlt₁⟩ => ?_⟩
    · by_cases hkr : k = r
      · subst hkr; left; intro l hl _
        obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
        have hqin := (List.mem_filter.mp hqf).1
        have hex := (List.mem_filter.mp hqf).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
        rcases hqin with rfl | rfl
        · dsimp at hex; rw [kbkf_not_isExist_u hr] at hex; cases hex
        · have hlkp := (hξ_spec (3 * k + 2) true).mpr ⟨kbkf_isUniv_of_lt hr, List.mem_cons_self⟩
          dsimp only
          rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega), hlkp]
          rfl
      · right; intro l hl _
        obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp hl
        have hqin := (List.mem_filter.mp hqf).1
        have hex := (List.mem_filter.mp hqf).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
        rcases hqin with rfl | rfl
        · dsimp at hex; rw [kbkf_not_isExist_u hk] at hex; cases hex
        · dsimp only
          rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega)]
          cases hb : irLookup ξ (3 * r + 2) with
          | none => rfl
          | some b =>
              have hmem := ((hξ_spec (3 * r + 2) b).mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h <;> (have hv := congrArg QLit.var h; dsimp at hv; omega)
    · exfalso
      obtain ⟨ql₁, hqf₁, rfl⟩ := List.mem_map.mp hl₁
      have hqin := (List.mem_filter.mp hqf₁).1
      have hex := (List.mem_filter.mp hqf₁).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqin
      rcases hqin with rfl | rfl
      · dsimp at hex; rw [kbkf_not_isExist_u hk] at hex; cases hex
      · dsimp at hlt₁; omega

private theorem kbkf_ir_dom_inv {n : Nat} (π : IRCalcProof (kbkfPCNF n)) :
    ∀ j (hj : j < π.steps.length), ∀ r < n,
      UniformAbove n r (π.steps[j]'hj).clause ∧ CrossingFilled n r (π.steps[j]'hj).clause := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj r hr
      obtain ⟨hv, hwf⟩ := kbkf_step_spec π hj
      cases hs : π.steps[j]'hj with
      | axiomClause raw c =>
          obtain ⟨hraw_in, ξ, hξ, hiff⟩ := kbkf_irAxiom_unpack hj hs
          have hax := uniform_and_crossing_ax_aux hr hraw_in hξ
          dsimp only [IRStep.clause]
          refine ⟨?_, ?_⟩
          · rcases hax.1 with h1 | h2
            · exact Or.inl fun l hl => h1 l ((hiff l).mp hl)
            · exact Or.inr fun l hl => h2 l ((hiff l).mp hl)
          · intro ⟨l₁, hl₁, hlt₁⟩ ⟨l₂, hl₂, hgt₂⟩ l hl hgt
            exact hax.2 ⟨l₁, (hiff l₁).mp hl₁, hlt₁⟩ ⟨l₂, (hiff l₂).mp hl₂, hgt₂⟩ l ((hiff l).mp hl) hgt
      | inst idx ξ c =>
          obtain ⟨hidx, hinst, _⟩ := kbkf_irInst_unpack hj hs
          dsimp only [IRStep.clause]
          have ih₀ := ih idx hidx (Nat.lt_trans hidx hj) r hr
          have hwf₀ := kbkf_irClauseWF_spec (kbkf_step_spec π (Nat.lt_trans hidx hj)).2
          refine ⟨?_, ?_⟩
          · rcases ih₀.1 with hsome | hnone
            · refine Or.inl fun l hl hgt => ?_
              obtain ⟨l₀, hl₀, rfl⟩ := hinst l hl
              dsimp only [irInstLit] at hgt ⊢
              rw [kbkf_irLookup_inst_gt hr l₀.var (hwf₀ l₀ hl₀).2.1 hgt]
              cases hx : irLookup l₀.annot (3 * r + 2) with
              | none => have hs' := hsome l₀ hl₀ hgt; rw [hx] at hs'; cases hs'
              | some b => rfl
            · cases hξu : (irLookup ξ (3 * r + 2)).isSome with
              | true =>
                  refine Or.inl fun l hl hgt => ?_
                  obtain ⟨l₀, hl₀, rfl⟩ := hinst l hl
                  dsimp only [irInstLit] at hgt ⊢
                  rw [kbkf_irLookup_inst_gt hr l₀.var (hwf₀ l₀ hl₀).2.1 hgt, hnone l₀ hl₀ hgt]
                  exact hξu
              | false =>
                  refine Or.inr fun l hl hgt => ?_
                  obtain ⟨l₀, hl₀, rfl⟩ := hinst l hl
                  dsimp only [irInstLit] at hgt ⊢
                  rw [kbkf_irLookup_inst_gt hr l₀.var (hwf₀ l₀ hl₀).2.1 hgt, hnone l₀ hl₀ hgt]
                  cases hx : irLookup ξ (3 * r + 2) with
                  | none => rfl
                  | some b => rw [hx] at hξu; cases hξu
          · intro ⟨l₁, hl₁, hlt₁⟩ ⟨l₂, hl₂, hgt₂⟩ l hl hgt
            obtain ⟨l₁₀, hl₁₀, rfl⟩ := hinst l₁ hl₁
            obtain ⟨l₂₀, hl₂₀, rfl⟩ := hinst l₂ hl₂
            obtain ⟨l₀, hl₀, rfl⟩ := hinst l hl
            dsimp only [irInstLit] at hlt₁ hgt₂ hgt ⊢
            have hs₀ := ih₀.2 ⟨l₁₀, hl₁₀, hlt₁⟩ ⟨l₂₀, hl₂₀, hgt₂⟩ l₀ hl₀ hgt
            rw [kbkf_irLookup_inst_gt hr l₀.var (hwf₀ l₀ hl₀).2.1 hgt]
            cases hx : irLookup l₀.annot (3 * r + 2) with
            | none => rw [hx] at hs₀; cases hs₀
            | some b => rfl
      | resolve v τ iL iR c =>
          obtain ⟨hL, hR, hv_ex, _, _, hmL, hmR, hlr, _⟩ := kbkf_irResolve_unpack hj hs
          dsimp only [IRStep.clause]
          have ihL := ih iL hL (Nat.lt_trans hL hj) r hr
          have ihR := ih iR hR (Nat.lt_trans hR hj) r hr
          have hmem : ∀ l ∈ c,
              l ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause ∨
              l ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause := fun l hl =>
            (hlr l hl).elim (fun ⟨h, _⟩ => Or.inl h) (fun ⟨h, _⟩ => Or.inr h)
          have hv_ne : v ≠ 3 * r + 2 := fun heq => by
            rw [heq, kbkf_not_isExist_u hr] at hv_ex; cases hv_ex
          rcases Nat.lt_or_gt_of_ne hv_ne with hlt_v | hgt_v
          · have hall : ∀ l ∈ c,
                3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true := by
              intro l hl hgt
              rcases hmem l hl with hlL | hlR
              · exact ihL.2 ⟨⟨v, true, τ⟩, hmL, hlt_v⟩ ⟨l, hlL, hgt⟩ l hlL hgt
              · exact ihR.2 ⟨⟨v, false, τ⟩, hmR, hlt_v⟩ ⟨l, hlR, hgt⟩ l hlR hgt
            exact ⟨Or.inl hall, fun _ _ => hall⟩
          · cases hτu : (irLookup τ (3 * r + 2)).isSome with
            | true =>
                have hallL : ∀ l ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause,
                    3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true := by
                  rcases ihL.1 with h1 | h2
                  · exact h1
                  · have hn := h2 ⟨v, true, τ⟩ hmL hgt_v
                    dsimp only at hn; rw [hn] at hτu; cases hτu
                have hallR : ∀ l ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause,
                    3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true := by
                  rcases ihR.1 with h1 | h2
                  · exact h1
                  · have hn := h2 ⟨v, false, τ⟩ hmR hgt_v
                    dsimp only at hn; rw [hn] at hτu; cases hτu
                have hall : ∀ l ∈ c,
                    3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true := by
                  intro l hl hgt
                  rcases hmem l hl with hlL | hlR
                  · exact hallL l hlL hgt
                  · exact hallR l hlR hgt
                exact ⟨Or.inl hall, fun _ _ => hall⟩
            | false =>
                have hnoneL : ∀ l ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause,
                    3 * r + 2 < l.var → irLookup l.annot (3 * r + 2) = none := by
                  rcases ihL.1 with h1 | h2
                  · have hs' := h1 ⟨v, true, τ⟩ hmL hgt_v
                    dsimp only at hs'; rw [hs'] at hτu; cases hτu
                  · exact h2
                have hnoneR : ∀ l ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause,
                    3 * r + 2 < l.var → irLookup l.annot (3 * r + 2) = none := by
                  rcases ihR.1 with h1 | h2
                  · have hs' := h1 ⟨v, false, τ⟩ hmR hgt_v
                    dsimp only at hs'; rw [hs'] at hτu; cases hτu
                  · exact h2
                refine ⟨Or.inr fun l hl hgt => ?_, fun ⟨l₁, hl₁, hlt₁⟩ _ => False.elim ?_⟩
                · rcases hmem l hl with hlL | hlR
                  · exact hnoneL l hlL hgt
                  · exact hnoneR l hlR hgt
                · rcases hmem l₁ hl₁ with hlL | hlR
                  · have hs' := ihL.2 ⟨l₁, hlL, hlt₁⟩ ⟨⟨v, true, τ⟩, hmL, hgt_v⟩ ⟨v, true, τ⟩ hmL hgt_v
                    dsimp only at hs'; rw [hs'] at hτu; cases hτu
                  · have hs' := ihR.2 ⟨l₁, hlR, hlt₁⟩ ⟨⟨v, false, τ⟩, hmR, hgt_v⟩ ⟨v, false, τ⟩ hmR hgt_v
                    dsimp only at hs'; rw [hs'] at hτu; cases hτu

private def MissingUTruth (n r : Nat) (l : IRLit) : Bool :=
  if l.var < 3 * (r + 1) then l.sign
  else if l.var < 3 * n + 2 then l.sign == (irLookup l.annot (3 * r + 2)).isSome
  else !l.sign

private theorem missingUTruth_opp {n r v : Nat} {τ : List (Nat × Bool)} :
    MissingUTruth n r ⟨v, false, τ⟩ = !(MissingUTruth n r ⟨v, true, τ⟩) := by
  dsimp only [MissingUTruth]
  split_ifs <;> cases (irLookup τ (3 * r + 2)).isSome <;> rfl

private theorem kbkf_ir_missing_u_truth {n : Nat} (π : IRCalcProof (kbkfPCNF n)) :
    ∀ j (hj : j < π.steps.length), ∀ r < n,
      (∃ l ∈ (π.steps[j]'hj).clause, MissingUTruth n r l = true) ∨
      (∀ l ∈ (π.steps[j]'hj).clause,
        3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj r hr
      obtain ⟨hv, hwf⟩ := kbkf_step_spec π hj
      cases hs : π.steps[j]'hj with
      | axiomClause raw c =>
          obtain ⟨hraw_in, ξ, hξ, hiff⟩ := kbkf_irAxiom_unpack hj hs
          dsimp only [IRStep.clause]
          have hax_mem : ∀ ql ∈ raw, isExistVar (kbkfPrefix n) ql.var = true →
              ⟨ql.var, ql.sign, canonAnnot (kbkfPrefix n) ql.var ξ⟩ ∈ c := by
            intro ql hql hex
            exact (hiff _).mpr (List.mem_map.mpr ⟨ql, List.mem_filter.mpr ⟨hql, hex⟩, rfl⟩)
          have hξ_spec := univLitsFalsifying_spec_kbkf raw ξ hξ
          rcases kbkf_matrix_cases hraw_in with rfl | ⟨i, hi, rfl | rfl⟩ | (rfl | rfl) | ⟨k, hk, rfl | rfl⟩
          · left
            refine ⟨_, hax_mem ⟨0, true⟩ List.mem_cons_self
              (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
            simp [MissingUTruth]
          · by_cases hir : i = r
            · subst hir; right
              intro l hl hgt
              obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp ((hiff l).mp hl)
              have hex := (List.mem_filter.mp hqf).2
              have hqlv := (kbkf_isExist_bounds hex).1
              have hlkp := (hξ_spec (3 * i + 2) false).mpr
                ⟨kbkf_isUniv_of_lt hr, List.mem_cons_of_mem _ List.mem_cons_self⟩
              dsimp only at hgt ⊢
              rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt, hlkp]; rfl
            · rcases Nat.lt_or_gt_of_ne hir with hlt | hgt
              · left
                refine ⟨_, hax_mem ⟨3 * (i + 1), true⟩ (by simp)
                  (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                simp only [MissingUTruth, show 3 * (i + 1) < 3 * (r + 1) from by omega, ↓reduceIte]
              · left
                have hex := kbkf_isExist_of_lt (n := n) (v := 3 * i) (by omega)
                  (fun h => by omega)
                refine ⟨_, hax_mem ⟨3 * i, false⟩ List.mem_cons_self hex, ?_⟩
                have hlkp : irLookup (canonAnnot (kbkfPrefix n) (3 * i) ξ) (3 * r + 2) = none := by
                  rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega)]
                  cases hb : irLookup ξ (3 * r + 2) with
                  | none => rfl
                  | some b =>
                      have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with h | h | h | h <;> (have hv := congrArg QLit.var h; dsimp at hv; omega)
                simp [MissingUTruth, show ¬(3 * i < 3 * (r + 1)) from by omega,
                  show 3 * i < 3 * n + 2 from by omega, hlkp]
          · by_cases hir : i = r
            · subst hir; right
              intro l hl hgt
              obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp ((hiff l).mp hl)
              have hex := (List.mem_filter.mp hqf).2
              have hqlv := (kbkf_isExist_bounds hex).1
              have hlkp := (hξ_spec (3 * i + 2) true).mpr
                ⟨kbkf_isUniv_of_lt hr, List.mem_cons_of_mem _ List.mem_cons_self⟩
              dsimp only at hgt ⊢
              rw [kbkf_irLookup_canonAnnot_gt hr hqlv hgt, hlkp]; rfl
            · rcases Nat.lt_or_gt_of_ne hir with hlt | hgt
              · left
                refine ⟨_, hax_mem ⟨3 * (i + 1), true⟩ (by simp)
                  (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                simp only [MissingUTruth, show 3 * (i + 1) < 3 * (r + 1) from by omega, ↓reduceIte]
              · left
                have hex := kbkf_isExist_of_lt (n := n) (v := 3 * i + 1) (by omega)
                  (fun h => by omega)
                refine ⟨_, hax_mem ⟨3 * i + 1, false⟩ List.mem_cons_self hex, ?_⟩
                have hlkp : irLookup (canonAnnot (kbkfPrefix n) (3 * i + 1) ξ) (3 * r + 2) = none := by
                  rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega)]
                  cases hb : irLookup ξ (3 * r + 2) with
                  | none => rfl
                  | some b =>
                      have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                      rcases hm with h | h | h | h <;> (have hv := congrArg QLit.var h; dsimp at hv; omega)
                simp [MissingUTruth, show ¬(3 * i + 1 < 3 * (r + 1)) from by omega,
                  show 3 * i + 1 < 3 * n + 2 from by omega, hlkp]
          · left
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n) (by omega)
              (fun h => by omega)
            refine ⟨_, hax_mem ⟨3 * n, false⟩ List.mem_cons_self hex, ?_⟩
            have hlkp : irLookup (canonAnnot (kbkfPrefix n) (3 * n) ξ) (3 * r + 2) = none := by
              rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega)]
              cases hb : irLookup ξ (3 * r + 2) with
              | none => rfl
              | some b =>
                  have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
                  rcases List.mem_cons.mp hm with h | hft
                  · have hv := congrArg QLit.var h; dsimp at hv; omega
                  · obtain ⟨m, _, hft_eq⟩ := List.mem_map.mp hft
                    have hv := congrArg QLit.var hft_eq; dsimp at hv; omega
            simp [MissingUTruth, show ¬(3 * n < 3 * (r + 1)) from by omega, hlkp]
          · left
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n + 1) (by omega)
              (fun h => by omega)
            refine ⟨_, hax_mem ⟨3 * n + 1, false⟩ List.mem_cons_self hex, ?_⟩
            have hlkp : irLookup (canonAnnot (kbkfPrefix n) (3 * n + 1) ξ) (3 * r + 2) = none := by
              rw [kbkf_irLookup_canonAnnot_gt hr (by omega) (by omega)]
              cases hb : irLookup ξ (3 * r + 2) with
              | none => rfl
              | some b =>
                  have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
                  rcases List.mem_cons.mp hm with h | hft
                  · have hv := congrArg QLit.var h; dsimp at hv; omega
                  · obtain ⟨m, _, hft_eq⟩ := List.mem_map.mp hft
                    have hv := congrArg QLit.var hft_eq; dsimp at hv; omega
            simp [MissingUTruth, show ¬(3 * n + 1 < 3 * (r + 1)) from by omega, hlkp]
          · left
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n + 2 + k) (by omega)
              (fun h => by omega)
            refine ⟨_, hax_mem ⟨3 * n + 2 + k, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self) hex, ?_⟩
            simp [MissingUTruth, show ¬(3 * n + 2 + k < 3 * (r + 1)) from by omega,
              show ¬(3 * n + 2 + k < 3 * n + 2) from by omega]
          · left
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n + 2 + k) (by omega)
              (fun h => by omega)
            refine ⟨_, hax_mem ⟨3 * n + 2 + k, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self) hex, ?_⟩
            simp [MissingUTruth, show ¬(3 * n + 2 + k < 3 * (r + 1)) from by omega,
              show ¬(3 * n + 2 + k < 3 * n + 2) from by omega]
      | inst idx ξ c =>
          obtain ⟨hidx, hinst, hfwd⟩ := kbkf_irInst_unpack hj hs
          dsimp only [IRStep.clause]
          have hwf₀ := kbkf_irClauseWF_spec (kbkf_step_spec π (Nat.lt_trans hidx hj)).2
          have ih₀ := ih idx hidx (Nat.lt_trans hidx hj) r hr
          rcases ih₀ with ⟨l₀, hl₀, htru₀⟩ | hall₀
          · cases hξu : (irLookup ξ (3 * r + 2)).isSome with
            | true =>
                right
                intro l hl hgt
                obtain ⟨a₀, ha₀, rfl⟩ := hinst l hl
                dsimp only [irInstLit] at hgt ⊢
                rw [kbkf_irLookup_inst_gt hr a₀.var (hwf₀ a₀ ha₀).2.1 hgt]
                cases (irLookup a₀.annot (3 * r + 2)) <;> simp [hξu]
            | false =>
                have hξn : irLookup ξ (3 * r + 2) = none := by
                  cases hx : irLookup ξ (3 * r + 2) with
                  | none => rfl
                  | some b => rw [hx] at hξu; cases hξu
                left
                refine ⟨irInstLit (kbkfPrefix n) ξ l₀, hfwd l₀ hl₀, ?_⟩
                dsimp only [MissingUTruth, irInstLit] at htru₀ ⊢
                by_cases hlt1 : l₀.var < 3 * (r + 1)
                · simpa [hlt1] using htru₀
                · by_cases hlt2 : l₀.var < 3 * n + 2
                  · have hgt : 3 * r + 2 < l₀.var := by omega
                    rw [kbkf_irLookup_inst_gt hr l₀.var (hwf₀ l₀ hl₀).2.1 hgt, hξn]
                    cases ha : irLookup l₀.annot (3 * r + 2) <;> simpa [hlt1, hlt2, ha] using htru₀
                  · simpa [hlt1, hlt2] using htru₀
          · right
            intro l hl hgt
            obtain ⟨l₀, hl₀, rfl⟩ := hinst l hl
            dsimp only [irInstLit] at hgt ⊢
            rw [kbkf_irLookup_inst_gt hr l₀.var (hwf₀ l₀ hl₀).2.1 hgt]
            have hs₀ := hall₀ l₀ hl₀ hgt
            cases hx : irLookup l₀.annot (3 * r + 2) with
            | none => rw [hx] at hs₀; cases hs₀
            | some b => rfl
      | resolve v τ iL iR c =>
          obtain ⟨hL, hR, hv_ex, _, _, hmL, hmR, hlr, hback⟩ := kbkf_irResolve_unpack hj hs
          dsimp only [IRStep.clause]
          have ihL := ih iL hL (Nat.lt_trans hL hj) r hr
          have ihR := ih iR hR (Nat.lt_trans hR hj) r hr
          have hcL_pos := hback.1
          have hcR_neg := hback.2
          have hmem : ∀ l ∈ c,
              l ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause ∨
              l ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause := fun l hl =>
            (hlr l hl).elim (fun ⟨h, _⟩ => Or.inl h) (fun ⟨h, _⟩ => Or.inr h)
          have hv_ne : v ≠ 3 * r + 2 := fun heq => by
            rw [heq, kbkf_not_isExist_u hr] at hv_ex; cases hv_ex
          have fromBothAll :
              (∀ l ∈ (π.steps[iL]'(Nat.lt_trans hL hj)).clause,
                3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true) →
              (∀ l ∈ (π.steps[iR]'(Nat.lt_trans hR hj)).clause,
                3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true) →
              (∃ l ∈ c, MissingUTruth n r l = true) ∨
              (∀ l ∈ c, 3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true) :=
            fun h1 h2 => Or.inr fun l hl hgt => (hmem l hl).elim (fun a => h1 l a hgt) (fun a => h2 l a hgt)
          have hdomL := kbkf_ir_dom_inv π iL (Nat.lt_trans hL hj) r hr
          have hdomR := kbkf_ir_dom_inv π iR (Nat.lt_trans hR hj) r hr
          rcases ihL with ⟨lL, hlL, htL⟩ | hallL
          · rcases ihR with ⟨lR, hlR, htR⟩ | hallR
            · by_cases hneL : lL = ⟨v, true, τ⟩
              · by_cases hneR : lR = ⟨v, false, τ⟩
                · subst hneL; subst hneR
                  rw [missingUTruth_opp, htL] at htR; cases htR
                · exact Or.inl ⟨lR, hcR_neg lR hlR hneR, htR⟩
              · exact Or.inl ⟨lL, hcL_pos lL hlL hneL, htL⟩
            · by_cases hneL : lL = ⟨v, true, τ⟩
              · subst hneL
                rcases Nat.lt_or_gt_of_ne hv_ne with hlt_v | hgt_v
                · right; intro l hl hgt
                  rcases hmem l hl with hlL' | hlR'
                  · exact hdomL.2 ⟨⟨v, true, τ⟩, hmL, hlt_v⟩ ⟨l, hlL', hgt⟩ l hlL' hgt
                  · exact hallR l hlR' hgt
                · have hτu := hallR ⟨v, false, τ⟩ hmR hgt_v
                  dsimp only at hτu
                  refine fromBothAll ?_ hallR
                  rcases hdomL.1 with h1 | h2
                  · exact h1
                  · have hn := h2 ⟨v, true, τ⟩ hmL hgt_v; dsimp only at hn; rw [hn] at hτu; cases hτu
              · exact Or.inl ⟨lL, hcL_pos lL hlL hneL, htL⟩
          · rcases ihR with ⟨lR, hlR, htR⟩ | hallR
            · by_cases hneR : lR = ⟨v, false, τ⟩
              · subst hneR
                rcases Nat.lt_or_gt_of_ne hv_ne with hlt_v | hgt_v
                · right; intro l hl hgt
                  rcases hmem l hl with hlL' | hlR'
                  · exact hallL l hlL' hgt
                  · exact hdomR.2 ⟨⟨v, false, τ⟩, hmR, hlt_v⟩ ⟨l, hlR', hgt⟩ l hlR' hgt
                · have hτu := hallL ⟨v, true, τ⟩ hmL hgt_v
                  dsimp only at hτu
                  refine fromBothAll hallL ?_
                  rcases hdomR.1 with h1 | h2
                  · exact h1
                  · have hn := h2 ⟨v, false, τ⟩ hmR hgt_v; dsimp only at hn; rw [hn] at hτu; cases hτu
              · exact Or.inl ⟨lR, hcR_neg lR hlR hneR, htR⟩
            · exact fromBothAll hallL hallR

private theorem kbkf_all_pos_has_all_u {n : Nat} (π : IRCalcProof (kbkfPCNF n))
    {j : Nat} (hj : j < π.steps.length) (hpos : ∀ l ∈ (π.steps[j]'hj).clause, l.sign = true) :
    ∀ r < n, ∀ l ∈ (π.steps[j]'hj).clause,
      3 * r + 2 < l.var → (irLookup l.annot (3 * r + 2)).isSome = true := by
  intro r hr l hl hgt
  by_cases hcross : ∃ l₁ ∈ (π.steps[j]'hj).clause, l₁.var < 3 * r + 2
  · exact (kbkf_ir_dom_inv π j hj r hr).2 hcross ⟨l, hl, hgt⟩ l hl hgt
  · rcases kbkf_ir_missing_u_truth π j hj r hr with ⟨l₀, hl₀, htru₀⟩ | hall
    · have hls := hpos l₀ hl₀
      have hwf₀ := kbkf_irClauseWF_spec (kbkf_step_spec π hj).2 l₀ hl₀
      have hnot_lt1 : ¬(l₀.var < 3 * (r + 1)) := by
        intro hlt
        have hlt_a : l₀.var < 3 * r + 2 := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : l₀.var < (3 * r + 2) + 1)) with h | h
          · exact h
          · rw [h, kbkf_not_isExist_u hr] at hwf₀; cases hwf₀.1
        exact hcross ⟨l₀, hl₀, hlt_a⟩
      have hgt₀ : 3 * r + 2 < l₀.var := by omega
      simp only [MissingUTruth, hnot_lt1, ↓reduceIte] at htru₀
      by_cases hlt2 : l₀.var < 3 * n + 2
      · simp only [hlt2, ↓reduceIte, hls] at htru₀
        have hsome₀ : (irLookup l₀.annot (3 * r + 2)).isSome = true := by
          cases hb : (irLookup l₀.annot (3 * r + 2)).isSome with
          | true => rfl
          | false => rw [hb] at htru₀; cases htru₀
        rcases (kbkf_ir_dom_inv π j hj r hr).1 with h1' | h2'
        · exact h1' l hl hgt
        · have hn := h2' l₀ hl₀ hgt₀; rw [hn] at hsome₀; cases hsome₀
      · simp only [hlt2, ↓reduceIte, hls] at htru₀
        cases htru₀
    · exact hall l hl hgt

/-! ## Section 3: Semantic `GoodBeta` Invariant and Exponential Lower Bound -/

private def bitAtFinKBKF (n : Nat) (β : Fin (2 ^ n)) (r : Nat) : Bool :=
  bitAt β.val r

private def kbkfEAssign (n : Nat) (β : Fin (2 ^ n)) (v : Nat) : Bool :=
  if v < 3 * n then
    if v % 3 == 0 then !bitAtFinKBKF n β (v / 3)
    else bitAtFinKBKF n β (v / 3)
  else if v < 3 * n + 2 then true
  else false

private theorem kbkfEAssign_d {n r : Nat} (β : Fin (2 ^ n)) (hr : r < n) :
    kbkfEAssign n β (3 * r) = !bitAtFinKBKF n β r := by
  simp [kbkfEAssign, show 3 * r < 3 * n from by omega, show (3 * r) % 3 = 0 from by omega,
    show (3 * r) / 3 = r from by omega]

private theorem kbkfEAssign_e {n r : Nat} (β : Fin (2 ^ n)) (hr : r < n) :
    kbkfEAssign n β (3 * r + 1) = bitAtFinKBKF n β r := by
  simp [kbkfEAssign, show 3 * r + 1 < 3 * n from by omega, show (3 * r + 1) % 3 = 1 from by omega,
    show (3 * r + 1) / 3 = r from by omega]

private theorem kbkfEAssign_tail {n v : Nat} (β : Fin (2 ^ n)) (h1 : 3 * n ≤ v) (h2 : v < 3 * n + 2) :
    kbkfEAssign n β v = true := by
  simp [kbkfEAssign, show ¬(v < 3 * n) from by omega, h2]

private theorem kbkfEAssign_f {n v : Nat} (β : Fin (2 ^ n)) (h1 : 3 * n + 2 ≤ v) :
    kbkfEAssign n β v = false := by
  simp [kbkfEAssign, show ¬(v < 3 * n) from by omega, show ¬(v < 3 * n + 2) from by omega]

private def AnnotAgree (n : Nat) (β : Fin (2 ^ n)) (τ : List (Nat × Bool)) : Prop :=
  ∀ r < n, ∀ b, irLookup τ (3 * r + 2) = some b → b = bitAtFinKBKF n β r

private def IRLitBetaSat (n : Nat) (β : Fin (2 ^ n)) (l : IRLit) : Prop :=
  AnnotAgree n β l.annot ∧ kbkfEAssign n β l.var = l.sign

private def FullBetaAnnot (n : Nat) (β : Fin (2 ^ n)) (τ : List (Nat × Bool)) : Prop :=
  AnnotAgree n β τ ∧ ∀ r < n, (irLookup τ (3 * r + 2)).isSome = true

private def CoversM (n : Nat) (β : Fin (2 ^ n)) (C : IRClause) (m : Nat) : Prop :=
  (∃ l ∈ C, AnnotAgree n β l.annot ∧ l.var = 3 * n + 2 + m ∧ l.sign = true) ∨
  (∃ l ∈ C, AnnotAgree n β l.annot ∧ 3 * n ≤ l.var ∧ (irLookup l.annot (3 * m + 2)).isSome = true)

private def GoodBeta (n : Nat) (β : Fin (2 ^ n)) (C : IRClause) : Prop :=
  (∃ l ∈ C, IRLitBetaSat n β l) ∨
  (∀ m < n, CoversM n β C m) ∨
  ((∀ l ∈ C, ¬ AnnotAgree n β l.annot) ∧ (∃ l ∈ C, l.sign = false))

private theorem annotAgree_irInstLit_rev {n : Nat} {β : Fin (2 ^ n)} {ξ : List (Nat × Bool)}
    {l₀ : IRLit} (hwf : l₀.var < 4 * n + 2)
    (hcan : l₀.annot = canonAnnot (kbkfPrefix n) l₀.var l₀.annot)
    (hag : AnnotAgree n β (irInstLit (kbkfPrefix n) ξ l₀).annot) :
    AnnotAgree n β l₀.annot := by
  intro r hr b hlkp
  by_cases hgt : 3 * r + 2 < l₀.var
  · apply hag r hr b
    dsimp only [irInstLit]
    rw [kbkf_irLookup_inst_gt hr l₀.var hwf hgt, hlkp]
  · rw [hcan, irLookup_canonAnnot_kbkf (kbkf_prefix_nodup n),
      levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix hwf,
      decide_eq_false (by omega), Bool.and_false] at hlkp
    simp only [Bool.false_eq_true, ↓reduceIte] at hlkp
    cases hlkp

private theorem annotAgree_irInstLit_fwd {n : Nat} {β : Fin (2 ^ n)} {ξ : List (Nat × Bool)}
    {l₀ : IRLit} (hwf : l₀.var < 4 * n + 2)
    (hag₀ : AnnotAgree n β l₀.annot)
    (hkept : ∀ r < n, 3 * r + 2 < l₀.var → irLookup l₀.annot (3 * r + 2) = none →
      ∀ b, irLookup ξ (3 * r + 2) = some b → b = bitAtFinKBKF n β r) :
    AnnotAgree n β (irInstLit (kbkfPrefix n) ξ l₀).annot := by
  intro r hr b hlkp
  dsimp only [irInstLit] at hlkp
  by_cases hgt : 3 * r + 2 < l₀.var
  · rw [kbkf_irLookup_inst_gt hr l₀.var hwf hgt] at hlkp
    cases ha : irLookup l₀.annot (3 * r + 2) with
    | some b0 =>
        rw [ha] at hlkp
        obtain rfl := Option.some.inj hlkp
        exact hag₀ r hr b0 ha
    | none =>
        rw [ha] at hlkp
        exact hkept r hr hgt ha b hlkp
  · dsimp only [irInstAnnot] at hlkp
    rw [irLookup_canonAnnot_kbkf (kbkf_prefix_nodup n), levelOf_kbkfPrefix (by omega),
      levelOf_kbkfPrefix hwf, decide_eq_false (by omega), Bool.and_false] at hlkp
    simp only [Bool.false_eq_true, ↓reduceIte] at hlkp
    cases hlkp

private theorem goodBeta_inst {n : Nat} (_hn : 1 ≤ n) (π : IRCalcProof (kbkfPCNF n))
    (β : Fin (2 ^ n)) {j idx : Nat} (hj : j < π.steps.length)
    {ξ : List (Nat × Bool)} {c : IRClause} (hs : π.steps[j]'hj = .inst idx ξ c)
    (ih₀ : GoodBeta n β (π.steps[idx]'(Nat.lt_trans (kbkf_irInst_idx_lt hj hs) hj)).clause) :
    GoodBeta n β (π.steps[j]'hj).clause := by
  obtain ⟨hidx, hback_c, hfwd_c⟩ := kbkf_irInst_unpack hj hs
  have hcl : (π.steps[j]'hj).clause = c := by rw [hs]; rfl
  rw [hcl]
  have hidx_lt : idx < π.steps.length := Nat.lt_trans hidx hj
  have hwf₀ := kbkf_irClauseWF_spec (kbkf_step_spec π hidx_lt).2
  have keep_annot_on_all_pos :
      (∀ l₀ ∈ (π.steps[idx]'hidx_lt).clause, l₀.sign = true) →
      ∀ l₀ ∈ (π.steps[idx]'hidx_lt).clause,
        AnnotAgree n β l₀.annot → AnnotAgree n β (irInstLit (kbkfPrefix n) ξ l₀).annot := by
    intro hall_pos l₀ hl₀ hag₀
    refine annotAgree_irInstLit_fwd (hwf₀ l₀ hl₀).2.1 hag₀ ?_
    intro r hr hgt hnone
    have hsome := kbkf_all_pos_has_all_u π hidx_lt hall_pos r hr l₀ hl₀ hgt
    rw [hnone] at hsome; cases hsome
  by_cases hneg : ∃ l_neg ∈ (π.steps[idx]'hidx_lt).clause, l_neg.sign = false
  · obtain ⟨l_neg, hl_neg, hl_neg_s⟩ := hneg
    rcases ih₀ with ⟨l₀, hl₀, hsat₀⟩ | hcov₀ | ⟨hno₀, _⟩
    · by_cases hag_res : ∃ l ∈ c, AnnotAgree n β l.annot
      · by_cases hkeep : AnnotAgree n β (irInstLit (kbkfPrefix n) ξ l₀).annot
        · exact Or.inl ⟨_, hfwd_c l₀ hl₀, hkeep, hsat₀.2⟩
        · exfalso
          obtain ⟨l', hl', hag'⟩ := hag_res
          obtain ⟨l₁, hl₁, rfl⟩ := hback_c l' hl'
          have hbad : ∃ r < n, ∃ b, 3 * r + 2 < l₀.var ∧ irLookup l₀.annot (3 * r + 2) = none ∧
              irLookup ξ (3 * r + 2) = some b ∧ b ≠ bitAtFinKBKF n β r := by
            by_contra hok
            apply hkeep
            refine annotAgree_irInstLit_fwd (hwf₀ l₀ hl₀).2.1 hsat₀.1 ?_
            intro r hr hgt hnone b hlkp
            by_contra hne
            exact hok ⟨r, hr, b, hgt, hnone, hlkp, hne⟩
          obtain ⟨r, hr, b, hgt₀, hnone₀, hlkpξ, hneβ⟩ := hbad
          have hlt₁ : l₁.var < 3 * r + 2 := by
            by_contra hge₁
            have hgt₁ : 3 * r + 2 < l₁.var := by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge₁) with h | h
              · exact h
              · have hx := (hwf₀ l₁ hl₁).1
                rw [← h, kbkf_not_isExist_u hr] at hx; cases hx
            rcases (kbkf_ir_dom_inv π idx hidx_lt r hr).1 with hsome | hnone
            · have hs0 := hsome l₀ hl₀ hgt₀; rw [hnone₀] at hs0; cases hs0
            · have hn1 := hnone l₁ hl₁ hgt₁
              have hbad1 := hag' r hr b (by
                dsimp only [irInstLit]
                rw [kbkf_irLookup_inst_gt hr l₁.var (hwf₀ l₁ hl₁).2.1 hgt₁, hn1, hlkpξ])
              exact hneβ hbad1
          have hsome₀ := (kbkf_ir_dom_inv π idx hidx_lt r hr).2 ⟨l₁, hl₁, hlt₁⟩
            ⟨l₀, hl₀, hgt₀⟩ l₀ hl₀ hgt₀
          rw [hnone₀] at hsome₀; cases hsome₀
      · refine Or.inr (Or.inr ⟨fun l hl ha => hag_res ⟨l, hl, ha⟩, ?_⟩)
        exact ⟨irInstLit (kbkfPrefix n) ξ l_neg, hfwd_c l_neg hl_neg, hl_neg_s⟩
    · by_cases hag_ge : ∀ l₀ ∈ (π.steps[idx]'hidx_lt).clause,
          AnnotAgree n β l₀.annot → 3 * n ≤ l₀.var →
          AnnotAgree n β (irInstLit (kbkfPrefix n) ξ l₀).annot
      · refine Or.inr (Or.inl fun m hm => ?_)
        rcases hcov₀ m hm with ⟨l₀, hl₀, hag₀, hlv₀, hls₀⟩ | ⟨l₀, hl₀, hag₀, hle₀, hsome₀⟩
        · exact Or.inl ⟨irInstLit (kbkfPrefix n) ξ l₀, hfwd_c l₀ hl₀,
            hag_ge l₀ hl₀ hag₀ (by omega), hlv₀, hls₀⟩
        · refine Or.inr ⟨irInstLit (kbkfPrefix n) ξ l₀, hfwd_c l₀ hl₀,
            hag_ge l₀ hl₀ hag₀ hle₀, hle₀, ?_⟩
          dsimp only [irInstLit]
          rw [kbkf_irLookup_inst_gt hm l₀.var (hwf₀ l₀ hl₀).2.1 (by omega)]
          cases hx : irLookup l₀.annot (3 * m + 2) with
          | none => rw [hx] at hsome₀; cases hsome₀
          | some b => rfl
      · have hfail : ∃ l₀ ∈ (π.steps[idx]'hidx_lt).clause,
            AnnotAgree n β l₀.annot ∧ 3 * n ≤ l₀.var ∧
            ¬ AnnotAgree n β (irInstLit (kbkfPrefix n) ξ l₀).annot := by
          by_contra hok; apply hag_ge; intro l₀ hl₀ hag₀ hle₀
          by_contra hbad; exact hok ⟨l₀, hl₀, hag₀, hle₀, hbad⟩
        obtain ⟨l₀, hl₀, hag₀, hle₀, hbad₀⟩ := hfail
        have hbad : ∃ r < n, ∃ b, 3 * r + 2 < l₀.var ∧ irLookup l₀.annot (3 * r + 2) = none ∧
            irLookup ξ (3 * r + 2) = some b ∧ b ≠ bitAtFinKBKF n β r := by
          by_contra hok; apply hbad₀
          refine annotAgree_irInstLit_fwd (hwf₀ l₀ hl₀).2.1 hag₀ ?_
          intro r hr hgt hnone b hlkp; by_contra hne; exact hok ⟨r, hr, b, hgt, hnone, hlkp, hne⟩
        obtain ⟨r, hr, b, hgt₀, hnone₀, hlkpξ, hneβ⟩ := hbad
        have hno_lt : ¬ ∃ l₁ ∈ (π.steps[idx]'hidx_lt).clause, l₁.var < 3 * r + 2 := fun hcross => by
          have hs0 := (kbkf_ir_dom_inv π idx hidx_lt r hr).2 hcross ⟨l₀, hl₀, hgt₀⟩ l₀ hl₀ hgt₀
          rw [hnone₀] at hs0; cases hs0
        have hall_none : ∀ l₁ ∈ (π.steps[idx]'hidx_lt).clause,
            3 * r + 2 < l₁.var → irLookup l₁.annot (3 * r + 2) = none := by
          rcases (kbkf_ir_dom_inv π idx hidx_lt r hr).1 with hsome | hnone
          · have hs0 := hsome l₀ hl₀ hgt₀; rw [hnone₀] at hs0; cases hs0
          · exact hnone
        refine Or.inr (Or.inr ⟨fun l hl hag => ?_,
          ⟨irInstLit (kbkfPrefix n) ξ l_neg, hfwd_c l_neg hl_neg, hl_neg_s⟩⟩)
        obtain ⟨l₁, hl₁, rfl⟩ := hback_c l hl
        have hgt₁ : 3 * r + 2 < l₁.var := by
          by_contra hle₁
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle₁) with h | h
          · exact hno_lt ⟨l₁, hl₁, h⟩
          · have hx := (hwf₀ l₁ hl₁).1; rw [h, kbkf_not_isExist_u hr] at hx; cases hx
        have hn1 := hall_none l₁ hl₁ hgt₁
        have hbad1 := hag r hr b (by
          dsimp only [irInstLit]
          rw [kbkf_irLookup_inst_gt hr l₁.var (hwf₀ l₁ hl₁).2.1 hgt₁, hn1, hlkpξ])
        exact hneβ hbad1
    · refine Or.inr (Or.inr ⟨fun l hl hag => ?_,
        ⟨irInstLit (kbkfPrefix n) ξ l_neg, hfwd_c l_neg hl_neg, hl_neg_s⟩⟩)
      obtain ⟨l₀, hl₀, rfl⟩ := hback_c l hl
      exact hno₀ l₀ hl₀ (annotAgree_irInstLit_rev (hwf₀ l₀ hl₀).2.1 (hwf₀ l₀ hl₀).2.2.2 hag)
  · have hall_pos : ∀ l₀ ∈ (π.steps[idx]'hidx_lt).clause, l₀.sign = true := by
      intro l₀ hl₀
      cases hs₀ : l₀.sign with
      | true => rfl
      | false => exact False.elim (hneg ⟨l₀, hl₀, hs₀⟩)
    rcases ih₀ with ⟨l₀, hl₀, hsat₀⟩ | hcov₀ | ⟨_, l_neg, hl_neg, hl_neg_s⟩
    · exact Or.inl ⟨irInstLit (kbkfPrefix n) ξ l₀, hfwd_c l₀ hl₀,
        keep_annot_on_all_pos hall_pos l₀ hl₀ hsat₀.1, hsat₀.2⟩
    · refine Or.inr (Or.inl fun m hm => ?_)
      rcases hcov₀ m hm with ⟨l₀, hl₀, hag₀, hlv₀, hls₀⟩ | ⟨l₀, hl₀, hag₀, hle₀, hsome₀⟩
      · exact Or.inl ⟨irInstLit (kbkfPrefix n) ξ l₀, hfwd_c l₀ hl₀,
          keep_annot_on_all_pos hall_pos l₀ hl₀ hag₀, hlv₀, hls₀⟩
      · refine Or.inr ⟨irInstLit (kbkfPrefix n) ξ l₀, hfwd_c l₀ hl₀,
          keep_annot_on_all_pos hall_pos l₀ hl₀ hag₀, hle₀, ?_⟩
        dsimp only [irInstLit]
        rw [kbkf_irLookup_inst_gt hm l₀.var (hwf₀ l₀ hl₀).2.1 (by omega)]
        cases hx : irLookup l₀.annot (3 * m + 2) with
        | none => rw [hx] at hsome₀; cases hsome₀
        | some b => rfl
    · rw [hall_pos l_neg hl_neg] at hl_neg_s; cases hl_neg_s

private theorem goodBeta_resolve {n : Nat} (_hn : 1 ≤ n) (π : IRCalcProof (kbkfPCNF n))
    (β : Fin (2 ^ n))
    (hno_full : ∀ j (hj : j < π.steps.length), ∀ v τ iL iR c,
      π.steps[j]'hj = .resolve v τ iL iR c → ¬(3 * n ≤ v ∧ FullBetaAnnot n β τ))
    {j v iL iR : Nat} (hj : j < π.steps.length) {τ : List (Nat × Bool)} {c : IRClause}
    (hs : π.steps[j]'hj = .resolve v τ iL iR c)
    (ihL : GoodBeta n β (π.steps[iL]'(Nat.lt_trans (kbkf_irResolve_unpack hj hs).1 hj)).clause)
    (ihR : GoodBeta n β (π.steps[iR]'(Nat.lt_trans (kbkf_irResolve_unpack hj hs).2.1 hj)).clause) :
    GoodBeta n β (π.steps[j]'hj).clause := by
  obtain ⟨hL, hR, _, hv_lt, _, hmL, hmR, hlr, hback⟩ := kbkf_irResolve_unpack hj hs
  have hcl : (π.steps[j]'hj).clause = c := by rw [hs]; rfl
  rw [hcl]
  have hL_lt : iL < π.steps.length := Nat.lt_trans hL hj
  have hR_lt : iR < π.steps.length := Nat.lt_trans hR hj
  have hcL_pos := hback.1
  have hcR_neg := hback.2
  have hmem : ∀ l ∈ c,
      l ∈ (π.steps[iL]'hL_lt).clause ∨ l ∈ (π.steps[iR]'hR_lt).clause := fun l hl =>
    (hlr l hl).elim (fun ⟨h, _⟩ => Or.inl h) (fun ⟨h, _⟩ => Or.inr h)
  by_cases hagτ : AnnotAgree n β τ
  · have case3L : ((∀ l ∈ (π.steps[iL]'hL_lt).clause, ¬ AnnotAgree n β l.annot) ∧
        (∃ l ∈ (π.steps[iL]'hL_lt).clause, l.sign = false)) → False := fun h =>
      h.1 ⟨v, true, τ⟩ hmL hagτ
    have case3R : ((∀ l ∈ (π.steps[iR]'hR_lt).clause, ¬ AnnotAgree n β l.annot) ∧
        (∃ l ∈ (π.steps[iR]'hR_lt).clause, l.sign = false)) → False := fun h =>
      h.1 ⟨v, false, τ⟩ hmR hagτ
    rcases Nat.lt_or_ge v (3 * n) with hv_small | hv_ge
    · cases hev : kbkfEAssign n β v with
      | false =>
          rcases ihL with ⟨l, hl, hsat⟩ | hcov | h3
          · exact Or.inl ⟨l, hcL_pos l hl (fun heq => by
              have h1 := hsat.2; rw [heq] at h1; dsimp at h1; rw [hev] at h1; cases h1), hsat⟩
          · refine Or.inr (Or.inl fun m hm => ?_)
            rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
            · exact Or.inl ⟨l, hcL_pos l hl (fun heq => by
                have := congrArg IRLit.var heq; dsimp at this; omega), hag, hlv, hls⟩
            · exact Or.inr ⟨l, hcL_pos l hl (fun heq => by
                have := congrArg IRLit.var heq; dsimp at this; omega), hag, hle, hsome⟩
          · exact False.elim (case3L h3)
      | true =>
          rcases ihR with ⟨l, hl, hsat⟩ | hcov | h3
          · exact Or.inl ⟨l, hcR_neg l hl (fun heq => by
              have h1 := hsat.2; rw [heq] at h1; dsimp at h1; rw [hev] at h1; cases h1), hsat⟩
          · refine Or.inr (Or.inl fun m hm => ?_)
            rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
            · exact Or.inl ⟨l, hcR_neg l hl (fun heq => by
                have := congrArg IRLit.var heq; dsimp at this; omega), hag, hlv, hls⟩
            · exact Or.inr ⟨l, hcR_neg l hl (fun heq => by
                have := congrArg IRLit.var heq; dsimp at this; omega), hag, hle, hsome⟩
          · exact False.elim (case3R h3)
    · rcases Nat.lt_or_ge v (3 * n + 2) with hv_tail | hv_f
      · have hev : kbkfEAssign n β v = true := kbkfEAssign_tail β hv_ge hv_tail
        rcases ihR with ⟨l, hl, hsat⟩ | hcov | h3
        · exact Or.inl ⟨l, hcR_neg l hl (fun heq => by
            have h1 := hsat.2; rw [heq] at h1; dsimp at h1; rw [hev] at h1; cases h1), hsat⟩
        · by_cases hex_f : ∃ l₀ ∈ (π.steps[iR]'hR_lt).clause,
              AnnotAgree n β l₀.annot ∧ 3 * n + 2 ≤ l₀.var ∧ l₀.sign = true
          · obtain ⟨l₀, hl₀, hag₀, hge₀, _⟩ := hex_f
            have hl₀_j : l₀ ∈ c :=
              hcR_neg l₀ hl₀ (fun heq => by have := congrArg IRLit.var heq; dsimp at this; omega)
            refine Or.inr (Or.inl fun m hm => ?_)
            rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
            · exact Or.inl ⟨l, hcR_neg l hl (fun heq => by
                have := congrArg IRLit.var heq; dsimp at this; omega), hag, hlv, hls⟩
            · refine Or.inr ⟨l₀, hl₀_j, hag₀, by omega, ?_⟩
              rcases (kbkf_ir_dom_inv π iR hR_lt m hm).1 with h1 | h2
              · exact h1 l₀ hl₀ (by omega)
              · have hn := h2 l hl (by omega); rw [hn] at hsome; cases hsome
          · exfalso
            refine hno_full j hj v τ iL iR c hs ⟨hv_ge, hagτ, fun m hm => ?_⟩
            rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
            · exact False.elim (hex_f ⟨l, hl, hag, by omega, hls⟩)
            · rcases (kbkf_ir_dom_inv π iR hR_lt m hm).1 with h1 | h2
              · exact h1 ⟨v, false, τ⟩ hmR (by dsimp; omega)
              · have hn := h2 l hl (by omega); rw [hn] at hsome; cases hsome
        · exact False.elim (case3R h3)
      · have hev : kbkfEAssign n β v = false := kbkfEAssign_f β hv_f
        have hkm_lt : v - (3 * n + 2) < n := by omega
        have hvk_eq : v = 3 * n + 2 + (v - (3 * n + 2)) := by omega
        have hτk := kbkf_ir_neg_f_has_u π iR hR_lt ⟨v, false, τ⟩ hmR (v - (3 * n + 2)) hkm_lt hvk_eq rfl
        rcases ihL with ⟨l, hl, hsat⟩ | hcov | h3
        · exact Or.inl ⟨l, hcL_pos l hl (fun heq => by
            have h1 := hsat.2; rw [heq] at h1; dsimp at h1; rw [hev] at h1; cases h1), hsat⟩
        · by_cases hex_f : ∃ l₀ ∈ (π.steps[iL]'hL_lt).clause,
              l₀ ≠ ⟨v, true, τ⟩ ∧ AnnotAgree n β l₀.annot ∧ 3 * n + 2 ≤ l₀.var ∧ l₀.sign = true
          · obtain ⟨l₀, hl₀, hne₀, hag₀, hge₀, _⟩ := hex_f
            have hl₀_j : l₀ ∈ c := hcL_pos l₀ hl₀ hne₀
            refine Or.inr (Or.inl fun m hm => ?_)
            by_cases hmk : m = v - (3 * n + 2)
            · refine Or.inr ⟨l₀, hl₀_j, hag₀, by omega, ?_⟩
              rw [hmk]
              rcases (kbkf_ir_dom_inv π iL hL_lt (v - (3 * n + 2)) hkm_lt).1 with h1 | h2
              · exact h1 l₀ hl₀ (by omega)
              · have hn := h2 ⟨v, true, τ⟩ hmL (by dsimp; omega)
                dsimp only at hn; rw [hn] at hτk; cases hτk
            · rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
              · exact Or.inl ⟨l, hcL_pos l hl (fun heq => by
                  have hveq := congrArg IRLit.var heq; dsimp at hveq; omega), hag, hlv, hls⟩
              · refine Or.inr ⟨l₀, hl₀_j, hag₀, by omega, ?_⟩
                rcases (kbkf_ir_dom_inv π iL hL_lt m hm).1 with h1 | h2
                · exact h1 l₀ hl₀ (by omega)
                · have hn := h2 l hl (by omega); rw [hn] at hsome; cases hsome
          · exfalso
            refine hno_full j hj v τ iL iR c hs ⟨hv_ge, hagτ, fun m hm => ?_⟩
            by_cases hmk : m = v - (3 * n + 2)
            · rw [hmk]; exact hτk
            · rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
              · exact False.elim (hex_f ⟨l, hl, fun heq => by
                  have := congrArg IRLit.var heq; dsimp at this; omega, hag, by omega, hls⟩)
              · rcases (kbkf_ir_dom_inv π iL hL_lt m hm).1 with h1 | h2
                · exact h1 ⟨v, true, τ⟩ hmL (by dsimp; omega)
                · have hn := h2 l hl (by omega); rw [hn] at hsome; cases hsome
        · exact False.elim (case3L h3)
  · have keepL_sat : (∃ l ∈ (π.steps[iL]'hL_lt).clause, IRLitBetaSat n β l) →
        GoodBeta n β c := fun ⟨l, hl, hsat⟩ =>
      Or.inl ⟨l, hcL_pos l hl (fun heq => hagτ (by subst heq; exact hsat.1)), hsat⟩
    have keepR_sat : (∃ l ∈ (π.steps[iR]'hR_lt).clause, IRLitBetaSat n β l) →
        GoodBeta n β c := fun ⟨l, hl, hsat⟩ =>
      Or.inl ⟨l, hcR_neg l hl (fun heq => hagτ (by subst heq; exact hsat.1)), hsat⟩
    have keepL_cov : (∀ m < n, CoversM n β (π.steps[iL]'hL_lt).clause m) →
        GoodBeta n β c := fun hcov => by
      refine Or.inr (Or.inl fun m hm => ?_)
      rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
      · exact Or.inl ⟨l, hcL_pos l hl (fun heq => hagτ (by subst heq; exact hag)),
          hag, hlv, hls⟩
      · exact Or.inr ⟨l, hcL_pos l hl (fun heq => hagτ (by subst heq; exact hag)),
          hag, hle, hsome⟩
    have keepR_cov : (∀ m < n, CoversM n β (π.steps[iR]'hR_lt).clause m) →
        GoodBeta n β c := fun hcov => by
      refine Or.inr (Or.inl fun m hm => ?_)
      rcases hcov m hm with ⟨l, hl, hag, hlv, hls⟩ | ⟨l, hl, hag, hle, hsome⟩
      · exact Or.inl ⟨l, hcR_neg l hl (fun heq => hagτ (by subst heq; exact hag)),
          hag, hlv, hls⟩
      · exact Or.inr ⟨l, hcR_neg l hl (fun heq => hagτ (by subst heq; exact hag)),
          hag, hle, hsome⟩
    rcases ihL with h1L | h2L | ⟨hnoL, l_negL, hl_negL, hsignL⟩
    · exact keepL_sat h1L
    · exact keepL_cov h2L
    · rcases ihR with h1R | h2R | ⟨hnoR, _, _, _⟩
      · exact keepR_sat h1R
      · exact keepR_cov h2R
      · refine Or.inr (Or.inr ⟨fun l hl => (hmem l hl).elim (hnoL l) (hnoR l), ?_⟩)
        refine ⟨l_negL, hcL_pos l_negL hl_negL (fun heq => ?_), hsignL⟩
        have hseq := congrArg IRLit.sign heq; dsimp at hseq; rw [hsignL] at hseq; cases hseq

private theorem kbkf_ir_goodBeta {n : Nat} (hn : 1 ≤ n) (π : IRCalcProof (kbkfPCNF n))
    (β : Fin (2 ^ n))
    (hno_full : ∀ j (hj : j < π.steps.length), ∀ v τ iL iR c,
      π.steps[j]'hj = .resolve v τ iL iR c → ¬(3 * n ≤ v ∧ FullBetaAnnot n β τ)) :
    ∀ j (hj : j < π.steps.length), GoodBeta n β (π.steps[j]'hj).clause := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj
      cases hs : π.steps[j]'hj with
      | axiomClause raw c =>
          obtain ⟨hraw_in, ξ, hξ, hiff⟩ := kbkf_irAxiom_unpack hj hs
          dsimp only [IRStep.clause]
          have hax_mem : ∀ ql ∈ raw, isExistVar (kbkfPrefix n) ql.var = true →
              ⟨ql.var, ql.sign, canonAnnot (kbkfPrefix n) ql.var ξ⟩ ∈ c := fun ql hql hex =>
            (hiff _).mpr (List.mem_map.mpr ⟨ql, List.mem_filter.mpr ⟨hql, hex⟩, rfl⟩)
          have hback : ∀ l ∈ c, ∃ ql ∈ raw, isExistVar (kbkfPrefix n) ql.var = true ∧
              l = ⟨ql.var, ql.sign, canonAnnot (kbkfPrefix n) ql.var ξ⟩ := by
            intro l hl
            obtain ⟨ql, hqf, rfl⟩ := List.mem_map.mp ((hiff l).mp hl)
            obtain ⟨hql, hex⟩ := List.mem_filter.mp hqf
            exact ⟨ql, hql, hex, rfl⟩
          have hξ_spec := univLitsFalsifying_spec_kbkf raw ξ hξ
          have agree_of_raw_none :
              (∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → b = bitAtFinKBKF n β r) →
              ∀ ql : QLit, ql.var < 4 * n + 2 →
                AnnotAgree n β (canonAnnot (kbkfPrefix n) ql.var ξ) := by
            intro hξ_ag ql hqlv r hr b hlkp
            rw [irLookup_canonAnnot_kbkf (kbkf_prefix_nodup n), kbkf_isUniv_of_lt hr,
              levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix hqlv] at hlkp
            by_cases hgt : 3 * r + 2 < ql.var
            · simp [hgt] at hlkp; exact hξ_ag r hr b hlkp
            · simp [hgt] at hlkp
          rcases kbkf_matrix_cases hraw_in with rfl | ⟨i, hi, rfl | rfl⟩ | (rfl | rfl) | ⟨k, hk, rfl | rfl⟩
          · have hξ_ag : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → b = bitAtFinKBKF n β r := by
              intro r hr b hb
              have hmem := ((hξ_spec (3 * r + 2) b).mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h <;> (have hv := congrArg QLit.var h; dsimp at hv; omega)
            cases hb0 : bitAtFinKBKF n β 0
            · refine Or.inl ⟨_, hax_mem ⟨0, true⟩ List.mem_cons_self
                (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
              refine ⟨agree_of_raw_none hξ_ag ⟨0, true⟩ (by dsimp; omega), ?_⟩
              simpa [kbkfEAssign_d β (show 0 < n by omega)] using congrArg Bool.not hb0
            · refine Or.inl ⟨_, hax_mem ⟨1, true⟩ (by simp)
                (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
              refine ⟨agree_of_raw_none hξ_ag ⟨1, true⟩ (by dsimp; omega), ?_⟩
              simpa [kbkfEAssign_e β (show 0 < n by omega)] using hb0
          · have hξ_b : irLookup ξ (3 * i + 2) = some false :=
              (hξ_spec (3 * i + 2) false).mpr
                ⟨kbkf_isUniv_of_lt hi, List.mem_cons_of_mem _ List.mem_cons_self⟩
            have hξ_only : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → r = i ∧ b = false := by
              intro r hr b hb
              have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h | h | h
              · have hv := congrArg QLit.var h; dsimp at hv; omega
              · refine ⟨by have hv := congrArg QLit.var h; dsimp at hv; omega, ?_⟩
                have hs' := congrArg QLit.sign h; dsimp at hs'; cases b <;> simp_all
              · have hv := congrArg QLit.var h; dsimp at hv; omega
              · have hv := congrArg QLit.var h; dsimp at hv; omega
            cases hbi : bitAtFinKBKF n β i
            · have hξ_ag : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → b = bitAtFinKBKF n β r := by
                intro r hr b hb; obtain ⟨rfl, rfl⟩ := hξ_only r hr b hb; exact hbi.symm
              by_cases hi1 : i + 1 < n
              · cases hbi1 : bitAtFinKBKF n β (i + 1)
                · refine Or.inl ⟨_, hax_mem ⟨3 * (i + 1), true⟩ (by simp)
                    (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                  refine ⟨agree_of_raw_none hξ_ag ⟨3 * (i + 1), true⟩ (by dsimp; omega), ?_⟩
                  simpa [kbkfEAssign_d β hi1] using congrArg Bool.not hbi1
                · refine Or.inl ⟨_, hax_mem ⟨3 * (i + 1) + 1, true⟩ (by simp)
                    (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                  refine ⟨agree_of_raw_none hξ_ag ⟨3 * (i + 1) + 1, true⟩ (by dsimp; omega), ?_⟩
                  simpa [kbkfEAssign_e β hi1] using hbi1
              · refine Or.inl ⟨_, hax_mem ⟨3 * (i + 1), true⟩ (by simp)
                  (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                refine ⟨agree_of_raw_none hξ_ag ⟨3 * (i + 1), true⟩ (by dsimp; omega), ?_⟩
                exact kbkfEAssign_tail β (by dsimp; omega) (by dsimp; omega)
            · refine Or.inl ⟨_, hax_mem ⟨3 * i, false⟩ List.mem_cons_self
                (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
              refine ⟨fun r hr b hb => ?_, ?_⟩
              · rw [irLookup_canonAnnot_kbkf (kbkf_prefix_nodup n), kbkf_isUniv_of_lt hr,
                  levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix (by dsimp; omega)] at hb
                dsimp only at hb
                by_cases hgt : 3 * r + 2 < 3 * i
                · simp [hgt] at hb; obtain ⟨rfl, _⟩ := hξ_only r hr b hb; omega
                · simp [hgt] at hb
              · simpa [kbkfEAssign_d β hi] using congrArg Bool.not hbi
          · have hξ_b : irLookup ξ (3 * i + 2) = some true :=
              (hξ_spec (3 * i + 2) true).mpr
                ⟨kbkf_isUniv_of_lt hi, List.mem_cons_of_mem _ List.mem_cons_self⟩
            have hξ_only : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → r = i ∧ b = true := by
              intro r hr b hb
              have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h | h | h
              · have hv := congrArg QLit.var h; dsimp at hv; omega
              · refine ⟨by have hv := congrArg QLit.var h; dsimp at hv; omega, ?_⟩
                have hs' := congrArg QLit.sign h; dsimp at hs'; cases b <;> simp_all
              · have hv := congrArg QLit.var h; dsimp at hv; omega
              · have hv := congrArg QLit.var h; dsimp at hv; omega
            cases hbi : bitAtFinKBKF n β i
            · refine Or.inl ⟨_, hax_mem ⟨3 * i + 1, false⟩ List.mem_cons_self
                (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
              refine ⟨fun r hr b hb => ?_, ?_⟩
              · rw [irLookup_canonAnnot_kbkf (kbkf_prefix_nodup n), kbkf_isUniv_of_lt hr,
                  levelOf_kbkfPrefix (by omega), levelOf_kbkfPrefix (by dsimp; omega)] at hb
                dsimp only at hb
                by_cases hgt : 3 * r + 2 < 3 * i + 1
                · simp [hgt] at hb; obtain ⟨rfl, _⟩ := hξ_only r hr b hb; omega
                · simp [hgt] at hb
              · simpa [kbkfEAssign_e β hi] using hbi
            · have hξ_ag : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → b = bitAtFinKBKF n β r := by
                intro r hr b hb; obtain ⟨rfl, rfl⟩ := hξ_only r hr b hb; exact hbi.symm
              by_cases hi1 : i + 1 < n
              · cases hbi1 : bitAtFinKBKF n β (i + 1)
                · refine Or.inl ⟨_, hax_mem ⟨3 * (i + 1), true⟩ (by simp)
                    (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                  refine ⟨agree_of_raw_none hξ_ag ⟨3 * (i + 1), true⟩ (by dsimp; omega), ?_⟩
                  simpa [kbkfEAssign_d β hi1] using congrArg Bool.not hbi1
                · refine Or.inl ⟨_, hax_mem ⟨3 * (i + 1) + 1, true⟩ (by simp)
                    (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                  refine ⟨agree_of_raw_none hξ_ag ⟨3 * (i + 1) + 1, true⟩ (by dsimp; omega), ?_⟩
                  simpa [kbkfEAssign_e β hi1] using hbi1
              · refine Or.inl ⟨_, hax_mem ⟨3 * (i + 1), true⟩ (by simp)
                  (kbkf_isExist_of_lt (by dsimp; omega) (fun h => by dsimp at h; omega)), ?_⟩
                refine ⟨agree_of_raw_none hξ_ag ⟨3 * (i + 1), true⟩ (by dsimp; omega), ?_⟩
                exact kbkfEAssign_tail β (by dsimp; omega) (by dsimp; omega)
          · refine Or.inr (Or.inl fun m hm => Or.inl ?_)
            have hξ_ag : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → b = bitAtFinKBKF n β r := by
              intro r hr b hb
              have hm' := ((hξ_spec (3 * r + 2) b).mp hb).2
              rcases List.mem_cons.mp hm' with h | hft
              · have hv := congrArg QLit.var h; dsimp at hv; omega
              · obtain ⟨m', _, hft_eq⟩ := List.mem_map.mp hft
                have hv := congrArg QLit.var hft_eq; dsimp at hv; omega
            have hmem_ft : (⟨3 * n + 2 + m, true⟩ : QLit) ∈ ⟨3 * n, false⟩ :: kbkfFTail n n :=
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n + 2 + m) (by omega) (fun h => by omega)
            exact ⟨_, hax_mem _ hmem_ft hex, agree_of_raw_none hξ_ag _ (by dsimp; omega), rfl, rfl⟩
          · refine Or.inr (Or.inl fun m hm => Or.inl ?_)
            have hξ_ag : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → b = bitAtFinKBKF n β r := by
              intro r hr b hb
              have hm' := ((hξ_spec (3 * r + 2) b).mp hb).2
              rcases List.mem_cons.mp hm' with h | hft
              · have hv := congrArg QLit.var h; dsimp at hv; omega
              · obtain ⟨m', _, hft_eq⟩ := List.mem_map.mp hft
                have hv := congrArg QLit.var hft_eq; dsimp at hv; omega
            have hmem_ft : (⟨3 * n + 2 + m, true⟩ : QLit) ∈ ⟨3 * n + 1, false⟩ :: kbkfFTail n n :=
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n + 2 + m) (by omega) (fun h => by omega)
            exact ⟨_, hax_mem _ hmem_ft hex, agree_of_raw_none hξ_ag _ (by dsimp; omega), rfl, rfl⟩
          · have hξ_b : irLookup ξ (3 * k + 2) = some false :=
              (hξ_spec (3 * k + 2) false).mpr ⟨kbkf_isUniv_of_lt hk, List.mem_cons_self⟩
            have hξ_only : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → r = k ∧ b = false := by
              intro r hr b hb
              have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h
              · refine ⟨by have hv := congrArg QLit.var h; dsimp at hv; omega, ?_⟩
                have hs' := congrArg QLit.sign h; dsimp at hs'; cases b <;> simp_all
              · have hv := congrArg QLit.var h; dsimp at hv; omega
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n + 2 + k) (by omega) (fun h => by omega)
            have hmem_f := hax_mem ⟨3 * n + 2 + k, false⟩
              (List.mem_cons_of_mem _ List.mem_cons_self) hex
            cases hbk : bitAtFinKBKF n β k
            · refine Or.inl ⟨_, hmem_f, ?_, kbkfEAssign_f β (by dsimp; omega)⟩
              refine agree_of_raw_none (fun r hr b hb => ?_) ⟨3 * n + 2 + k, false⟩ (by dsimp; omega)
              obtain ⟨rfl, rfl⟩ := hξ_only r hr b hb; exact hbk.symm
            · refine Or.inr (Or.inr ⟨fun l hl hag => ?_, _, hmem_f, rfl⟩)
              obtain ⟨ql, hql, hexq, rfl⟩ := hback l hl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
              rcases hql with rfl | rfl
              · dsimp at hexq; rw [kbkf_not_isExist_u hk] at hexq; cases hexq
              · have hbad := hag k hk false (by
                  dsimp only
                  rw [kbkf_irLookup_canonAnnot_gt hk (by omega) (by omega), hξ_b])
                rw [hbk] at hbad; cases hbad
          · have hξ_b : irLookup ξ (3 * k + 2) = some true :=
              (hξ_spec (3 * k + 2) true).mpr ⟨kbkf_isUniv_of_lt hk, List.mem_cons_self⟩
            have hξ_only : ∀ r < n, ∀ b, irLookup ξ (3 * r + 2) = some b → r = k ∧ b = true := by
              intro r hr b hb
              have hm := ((hξ_spec (3 * r + 2) b).mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h
              · refine ⟨by have hv := congrArg QLit.var h; dsimp at hv; omega, ?_⟩
                have hs' := congrArg QLit.sign h; dsimp at hs'; cases b <;> simp_all
              · have hv := congrArg QLit.var h; dsimp at hv; omega
            have hex := kbkf_isExist_of_lt (n := n) (v := 3 * n + 2 + k) (by omega) (fun h => by omega)
            have hmem_f := hax_mem ⟨3 * n + 2 + k, false⟩
              (List.mem_cons_of_mem _ List.mem_cons_self) hex
            cases hbk : bitAtFinKBKF n β k
            · refine Or.inr (Or.inr ⟨fun l hl hag => ?_, _, hmem_f, rfl⟩)
              obtain ⟨ql, hql, hexq, rfl⟩ := hback l hl
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hql
              rcases hql with rfl | rfl
              · dsimp at hexq; rw [kbkf_not_isExist_u hk] at hexq; cases hexq
              · have hbad := hag k hk true (by
                  dsimp only
                  rw [kbkf_irLookup_canonAnnot_gt hk (by omega) (by omega), hξ_b])
                rw [hbk] at hbad; cases hbad
            · refine Or.inl ⟨_, hmem_f, ?_, kbkfEAssign_f β (by dsimp; omega)⟩
              refine agree_of_raw_none (fun r hr b hb => ?_) ⟨3 * n + 2 + k, false⟩ (by dsimp; omega)
              obtain ⟨rfl, rfl⟩ := hξ_only r hr b hb; exact hbk.symm
      | inst idx ξ c =>
          have hidx := (kbkf_irInst_unpack hj hs).1
          have hg := goodBeta_inst hn π β hj hs (ih idx hidx (Nat.lt_trans hidx hj))
          simpa only [hs] using hg
      | resolve v τ iL iR c =>
          have hL := (kbkf_irResolve_unpack hj hs).1
          have hR := (kbkf_irResolve_unpack hj hs).2.1
          have hg := goodBeta_resolve hn π β hno_full hj hs
            (ih iL hL (Nat.lt_trans hL hj)) (ih iR hR (Nat.lt_trans hR hj))
          simpa only [hs] using hg

/-- **Unconditional Exponential `IR-calc` Lower Bound on `KBKF_n`:**
Every `IRCalcProof (kbkfPCNF n)` requires at least `2 ^ n` steps
(whereas `LD-Q-Res` and `QU-Res` refute `kbkfPCNF n` in `O(n)` steps). -/
theorem irCalc_kbkf_exp_lower_bound (n : Nat) (π : IRCalcProof (kbkfPCNF n)) :
    2 ^ n ≤ π.size := by
  by_cases hn0 : n = 0
  · subst hn0; exact π.one_le_size
  · have hn : 1 ≤ n := by omega
    let stepOk (β : Fin (2 ^ n)) (s : IRStep) : Bool :=
      match s with
      | .resolve v τ _ _ _ =>
          decide (3 * n ≤ v) &&
          (List.range n).all fun r =>
            match irLookup τ (3 * r + 2) with
            | none => false
            | some b => decide (b = bitAtFinKBKF n β r)
      | _ => false
    have hstepOk_iff : ∀ (β : Fin (2 ^ n)) (s : IRStep),
        stepOk β s = true ↔ ∃ v τ iL iR c,
          s = .resolve v τ iL iR c ∧ 3 * n ≤ v ∧ FullBetaAnnot n β τ := by
      intro β s
      cases s with
      | axiomClause _ _ => simp [stepOk]
      | inst _ _ _ => simp [stepOk]
      | resolve v τ iL iR c =>
          simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
          constructor
          · rintro ⟨hv, hall⟩
            refine ⟨v, τ, iL, iR, c, rfl, hv, fun r hr b hb => ?_, fun r hr => ?_⟩
            · have hr_ok := hall r hr; rw [hb] at hr_ok; exact of_decide_eq_true hr_ok
            · have hr_ok := hall r hr
              cases hb : irLookup τ (3 * r + 2) with
              | none => rw [hb] at hr_ok; cases hr_ok
              | some b => rfl
          · rintro ⟨_, _, _, _, _, heq, hv, hag, hsome⟩
            cases heq
            refine ⟨hv, fun r hr => ?_⟩
            cases hb : irLookup τ (3 * r + 2) with
            | none => have hs := hsome r hr; rw [hb] at hs; cases hs
            | some b => exact decide_eq_true (hag r hr b hb)
    let pickJ (β : Fin (2 ^ n)) : Nat :=
      ((List.range π.steps.length).find? fun j =>
        match π.steps[j]? with
        | none => false
        | some s => stepOk β s).getD 0
    have hpick : ∀ β : Fin (2 ^ n),
        ∃ hj : pickJ β < π.steps.length, stepOk β (π.steps[pickJ β]'hj) = true := by
      intro β
      have hex : ∃ j : Nat, ∃ hj : j < π.steps.length, stepOk β (π.steps[j]'hj) = true := by
        by_contra hnone
        have hno_full : ∀ j (hj : j < π.steps.length), ∀ v τ iL iR c,
            π.steps[j]'hj = .resolve v τ iL iR c → ¬(3 * n ≤ v ∧ FullBetaAnnot n β τ) := by
          intro j hj v τ iL iR c hs ⟨hge, hfull⟩
          apply hnone
          exact ⟨j, hj, (hstepOk_iff β _).mpr ⟨v, τ, iL, iR, c, hs, hge, hfull⟩⟩
        have hlast_lt : π.steps.length - 1 < π.steps.length := by
          have := List.length_pos_of_ne_nil π.nonempty; omega
        have hgood := kbkf_ir_goodBeta hn π β hno_full (π.steps.length - 1) hlast_lt
        have hnil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
          rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
        rw [hnil] at hgood
        rcases hgood with ⟨l, hl, _⟩ | hcov | ⟨_, l, hl, _⟩
        · cases hl
        · rcases hcov 0 (by omega) with ⟨l, hl, _⟩ | ⟨l, hl, _⟩ <;> cases hl
        · cases hl
      obtain ⟨j₀, hj₀, hok₀⟩ := hex
      cases hf : (List.range π.steps.length).find? (fun j =>
          match π.steps[j]? with | none => false | some s => stepOk β s) with
      | none =>
          exfalso
          refine (List.find?_eq_none.mp hf) j₀ (List.mem_range.mpr hj₀) ?_
          rw [List.getElem?_eq_getElem hj₀]; exact hok₀
      | some jFound =>
          have hp : pickJ β = jFound := by dsimp only [pickJ]; rw [hf]; rfl
          have hj_lt : jFound < π.steps.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hsp := List.find?_some (p := fun j =>
            match π.steps[j]? with | none => false | some s => stepOk β s) hf
          rw [List.getElem?_eq_getElem hj_lt] at hsp
          refine ⟨hp ▸ hj_lt, ?_⟩
          simpa only [hp] using hsp
    refine inj_fin_le pickJ (fun β => (hpick β).1) fun β₁ β₂ heq => ?_
    obtain ⟨hj₁, hok₁⟩ := hpick β₁
    obtain ⟨hj₂, hok₂⟩ := hpick β₂
    obtain ⟨v₁, τ₁, iL₁, iR₁, c₁, hs₁, _, hfull₁⟩ := (hstepOk_iff β₁ _).mp hok₁
    obtain ⟨v₂, τ₂, iL₂, iR₂, c₂, hs₂, _, hfull₂⟩ := (hstepOk_iff β₂ _).mp hok₂
    have hτ_eq : τ₁ = τ₂ := by
      have hse : π.steps[pickJ β₁]'hj₁ = π.steps[pickJ β₂]'hj₂ := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hj₁, ← List.getElem?_eq_getElem hj₂, heq]
      rw [hs₁, hs₂] at hse
      injection hse
    apply Fin.ext
    apply bitAt_inj n β₁.val β₂.val β₁.isLt β₂.isLt
    intro r hr
    cases hb : irLookup τ₁ (3 * r + 2) with
    | none => have h1 := hfull₁.2 r hr; rw [hb] at h1; cases h1
    | some b =>
        have hb1 := hfull₁.1 r hr b hb
        have hb2 := hfull₂.1 r hr b (hτ_eq ▸ hb)
        change bitAtFinKBKF n β₁ r = bitAtFinKBKF n β₂ r
        rw [← hb1, ← hb2]

end PNP.QBFIRCalcKBKFLowerBound
