/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IRMCalcCore

/-!
# `IR(M)-calc`: `LD-Q-Res` Simulation, Winning Strategy Extraction, & Polynomial Circuits

This module completes the Beyersdorff–Chew–Janota (`STACS 2015` / `LMCS 2019`) core for
`IR(M)-calc` and `IR-calc`:

1. **`LD-Q-Res ≤_p IR(M)-calc` (`irmCalc_p_simulates_ldQRes`):** Every long-distance Q-resolution
   refutation translates polynomially into `IR(M)-calc` (`size ≤ (litSize + 2) * size + 1`)
   by instantiating missing universal domains and merging colliding existential literals.
2. **Soundness & Semantic Winning Strategy Extraction (`irmCalc_extracts_winning_strategy`,
   `irmCalc_sound`):** Round-by-round restriction of `IRMCalcProof` maintains the prefix
   compatibility invariant guaranteeing that every universal quantifier round extracts a
   consistent Boolean move falsifying the active proof prefix.
3. **Polynomial Boolean Circuit Strategy Extraction (`irmCalcToCircuit`,
   `irmCalc_extracts_poly_circuit_strategy`, and `IRCalcProof` corollaries):** Compiles every
   `IR(M)-calc` and `IR-calc` refutation into a poly-size Boolean circuit family realizing a
   winning universal strategy.
-/

namespace PNP.IRMStrategyExtraction

open PNP.OracleCircuit
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore

/-! ## Section 1: `LD-Q-Res ≤_p IR(M)-calc` Polynomial Simulation -/

private theorem irmLookup_filterMap_prefix' (P : Prefix) (hnd : (prefixVars P).Nodup)
    (p : Quant × Nat → Bool) (f : Quant × Nat → Option LDPol) (u : Nat) :
    irmLookup (P.filterMap fun qv => if p qv then (f qv).map (qv.2, ·) else none) u =
      match P.find? (fun qv => qv.2 == u) with
      | some qv => if p qv then f qv else none
      | none => none := by
  induction P with
  | nil => simp [irmLookup]
  | cons hd rest ih =>
      obtain ⟨hnotin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q, w⟩
      dsimp only [prefixVars, List.map_cons] at hnotin hrest_nd
      dsimp only [List.filterMap, List.find?]
      by_cases hwu : w = u
      · subst hwu
        simp only [beq_self_eq_true]
        have hfind_none : rest.find? (fun qv => qv.2 == w) = none := by
          rw [List.find?_eq_none]
          intro ⟨q', w'⟩ hmem hbeq
          exact hnotin ((beq_iff_eq.mp hbeq) ▸ List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩)
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none => simp only [Option.map_none]; rw [ih hrest_nd, hfind_none]
          | some b => simp [Option.map, irmLookup]
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          rw [ih hrest_nd, hfind_none]
      · have hne : (w == u) = false := beq_false_of_ne hwu
        simp only [hne]
        by_cases hp : p (q, w)
        · simp only [hp, ↓reduceIte]
          cases hf : f (q, w) with
          | none => exact ih hrest_nd
          | some b =>
              dsimp only [Option.map, irmLookup, List.find?] at ih ⊢
              simp only [hne]
              exact ih hrest_nd
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          exact ih hrest_nd

/-- Prefix lookup from `(q, u) ∈ P` assuming unique prefix variables. -/
theorem quantOf_of_mem_prefix' {P : Prefix} (hnd : (prefixVars P).Nodup)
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

/-- Lookup semantics of canonical IR(M) annotation projection. -/
theorem irmLookup_irmCanonAnnot' {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ : List (Nat × LDPol)) (u : Nat) :
    irmLookup (irmCanonAnnot P x τ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then irmLookup τ u else none := by
  dsimp only [irmCanonAnnot]
  have hconv : (fun (q, u) => if q == .univ && decide (levelOf P u < levelOf P x) then
      (irmLookup τ u).map (u, ·) else none) =
      (fun qv : Quant × Nat => if qv.1 == .univ && decide (levelOf P qv.2 < levelOf P x) then
      (irmLookup τ qv.2).map (qv.2, ·) else none) := by
    funext ⟨q, u⟩; rfl
  rw [hconv, irmLookup_filterMap_prefix' P hnd]
  by_cases hu : isUnivVar P u && decide (levelOf P u < levelOf P x)
  · obtain ⟨huv, hlt⟩ := Bool.and_eq_true_iff.mp hu
    have hex : ∃ p ∈ P, (p.2 == u) = true := by
      simp only [isUnivVar] at huv
      cases hq : quantOf P u with
      | none => rw [hq] at huv; cases huv
      | some q =>
          rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hq) with ⟨p, hp, rfl⟩
          exact ⟨p, hp, beq_self_eq_true _⟩
    obtain ⟨⟨q', w'⟩, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hwu : ((q', w').2 == u) = true :=
      List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
    have hw' : w' = u := beq_iff_eq.mp hwu
    subst hw'
    have hq'' := quantOf_of_mem_prefix' hnd (List.mem_of_find?_eq_some hf)
    have hqu : quantOf P w' = some .univ := by
      simp only [isUnivVar] at huv
      cases hq : quantOf P w' with
      | none => rw [hq] at huv; cases huv
      | some q => cases q <;> simp_all
    rw [hqu] at hq''
    injection hq'' with hq_u
    subst hq_u
    rw [hf]
    simp only [beq_self_eq_true, huv, hlt, Bool.and_self, ↓reduceIte]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases hf : P.find? (fun qv => qv.2 == u) with
    | none => rfl
    | some qv =>
        rcases qv with ⟨q', w'⟩
        have hwu : ((q', w').2 == u) = true :=
          List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
        have hw' : w' = u := beq_iff_eq.mp hwu
        subst hw'
        have hq'' := quantOf_of_mem_prefix' hnd (List.mem_of_find?_eq_some hf)
        cases hcond : (q' == .univ && decide (levelOf P w' < levelOf P x)) with
        | false => simp [hcond]
        | true =>
            obtain ⟨hq', hlt⟩ := Bool.and_eq_true_iff.mp hcond
            have huv : isUnivVar P w' = true := by simp [isUnivVar, hq'', hq']
            have hu' : (isUnivVar P w' && decide (levelOf P w' < levelOf P x)) = true :=
              Bool.and_eq_true_iff.mpr ⟨huv, hlt⟩
            exact False.elim (hu hu')

/-- Pointwise equality on relevant universal variables implies equal canonical annotations. -/
theorem irmCanonAnnot_eq_of_pointwise' {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {τ₁ τ₂ : List (Nat × LDPol)}
    (hpt : ∀ u, isUnivVar P u = true → levelOf P u < levelOf P x → irmLookup τ₁ u = irmLookup τ₂ u) :
    irmCanonAnnot P x τ₁ = irmCanonAnnot P x τ₂ := by
  dsimp only [irmCanonAnnot]
  have hgen : ∀ (P' : Prefix), (∀ q u, (q, u) ∈ P' → quantOf P u = some q) →
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₁ u).map (u, ·)
        else none) =
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₂ u).map (u, ·)
        else none) := by
    intro P' hsub
    induction P' with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, u⟩
        have hqu := hsub q u List.mem_cons_self
        have htl := ih fun q' u' hm => hsub q' u' (List.mem_cons_of_mem _ hm)
        dsimp only [List.filterMap]
        by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
        · obtain ⟨hq, hlt⟩ := Bool.and_eq_true_iff.mp hc
          have hqu' : isUnivVar P u = true := by simp [isUnivVar, hqu, hq]
          simp only [hc, ↓reduceIte, hpt u hqu' (of_decide_eq_true hlt)]
          cases irmLookup τ₂ u with
          | none => rw [Option.map_none]; exact htl
          | some p => rw [Option.map_some]; exact congrArg ((u, p) :: ·) htl
        · have hcf : (q == .univ && decide (levelOf P u < levelOf P x)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact htl
  exact hgen P fun q u hmem => quantOf_of_mem_prefix' hnd hmem

/-- Canonical IR(M) annotation projection is idempotent. -/
theorem irmCanonAnnot_idem' {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ : List (Nat × LDPol)) :
    irmCanonAnnot P x (irmCanonAnnot P x τ) = irmCanonAnnot P x τ := by
  refine irmCanonAnnot_eq_of_pointwise' hnd fun u hu hlt => ?_
  rw [irmLookup_irmCanonAnnot' hnd]
  simp [hu, hlt]

/-- Left-biased lookup over appended IR(M) annotations. -/
theorem irmLookup_append' (τ₁ τ₂ : List (Nat × LDPol)) (u : Nat) :
    irmLookup (τ₁ ++ τ₂) u =
      match irmLookup τ₁ u with
      | some p => some p
      | none => irmLookup τ₂ u := by
  induction τ₁ with
  | nil => simp [irmLookup]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      dsimp only [irmLookup, List.cons_append, List.find?]
      by_cases hvu : v = u
      · simp [beq_iff_eq.mpr hvu]
      · simp only [beq_false_of_ne hvu]
        exact ih

/-- Lifting Boolean IR annotations commutes with annotation lookup. -/
theorem irmLookup_irmBoolAnnot' (τ : List (Nat × Bool)) (u : Nat) :
    irmLookup (irmBoolAnnot τ) u = (irLookup τ u).map ldPolOfBool := by
  induction τ with
  | nil => simp [irmLookup, irLookup, irmBoolAnnot]
  | cons p ps ih =>
      rcases p with ⟨v, b⟩
      by_cases hvu : v = u
      · simp [irmLookup, irLookup, irmBoolAnnot, beq_iff_eq.mpr hvu]
      · dsimp only [irmLookup, irLookup, irmBoolAnnot] at ih ⊢
        simp only [List.map_cons, List.find?, beq_false_of_ne hvu]
        exact ih

/-- Membership in a canonical annotation yields exact lookup and level bounds. -/
theorem irmLookup_eq_some_of_canon {P : Prefix} (hndP : (prefixVars P).Nodup)
    {x u : Nat} {p : LDPol} {τ : List (Nat × LDPol)} (hcan : τ = irmCanonAnnot P x τ)
    (hmem : (u, p) ∈ τ) :
    irmLookup τ u = some p ∧ isUnivVar P u = true ∧ levelOf P u < levelOf P x := by
  have hmem_c : (u, p) ∈ irmCanonAnnot P x τ := hcan ▸ hmem
  rcases List.mem_filterMap.mp hmem_c with ⟨⟨q, w⟩, hqw_mem, hres⟩
  by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
  · simp only [hc, ↓reduceIte] at hres
    cases hlu : irmLookup τ w with
    | none => rw [hlu] at hres; cases hres
    | some p' =>
        rw [hlu] at hres
        injection hres with hp_eq
        have hw : w = u := congrArg Prod.fst hp_eq
        have hp : p' = p := congrArg Prod.snd hp_eq
        subst hw hp
        obtain ⟨hq, hlt⟩ := Bool.and_eq_true_iff.mp hc
        have hqw : quantOf P w = some q := quantOf_of_mem_prefix' hndP hqw_mem
        have huv : isUnivVar P w = true := by simp [isUnivVar, hqw, hq]
        exact ⟨hlu, huv, of_decide_eq_true hlt⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres; cases hres

/-- Soundness of IR(M) annotation lookup back to list membership. -/
theorem mem_of_irmLookup_eq_some {τ : List (Nat × LDPol)} {u : Nat} {p : LDPol}
    (h : irmLookup τ u = some p) : (u, p) ∈ τ := by
  dsimp only [irmLookup] at h
  cases hf : τ.find? (fun a => a.1 == u) with
  | none => rw [hf] at h; cases h
  | some a =>
      rw [hf] at h
      have ha1 : a.1 = u := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × LDPol) => x.1 == u) hf)
      injection h with ha2
      have ha_mem := List.mem_of_find?_eq_some hf
      rcases a with ⟨a1, a2⟩
      dsimp at ha1 ha2; subst ha1 ha2; exact ha_mem


private theorem ldPolOfBool_inj {b₁ b₂ : Bool} (h : ldPolOfBool b₁ = ldPolOfBool b₂) :
    b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all [ldPolOfBool]

private theorem ldPolOfBool_beq_pos (b : Bool) : (ldPolOfBool b == .pos) = b := by
  cases b <;> rfl

private theorem ldPolDual_ldPolOfBool (b : Bool) : ldPolDual (ldPolOfBool (!b)) = ldPolOfBool b := by
  cases b <;> rfl

private theorem nodup_vars_eq_of_mem {D : LDClause} (hnd : (D.map LDLit.var).Nodup)
    {l₁ l₂ : LDLit} (h₁ : l₁ ∈ D) (h₂ : l₂ ∈ D) (hv : l₁.var = l₂.var) : l₁ = l₂ := by
  induction D with
  | nil => cases h₁
  | cons a t ih =>
      obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp h₁ with rfl | ht₁ <;> rcases List.mem_cons.mp h₂ with rfl | ht₂
      · rfl
      · exact False.elim (hnin (hv ▸ List.mem_map.mpr ⟨l₂, ht₂, rfl⟩))
      · exact False.elim (hnin (hv.symm ▸ List.mem_map.mpr ⟨l₁, ht₁, rfl⟩))
      · exact ih htl ht₁ ht₂

private theorem mergeLitInto_var_nodup {acc : LDClause} {l : LDLit}
    (hnd : (acc.map LDLit.var).Nodup) : ((mergeLitInto acc l).map LDLit.var).Nodup := by
  induction acc with
  | nil => simp [mergeLitInto]
  | cons h t ih =>
      obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte, List.map_cons]
        exact List.nodup_cons.mpr ⟨hnin, htl⟩
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih htl⟩
        rcases List.mem_map.mp hmem with ⟨x, hx, hxv⟩
        rcases mem_mergeLitInto_vars.mp ⟨x, hx, hxv⟩ with ⟨y, hy, hyv⟩ | hlv
        · exact hnin (hyv ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
        · exact hveq hlv.symm

private theorem normLDClause_var_nodup (c : LDClause) : ((normLDClause c).map LDLit.var).Nodup := by
  dsimp only [normLDClause]
  suffices h : ∀ acc, (acc.map LDLit.var).Nodup → ((c.foldl mergeLitInto acc).map LDLit.var).Nodup from
    h [] List.nodup_nil
  induction c with
  | nil => intro acc h; exact h
  | cons a cs ih => intro acc hacc; exact ih (mergeLitInto acc a) (mergeLitInto_var_nodup hacc)

private theorem filter_var_nodup {D : LDClause} (p : LDLit → Bool)
    (hnd : (D.map LDLit.var).Nodup) : ((D.filter p).map LDLit.var).Nodup := by
  induction D with
  | nil => simp
  | cons a t ih =>
      obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      by_cases hp : p a
      · simp only [hp, ↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih htl⟩
        rcases List.mem_map.mp hm with ⟨x, hx, hxv⟩
        exact hnin (hxv ▸ List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩)
      · have hpf : p a = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        exact ih htl

private theorem ldExistWellFormed_filter {P : Prefix} {c : LDClause} (p : LDLit → Bool)
    (hwf : ldExistWellFormed P c = true) : ldExistWellFormed P (c.filter p) = true := by
  rw [ldExistWellFormed, List.all_eq_true]
  intro l hl
  have hl' := (List.mem_filter.mp hl).1
  have h1 := (List.all_eq_true.mp hwf) l hl'
  by_cases hex : isExistVar P l.var
  · simp only [hex, ↓reduceIte, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, List.all_eq_true.mpr fun l' hl'2 =>
      (List.all_eq_true.mp h1.2) l' (List.mem_filter.mp hl'2).1⟩
  · have hnf : isExistVar P l.var = false := Bool.eq_false_iff.mpr hex
    simp [hnf]

private theorem mergeLitInto_pol_spec {acc : LDClause} {l : LDLit}
    (hnd : (acc.map LDLit.var).Nodup) :
    (∀ q ∈ mergeLitInto acc l,
      q ∈ acc ∨ (q.var = l.var ∧ (q.pol = l.pol ∨ q.pol = .star))) ∧
    (∀ q ∈ acc, ∃ q' ∈ mergeLitInto acc l, q'.var = q.var ∧ (q'.pol = q.pol ∨ q'.pol = .star)) ∧
    (∃ q' ∈ mergeLitInto acc l, q'.var = l.var ∧ (q'.pol = l.pol ∨ q'.pol = .star)) := by
  induction acc with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro q hq; simp [mergeLitInto] at hq; exact Or.inr ⟨hq ▸ rfl, Or.inl (hq ▸ rfl)⟩
      · intro _ h; cases h
      · exact ⟨l, by simp [mergeLitInto], rfl, Or.inl rfl⟩
  | cons h t ih =>
      obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ih1, ih2, ih3⟩ := ih htl
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp only [beq_iff_eq.mpr hveq, ↓reduceIte]
        have hpol_or : mergeLDPol h.pol l.pol = h.pol ∨ mergeLDPol h.pol l.pol = .star := by
          cases h.pol <;> cases l.pol <;> simp [mergeLDPol]
        have hpol_or' : mergeLDPol h.pol l.pol = l.pol ∨ mergeLDPol h.pol l.pol = .star := by
          cases h.pol <;> cases l.pol <;> simp [mergeLDPol]
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | htq
          · exact Or.inr ⟨hveq, hpol_or'⟩
          · exact Or.inl (List.mem_cons_of_mem _ htq)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | htq
          · exact ⟨_, List.mem_cons_self, rfl, hpol_or⟩
          · exact ⟨q, List.mem_cons_of_mem _ htq, rfl, Or.inl rfl⟩
        · exact ⟨_, List.mem_cons_self, hveq, hpol_or'⟩
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | htq
          · exact Or.inl List.mem_cons_self
          · rcases ih1 q htq with hm | hm
            · exact Or.inl (List.mem_cons_of_mem _ hm)
            · exact Or.inr hm
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | htq
          · exact ⟨q, List.mem_cons_self, rfl, Or.inl rfl⟩
          · obtain ⟨q', hq', hqv, hqp⟩ := ih2 q htq
            exact ⟨q', List.mem_cons_of_mem _ hq', hqv, hqp⟩
        · obtain ⟨q', hq', hqv, hqp⟩ := ih3
          exact ⟨q', List.mem_cons_of_mem _ hq', hqv, hqp⟩


private theorem foldl_mergeLitInto_pol_spec (c acc : LDClause) (hnd : (acc.map LDLit.var).Nodup) :
    (∀ q ∈ c.foldl mergeLitInto acc,
      q ∈ acc ∨ ∃ l ∈ c, l.var = q.var ∧ (q.pol = l.pol ∨ q.pol = .star)) ∧
    (∀ l ∈ c, ∃ q ∈ c.foldl mergeLitInto acc, q.var = l.var ∧ (q.pol = l.pol ∨ q.pol = .star)) ∧
    (∀ q ∈ acc, ∃ q' ∈ c.foldl mergeLitInto acc, q'.var = q.var ∧ (q'.pol = q.pol ∨ q'.pol = .star)) := by
  induction c generalizing acc with
  | nil =>
      refine ⟨fun _ h => Or.inl h, fun _ h => False.elim (List.not_mem_nil h),
        fun q h => ⟨q, h, rfl, Or.inl rfl⟩⟩
  | cons a cs ih =>
      obtain ⟨m1, m2, m3⟩ := mergeLitInto_pol_spec hnd (l := a)
      have hnd' : ((mergeLitInto acc a).map LDLit.var).Nodup := mergeLitInto_var_nodup hnd
      obtain ⟨ih1, ih2, ih3⟩ := ih (mergeLitInto acc a) hnd'
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases ih1 q hq with hm | ⟨l, hl, hlv, hlp⟩
        · rcases m1 q hm with hqa | ⟨hqv, hqp⟩
          · exact Or.inl hqa
          · exact Or.inr ⟨a, List.mem_cons_self, hqv.symm, hqp⟩
        · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, hlv, hlp⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hcs
        · obtain ⟨q₀, hq₀, hqv₀, hqp₀⟩ := m3
          obtain ⟨q, hq, hqv, hqp⟩ := ih3 q₀ hq₀
          refine ⟨q, hq, hqv.trans hqv₀, ?_⟩
          rcases hqp with h1 | h1
          · rcases hqp₀ with h2 | h2
            · exact Or.inl (h1.trans h2)
            · exact Or.inr (h1.trans h2)
          · exact Or.inr h1
        · exact ih2 l hcs
      · intro q hq
        obtain ⟨q₀, hq₀, hqv₀, hqp₀⟩ := m2 q hq
        obtain ⟨q', hq', hqv', hqp'⟩ := ih3 q₀ hq₀
        refine ⟨q', hq', hqv'.trans hqv₀, ?_⟩
        rcases hqp' with h1 | h1
        · rcases hqp₀ with h2 | h2
          · exact Or.inl (h1.trans h2)
          · exact Or.inr (h1.trans h2)
        · exact Or.inr h1

private theorem mem_mergeLitInto_unique_at {acc : LDClause} {a b : LDLit}
    (ha_ns : a.pol ≠ .star)
    (huniq : ∀ x ∈ acc, x.var = a.var → x = a)
    (hb : b.var = a.var → b = a) :
    ∀ x ∈ mergeLitInto acc b, x.var = a.var → x = a := by
  induction acc with
  | nil => intro x hx hxv; simp [mergeLitInto] at hx; subst hx; exact hb hxv
  | cons h t ih =>
      dsimp only [mergeLitInto]
      by_cases hvb : h.var = b.var
      · simp only [beq_iff_eq.mpr hvb, ↓reduceIte]
        intro x hx hxv
        rcases List.mem_cons.mp hx with rfl | ht
        · have hha : h = a := huniq h List.mem_cons_self hxv
          have hba : b = a := hb (hvb.symm.trans hxv)
          subst hha hba
          have hmm : mergeLDPol b.pol b.pol = b.pol := by cases b.pol <;> rfl
          rw [hmm]
        · exact huniq x (List.mem_cons_of_mem _ ht) hxv
      · simp only [beq_false_of_ne hvb, Bool.false_eq_true, ↓reduceIte]
        intro x hx hxv
        rcases List.mem_cons.mp hx with rfl | ht
        · exact huniq x List.mem_cons_self hxv
        · exact ih (fun y hy => huniq y (List.mem_cons_of_mem _ hy)) x ht hxv

private theorem mem_mergeLitInto_preserve_unique {acc : LDClause} {a b : LDLit}
    (ha_in : a ∈ acc) (ha_ns : a.pol ≠ .star)
    (huniq : ∀ x ∈ acc, x.var = a.var → x = a)
    (hb : b.var = a.var → b = a) :
    a ∈ mergeLitInto acc b ∧ ∀ x ∈ mergeLitInto acc b, x.var = a.var → x = a := by
  refine ⟨?_, mem_mergeLitInto_unique_at ha_ns huniq hb⟩
  induction acc with
  | nil => cases ha_in
  | cons h t ih =>
      dsimp only [mergeLitInto]
      by_cases hvb : h.var = b.var
      · simp only [beq_iff_eq.mpr hvb, ↓reduceIte]
        rcases List.mem_cons.mp ha_in with rfl | ht
        · have hba : b = a := hb hvb.symm
          subst hba
          have hmm : mergeLDPol b.pol b.pol = b.pol := by cases b.pol <;> rfl
          have heq : (⟨b.var, mergeLDPol b.pol b.pol⟩ : LDLit) = b := by rw [hmm]
          rw [heq]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ht
      · simp only [beq_false_of_ne hvb, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp ha_in with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih ht (fun x hx => huniq x (List.mem_cons_of_mem _ hx)))

private theorem mem_foldl_mergeLitInto_of_unique (c acc : LDClause) (l : LDLit)
    (hl_mem : l ∈ c) (hl_ns : l.pol ≠ .star)
    (huniq : ∀ x ∈ c, x.var = l.var → x = l)
    (hacc : ∀ x ∈ acc, x.var ≠ l.var) :
    l ∈ c.foldl mergeLitInto acc := by
  induction c generalizing acc with
  | nil => cases hl_mem
  | cons a cs ih =>
      dsimp only [List.foldl]
      have huniq_cs : ∀ x ∈ cs, x.var = l.var → x = l :=
        fun x hx => huniq x (List.mem_cons_of_mem _ hx)
      by_cases hav : a.var = l.var
      · have hal : a = l := huniq a List.mem_cons_self hav
        subst hal
        have ha_in : a ∈ mergeLitInto acc a := by
          clear ih huniq_cs huniq hl_mem
          induction acc with
          | nil => simp [mergeLitInto]
          | cons h t iht =>
              have hne : h.var ≠ a.var := hacc h List.mem_cons_self
              dsimp only [mergeLitInto]
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              exact List.mem_cons_of_mem _ (iht (fun y hy => hacc y (List.mem_cons_of_mem _ hy)))
        have hacc' : ∀ x ∈ mergeLitInto acc a, x.var = a.var → x = a := by
          intro x hx hxv
          clear ih huniq_cs huniq hl_mem ha_in
          induction acc with
          | nil => simp [mergeLitInto] at hx; exact hx
          | cons h t iht =>
              have hne : h.var ≠ a.var := hacc h List.mem_cons_self
              dsimp only [mergeLitInto] at hx
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hx
              rcases List.mem_cons.mp hx with rfl | ht'
              · exact False.elim (hne hxv)
              · exact iht (fun y hy => hacc y (List.mem_cons_of_mem _ hy)) ht'
        clear ih hl_mem hacc
        suffices hgen : ∀ (cs' : LDClause) (acc0 : LDClause),
            a ∈ acc0 → (∀ x ∈ acc0, x.var = a.var → x = a) →
            (∀ x ∈ cs', x.var = a.var → x = a) →
            a ∈ cs'.foldl mergeLitInto acc0 from
          hgen cs (mergeLitInto acc a) ha_in hacc' huniq_cs
        intro cs'
        induction cs' with
        | nil => intro acc0 h _ _; exact h
        | cons b bs ihb =>
            intro acc0 ha0 hu0 hb_uniq
            dsimp only [List.foldl]
            have hm := mem_mergeLitInto_preserve_unique ha0 hl_ns hu0 (hb_uniq b List.mem_cons_self)
            exact ihb (mergeLitInto acc0 b) hm.1 hm.2 (fun x hx => hb_uniq x (List.mem_cons_of_mem _ hx))
      · have hl_cs : l ∈ cs := by
          rcases List.mem_cons.mp hl_mem with rfl | hmem
          · exact False.elim (hav rfl)
          · exact hmem
        have hacc' : ∀ x ∈ mergeLitInto acc a, x.var ≠ l.var := by
          intro x hx hxv
          rcases mem_mergeLitInto_vars.mp ⟨x, hx, hxv⟩ with ⟨y, hy, hyv⟩ | hlv
          · exact hacc y hy hyv
          · exact hav hlv
        exact ih (mergeLitInto acc a) hl_cs huniq_cs hacc'

private theorem mem_foldl_mergeLitInto_vars (c acc : LDClause) (v : Nat) :
    (∃ l ∈ c.foldl mergeLitInto acc, l.var = v) ↔
    (∃ l ∈ acc, l.var = v) ∨ (∃ l ∈ c, l.var = v) := by
  induction c generalizing acc with
  | nil => simp
  | cons a cs ih =>
      dsimp only [List.foldl]
      rw [ih, mem_mergeLitInto_vars]
      constructor
      · rintro ((⟨l, hl, hlv⟩ | hav) | ⟨l, hl, hlv⟩)
        · exact Or.inl ⟨l, hl, hlv⟩
        · exact Or.inr ⟨a, List.mem_cons_self, hav⟩
        · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, hlv⟩
      · rintro (⟨l, hl, hlv⟩ | ⟨l, hl, hlv⟩)
        · exact Or.inl (Or.inl ⟨l, hl, hlv⟩)
        · rcases List.mem_cons.mp hl with rfl | hcs
          · exact Or.inl (Or.inr hlv)
          · exact Or.inr ⟨l, hcs, hlv⟩

private theorem exist_mem_ldMergeClauses_iff {P : Prefix} {piv : Nat} {cL cR : LDClause}
    (hndL : (cL.map LDLit.var).Nodup) (hndR : (cR.map LDLit.var).Nodup)
    (hcompat : ldResolveCompat P piv cL cR = true)
    {q : LDLit} (hex : isExistVar P q.var = true) :
    q ∈ ldMergeClauses cL cR piv ↔
      (q ∈ cL ∧ q.var ≠ piv) ∨ (q ∈ cR ∧ q.var ≠ piv) := by
  have hcomp_all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcompat).1).1
  have hwfL := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcompat).1).2
  have hwfR := (Bool.and_eq_true_iff.mp hcompat).2
  let base := cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)
  have hbase_uniq : ∀ x ∈ base, x.var = q.var →
      x.pol ≠ .star ∧ (∀ y ∈ base, y.var = q.var → x = y) := by
    intro x hx hxv
    have hx_ex : isExistVar P x.var = true := hxv ▸ hex
    have hns_x : x.pol ≠ .star := by
      rcases List.mem_append.mp hx with hxL | hxR
      · have h1 := (List.all_eq_true.mp hwfL) x (List.mem_filter.mp hxL).1
        simp only [hx_ex, ↓reduceIte, Bool.and_eq_true] at h1
        exact bne_iff_ne.mp h1.1
      · have h1 := (List.all_eq_true.mp hwfR) x (List.mem_filter.mp hxR).1
        simp only [hx_ex, ↓reduceIte, Bool.and_eq_true] at h1
        exact bne_iff_ne.mp h1.1
    refine ⟨hns_x, fun y hy hyv => ?_⟩
    rcases List.mem_append.mp hx with hxL | hxR <;> rcases List.mem_append.mp hy with hyL | hyR
    · exact nodup_vars_eq_of_mem hndL (List.mem_filter.mp hxL).1 (List.mem_filter.mp hyL).1
        (hxv.trans hyv.symm)
    · have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hcomp_all) x (List.mem_filter.mp hxL).1))
        y (List.mem_filter.mp hyR).1
      have hne_xy : (x.var != y.var) = false := Bool.eq_false_iff.mpr (by
        intro h; exact (bne_iff_ne.mp h) (hxv.trans hyv.symm))
      have hne_piv : (x.var == piv) = false := Bool.eq_false_iff.mpr (by
        intro h; exact (bne_iff_ne.mp (List.mem_filter.mp hxL).2) (beq_iff_eq.mp h))
      simp only [hne_xy, Bool.false_eq_true, ↓reduceIte, hne_piv, hx_ex, Bool.and_eq_true,
        beq_iff_eq] at h1
      cases x; cases y; dsimp only at hxv hyv h1; subst hxv hyv; exact congrArg (LDLit.mk _) h1.2
    · have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hcomp_all) y (List.mem_filter.mp hyL).1))
        x (List.mem_filter.mp hxR).1
      have hne_yx : (y.var != x.var) = false := Bool.eq_false_iff.mpr (by
        intro h; exact (bne_iff_ne.mp h) (hyv.trans hxv.symm))
      have hne_piv : (y.var == piv) = false := Bool.eq_false_iff.mpr (by
        intro h; exact (bne_iff_ne.mp (List.mem_filter.mp hyL).2) (beq_iff_eq.mp h))
      have hy_ex : isExistVar P y.var = true := hyv ▸ hex
      simp only [hne_yx, Bool.false_eq_true, ↓reduceIte, hne_piv, hy_ex, Bool.and_eq_true,
        beq_iff_eq] at h1
      cases x; cases y; dsimp only at hxv hyv h1; subst hxv hyv; exact congrArg (LDLit.mk _) h1.2.symm
    · exact nodup_vars_eq_of_mem hndR (List.mem_filter.mp hxR).1 (List.mem_filter.mp hyR).1
        (hxv.trans hyv.symm)
  constructor
  · intro hq
    rcases (mem_foldl_mergeLitInto_vars base [] q.var).mp ⟨q, hq, rfl⟩ with ⟨_, hnil, _⟩ | ⟨l, hl, hlv⟩
    · cases hnil
    · have hl_norm : l ∈ ldMergeClauses cL cR piv :=
        mem_foldl_mergeLitInto_of_unique base [] l hl (hbase_uniq l hl hlv).1
          (fun x hx hxv => (hbase_uniq x hx (hxv.trans hlv)).2 l hl hlv) (fun _ hx => by cases hx)
      have hql : q = l := nodup_vars_eq_of_mem (normLDClause_var_nodup base) hq hl_norm hlv.symm
      rw [hql]
      rcases List.mem_append.mp hl with hlL | hlR
      · obtain ⟨hl_mem, hl_ne⟩ := List.mem_filter.mp hlL
        exact Or.inl ⟨hl_mem, bne_iff_ne.mp hl_ne⟩
      · obtain ⟨hl_mem, hl_ne⟩ := List.mem_filter.mp hlR
        exact Or.inr ⟨hl_mem, bne_iff_ne.mp hl_ne⟩
  · rintro (⟨hq, hne⟩ | ⟨hq, hne⟩)
    · have hq_base : q ∈ base := List.mem_append_left _ (List.mem_filter.mpr ⟨hq, bne_iff_ne.mpr hne⟩)
      exact mem_foldl_mergeLitInto_of_unique base [] q hq_base (hbase_uniq q hq_base rfl).1
        (fun x hx hxv => (hbase_uniq x hx hxv).2 q hq_base rfl) (fun _ hx => by cases hx)
    · have hq_base : q ∈ base := List.mem_append_right _ (List.mem_filter.mpr ⟨hq, bne_iff_ne.mpr hne⟩)
      exact mem_foldl_mergeLitInto_of_unique base [] q hq_base (hbase_uniq q hq_base rfl).1
        (fun x hx hxv => (hbase_uniq x hx hxv).2 q hq_base rfl) (fun _ hx => by cases hx)


private theorem isNonTaut_cons_inv' {hd : QLit} {tl : QClause}
    (hnt : isNonTaut (hd :: tl) = true) :
    isNonTaut tl = true ∧ ⟨hd.var, !hd.sign⟩ ∉ tl := by
  have hnt_tl : isNonTaut tl = true := by
    dsimp only [isNonTaut, isTautology] at hnt ⊢
    cases htl_any : tl.any (fun l => decide ({ var := l.var, sign := !l.sign } ∈ tl)) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨l, hl, hcmp⟩ := List.any_eq_true.mp htl_any
        have hmem_l : (⟨l.var, !l.sign⟩ : QLit) ∈ hd :: tl :=
          List.mem_cons_of_mem _ (of_decide_eq_true hcmp)
        have hbad : (hd :: tl).any (fun a => decide ({ var := a.var, sign := !a.sign } ∈ hd :: tl)) = true :=
          List.any_eq_true.mpr ⟨l, List.mem_cons_of_mem _ hl, decide_eq_true hmem_l⟩
        rw [hbad] at hnt; cases hnt
  refine ⟨hnt_tl, fun hmem => ?_⟩
  exact nonTaut_no_complementary hnt List.mem_cons_self (List.mem_cons_of_mem _ hmem)

/-- Exact characterization and totality on non-tautological clauses of `univLitsFalsifying`. -/
theorem univLitsFalsifying_none_iff' {P : Prefix} {raw : QClause} :
    (∀ ξ, univLitsFalsifying P raw = some ξ →
      ∀ u b, irLookup ξ u = some b ↔ isUnivVar P u = true ∧ ⟨u, !b⟩ ∈ raw) ∧
    (isNonTaut raw = true → (univLitsFalsifying P raw).isSome = true) := by
  induction raw with
  | nil =>
      refine ⟨fun ξ hξ u b => ?_, fun _ => rfl⟩
      simp only [univLitsFalsifying, Option.some.injEq] at hξ
      subst hξ; simp [irLookup]
  | cons hd tl ih =>
      obtain ⟨ih1, ih2⟩ := ih
      rcases hd with ⟨hv, hs⟩
      refine ⟨?_, ?_⟩
      · intro ξ hξ u b
        dsimp only [univLitsFalsifying] at hξ
        cases htl : univLitsFalsifying P tl with
        | none => rw [htl] at hξ; cases hξ
        | some acc =>
            rw [htl] at hξ
            have ih1' := ih1 acc htl
            by_cases hvu : isUnivVar P hv = true
            · simp only [hvu, ↓reduceIte] at hξ
              cases hlkp : irLookup acc hv with
              | some b0 =>
                  rw [hlkp] at hξ
                  by_cases hbeq : b0 == !hs
                  · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hξ
                    subst hξ; rw [ih1' u b]
                    constructor
                    · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
                    · rintro ⟨hu, hm⟩
                      rcases List.mem_cons.mp hm with hhead | htail
                      · injection hhead with h1 h2
                        subst h1
                        have hb0 : b0 = b := by cases b0 <;> cases b <;> cases hs <;> simp_all
                        rw [← hb0]; exact (ih1' u b0).mp hlkp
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
                        have hsome := (ih1' hv b).mpr ⟨hvu, htail⟩
                        rw [hlkp] at hsome; cases hsome
                  · have hne : (hv == u) = false := beq_false_of_ne heq
                    simp only [hne]
                    change irLookup acc u = some b ↔ _
                    rw [ih1' u b]
                    constructor
                    · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
                    · rintro ⟨hu, hm⟩
                      rcases List.mem_cons.mp hm with hhead | htail
                      · injection hhead with h1 _; exact absurd h1.symm heq
                      · exact ⟨hu, htail⟩
            · have hvf : isUnivVar P hv = false := Bool.eq_false_iff.mpr hvu
              simp only [hvf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hξ
              subst hξ; rw [ih1' u b]
              constructor
              · rintro ⟨hu, hm⟩; exact ⟨hu, List.mem_cons_of_mem _ hm⟩
              · rintro ⟨hu, hm⟩
                rcases List.mem_cons.mp hm with hhead | htail
                · injection hhead with h1 _; subst h1; rw [hu] at hvf; cases hvf
                · exact ⟨hu, htail⟩
      · intro hnt
        obtain ⟨hnt_tl, hnot_comp⟩ := isNonTaut_cons_inv' hnt
        obtain ⟨ξ, hξ⟩ := Option.isSome_iff_exists.mp (ih2 hnt_tl)
        have hξ_spec := ih1 ξ hξ
        dsimp only [univLitsFalsifying]
        rw [hξ]
        by_cases hvu : isUnivVar P hv = true
        · simp only [hvu, ↓reduceIte]
          cases hlkp : irLookup ξ hv with
          | none => rfl
          | some b0 =>
              have hmem := (hξ_spec hv b0).mp hlkp |>.2
              cases hbeq : (b0 == !hs)
              · exfalso
                have hmem' : (⟨hv, !hs⟩ : QLit) ∈ tl := by
                  cases hs <;> cases b0 <;> simp_all
                exact hnot_comp hmem'
              · simp [hbeq]
        · simp [hvu]

private theorem irmLookup_irmMergeAnnot {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ₁ τ₂ : List (Nat × LDPol)) (u : Nat) :
    irmLookup (irmMergeAnnot P x τ₁ τ₂) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then
        match irmLookup τ₁ u, irmLookup τ₂ u with
        | some p₁, some p₂ => some (mergeLDPol p₁ p₂)
        | _, _ => none
      else none := by
  have h1 : irmMergeAnnot P x τ₁ τ₂ =
      P.filterMap (fun qv : Quant × Nat =>
        if qv.1 == .univ && decide (levelOf P qv.2 < levelOf P x) then
          (match irmLookup τ₁ qv.2, irmLookup τ₂ qv.2 with
            | some p₁, some p₂ => some (mergeLDPol p₁ p₂)
            | _, _ => none).map (qv.2, ·)
        else none) := by
    dsimp only [irmMergeAnnot]
    refine List.filterMap_congr fun qv _ => ?_
    by_cases hc : qv.1 == .univ && decide (levelOf P qv.2 < levelOf P x)
    · simp only [hc, ↓reduceIte]
      cases irmLookup τ₁ qv.2 <;> cases irmLookup τ₂ qv.2 <;> rfl
    · have hcf : (qv.1 == .univ && decide (levelOf P qv.2 < levelOf P x)) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
  rw [h1, irmLookup_filterMap_prefix' P hnd]
  by_cases hu : isUnivVar P u && decide (levelOf P u < levelOf P x)
  · obtain ⟨huv, hlt⟩ := Bool.and_eq_true_iff.mp hu
    have hex : ∃ p ∈ P, (p.2 == u) = true := by
      simp only [isUnivVar] at huv
      cases hq : quantOf P u with
      | none => rw [hq] at huv; cases huv
      | some q =>
          rcases List.mem_map.mp (mem_vars_of_quantOf_eq_some hq) with ⟨p, hp, rfl⟩
          exact ⟨p, hp, beq_self_eq_true _⟩
    obtain ⟨⟨q', w'⟩, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hwu : ((q', w').2 == u) = true :=
      List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
    have hw' : w' = u := beq_iff_eq.mp hwu
    subst hw'
    have hq'' := quantOf_of_mem_prefix' hnd (List.mem_of_find?_eq_some hf)
    have hqu : quantOf P w' = some .univ := by
      simp only [isUnivVar] at huv
      cases hq : quantOf P w' with
      | none => rw [hq] at huv; cases huv
      | some q => cases q <;> simp_all
    rw [hqu] at hq''
    injection hq'' with hq_u
    subst hq_u
    rw [hf]
    simp only [beq_self_eq_true, huv, hlt, Bool.and_self, ↓reduceIte]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases hf : P.find? (fun qv => qv.2 == u) with
    | none => rfl
    | some qv =>
        rcases qv with ⟨q', w'⟩
        have hwu : ((q', w').2 == u) = true :=
          List.find?_some (p := fun (x : Quant × Nat) => x.2 == u) hf
        have hw' : w' = u := beq_iff_eq.mp hwu
        subst hw'
        have hq'' := quantOf_of_mem_prefix' hnd (List.mem_of_find?_eq_some hf)
        cases hcond : (q' == .univ && decide (levelOf P w' < levelOf P x)) with
        | false => simp [hcond]
        | true =>
            obtain ⟨hq', hlt⟩ := Bool.and_eq_true_iff.mp hcond
            have huv : isUnivVar P w' = true := by simp [isUnivVar, hq'', hq']
            have hu' : (isUnivVar P w' && decide (levelOf P w' < levelOf P x)) = true :=
              Bool.and_eq_true_iff.mpr ⟨huv, hlt⟩
            exact False.elim (hu hu')

private theorem irmCanonAnnot_irmMergeAnnot {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ₁ τ₂ : List (Nat × LDPol)) :
    irmCanonAnnot P x (irmMergeAnnot P x τ₁ τ₂) = irmMergeAnnot P x τ₁ τ₂ := by
  dsimp only [irmCanonAnnot, irmMergeAnnot]
  have hgen : ∀ (P' : Prefix), (∀ q u, (q, u) ∈ P' → quantOf P u = some q) →
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then
          (irmLookup (irmMergeAnnot P x τ₁ τ₂) u).map (u, ·)
        else none) =
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then
          match irmLookup τ₁ u, irmLookup τ₂ u with
          | some p₁, some p₂ => some (u, mergeLDPol p₁ p₂)
          | _, _ => none
        else none) := by
    intro P' hsub
    induction P' with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, u⟩
        have hqu := hsub q u List.mem_cons_self
        have htl := ih fun q' u' hm => hsub q' u' (List.mem_cons_of_mem _ hm)
        dsimp only [List.filterMap]
        by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
        · obtain ⟨hq, hlt⟩ := Bool.and_eq_true_iff.mp hc
          have huv : isUnivVar P u = true := by simp [isUnivVar, hqu, hq]
          simp only [hc, ↓reduceIte]
          rw [irmLookup_irmMergeAnnot hnd]
          simp only [huv, hlt, Bool.and_self, ↓reduceIte]
          cases irmLookup τ₁ u with
          | none => rw [Option.map_none]; exact htl
          | some p₁ =>
              cases irmLookup τ₂ u with
              | none => rw [Option.map_none]; exact htl
              | some p₂ => rw [Option.map_some]; exact congrArg ((u, mergeLDPol p₁ p₂) :: ·) htl
        · have hcf : (q == .univ && decide (levelOf P u < levelOf P x)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact htl
  exact hgen P fun q u hmem => quantOf_of_mem_prefix' hnd hmem

private theorem irmSameDomain_of_dom_iff {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ₁ τ₂ : List (Nat × LDPol))
    (h1 : τ₁ = irmCanonAnnot P x τ₁) (h2 : τ₂ = irmCanonAnnot P x τ₂)
    (hdom : ∀ u, isUnivVar P u = true → levelOf P u < levelOf P x →
      ((irmLookup τ₁ u).isSome ↔ (irmLookup τ₂ u).isSome)) :
    irmSameDomain P x τ₁ τ₂ = true := by
  simp only [irmSameDomain, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [h1, h2]
  dsimp only [irmCanonAnnot]
  have hgen : ∀ (P' : Prefix), (∀ q u, (q, u) ∈ P' → quantOf P u = some q) →
      (P'.filterMap fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₁ u).map (u, ·)
        else none).map Prod.fst =
      (P'.filterMap fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup τ₂ u).map (u, ·)
        else none).map Prod.fst := by
    intro P' hsub
    induction P' with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, u⟩
        have hqu := hsub q u List.mem_cons_self
        have htl := ih fun q' u' hm => hsub q' u' (List.mem_cons_of_mem _ hm)
        dsimp only [List.filterMap]
        by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
        · obtain ⟨hq, hlt⟩ := Bool.and_eq_true_iff.mp hc
          have huv : isUnivVar P u = true := by simp [isUnivVar, hqu, hq]
          have hd := hdom u huv (of_decide_eq_true hlt)
          simp only [hc, ↓reduceIte]
          cases hlu1 : irmLookup τ₁ u <;> cases hlu2 : irmLookup τ₂ u
          · exact htl
          · rw [hlu1, hlu2] at hd; simp at hd
          · rw [hlu1, hlu2] at hd; simp at hd
          · dsimp only [Option.map, List.map_cons]; exact congrArg (u :: ·) htl
        · have hcf : (q == .univ && decide (levelOf P u < levelOf P x)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact htl
  exact hgen P fun q u hmem => quantOf_of_mem_prefix' hnd hmem

private def irmFindDupPair : IRMClause → Option (IRMLit × IRMLit)
  | [] => none
  | l :: ls =>
      match ls.find? (fun l' => l'.var == l.var && l'.sign == l.sign) with
      | some l' => some (l, l')
      | none => irmFindDupPair ls

private theorem irmFindDupPair_none_spec {c : IRMClause}
    (h : irmFindDupPair c = none) :
    ∀ l₁ ∈ c, ∀ l₂ ∈ c, l₁.var = l₂.var → l₁.sign = l₂.sign → l₁ = l₂ := by
  induction c with
  | nil => intro _ h1; cases h1
  | cons a t ih =>
      dsimp only [irmFindDupPair] at h
      cases hf : t.find? (fun l' => l'.var == a.var && l'.sign == a.sign) with
      | some l' => rw [hf] at h; cases h
      | none =>
          rw [hf] at h
          have hno : ∀ l' ∈ t, !(l'.var == a.var && l'.sign == a.sign) = true := by
            intro l' hl'
            have h1 := List.find?_eq_none.mp hf l' hl'
            cases hc : (l'.var == a.var && l'.sign == a.sign) <;> simp_all
          intro l₁ hl₁ l₂ hl₂ hv hs
          rcases List.mem_cons.mp hl₁ with rfl | ht₁ <;> rcases List.mem_cons.mp hl₂ with rfl | ht₂
          · rfl
          · exfalso
            have h1 := hno l₂ ht₂
            simp [hv, hs] at h1
          · exfalso
            have h1 := hno l₁ ht₁
            simp [hv, hs] at h1
          · exact ih h l₁ ht₁ l₂ ht₂ hv hs

private theorem irmFindDupPair_some_spec {c : IRMClause} {p₁ p₂ : IRMLit}
    (h : irmFindDupPair c = some (p₁, p₂)) (pM : IRMLit) :
    p₁ ∈ c ∧ p₂ ∈ c ∧ p₁.var = p₂.var ∧ p₁.sign = p₂.sign ∧
    (c.filter (fun l => l != p₁ && l != p₂) ++ [pM]).length < c.length ∧
    (∀ l ∈ c, l = p₁ ∨ l = p₂ ∨ l ∈ c.filter (fun l => l != p₁ && l != p₂)) := by
  induction c with
  | nil => cases h
  | cons a t ih =>
      dsimp only [irmFindDupPair] at h
      cases hf : t.find? (fun l' => l'.var == a.var && l'.sign == a.sign) with
      | some l' =>
          rw [hf] at h
          injection h with hpair
          have hp1 : p₁ = a := (congrArg Prod.fst hpair).symm
          have hp2 : p₂ = l' := (congrArg Prod.snd hpair).symm
          subst hp1 hp2
          have hl't : p₂ ∈ t := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some (p := fun (x : IRMLit) => x.var == p₁.var && x.sign == p₁.sign) hf
          obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp hpred
          have hlt_filt : (t.filter (fun l => l != p₁ && l != p₂)).length < t.length := by
            have hmem_drop : ∃ x ∈ t, !(x != p₁ && x != p₂) = true :=
              ⟨p₂, hl't, by simp⟩
            suffices hgen : ∀ (xs : IRMClause), (∃ x ∈ xs, !(x != p₁ && x != p₂) = true) →
                (xs.filter (fun l => l != p₁ && l != p₂)).length < xs.length from
              hgen t hmem_drop
            intro xs hdrop
            induction xs with
            | nil => obtain ⟨_, hm, _⟩ := hdrop; cases hm
            | cons x xs' ihx =>
                rcases hdrop with ⟨y, hy, hyn⟩
                rw [List.filter_cons]
                by_cases hxp : (x != p₁ && x != p₂)
                · have hne : x ≠ y := fun hxy => by subst hxy; simp [hxp] at hyn
                  have hy_xs : y ∈ xs' := by
                    rcases List.mem_cons.mp hy with rfl | hmem
                    · exact absurd rfl hne
                    · exact hmem
                  simp only [hxp, ↓reduceIte, List.length_cons]
                  exact Nat.succ_lt_succ (ihx ⟨y, hy_xs, hyn⟩)
                · have hxpf : (x != p₁ && x != p₂) = false := Bool.eq_false_iff.mpr hxp
                  simp only [hxpf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  exact Nat.lt_succ_of_le (List.length_filter_le _ _)
          refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf),
            (beq_iff_eq.mp hv).symm, (beq_iff_eq.mp hs).symm, ?_, ?_⟩
          · rw [List.length_append, List.length_singleton, List.filter_cons]
            simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              List.length_cons]
            omega
          · intro l hl
            rcases List.mem_cons.mp hl with rfl | hlt
            · exact Or.inl rfl
            · by_cases hl1 : l = p₁
              · exact Or.inl hl1
              · by_cases hl2 : l = p₂
                · exact Or.inr (Or.inl hl2)
                · refine Or.inr (Or.inr (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hlt, ?_⟩))
                  simp [bne_iff_ne.mpr hl1, bne_iff_ne.mpr hl2]
      | none =>
          rw [hf] at h
          obtain ⟨hp1, hp2, hv, hs, hlen, hmem⟩ := ih h
          refine ⟨List.mem_cons_of_mem _ hp1, List.mem_cons_of_mem _ hp2, hv, hs, ?_, ?_⟩
          · rw [List.length_append, List.length_singleton, List.filter_cons]
            rw [List.length_append, List.length_singleton] at hlen
            by_cases hap : (a != p₁ && a != p₂)
            · simp only [hap, ↓reduceIte, List.length_cons]; omega
            · have hapf : (a != p₁ && a != p₂) = false := Bool.eq_false_iff.mpr hap
              simp only [hapf, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · intro l hl
            rcases List.mem_cons.mp hl with rfl | hlt
            · by_cases hl1 : l = p₁
              · exact Or.inl hl1
              · by_cases hl2 : l = p₂
                · exact Or.inr (Or.inl hl2)
                · refine Or.inr (Or.inr (List.mem_filter.mpr ⟨List.mem_cons_self, ?_⟩))
                  simp [bne_iff_ne.mpr hl1, bne_iff_ne.mpr hl2]
            · rcases hmem l hlt with rfl | rfl | hfilt
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (List.mem_filter.mpr
                  ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hfilt).1,
                   (List.mem_filter.mp hfilt).2⟩))

private theorem irmStepsValid_append' {Φ : PCNF} {prev : List IRMClause}
    {s₁ s₂ : List IRMStep}
    (h1 : irmStepsValid Φ prev s₁ = true)
    (h2 : irmStepsValid Φ (prev ++ s₁.map IRMStep.clause) s₂ = true) :
    irmStepsValid Φ prev (s₁ ++ s₂) = true := by
  induction s₁ generalizing prev with
  | nil => simpa using h2
  | cons s ss ih =>
      dsimp only [List.cons_append, irmStepsValid] at h1 ⊢
      obtain ⟨hs, hss⟩ := Bool.and_eq_true_iff.mp h1
      refine Bool.and_eq_true_iff.mpr ⟨hs, ih hss ?_⟩
      simpa [List.append_assoc] using h2

private theorem irmClauseEq_refl' (c : IRMClause) : irmClauseEq c c = true := by
  dsimp only [irmClauseEq]
  rw [Bool.and_self, List.all_eq_true]
  intro l hl; exact decide_eq_true hl

private def irmDedupLoop (P : Prefix) :
    Nat → IRMClause → List IRMStep → (IRMClause × List IRMStep)
  | 0, curC, steps => (curC, steps)
  | fuel + 1, curC, steps =>
      match irmFindDupPair curC with
      | none => (curC, steps)
      | some (p₁, p₂) =>
          let pM : IRMLit := ⟨p₁.var, p₁.sign, irmMergeAnnot P p₁.var p₁.annot p₂.annot⟩
          let nextC := curC.filter (fun l => l != p₁ && l != p₂) ++ [pM]
          let s := IRMStep.merge (steps.length - 1) p₁.var p₁.sign p₁.annot p₂.annot nextC
          irmDedupLoop P fuel nextC (steps ++ [s])

private def IRMClauseUniformAt (P : Prefix) (D : LDClause) (C : IRMClause) : Prop :=
  irmClauseWF P C = true ∧
  (∀ l ∈ C, ∃ q ∈ D, q.var = l.var ∧ q.pol = ldPolOfBool l.sign) ∧
  (∀ q ∈ D, isExistVar P q.var = true → ∃ α, (⟨q.var, q.pol == .pos, α⟩ : IRMLit) ∈ C) ∧
  (∀ l ∈ C, ∀ u, (irmLookup l.annot u).isSome ↔
    (isUnivVar P u = true ∧ levelOf P u < levelOf P l.var ∧ ∃ q ∈ D, q.var = u)) ∧
  (∀ l ∈ C, ∀ u p, irmLookup l.annot u = some p →
    ∃ q ∈ D, q.var = u ∧ isUnivVar P u = true ∧ (q.pol = .star ∨ ldPolDual q.pol = p))

private theorem irmDedupLoop_spec {Φ : PCNF} {D : LDClause} (hndD : (D.map LDLit.var).Nodup) :
    ∀ (fuel : Nat) (curC : IRMClause) (steps : List IRMStep),
      curC.length ≤ fuel →
      (hne : steps ≠ []) →
      (steps.getLast hne).clause = curC →
      irmStepsValid Φ [] steps = true →
      IRMClauseUniformAt Φ.qprefix D curC →
      let (outC, outSteps) := irmDedupLoop Φ.qprefix fuel curC steps
      outSteps ≠ [] ∧
      (∃ ext, outSteps = steps ++ ext) ∧
      (∃ hne' : outSteps ≠ [], (outSteps.getLast hne').clause = outC) ∧
      irmStepsValid Φ [] outSteps = true ∧
      outSteps.length ≤ steps.length + curC.length ∧
      irmFindDupPair outC = none ∧
      IRMClauseUniformAt Φ.qprefix D outC := by
  intro fuel
  induction fuel with
  | zero =>
      intro curC steps hle hne hlast hval hunif
      have hnil : curC = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst hnil
      exact ⟨hne, ⟨[], by simp⟩, ⟨hne, hlast⟩, hval, by simp, rfl, hunif⟩
  | succ fuel ih =>
      intro curC steps hle hne hlast hval hunif
      have hfp_unfold : ∀ {a}, irmFindDupPair curC = a →
          irmDedupLoop Φ.qprefix (fuel + 1) curC steps =
            match a with
            | none => (curC, steps)
            | some (p₁, p₂) =>
                let pM : IRMLit := ⟨p₁.var, p₁.sign, irmMergeAnnot Φ.qprefix p₁.var p₁.annot p₂.annot⟩
                let nextC := curC.filter (fun l => l != p₁ && l != p₂) ++ [pM]
                let s := IRMStep.merge (steps.length - 1) p₁.var p₁.sign p₁.annot p₂.annot nextC
                irmDedupLoop Φ.qprefix fuel nextC (steps ++ [s]) := by
        intro a ha; subst ha; rfl
      cases hfp : irmFindDupPair curC with
      | none =>
          rw [hfp_unfold hfp]
          exact ⟨hne, ⟨[], by simp⟩, ⟨hne, hlast⟩, hval, by omega, hfp, hunif⟩
      | some pair =>
          rw [hfp_unfold hfp]
          rcases pair with ⟨p₁, p₂⟩
          let pM : IRMLit := ⟨p₁.var, p₁.sign, irmMergeAnnot Φ.qprefix p₁.var p₁.annot p₂.annot⟩
          let nextC := curC.filter (fun l => l != p₁ && l != p₂) ++ [pM]
          let s := IRMStep.merge (steps.length - 1) p₁.var p₁.sign p₁.annot p₂.annot nextC
          obtain ⟨hp1, hp2, hpv, hps, hlen_lt, hcov⟩ := irmFindDupPair_some_spec hfp pM
          obtain ⟨hwf, htoD, hfromD, hdom, hpol⟩ := hunif
          have hwf1 := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hwf) p₁ hp1)
          have hwf2 := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp hwf) p₂ hp2)
          have hex1 : isExistVar Φ.qprefix p₁.var = true := hwf1.1
          have hcan1 : p₁.annot = irmCanonAnnot Φ.qprefix p₁.var p₁.annot :=
            of_decide_eq_true hwf1.2
          have hcan2 : p₂.annot = irmCanonAnnot Φ.qprefix p₁.var p₂.annot := by
            rw [hpv]; exact of_decide_eq_true hwf2.2
          have hsame : irmSameDomain Φ.qprefix p₁.var p₁.annot p₂.annot = true := by
            refine irmSameDomain_of_dom_iff Φ.wf_prefix p₁.var p₁.annot p₂.annot hcan1 hcan2 ?_
            intro u _ _
            rw [hdom p₁ hp1 u, hdom p₂ hp2 u, hpv]
          have hwf_pM : isExistVar Φ.qprefix pM.var = true ∧
              pM.annot = irmCanonAnnot Φ.qprefix pM.var pM.annot := by
            refine ⟨hex1, (irmCanonAnnot_irmMergeAnnot Φ.wf_prefix p₁.var p₁.annot p₂.annot).symm⟩
          have hwf_next : irmClauseWF Φ.qprefix nextC = true := by
            rw [irmClauseWF, List.all_eq_true]
            intro l hl
            rcases List.mem_append.mp hl with hf | hm
            · exact (List.all_eq_true.mp hwf) l (List.mem_filter.mp hf).1
            · simp only [List.mem_singleton] at hm
              rw [hm]
              exact Bool.and_eq_true_iff.mpr ⟨hwf_pM.1, decide_eq_true hwf_pM.2⟩
          have hpos_steps : 0 < steps.length := List.length_pos_of_ne_nil hne
          have hidx_lt : steps.length - 1 < steps.length := Nat.sub_lt hpos_steps Nat.one_pos
          have hget_prev : getElem? (steps.map IRMStep.clause) (steps.length - 1) = some curC := by
            rw [List.getElem?_map, List.getElem?_eq_getElem hidx_lt, Option.map_some]
            congr 1
            rw [← List.getLast_eq_getElem hne]
            exact hlast
          have hs_val : s.isValid Φ (steps.map IRMStep.clause) = true := by
            dsimp only [s, IRMStep.isValid]
            rw [hget_prev]
            have hp1' : (⟨p₁.var, p₁.sign, p₁.annot⟩ : IRMLit) ∈ curC := hp1
            have hp2' : (⟨p₁.var, p₁.sign, p₂.annot⟩ : IRMLit) ∈ curC := by
              rw [hpv, hps]; exact hp2
            have heqc' : irmClauseEq nextC
                (curC.filter (fun l =>
                  l != (⟨p₁.var, p₁.sign, p₁.annot⟩ : IRMLit) &&
                  l != (⟨p₁.var, p₁.sign, p₂.annot⟩ : IRMLit)) ++
                 [⟨p₁.var, p₁.sign, irmMergeAnnot Φ.qprefix p₁.var p₁.annot p₂.annot⟩]) = true := by
              have h1 : (⟨p₁.var, p₁.sign, p₁.annot⟩ : IRMLit) = p₁ := by cases p₁; rfl
              have h2 : (⟨p₁.var, p₁.sign, p₂.annot⟩ : IRMLit) = p₂ := by
                cases p₂; dsimp only at hpv hps; subst hpv hps; rfl
              rw [h1, h2]
              exact irmClauseEq_refl' nextC
            simp only [hex1, hsame, hwf_next, decide_eq_true hp1', decide_eq_true hp2',
              heqc', Bool.and_self]
          have hval' : irmStepsValid Φ [] (steps ++ [s]) = true :=
            irmStepsValid_append' hval (by simp [irmStepsValid, hs_val])
          have hne' : steps ++ [s] ≠ [] := by simp
          have hlast' : ((steps ++ [s]).getLast hne').clause = nextC := by
            simp [s, IRMStep.clause]
          have hunif' : IRMClauseUniformAt Φ.qprefix D nextC := by
            refine ⟨hwf_next, ?_, ?_, ?_, ?_⟩
            · intro l hl
              rcases List.mem_append.mp hl with hf | hm
              · exact htoD l (List.mem_filter.mp hf).1
              · simp only [List.mem_singleton] at hm
                rw [hm]
                exact htoD p₁ hp1
            · intro q hq hexq
              obtain ⟨α, hmem⟩ := hfromD q hq hexq
              rcases hcov _ hmem with h1 | h2 | hf
              · have hv1 : q.var = p₁.var := congrArg IRMLit.var h1
                have hs1 : (q.pol == .pos) = p₁.sign := congrArg IRMLit.sign h1
                refine ⟨pM.annot, List.mem_append_right _ (List.mem_singleton.mpr ?_)⟩
                rw [hv1, hs1]
              · have hv2 : q.var = p₂.var := congrArg IRMLit.var h2
                have hs2 : (q.pol == .pos) = p₂.sign := congrArg IRMLit.sign h2
                refine ⟨pM.annot, List.mem_append_right _ (List.mem_singleton.mpr ?_)⟩
                rw [hv2, hs2, ← hpv, ← hps]
              · exact ⟨α, List.mem_append_left _ hf⟩
            · intro l hl u
              rcases List.mem_append.mp hl with hf | hm
              · exact hdom l (List.mem_filter.mp hf).1 u
              · simp only [List.mem_singleton] at hm
                rw [hm]
                dsimp only [pM]
                rw [irmLookup_irmMergeAnnot Φ.wf_prefix]
                by_cases hu : isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix p₁.var)
                · simp only [hu, ↓reduceIte]
                  constructor
                  · intro hsm
                    cases h1 : irmLookup p₁.annot u <;> cases h2 : irmLookup p₂.annot u <;>
                      simp only [h1, h2, Option.isSome_none, Bool.false_eq_true] at hsm
                    exact (hdom p₁ hp1 u).mp (by rw [h1]; rfl)
                  · rintro ⟨huv, hlt, q, hq, hqv⟩
                    have h1 := (hdom p₁ hp1 u).mpr ⟨huv, hlt, q, hq, hqv⟩
                    have h2 := (hdom p₂ hp2 u).mpr ⟨huv, by rw [← hpv]; exact hlt, q, hq, hqv⟩
                    cases hl1 : irmLookup p₁.annot u <;> cases hl2 : irmLookup p₂.annot u <;>
                      simp only [hl1, hl2, Option.isSome_none, Option.isSome_some] at h1 h2 ⊢
                    · cases h1
                    · cases h1
                    · cases h2
                · have huf : (isUnivVar Φ.qprefix u &&
                      decide (levelOf Φ.qprefix u < levelOf Φ.qprefix p₁.var)) = false :=
                    Bool.eq_false_iff.mpr hu
                  simp only [huf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
                  rintro ⟨huv, hlt, _⟩
                  have hu' : (isUnivVar Φ.qprefix u &&
                      decide (levelOf Φ.qprefix u < levelOf Φ.qprefix p₁.var)) = true :=
                    Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt⟩
                  rw [hu'] at hu; exact hu rfl
            · intro l hl u p hlkp
              rcases List.mem_append.mp hl with hf | hm
              · exact hpol l (List.mem_filter.mp hf).1 u p hlkp
              · simp only [List.mem_singleton] at hm
                rw [hm] at hlkp
                dsimp only [pM] at hlkp
                rw [irmLookup_irmMergeAnnot Φ.wf_prefix] at hlkp
                by_cases hu : isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix p₁.var)
                · simp only [hu, ↓reduceIte] at hlkp
                  cases hlu1 : irmLookup p₁.annot u with
                  | none => rw [hlu1] at hlkp; cases hlkp
                  | some q₁ =>
                      cases hlu2 : irmLookup p₂.annot u with
                      | none => rw [hlu1, hlu2] at hlkp; cases hlkp
                      | some q₂ =>
                          rw [hlu1, hlu2] at hlkp
                          injection hlkp with hpm
                          obtain ⟨qd, hqd, hqv, huv, hpq1⟩ := hpol p₁ hp1 u q₁ hlu1
                          obtain ⟨qd2, hqd2, hqv2, _, hpq2⟩ := hpol p₂ hp2 u q₂ hlu2
                          refine ⟨qd, hqd, hqv, huv, ?_⟩
                          cases hpq1 with
                          | inl hst => exact Or.inl hst
                          | inr heq1 =>
                              cases hpq2 with
                              | inl hst2 =>
                                  have hq_eq : qd2 = qd :=
                                    nodup_vars_eq_of_mem hndD hqd2 hqd (hqv2.trans hqv.symm)
                                  rw [← hq_eq]; exact Or.inl hst2
                              | inr heq2 =>
                                  have hq_eq : qd2 = qd :=
                                    nodup_vars_eq_of_mem hndD hqd2 hqd (hqv2.trans hqv.symm)
                                  rw [hq_eq] at heq2
                                  rw [← hpm, ← heq1, ← heq2]
                                  cases ldPolDual qd.pol <;> simp [mergeLDPol]
                · have huf : (isUnivVar Φ.qprefix u &&
                      decide (levelOf Φ.qprefix u < levelOf Φ.qprefix p₁.var)) = false :=
                    Bool.eq_false_iff.mpr hu
                  simp only [huf, Bool.false_eq_true, ↓reduceIte] at hlkp; cases hlkp
          have hlen_next : nextC.length ≤ fuel := by
            dsimp only [nextC, pM] at *; omega
          have hrec := ih nextC (steps ++ [s]) hlen_next hne' hlast' hval' hunif'
          dsimp only [nextC, pM, s] at hrec ⊢
          rcases hloop : irmDedupLoop Φ.qprefix fuel
              (curC.filter (fun l => l != p₁ && l != p₂) ++
                [⟨p₁.var, p₁.sign, irmMergeAnnot Φ.qprefix p₁.var p₁.annot p₂.annot⟩])
              (steps ++ [IRMStep.merge (steps.length - 1) p₁.var p₁.sign p₁.annot p₂.annot
                (curC.filter (fun l => l != p₁ && l != p₂) ++
                  [⟨p₁.var, p₁.sign, irmMergeAnnot Φ.qprefix p₁.var p₁.annot p₂.annot⟩])]) with
            ⟨outC, outSteps⟩
          rw [hloop] at hrec ⊢
          dsimp only at hrec ⊢
          obtain ⟨hne_out, ⟨ext_out, hext_out⟩, hlast_out, hval_out, hlen_out, hfp_out, hunif_out⟩ := hrec
          refine ⟨hne_out, ⟨_ :: ext_out, by rw [hext_out, List.append_assoc]; rfl⟩,
            hlast_out, hval_out, ?_, hfp_out, hunif_out⟩
          dsimp only [nextC, pM] at hlen_lt hlen_out
          simp only [List.length_append, List.length_singleton] at hlen_out hlen_lt
          omega



private def IRMRepresentsLD (P : Prefix) (D : LDClause) (C : IRMClause) : Prop :=
  irmClauseWF P C = true ∧
  (D.map LDLit.var).Nodup ∧
  ldExistWellFormed P D = true ∧
  (∀ l ∈ C, ∃ q ∈ D, q.var = l.var ∧ q.pol = ldPolOfBool l.sign) ∧
  (∀ q ∈ D, isExistVar P q.var = true → ∃ α, (⟨q.var, q.pol == .pos, α⟩ : IRMLit) ∈ C) ∧
  irmFindDupPair C = none ∧
  (∀ l ∈ C, ∀ u p, irmLookup l.annot u = some p →
    ∃ q ∈ D, q.var = u ∧ isUnivVar P u = true ∧ (q.pol = .star ∨ ldPolDual q.pol = p))

private theorem ldNodup_subset_length_le {A B : List Nat} (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a t ih =>
      obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd
      have haB : a ∈ B := hsub a List.mem_cons_self
      have hlen_er : (B.erase a).length + 1 = B.length := by
        rw [List.length_erase_of_mem haB]
        exact Nat.sub_add_cancel (List.length_pos_of_mem haB)
      have hsub' : ∀ x ∈ t, x ∈ B.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => hnin (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hle := ih htl hsub'
      rw [← hlen_er, List.length_cons]
      omega

private theorem irmFindDupPair_tail {l : IRMLit} {ls : IRMClause}
    (h : irmFindDupPair (l :: ls) = none) :
    irmFindDupPair ls = none ∧ ∀ l' ∈ ls, !(l'.var == l.var && l'.sign == l.sign) = true := by
  dsimp only [irmFindDupPair] at h
  cases hf : ls.find? (fun l' => l'.var == l.var && l'.sign == l.sign) with
  | some _ => rw [hf] at h; cases h
  | none =>
      rw [hf] at h
      refine ⟨h, fun l' hl' => ?_⟩
      have h1 := List.find?_eq_none.mp hf l' hl'
      cases hc : (l'.var == l.var && l'.sign == l.sign) <;> simp_all

private theorem c_length_le_of_rep {P : Prefix} {D : LDClause} {C : IRMClause}
    (hrep : IRMRepresentsLD P D C) : C.length ≤ D.length := by
  obtain ⟨_, hndD, _, htoD, _, hfp, _⟩ := hrep
  have hndC : (C.map IRMLit.var).Nodup := by
    suffices hgen : ∀ (C' : IRMClause),
        (∀ l ∈ C', ∃ q ∈ D, q.var = l.var ∧ q.pol = ldPolOfBool l.sign) →
        irmFindDupPair C' = none → (C'.map IRMLit.var).Nodup from hgen C htoD hfp
    intro C' htoD' hfp'
    induction C' with
    | nil => simp
    | cons l ls ih =>
        obtain ⟨hfp_ls, hno⟩ := irmFindDupPair_tail hfp'
        have htoD_ls : ∀ l' ∈ ls, ∃ q ∈ D, q.var = l'.var ∧ q.pol = ldPolOfBool l'.sign :=
          fun l' hl' => htoD' l' (List.mem_cons_of_mem _ hl')
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih htoD_ls hfp_ls⟩
        rcases List.mem_map.mp hmem with ⟨l', hl', hlv⟩
        obtain ⟨q, hq, hqv, hqp⟩ := htoD' l List.mem_cons_self
        obtain ⟨q', hq', hqv', hqp'⟩ := htoD_ls l' hl'
        have hqq' : q = q' := nodup_vars_eq_of_mem hndD hq hq' (hqv.trans (hlv.symm.trans hqv'.symm))
        subst hqq'
        have hsign : l.sign = l'.sign := ldPolOfBool_inj (hqp.symm.trans hqp')
        have hbad := hno l' hl'
        simp [hlv, hsign] at hbad
  have hsub : ∀ v ∈ C.map IRMLit.var, v ∈ D.map LDLit.var := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨l, hl, rfl⟩
    obtain ⟨q, hq, hqv, _⟩ := htoD l hl
    exact List.mem_map.mpr ⟨q, hq, hqv⟩
  simpa using ldNodup_subset_length_le hndC hsub

private theorem mergeLitInto_length_le (acc : LDClause) (l : LDLit) :
    (mergeLitInto acc l).length ≤ acc.length + 1 := by
  induction acc with
  | nil => simp [mergeLitInto]
  | cons h t ih =>
      dsimp only [mergeLitInto]
      by_cases hveq : h.var = l.var
      · simp [beq_iff_eq.mpr hveq]
      · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

private theorem normLDClause_length_le (c : LDClause) : (normLDClause c).length ≤ c.length := by
  dsimp only [normLDClause]
  suffices h : ∀ acc, (c.foldl mergeLitInto acc).length ≤ acc.length + c.length from by
    simpa using h []
  induction c with
  | nil => intro acc; simp
  | cons a cs ih =>
      intro acc
      dsimp only [List.foldl, List.length_cons]
      have h1 := ih (mergeLitInto acc a)
      have h2 := mergeLitInto_length_le acc a
      omega

private theorem foldl_litCost_mono (ss : List LDStep) (x y : Nat) (hxy : x ≤ y) :
    x ≤ ss.foldl (fun z st => z + st.litCost) y := by
  induction ss generalizing x y with
  | nil => exact hxy
  | cons hd tl ih =>
      dsimp only [List.foldl]
      exact ih x (y + hd.litCost) (by omega)

private theorem foldl_litCost_single (ss : List LDStep) (y i : Nat) (hi : i < ss.length) :
    (ss[i]'hi).litCost + y ≤ ss.foldl (fun z st => z + st.litCost) y := by
  induction ss generalizing y i with
  | nil => cases hi
  | cons hd tl ih =>
      dsimp only [List.foldl]
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero]
          exact foldl_litCost_mono tl (hd.litCost + y) (y + hd.litCost) (by omega)
      | succ i' =>
          simp only [List.getElem_cons_succ]
          have h1 := ih (y + hd.litCost) i' (Nat.lt_of_succ_lt_succ hi)
          omega

private theorem ldClause_pair_litCost_le_litSize {steps : List LDStep}
    {prevLD : List LDClause} {iL iR : Nat}
    (hlen : prevLD.length ≤ steps.length)
    (heq : ∀ k (hk : k < prevLD.length),
      prevLD[k]'hk = (steps[k]'(Nat.lt_of_lt_of_le hk hlen)).clause)
    (hiL : iL < prevLD.length) (hiR : iR < prevLD.length) (hne : iL ≠ iR) :
    (prevLD[iL]'hiL).length + (prevLD[iR]'hiR).length + 2 ≤
      steps.foldl (fun acc s => acc + s.litCost) 0 := by
  have hgen : ∀ (ss : List LDStep) (acc a b : Nat) (ha : a < ss.length) (hb : b < ss.length),
      a ≠ b → (ss[a]'ha).litCost + (ss[b]'hb).litCost + acc ≤
        ss.foldl (fun x s => x + s.litCost) acc := by
    intro ss
    induction ss with
    | nil => intro _ _ _ ha; cases ha
    | cons s rest ih =>
        intro acc a b ha hb hab
        dsimp only [List.foldl]
        cases a with
        | zero =>
            cases b with
            | zero => exact absurd rfl hab
            | succ b' =>
                have hres := foldl_litCost_single rest (acc + s.litCost) b' (Nat.lt_of_succ_lt_succ hb)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                omega
        | succ a' =>
            cases b with
            | zero =>
                have hres := foldl_litCost_single rest (acc + s.litCost) a' (Nat.lt_of_succ_lt_succ ha)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                omega
            | succ b' =>
                have ih' := ih (acc + s.litCost) a' b' (Nat.lt_of_succ_lt_succ ha)
                  (Nat.lt_of_succ_lt_succ hb) (fun h => hab (congrArg Nat.succ h))
                simp only [List.getElem_cons_succ]
                omega
  have hiL' : iL < steps.length := Nat.lt_of_lt_of_le hiL hlen
  have hiR' : iR < steps.length := Nat.lt_of_lt_of_le hiR hlen
  have h := hgen steps 0 iL iR hiL' hiR' hne
  have hcost : ∀ (s : LDStep), s.clause.length + 1 ≤ s.litCost := by
    intro s
    cases s with
    | axiomClause raw =>
        dsimp [LDStep.clause, LDStep.litCost]
        have h1 := normLDClause_length_le (ldClauseFromQClause raw)
        have h2 : (ldClauseFromQClause raw).length = raw.length := List.length_map _
        omega
    | univRed _ _ c' => simp [LDStep.clause, LDStep.litCost]
    | ldResolve _ _ _ c' => simp [LDStep.clause, LDStep.litCost]
  have hcL := hcost (steps[iL]'hiL')
  have hcR := hcost (steps[iR]'hiR')
  rw [← heq iL hiL] at hcL
  rw [← heq iR hiR] at hcR
  omega

private def irmSplitTau (αL αR : List (Nat × LDPol)) : List (Nat × Bool) :=
  αL.filterMap fun p =>
    match irmLookup αR p.1 with
    | none => none
    | some _ =>
        match p.2 with
        | .pos => some (p.1, true)
        | .neg => some (p.1, false)
        | .star => none

private def irmSplitExt (αA αB : List (Nat × LDPol)) : List (Nat × LDPol) :=
  αA.filter fun p => (irmLookup αB p.1).isNone

private theorem irmLookup_filterMap_of_canon {P : Prefix} (hndP : (prefixVars P).Nodup)
    {x : Nat} {α : List (Nat × LDPol)} (hcan : α = irmCanonAnnot P x α) :
    (∀ f : Nat × LDPol → Bool,
      irmCanonAnnot P x (α.filter f) = α.filter f ∧
      (∀ u, irmLookup (α.filter f) u =
        match irmLookup α u with
        | some p => if f (u, p) then some p else none
        | none => none)) := by
  intro f
  have hnodup_u : ∀ (P' : Prefix), (prefixVars P').Nodup → ∀ (u : Nat) (p₁ p₂ : LDPol),
      (u, p₁) ∈ P'.filterMap (fun (q, w) =>
        if q == .univ && decide (levelOf P w < levelOf P x) then (irmLookup α w).map (w, ·)
        else none) →
      (u, p₂) ∈ P'.filterMap (fun (q, w) =>
        if q == .univ && decide (levelOf P w < levelOf P x) then (irmLookup α w).map (w, ·)
        else none) →
      p₁ = p₂ := by
    intro P' hnd' u p₁ p₂ hm1 hm2
    induction P' with
    | nil => cases hm1
    | cons hd tl ih =>
        obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hnd'
        rcases hd with ⟨q, w⟩
        dsimp only [List.filterMap] at hm1 hm2
        by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
        · simp only [hc, ↓reduceIte] at hm1 hm2
          cases hlu : irmLookup α w with
          | none => rw [hlu] at hm1 hm2; exact ih htl hm1 hm2
          | some p0 =>
              rw [hlu] at hm1 hm2
              dsimp only [Option.map] at hm1 hm2
              rcases List.mem_cons.mp hm1 with h1 | ht1 <;> rcases List.mem_cons.mp hm2 with h2 | ht2
              · exact (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
              · exfalso
                have hw1 : u = w := congrArg Prod.fst h1
                rcases List.mem_filterMap.mp ht2 with ⟨⟨q', w'⟩, hmem_tl, hres⟩
                by_cases hc' : q' == .univ && decide (levelOf P w' < levelOf P x)
                · simp only [hc', ↓reduceIte] at hres
                  cases hlu' : irmLookup α w' with
                  | none => rw [hlu'] at hres; cases hres
                  | some p' =>
                      rw [hlu'] at hres; injection hres with heq
                      have hw2 : w' = u := congrArg Prod.fst heq
                      dsimp only at hnin hw1 hw2
                      exact hnin (by rw [← hw1, ← hw2]; exact List.mem_map.mpr ⟨(q', w'), hmem_tl, rfl⟩)
                · simp only [hc', Bool.false_eq_true, ↓reduceIte] at hres; cases hres
              · exfalso
                have hw2 : u = w := congrArg Prod.fst h2
                rcases List.mem_filterMap.mp ht1 with ⟨⟨q', w'⟩, hmem_tl, hres⟩
                by_cases hc' : q' == .univ && decide (levelOf P w' < levelOf P x)
                · simp only [hc', ↓reduceIte] at hres
                  cases hlu' : irmLookup α w' with
                  | none => rw [hlu'] at hres; cases hres
                  | some p' =>
                      rw [hlu'] at hres; injection hres with heq
                      have hw1 : w' = u := congrArg Prod.fst heq
                      dsimp only at hnin hw2 hw1
                      exact hnin (by rw [← hw2, ← hw1]; exact List.mem_map.mpr ⟨(q', w'), hmem_tl, rfl⟩)
                · simp only [hc', Bool.false_eq_true, ↓reduceIte] at hres; cases hres
              · exact ih htl ht1 ht2
        · have hcf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hm1 hm2
          exact ih htl hm1 hm2
  have hlkp_f : ∀ u, irmLookup (α.filter f) u =
      match irmLookup α u with
      | some p => if f (u, p) then some p else none
      | none => none := by
    intro u
    cases hlu : irmLookup α u with
    | none =>
        cases hlf : irmLookup (α.filter f) u with
        | none => rfl
        | some p =>
            exfalso
            have hm := (List.mem_filter.mp (mem_of_irmLookup_eq_some hlf)).1
            have h1 := (irmLookup_eq_some_of_canon hndP hcan hm).1
            rw [hlu] at h1; cases h1
    | some p =>
        have hm := mem_of_irmLookup_eq_some hlu
        by_cases hfp : f (u, p)
        · simp only [hfp, ↓reduceIte]
          have hm_f : (u, p) ∈ α.filter f := List.mem_filter.mpr ⟨hm, hfp⟩
          dsimp only [irmLookup]
          cases hfd : (α.filter f).find? (fun a => a.1 == u) with
          | none =>
              have hbad := List.find?_eq_none.mp hfd (u, p) hm_f
              simp at hbad
          | some a =>
              have ha1 : a.1 = u := beq_iff_eq.mp
                (List.find?_some (p := fun (y : Nat × LDPol) => y.1 == u) hfd)
              have ha_mem := (List.mem_filter.mp (List.mem_of_find?_eq_some hfd)).1
              have hap : a.2 = p := by
                rcases a with ⟨a1, a2⟩; dsimp at ha1; subst ha1
                have ha_can : (a1, a2) ∈ irmCanonAnnot P x α := by rw [← hcan]; exact ha_mem
                have hm_can : (a1, p) ∈ irmCanonAnnot P x α := by rw [← hcan]; exact hm
                exact hnodup_u P hndP a1 a2 p ha_can hm_can
              dsimp only [Option.map]; rw [hap]
        · have hfpf : f (u, p) = false := Bool.eq_false_iff.mpr hfp
          simp only [hfpf, Bool.false_eq_true, ↓reduceIte]
          cases hlf : irmLookup (α.filter f) u with
          | none => rfl
          | some p' =>
              exfalso
              have hm' := List.mem_filter.mp (mem_of_irmLookup_eq_some hlf)
              have hm'_can : (u, p') ∈ irmCanonAnnot P x α := by rw [← hcan]; exact hm'.1
              have hm_can : (u, p) ∈ irmCanonAnnot P x α := by rw [← hcan]; exact hm
              have hp' : p' = p := hnodup_u P hndP u p' p hm'_can hm_can
              subst hp'; rw [hfpf] at hm'; cases hm'.2
  refine ⟨?_, hlkp_f⟩
  have hgen : ∀ (P' : Prefix), (∀ q u, (q, u) ∈ P' → quantOf P u = some q) →
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then
          (irmLookup (α.filter f) u).map (u, ·)
        else none) =
      (P'.filterMap fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then (irmLookup α u).map (u, ·)
        else none).filter f := by
    intro P' hsub
    induction P' with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, w⟩
        have hqu := hsub q w List.mem_cons_self
        have htl := ih fun q' u' hm => hsub q' u' (List.mem_cons_of_mem _ hm)
        dsimp only [List.filterMap]
        by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
        · simp only [hc, ↓reduceIte]
          rw [hlkp_f w]
          cases hlu : irmLookup α w with
          | none => dsimp only [Option.map]; exact htl
          | some p =>
              dsimp only [Option.map]
              by_cases hfp : f (w, p)
              · simp only [hfp, ↓reduceIte, List.filter_cons]
                exact congrArg ((w, p) :: ·) htl
              · have hfpf : f (w, p) = false := Bool.eq_false_iff.mpr hfp
                simp only [hfpf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                exact htl
        · have hcf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact htl
  have hres := hgen P fun q u hm => quantOf_of_mem_prefix' hndP hm
  change irmCanonAnnot P x (α.filter f) = (irmCanonAnnot P x α).filter f at hres
  rw [← hcan] at hres
  exact hres




private theorem irmSplitTau_spec {P : Prefix} (hndP : (prefixVars P).Nodup)
    {v : Nat} {αL αR : List (Nat × LDPol)}
    (hcanL : αL = irmCanonAnnot P v αL) (hcanR : αR = irmCanonAnnot P v αR)
    (hagree : ∀ u p₁ p₂, irmLookup αL u = some p₁ → irmLookup αR u = some p₂ →
      p₁ = p₂ ∧ p₁ ≠ .star) :
    let τ := irmSplitTau αL αR
    let ξ := irmSplitExt αL αR
    let σ := irmSplitExt αR αL
    irmResolveDomainsOK P v τ ξ σ = true ∧
    irmCanonAnnot P v (irmBoolAnnot τ ++ ξ) = αL ∧
    irmCanonAnnot P v (irmBoolAnnot τ ++ σ) = αR ∧
    (∀ u p, irmLookup ξ u = some p → irmLookup αL u = some p ∧ irmLookup αR u = none) ∧
    (∀ u p, irmLookup σ u = some p → irmLookup αR u = some p ∧ irmLookup αL u = none) := by
  intro τ ξ σ
  obtain ⟨hcan_ξ, hlkp_ξ⟩ := irmLookup_filterMap_of_canon hndP hcanL
    (fun p => (irmLookup αR p.1).isNone)
  obtain ⟨hcan_σ, hlkp_σ⟩ := irmLookup_filterMap_of_canon hndP hcanR
    (fun p => (irmLookup αL p.1).isNone)
  have hξ_spec : ∀ u p, irmLookup ξ u = some p ↔
      irmLookup αL u = some p ∧ irmLookup αR u = none := by
    intro u p
    dsimp only [ξ, irmSplitExt]
    rw [hlkp_ξ u]
    cases hlu : irmLookup αL u with
    | none => simp
    | some pL =>
        cases hru : irmLookup αR u with
        | none => simp [hru]
        | some pR => simp [hru]
  have hσ_spec : ∀ u p, irmLookup σ u = some p ↔
      irmLookup αR u = some p ∧ irmLookup αL u = none := by
    intro u p
    dsimp only [σ, irmSplitExt]
    rw [hlkp_σ u]
    cases hru : irmLookup αR u with
    | none => simp
    | some pR =>
        cases hlu : irmLookup αL u with
        | none => simp [hlu]
        | some pL => simp [hlu]
  have hτ_def : irmBoolAnnot τ = αL.filter (fun q => (irmLookup αR q.1).isSome && (q.2 != .star)) := by
    dsimp only [τ]
    suffices hgen : ∀ (xs : List (Nat × LDPol)),
        irmBoolAnnot (irmSplitTau xs αR) =
        xs.filter (fun q => (irmLookup αR q.1).isSome && (q.2 != .star)) from hgen αL
    intro xs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
        rcases a with ⟨w, q⟩
        dsimp only [irmSplitTau, irmBoolAnnot] at ih ⊢
        rw [List.filterMap_cons, List.filter_cons]
        cases hru : irmLookup αR w with
        | none =>
            simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact ih
        | some r =>
            simp only [Option.isSome_some, Bool.true_and]
            cases q with
            | pos =>
                simp only [ldPolOfBool, List.map_cons]
                exact congrArg ((w, .pos) :: ·) ih
            | neg =>
                simp only [ldPolOfBool, List.map_cons]
                exact congrArg ((w, .neg) :: ·) ih
            | star => exact ih
  obtain ⟨hcan_τ_bool, hlkp_τ_bool⟩ := irmLookup_filterMap_of_canon hndP hcanL
    (fun q => (irmLookup αR q.1).isSome && (q.2 != .star))
  have hcan_τb : irmBoolAnnot τ = irmCanonAnnot P v (irmBoolAnnot τ) := by
    rw [hτ_def]; exact hcan_τ_bool.symm
  have hτ_bool_spec : ∀ u p, irmLookup (irmBoolAnnot τ) u = some p ↔
      irmLookup αL u = some p ∧ (irmLookup αR u).isSome = true := by
    intro u p
    rw [hτ_def, hlkp_τ_bool u]
    cases hlu : irmLookup αL u with
    | none => simp
    | some pL =>
        cases hru : irmLookup αR u with
        | none => simp [hru]
        | some pR =>
            have hns := (hagree u pL pR hlu hru).2
            have hne : (pL != .star) = true := bne_iff_ne.mpr hns
            simp [hne, hru]
  have hτ_spec : ∀ u b, irLookup τ u = some b ↔
      irmLookup αL u = some (ldPolOfBool b) ∧ (irmLookup αR u).isSome = true := by
    intro u b
    rw [← hτ_bool_spec u (ldPolOfBool b), irmLookup_irmBoolAnnot']
    cases irLookup τ u with
    | none => simp
    | some b' =>
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨fun h => by subst h; rfl, ldPolOfBool_inj⟩
  have hcan_τ : τ = canonAnnot P v τ := by
    have hcanon_eq : ∀ (P' : Prefix),
        irmBoolAnnot (P'.filterMap fun (q, w) =>
          if q == .univ && decide (levelOf P w < levelOf P v) then (irLookup τ w).map (w, ·)
          else none) =
        P'.filterMap fun (q, w) =>
          if q == .univ && decide (levelOf P w < levelOf P v) then
            (irmLookup (irmBoolAnnot τ) w).map (w, ·)
          else none := by
      intro P'
      induction P' with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨q, w⟩
          dsimp only [List.filterMap]
          by_cases hc : q == .univ && decide (levelOf P w < levelOf P v)
          · simp only [hc, ↓reduceIte]
            rw [irmLookup_irmBoolAnnot']
            cases irLookup τ w with
            | none => rw [Option.map_none, Option.map_none]; exact ih
            | some b =>
                rw [Option.map_some, Option.map_some]
                exact congrArg ((w, ldPolOfBool b) :: ·) ih
          · have hcf : (q == .univ && decide (levelOf P w < levelOf P v)) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ih
    have hmap : irmBoolAnnot τ = irmBoolAnnot (canonAnnot P v τ) := by
      rw [hcan_τb]; exact (hcanon_eq P).symm
    refine List.map_injective_iff.mpr (fun ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h => ?_) hmap
    dsimp at h; injection h with hu hb; subst hu; exact congrArg (u₁, ·) (ldPolOfBool_inj hb)
  have hdom_ok : irmResolveDomainsOK P v τ ξ σ = true := by
    simp only [irmResolveDomainsOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hcan_τ, hcan_ξ.symm⟩, hcan_σ.symm⟩, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro ⟨u, b⟩ hm
      have hb : irLookup τ u = some b := by
        have hmem_b : (u, ldPolOfBool b) ∈ irmBoolAnnot τ :=
          List.mem_map.mpr ⟨(u, b), hm, rfl⟩
        have hlkb := (irmLookup_eq_some_of_canon hndP hcan_τb hmem_b).1
        rw [irmLookup_irmBoolAnnot'] at hlkb
        cases hlu : irLookup τ u with
        | none => rw [hlu] at hlkb; cases hlkb
        | some b' => rw [hlu] at hlkb; simp at hlkb; exact congrArg some (ldPolOfBool_inj hlkb)
      obtain ⟨hL, hR⟩ := (hτ_spec u b).mp hb
      have hξn : (irmLookup ξ u).isNone = true := by
        cases h1 : irmLookup ξ u with
        | none => rfl
        | some p => exfalso; have h2 := (hξ_spec u p).mp h1 |>.2; rw [h2] at hR; cases hR
      have hσn : (irmLookup σ u).isNone = true := by
        cases h1 : irmLookup σ u with
        | none => rfl
        | some p => exfalso; have h2 := (hσ_spec u p).mp h1 |>.2; rw [h2] at hL; cases hL
      exact Bool.and_eq_true_iff.mpr ⟨hξn, hσn⟩
    · rw [List.all_eq_true]
      intro ⟨u, p⟩ hm
      have hlu := (irmLookup_eq_some_of_canon hndP hcan_ξ.symm hm).1
      have hru := (hξ_spec u p).mp hlu |>.2
      cases h1 : irmLookup σ u with
      | none => rfl
      | some p' => exfalso; have h2 := (hσ_spec u p').mp h1 |>.1; rw [h2] at hru; cases hru
  have hcombL : irmCanonAnnot P v (irmBoolAnnot τ ++ ξ) = αL := by
    rw [hcanL]
    refine irmCanonAnnot_eq_of_pointwise' hndP fun u _ _ => ?_
    rw [irmLookup_append']
    cases hlu : irmLookup αL u with
    | none =>
        have h1 : irmLookup (irmBoolAnnot τ) u = none := by
          cases h : irmLookup (irmBoolAnnot τ) u with
          | none => rfl
          | some p => exfalso; have h' := (hτ_bool_spec u p).mp h |>.1; rw [hlu] at h'; cases h'
        have h2 : irmLookup ξ u = none := by
          cases h : irmLookup ξ u with
          | none => rfl
          | some p => exfalso; have h' := (hξ_spec u p).mp h |>.1; rw [hlu] at h'; cases h'
        rw [h1, h2]
    | some p =>
        cases hru : irmLookup αR u with
        | none =>
            have h1 : irmLookup (irmBoolAnnot τ) u = none := by
              cases h : irmLookup (irmBoolAnnot τ) u with
              | none => rfl
              | some q => exfalso; have h' := (hτ_bool_spec u q).mp h |>.2; rw [hru] at h'; cases h'
            have h2 : irmLookup ξ u = some p := (hξ_spec u p).mpr ⟨hlu, hru⟩
            rw [h1, h2]
        | some q =>
            have h1 : irmLookup (irmBoolAnnot τ) u = some p :=
              (hτ_bool_spec u p).mpr ⟨hlu, by rw [hru]; rfl⟩
            rw [h1]
  have hcombR : irmCanonAnnot P v (irmBoolAnnot τ ++ σ) = αR := by
    rw [hcanR]
    refine irmCanonAnnot_eq_of_pointwise' hndP fun u _ _ => ?_
    rw [irmLookup_append']
    cases hru : irmLookup αR u with
    | none =>
        have h1 : irmLookup (irmBoolAnnot τ) u = none := by
          cases h : irmLookup (irmBoolAnnot τ) u with
          | none => rfl
          | some p =>
              exfalso
              have h' := (hτ_bool_spec u p).mp h |>.2
              rw [hru] at h'; cases h'
        have h2 : irmLookup σ u = none := by
          cases h : irmLookup σ u with
          | none => rfl
          | some p => exfalso; have h' := (hσ_spec u p).mp h |>.1; rw [hru] at h'; cases h'
        rw [h1, h2]
    | some p =>
        cases hlu : irmLookup αL u with
        | none =>
            have h1 : irmLookup (irmBoolAnnot τ) u = none := by
              cases h : irmLookup (irmBoolAnnot τ) u with
              | none => rfl
              | some q => exfalso; have h' := (hτ_bool_spec u q).mp h |>.1; rw [hlu] at h'; cases h'
            have h2 : irmLookup σ u = some p := (hσ_spec u p).mpr ⟨hru, hlu⟩
            rw [h1, h2]
        | some q =>
            have hqp := (hagree u q p hlu hru).1
            subst hqp
            have h1 : irmLookup (irmBoolAnnot τ) u = some q :=
              (hτ_bool_spec u q).mpr ⟨hlu, by rw [hru]; rfl⟩
            rw [h1]
  exact ⟨hdom_ok, hcombL, hcombR, fun u p => (hξ_spec u p).mp, fun u p => (hσ_spec u p).mp⟩

private def translateLDToIRMAcc (Φ : PCNF) :
    List LDStep → (List IRMStep × List Nat) → (List IRMStep × List Nat)
  | [], acc => acc
  | s :: ss, (irSteps, stepMap) =>
      match s with
      | .axiomClause raw =>
          let ξ₀ := (univLitsFalsifying Φ.qprefix raw).getD []
          let cAx := irmAxiomClause Φ.qprefix raw ξ₀
          let sAx := IRMStep.axiomClause raw cAx
          let stepsOut := (irmDedupLoop Φ.qprefix cAx.length cAx (irSteps ++ [sAx])).2
          translateLDToIRMAcc Φ ss (stepsOut, stepMap ++ [stepsOut.length - 1])
      | .univRed _ idx _ =>
          let m := stepMap[idx]?.getD 0
          translateLDToIRMAcc Φ ss (irSteps, stepMap ++ [m])
      | .ldResolve piv iL iR D =>
          let mL := stepMap[iL]?.getD 0
          let mR := stepMap[iR]?.getD 0
          let cL := (irSteps[mL]?.map IRMStep.clause).getD []
          let cR := (irSteps[mR]?.map IRMStep.clause).getD []
          let pL := (cL.find? (fun l => l.var == piv && l.sign == true)).getD ⟨piv, true, []⟩
          let pR := (cR.find? (fun l => l.var == piv && l.sign == false)).getD ⟨piv, false, []⟩
          let αL := pL.annot
          let αR := pR.annot
          let τ := irmSplitTau αL αR
          let ξ := irmSplitExt αL αR
          let σ := irmSplitExt αR αL
          let cRes :=
            irmInstClauseLD Φ.qprefix σ (cL.filter (· != pL)) ++
            irmInstClauseLD Φ.qprefix ξ (cR.filter (· != pR))
          let sRes := IRMStep.resolve piv τ ξ σ mL mR cRes
          let δ := D.filterMap fun q =>
            if isUnivVar Φ.qprefix q.var then
              some (q.var, match q.pol with | .pos => false | .neg => true | .star => false)
            else none
          let cInst := irmInstClause Φ.qprefix δ cRes
          let sInst := IRMStep.inst irSteps.length δ cInst
          let stepsOut := (irmDedupLoop Φ.qprefix cInst.length cInst (irSteps ++ [sRes, sInst])).2
          translateLDToIRMAcc Φ ss (stepsOut, stepMap ++ [stepsOut.length - 1])

private theorem axiomClause_step_rep {Φ : PCNF} {raw : QClause}
    (hmat : raw ∈ Φ.matrix) (hnt : isNonTaut raw = true)
    {irSteps : List IRMStep} (hval : irmStepsValid Φ [] irSteps = true) :
    let ξ₀ := (univLitsFalsifying Φ.qprefix raw).getD []
    let cAx := irmAxiomClause Φ.qprefix raw ξ₀
    let sAx := IRMStep.axiomClause raw cAx
    let D := normLDClause (ldClauseFromQClause raw)
    let res := irmDedupLoop Φ.qprefix cAx.length cAx (irSteps ++ [sAx])
    res.2 ≠ [] ∧
    (∃ ext, res.2 = irSteps ++ ext) ∧
    (∃ hne : res.2 ≠ [], (res.2.getLast hne).clause = res.1) ∧
    irmStepsValid Φ [] res.2 = true ∧
    res.2.length ≤ irSteps.length + raw.length + 1 ∧
    IRMRepresentsLD Φ.qprefix D res.1 := by
  intro ξ₀ cAx sAx D res
  have hsome_b : (univLitsFalsifying Φ.qprefix raw).isSome = true := univLitsFalsifying_none_iff'.2 hnt
  obtain ⟨ξ, hξ⟩ := Option.isSome_iff_exists.mp hsome_b
  have hξ₀_eq : ξ₀ = ξ := by dsimp only [ξ₀]; rw [hξ]; rfl
  have hlkp_ξ := univLitsFalsifying_none_iff'.1 ξ hξ
  have hcAx_wf : irmClauseWF Φ.qprefix cAx = true := by
    rw [irmClauseWF, List.all_eq_true]
    intro l hl
    dsimp only [cAx, irmAxiomClause] at hl
    rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
    have hex : isExistVar Φ.qprefix r.var = true := (List.mem_filter.mp hr).2
    have hcan := irmCanonAnnot_idem' Φ.wf_prefix r.var (irmBoolAnnot ξ₀)
    simp only [hex, Bool.true_and, decide_eq_true_eq]
    exact hcan.symm
  have hsAx_val : sAx.isValid Φ (irSteps.map IRMStep.clause) = true := by
    dsimp only [sAx, IRMStep.isValid]
    rw [hξ, decide_eq_true hmat, hcAx_wf]
    dsimp only [cAx]; rw [hξ₀_eq]
    exact irmClauseEq_refl' _
  have hval1 : irmStepsValid Φ [] (irSteps ++ [sAx]) = true :=
    irmStepsValid_append' hval (by simp [irmStepsValid, hsAx_val])
  have hndD : (D.map LDLit.var).Nodup := normLDClause_var_nodup _
  have hmemD_iff : ∀ l, l ∈ D ↔ l ∈ ldClauseFromQClause raw :=
    fun l => mem_normLDClause_of_nonTaut hnt l
  have hEW : ldExistWellFormed Φ.qprefix D = true :=
    ldExistWellFormed_of_nonTaut Φ.qprefix hnt fun l hl => (hmemD_iff l).mp hl
  have hpol_ξ₀ : ∀ u p, irmLookup (irmBoolAnnot ξ₀) u = some p →
      isUnivVar Φ.qprefix u = true ∧ ∃ q ∈ D, q.var = u ∧ ldPolDual q.pol = p := by
    intro u p hu
    rw [irmLookup_irmBoolAnnot', Option.map_eq_some_iff] at hu
    obtain ⟨b, hb, rfl⟩ := hu
    rw [hξ₀_eq] at hb
    obtain ⟨huv, hmem_r⟩ := (hlkp_ξ u b).mp hb
    have hmem_D : ldLitFromQLit ⟨u, !b⟩ ∈ D :=
      (hmemD_iff _).mpr (List.mem_map.mpr ⟨⟨u, !b⟩, hmem_r, rfl⟩)
    refine ⟨huv, ldLitFromQLit ⟨u, !b⟩, hmem_D, rfl, ?_⟩
    dsimp only [ldLitFromQLit]
    cases b <;> rfl
  have hunif : IRMClauseUniformAt Φ.qprefix D cAx := by
    refine ⟨hcAx_wf, ?_, ?_, ?_, ?_⟩
    · intro l hl
      dsimp only [cAx, irmAxiomClause] at hl
      rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
      have hmem_r : r ∈ raw := (List.mem_filter.mp hr).1
      refine ⟨ldLitFromQLit r, (hmemD_iff _).mpr (List.mem_map.mpr ⟨r, hmem_r, rfl⟩), rfl, ?_⟩
      dsimp only [ldLitFromQLit, ldPolOfBool]
    · intro q hq hexq
      rcases List.mem_map.mp ((hmemD_iff q).mp hq) with ⟨r, hr, rfl⟩
      refine ⟨irmCanonAnnot Φ.qprefix r.var (irmBoolAnnot ξ₀), ?_⟩
      have hmem_f : r ∈ raw.filter (fun l => isExistVar Φ.qprefix l.var) := List.mem_filter.mpr ⟨hr, hexq⟩
      have hmem_cAx : (⟨r.var, r.sign, irmCanonAnnot Φ.qprefix r.var (irmBoolAnnot ξ₀)⟩ : IRMLit) ∈ cAx :=
        List.mem_map.mpr ⟨r, hmem_f, rfl⟩
      cases hr_s : r.sign with
      | true =>
          rw [ldLitFromQLit, hr_s]
          change (⟨r.var, true, irmCanonAnnot Φ.qprefix r.var (irmBoolAnnot ξ₀)⟩ : IRMLit) ∈ cAx
          rwa [← hr_s]
      | false =>
          rw [ldLitFromQLit, hr_s]
          change (⟨r.var, false, irmCanonAnnot Φ.qprefix r.var (irmBoolAnnot ξ₀)⟩ : IRMLit) ∈ cAx
          rwa [← hr_s]
    · intro l hl u
      dsimp only [cAx, irmAxiomClause] at hl
      rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
      dsimp only
      rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
      by_cases hcond : isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix r.var)
      · obtain ⟨huv, hlt⟩ := Bool.and_eq_true_iff.mp hcond
        simp only [hcond, ↓reduceIte]
        constructor
        · intro hsome
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨_, q, hqD, hqv, _⟩ := hpol_ξ₀ u p hp
          exact ⟨huv, of_decide_eq_true hlt, q, hqD, hqv⟩
        · rintro ⟨_, _, q, hqD, rfl⟩
          rcases List.mem_map.mp ((hmemD_iff q).mp hqD) with ⟨rq, hrq, hreq⟩
          have hq_v : rq.var = q.var := congrArg LDLit.var hreq
          have hq_p : ldPolOfBool rq.sign = q.pol := by
            have := congrArg LDLit.pol hreq
            dsimp only [ldLitFromQLit] at this
            dsimp only [ldPolOfBool]
            exact this
          have hmem_rq : (⟨q.var, !(!rq.sign)⟩ : QLit) ∈ raw := by
            rcases rq with ⟨rv, rs⟩; dsimp at hq_v; subst hq_v; simpa using hrq
          have hlu_ξ : irLookup ξ q.var = some (!rq.sign) := (hlkp_ξ q.var (!rq.sign)).mpr ⟨huv, hmem_rq⟩
          rw [irmLookup_irmBoolAnnot', hξ₀_eq, hlu_ξ]
          rfl
      · have hcf : (isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix r.var)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
        rintro ⟨huv, hlt, _⟩
        rw [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt⟩] at hcf; cases hcf
    · intro l hl u p hlu
      dsimp only [cAx, irmAxiomClause] at hl
      rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
      dsimp only at hlu
      rw [irmLookup_irmCanonAnnot' Φ.wf_prefix] at hlu
      by_cases hcond : isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix r.var)
      · simp only [hcond, ↓reduceIte] at hlu
        obtain ⟨huv, q, hqD, hqv, hp⟩ := hpol_ξ₀ u p hlu
        exact ⟨q, hqD, hqv, huv, Or.inr hp⟩
      · have hcf : (isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix r.var)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hlu; cases hlu
  have hne1 : irSteps ++ [sAx] ≠ [] := by simp
  have hlast1 : ((irSteps ++ [sAx]).getLast hne1).clause = cAx := by simp [sAx, IRMStep.clause]
  have hdedup := irmDedupLoop_spec hndD cAx.length cAx (irSteps ++ [sAx]) (Nat.le_refl _) hne1 hlast1 hval1 hunif
  dsimp only [res] at hdedup ⊢
  rcases hdedup with ⟨hne2, ⟨ext2, hext2⟩, hlast2, hval2, hlen2, hfp2, hunif2⟩
  have hcAx_len : cAx.length ≤ raw.length := by
    dsimp only [cAx, irmAxiomClause]
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hsteps_len : (irSteps ++ [sAx]).length = irSteps.length + 1 := by simp
  refine ⟨hne2, ⟨sAx :: ext2, by rw [hext2, List.append_assoc]; rfl⟩, hlast2, hval2, by omega,
    ⟨hunif2.1, hndD, hEW, hunif2.2.1, hunif2.2.2.1, hfp2, hunif2.2.2.2.2⟩⟩

private theorem univRed_step_rep {P : Prefix} {D₀ D : LDClause} {C : IRMClause} {u : Nat}
    (hrep : IRMRepresentsLD P D₀ C) (hu : isUnivVar P u = true)
    (hlev : ∀ q ∈ D₀, (!isExistVar P q.var || decide (levelOf P q.var < levelOf P u)) = true)
    (hDeq : D = D₀.filter (fun q => q.var != u)) :
    IRMRepresentsLD P D C := by
  obtain ⟨hwf, hnd0, hEW0, htoD0, hfromD0, hfp, hpol0⟩ := hrep
  have hnd : (D.map LDLit.var).Nodup := hDeq ▸ filter_var_nodup _ hnd0
  have hEW : ldExistWellFormed P D = true := hDeq ▸ ldExistWellFormed_filter _ hEW0
  refine ⟨hwf, hnd, hEW, ?_, ?_, hfp, ?_⟩
  · intro l hl
    obtain ⟨q, hq0, hqv, hqp⟩ := htoD0 l hl
    have hex_l : isExistVar P l.var = true := by
      have := (List.all_eq_true.mp hwf l hl)
      exact (Bool.and_eq_true_iff.mp this).1
    have hne_u : q.var ≠ u := by
      intro heq
      have h1 : isUnivVar P q.var = true := by rw [heq]; exact hu
      have h2 : isExistVar P q.var = true := by rw [hqv]; exact hex_l
      simp only [isUnivVar, isExistVar, beq_iff_eq] at h1 h2
      rw [h1] at h2; cases h2
    refine ⟨q, hDeq ▸ List.mem_filter.mpr ⟨hq0, bne_iff_ne.mpr hne_u⟩, hqv, hqp⟩
  · intro q hq hexq
    rw [hDeq] at hq
    exact hfromD0 q (List.mem_filter.mp hq).1 hexq
  · intro l hl w p hlu
    obtain ⟨q, hq0, hqv, huw, hp⟩ := hpol0 l hl w p hlu
    have hwf_l := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwf l hl)
    have hcan_l : l.annot = irmCanonAnnot P l.var l.annot := of_decide_eq_true hwf_l.2
    have hm_l := mem_of_irmLookup_eq_some hlu
    rw [hcan_l] at hm_l
    have hlt_lw : levelOf P w < levelOf P l.var := by
      rcases List.mem_filterMap.mp hm_l with ⟨⟨qw, ww⟩, _, hres⟩
      by_cases hc : qw == .univ && decide (levelOf P ww < levelOf P l.var)
      · simp only [hc, ↓reduceIte] at hres
        cases hlkp : irmLookup l.annot ww with
        | none => rw [hlkp] at hres; cases hres
        | some pw =>
            rw [hlkp] at hres; injection hres with heq
            have hw_eq : ww = w := congrArg Prod.fst heq
            rw [← hw_eq]
            exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
      · have hcf : (qw == .univ && decide (levelOf P ww < levelOf P l.var)) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hres; cases hres
    obtain ⟨qd, hqd0, hqdv, _⟩ := htoD0 l hl
    have hlev_qd := hlev qd hqd0
    have hex_qd : isExistVar P qd.var = true := by rw [hqdv]; exact hwf_l.1
    simp only [hex_qd, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hlev_qd
    have hne_wu : q.var ≠ u := by
      intro heq
      have hlt_u : levelOf P w < levelOf P u := Nat.lt_trans hlt_lw (hqdv ▸ hlev_qd)
      rw [← hqv, heq] at hlt_u
      exact Nat.lt_irrefl _ hlt_u
    exact ⟨q, hDeq ▸ List.mem_filter.mpr ⟨hq0, bne_iff_ne.mpr hne_wu⟩, hqv, huw, hp⟩

private theorem ldResolve_step_rep {Φ : PCNF} {piv mL mR : Nat}
    {D_L D_R D : LDClause} {cL cR : IRMClause} {irSteps : List IRMStep}
    (hval : irmStepsValid Φ [] irSteps = true)
    (hmL_lt : mL < irSteps.length) (hcL_eq : (irSteps[mL]'hmL_lt).clause = cL)
    (hmR_lt : mR < irSteps.length) (hcR_eq : (irSteps[mR]'hmR_lt).clause = cR)
    (hrepL : IRMRepresentsLD Φ.qprefix D_L cL) (hrepR : IRMRepresentsLD Φ.qprefix D_R cR)
    (hpiv_ex : isExistVar Φ.qprefix piv = true)
    (hpiv_L : (⟨piv, .pos⟩ : LDLit) ∈ D_L) (hpiv_R : (⟨piv, .neg⟩ : LDLit) ∈ D_R)
    (hcL_all : D_L.all (fun l => l.var != piv || l.pol == .pos) = true)
    (hcR_all : D_R.all (fun l => l.var != piv || l.pol == .neg) = true)
    (hcomp : ldResolveCompat Φ.qprefix piv D_L D_R = true)
    (hDeq : D = ldMergeClauses D_L D_R piv) :
    let pL := (cL.find? (fun l => l.var == piv && l.sign == true)).getD ⟨piv, true, []⟩
    let pR := (cR.find? (fun l => l.var == piv && l.sign == false)).getD ⟨piv, false, []⟩
    let τ := irmSplitTau pL.annot pR.annot
    let ξ := irmSplitExt pL.annot pR.annot
    let σ := irmSplitExt pR.annot pL.annot
    let cRes :=
      irmInstClauseLD Φ.qprefix σ (cL.filter (· != pL)) ++
      irmInstClauseLD Φ.qprefix ξ (cR.filter (· != pR))
    let sRes := IRMStep.resolve piv τ ξ σ mL mR cRes
    let δ := D.filterMap fun q =>
      if isUnivVar Φ.qprefix q.var then
        some (q.var, match q.pol with | .pos => false | .neg => true | .star => false)
      else none
    let cInst := irmInstClause Φ.qprefix δ cRes
    let sInst := IRMStep.inst irSteps.length δ cInst
    let res := irmDedupLoop Φ.qprefix cInst.length cInst (irSteps ++ [sRes, sInst])
    res.2 ≠ [] ∧
    (∃ ext, res.2 = irSteps ++ ext) ∧
    (∃ hne : res.2 ≠ [], (res.2.getLast hne).clause = res.1) ∧
    irmStepsValid Φ [] res.2 = true ∧
    res.2.length ≤ irSteps.length + D_L.length + D_R.length + 2 ∧
    IRMRepresentsLD Φ.qprefix D res.1 := by
  intro pL pR τ ξ σ cRes sRes δ cInst sInst res
  obtain ⟨hwfL, hndL, hEWL, htoDL, hfromDL, hfpL, hpolL⟩ := hrepL
  obtain ⟨hwfR, hndR, hEWR, htoDR, hfromDR, hfpR, hpolR⟩ := hrepR
  have hpL_props : pL ∈ cL ∧ pL.var = piv ∧ pL.sign = true := by
    obtain ⟨α₀, hmem₀⟩ := hfromDL ⟨piv, .pos⟩ hpiv_L hpiv_ex
    dsimp only [LDPol.pos] at hmem₀
    have hmem' : (⟨piv, true, α₀⟩ : IRMLit) ∈ cL := by simpa using hmem₀
    cases hfd : cL.find? (fun l => l.var == piv && l.sign == true) with
    | none =>
        have hbad := List.find?_eq_none.mp hfd ⟨piv, true, α₀⟩ hmem'
        simp at hbad
    | some pf =>
        have hpL_eq : pL = pf := by dsimp only [pL]; rw [hfd]; rfl
        have h1 := List.find?_some (p := fun (l : IRMLit) => l.var == piv && l.sign == true) hfd
        obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp h1
        rw [hpL_eq]
        exact ⟨List.mem_of_find?_eq_some hfd, beq_iff_eq.mp hv, beq_iff_eq.mp hs⟩
  have hpR_props : pR ∈ cR ∧ pR.var = piv ∧ pR.sign = false := by
    obtain ⟨α₀, hmem₀⟩ := hfromDR ⟨piv, .neg⟩ hpiv_R hpiv_ex
    have hmem' : (⟨piv, false, α₀⟩ : IRMLit) ∈ cR := by
      rw [show (LDPol.neg == LDPol.pos) = false from rfl] at hmem₀
      exact hmem₀
    cases hfd : cR.find? (fun l => l.var == piv && l.sign == false) with
    | none =>
        have hbad := List.find?_eq_none.mp hfd ⟨piv, false, α₀⟩ hmem'
        simp at hbad
    | some pf =>
        have hpR_eq : pR = pf := by dsimp only [pR]; rw [hfd]; rfl
        have h1 := List.find?_some (p := fun (l : IRMLit) => l.var == piv && l.sign == false) hfd
        obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp h1
        rw [hpR_eq]
        exact ⟨List.mem_of_find?_eq_some hfd, beq_iff_eq.mp hv, beq_iff_eq.mp hs⟩
  have hcanL : pL.annot = irmCanonAnnot Φ.qprefix piv pL.annot := by
    have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwfL pL hpL_props.1)
    rw [← hpL_props.2.1]; exact of_decide_eq_true h1.2
  have hcanR : pR.annot = irmCanonAnnot Φ.qprefix piv pR.annot := by
    have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwfR pR hpR_props.1)
    rw [← hpR_props.2.1]; exact of_decide_eq_true h1.2
  have hlt_can : ∀ {α : List (Nat × LDPol)} {u : Nat},
      α = irmCanonAnnot Φ.qprefix piv α → (irmLookup α u).isSome = true →
      levelOf Φ.qprefix u < levelOf Φ.qprefix piv := by
    intro α u hcan hs
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
    have hm := mem_of_irmLookup_eq_some hp
    rw [hcan] at hm
    rcases List.mem_filterMap.mp hm with ⟨⟨qw, ww⟩, _, hres⟩
    by_cases hc : qw == .univ && decide (levelOf Φ.qprefix ww < levelOf Φ.qprefix piv)
    · simp only [hc, ↓reduceIte] at hres
      cases hlkp : irmLookup α ww with
      | none => rw [hlkp] at hres; cases hres
      | some pw =>
          rw [hlkp] at hres; injection hres with heq
          have hw_eq : ww = u := congrArg Prod.fst heq
          rw [← hw_eq]
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
    · have hcf : (qw == .univ && decide (levelOf Φ.qprefix ww < levelOf Φ.qprefix piv)) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hres; cases hres
  have hagree : ∀ u p₁ p₂, irmLookup pL.annot u = some p₁ → irmLookup pR.annot u = some p₂ →
      p₁ = p₂ ∧ p₁ ≠ .star := by
    intro u p₁ p₂ hl1 hl2
    obtain ⟨q₁, hq1, hqv1, huv1, hp1⟩ := hpolL pL hpL_props.1 u p₁ hl1
    obtain ⟨q₂, hq2, hqv2, huv2, hp2⟩ := hpolR pR hpR_props.1 u p₂ hl2
    have hlt_u : levelOf Φ.qprefix u < levelOf Φ.qprefix piv :=
      hlt_can hcanL (by rw [hl1]; rfl)
    have hcomp_all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcomp).1).1
    have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hcomp_all) q₁ hq1)) q₂ hq2
    have hveq : (q₁.var != q₂.var) = false := Bool.eq_false_iff.mpr (by
      intro h; exact (bne_iff_ne.mp h) (hqv1.trans hqv2.symm))
    have hne_piv : (q₁.var == piv) = false := Bool.eq_false_iff.mpr (by
      intro h
      have heq : u = piv := hqv1.symm.trans (beq_iff_eq.mp h)
      have h1u : isUnivVar Φ.qprefix piv = true := heq ▸ huv1
      simp only [isUnivVar, isExistVar, beq_iff_eq] at h1u hpiv_ex
      rw [h1u] at hpiv_ex; cases hpiv_ex)
    have hnot_ex : isExistVar Φ.qprefix q₁.var = false := by
      have hu1 : isUnivVar Φ.qprefix q₁.var = true := hqv1 ▸ huv1
      cases hqt : quantOf Φ.qprefix q₁.var with
      | none => dsimp only [isUnivVar] at hu1; rw [hqt] at hu1; cases hu1
      | some qv =>
          cases qv with
          | univ => dsimp only [isExistVar]; rw [hqt]; rfl
          | exist => dsimp only [isUnivVar] at hu1; rw [hqt] at hu1; cases hu1
    have hlt_q : levelOf Φ.qprefix q₁.var < levelOf Φ.qprefix piv := hqv1 ▸ hlt_u
    simp only [hveq, Bool.false_eq_true, ↓reduceIte, hne_piv, hnot_ex, hlt_q] at h1
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
    obtain ⟨⟨hns1, hns2⟩, hpeq⟩ := h1
    have hp1' : ldPolDual q₁.pol = p₁ := hp1.resolve_left hns1
    have hp2' : ldPolDual q₂.pol = p₂ := hp2.resolve_left hns2
    refine ⟨hp1'.symm.trans (by rw [hpeq, hp2']), ?_⟩
    rw [← hp1']
    cases hqp : q₁.pol with
    | star => exact absurd hqp hns1
    | pos => decide
    | neg => decide
  obtain ⟨hdom_ok, hcombL, hcombR, hξ_spec, hσ_spec⟩ :=
    irmSplitTau_spec Φ.wf_prefix hcanL hcanR hagree
  have hcRes_wf : irmClauseWF Φ.qprefix cRes = true := by
    rw [irmClauseWF, List.all_eq_true]
    intro l hl
    dsimp only [cRes] at hl
    rcases List.mem_append.mp hl with hL | hR
    · rcases List.mem_map.mp hL with ⟨l₀, hl₀, rfl⟩
      have hwf0 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwfL l₀ (List.mem_filter.mp hl₀).1)
      simp only [irmInstLitLD, hwf0.1, Bool.true_and]
      exact decide_eq_true (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm
    · rcases List.mem_map.mp hR with ⟨l₀, hl₀, rfl⟩
      have hwf0 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwfR l₀ (List.mem_filter.mp hl₀).1)
      simp only [irmInstLitLD, hwf0.1, Bool.true_and]
      exact decide_eq_true (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm
  have hsRes_val : sRes.isValid Φ (irSteps.map IRMStep.clause) = true := by
    dsimp only [sRes, IRMStep.isValid]
    have hgetL : getElem? (irSteps.map IRMStep.clause) mL = some cL := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hmL_lt]
      exact congrArg some hcL_eq
    have hgetR : getElem? (irSteps.map IRMStep.clause) mR = some cR := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hmR_lt]
      exact congrArg some hcR_eq
    rw [hgetL, hgetR]
    dsimp only
    have hpL_mk : (⟨piv, true, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)⟩ : IRMLit) = pL := by
      rcases pL with ⟨pv, ps, pa⟩
      obtain ⟨_, hpv, hps⟩ := hpL_props
      dsimp only at hpv hps hcombL
      subst hpv hps
      rw [hcombL]
    have hpR_mk : (⟨piv, false, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)⟩ : IRMLit) = pR := by
      rcases pR with ⟨pv, ps, pa⟩
      obtain ⟨_, hpv, hps⟩ := hpR_props
      dsimp only at hpv hps hcombR
      subst hpv hps
      rw [hcombR]
    rw [hpiv_ex, hdom_ok, hcRes_wf, hpL_mk, hpR_mk,
      decide_eq_true hpL_props.1, decide_eq_true hpR_props.1, irmClauseEq_refl']
    rfl
  have hval1 : irmStepsValid Φ [] (irSteps ++ [sRes]) = true :=
    irmStepsValid_append' hval (by simp [irmStepsValid, hsRes_val])
  have hcInst_wf : irmClauseWF Φ.qprefix cInst = true := by
    rw [irmClauseWF, List.all_eq_true]
    intro l hl
    dsimp only [cInst, irmInstClause] at hl
    rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
    have hwf0 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcRes_wf l₀ hl₀)
    simp only [irmInstLit, hwf0.1, Bool.true_and]
    exact decide_eq_true (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm
  have hsInst_val : sInst.isValid Φ ((irSteps ++ [sRes]).map IRMStep.clause) = true := by
    dsimp only [sInst, IRMStep.isValid]
    have hget : getElem? ((irSteps ++ [sRes]).map IRMStep.clause) irSteps.length = some cRes := by
      rw [List.map_append, List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
      rfl
    rw [hget, hcInst_wf, Bool.true_and]
    exact irmClauseEq_refl' _
  have hval2 : irmStepsValid Φ [] (irSteps ++ [sRes, sInst]) = true := by
    rw [show irSteps ++ [sRes, sInst] = (irSteps ++ [sRes]) ++ [sInst] from by simp]
    rw [List.map_append, List.map_singleton] at hsInst_val
    exact irmStepsValid_append' hval1 (by simp [irmStepsValid, hsInst_val])
  have hndD : (D.map LDLit.var).Nodup := hDeq ▸ normLDClause_var_nodup _
  have hEWD : ldExistWellFormed Φ.qprefix D = true := by
    rw [ldExistWellFormed, List.all_eq_true]
    intro q hq
    by_cases hexq : isExistVar Φ.qprefix q.var = true
    · simp only [hexq, ↓reduceIte, Bool.and_eq_true]
      have hmem_ex : (q ∈ D_L ∧ q.var ≠ piv) ∨ (q ∈ D_R ∧ q.var ≠ piv) :=
        (exist_mem_ldMergeClauses_iff hndL hndR hcomp hexq).mp (hDeq ▸ hq)
      have hns : q.pol ≠ .star := by
        rcases hmem_ex with ⟨hqL, _⟩ | ⟨hqR, _⟩
        · have h1 := List.all_eq_true.mp hEWL q hqL
          simp only [hexq, ↓reduceIte, Bool.and_eq_true] at h1; exact bne_iff_ne.mp h1.1
        · have h1 := List.all_eq_true.mp hEWR q hqR
          simp only [hexq, ↓reduceIte, Bool.and_eq_true] at h1; exact bne_iff_ne.mp h1.1
      refine ⟨bne_iff_ne.mpr hns, List.all_eq_true.mpr fun q' hq' => ?_⟩
      by_cases hveq : q'.var = q.var
      · have hqq' : q' = q := nodup_vars_eq_of_mem hndD hq' hq hveq
        subst hqq'; simp
      · simp [bne_iff_ne.mpr hveq]
    · simp [hexq]
  have hcL_ne_piv : ∀ l ∈ cL.filter (· != pL), l.var ≠ piv := by
    intro l hl hvp
    obtain ⟨hl_cL, hne_pL⟩ := List.mem_filter.mp hl
    obtain ⟨q, hqL, hqv, hqp⟩ := htoDL l hl_cL
    have hq_all := List.all_eq_true.mp hcL_all q hqL
    have hveq : (q.var != piv) = false := Bool.eq_false_iff.mpr (by
      intro h; exact (bne_iff_ne.mp h) (hqv.trans hvp))
    simp only [hveq, Bool.false_or, beq_iff_eq] at hq_all
    have hsign : l.sign = true := ldPolOfBool_inj (hqp.symm.trans hq_all)
    have hl_eq : l = pL := irmFindDupPair_none_spec hfpL l hl_cL pL hpL_props.1
      (hvp.trans hpL_props.2.1.symm) (hsign.trans hpL_props.2.2.symm)
    rw [hl_eq] at hne_pL; simp at hne_pL
  have hcR_ne_piv : ∀ l ∈ cR.filter (· != pR), l.var ≠ piv := by
    intro l hl hvp
    obtain ⟨hl_cR, hne_pR⟩ := List.mem_filter.mp hl
    obtain ⟨q, hqR, hqv, hqp⟩ := htoDR l hl_cR
    have hq_all := List.all_eq_true.mp hcR_all q hqR
    have hveq : (q.var != piv) = false := Bool.eq_false_iff.mpr (by
      intro h; exact (bne_iff_ne.mp h) (hqv.trans hvp))
    simp only [hveq, Bool.false_or, beq_iff_eq] at hq_all
    have hsign : l.sign = false := ldPolOfBool_inj (hqp.symm.trans hq_all)
    have hl_eq : l = pR := irmFindDupPair_none_spec hfpR l hl_cR pR hpR_props.1
      (hvp.trans hpR_props.2.1.symm) (hsign.trans hpR_props.2.2.symm)
    rw [hl_eq] at hne_pR; simp at hne_pR
  let base := D_L.filter (fun l => l.var != piv) ++ D_R.filter (fun l => l.var != piv)
  have hlift_base : ∀ {q₀ : LDLit} {p : LDPol},
      q₀ ∈ base → isUnivVar Φ.qprefix q₀.var = true → (q₀.pol = .star ∨ ldPolDual q₀.pol = p) →
      ∃ q ∈ D, q.var = q₀.var ∧ isUnivVar Φ.qprefix q₀.var = true ∧ (q.pol = .star ∨ ldPolDual q.pol = p) := by
    intro q₀ p hq₀ hu₀ hp₀
    have hm := (foldl_mergeLitInto_pol_spec base [] List.nodup_nil).2.1 q₀ hq₀
    obtain ⟨q, hq, hqv, hqp⟩ := hm
    have hqD : q ∈ D := by rw [hDeq, ldMergeClauses, normLDClause]; exact hq
    refine ⟨q, hqD, hqv, hu₀, ?_⟩
    rcases hqp with heq | hst
    · rw [heq]; exact hp₀
    · exact Or.inl hst
  have hRes_pol : ∀ l ∈ cRes, ∀ u p, irmLookup l.annot u = some p →
      ∃ q ∈ D, q.var = u ∧ isUnivVar Φ.qprefix u = true ∧ (q.pol = .star ∨ ldPolDual q.pol = p) := by
    intro l hl u p hlu
    have hmem_can : ∀ {x : Nat} {α₁ α₂ : List (Nat × LDPol)},
        irmLookup (irmCanonAnnot Φ.qprefix x (α₁ ++ α₂)) u = some p →
        irmLookup α₁ u = some p ∨ irmLookup α₂ u = some p := by
      intro x α₁ α₂ hlkp
      rw [irmLookup_irmCanonAnnot' Φ.wf_prefix] at hlkp
      by_cases hcond : isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix x)
      · simp only [hcond, ↓reduceIte, irmLookup_append'] at hlkp
        cases h1 : irmLookup α₁ u with
        | some p1 => rw [h1] at hlkp; injection hlkp with hpeq; subst hpeq; exact Or.inl rfl
        | none => rw [h1] at hlkp; exact Or.inr hlkp
      · have hcf : (isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix x)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hlkp; cases hlkp
    dsimp only [cRes] at hl
    rcases List.mem_append.mp hl with hL | hR
    · rcases List.mem_map.mp hL with ⟨l₀, hl₀, rfl⟩
      rcases hmem_can hlu with h1 | h2
      · obtain ⟨q₀, hq₀, hqv, huv, hp⟩ := hpolL l₀ (List.mem_filter.mp hl₀).1 u p h1
        have hne : q₀.var ≠ piv := by
          intro h; rw [← hqv, h] at huv
          simp only [isUnivVar, isExistVar, beq_iff_eq] at huv hpiv_ex; rw [huv] at hpiv_ex; cases hpiv_ex
        have hqb : q₀ ∈ base := List.mem_append_left _ (List.mem_filter.mpr ⟨hq₀, bne_iff_ne.mpr hne⟩)
        simpa only [hqv] using hlift_base hqb (hqv ▸ huv) hp
      · obtain ⟨hR_u, _⟩ := hσ_spec u p h2
        obtain ⟨q₀, hq₀, hqv, huv, hp⟩ := hpolR pR hpR_props.1 u p hR_u
        have hne : q₀.var ≠ piv := by
          intro h; rw [← hqv, h] at huv
          simp only [isUnivVar, isExistVar, beq_iff_eq] at huv hpiv_ex; rw [huv] at hpiv_ex; cases hpiv_ex
        have hqb : q₀ ∈ base := List.mem_append_right _ (List.mem_filter.mpr ⟨hq₀, bne_iff_ne.mpr hne⟩)
        simpa only [hqv] using hlift_base hqb (hqv ▸ huv) hp
    · rcases List.mem_map.mp hR with ⟨l₀, hl₀, rfl⟩
      rcases hmem_can hlu with h1 | h2
      · obtain ⟨q₀, hq₀, hqv, huv, hp⟩ := hpolR l₀ (List.mem_filter.mp hl₀).1 u p h1
        have hne : q₀.var ≠ piv := by
          intro h; rw [← hqv, h] at huv
          simp only [isUnivVar, isExistVar, beq_iff_eq] at huv hpiv_ex; rw [huv] at hpiv_ex; cases hpiv_ex
        have hqb : q₀ ∈ base := List.mem_append_right _ (List.mem_filter.mpr ⟨hq₀, bne_iff_ne.mpr hne⟩)
        simpa only [hqv] using hlift_base hqb (hqv ▸ huv) hp
      · obtain ⟨hL_u, _⟩ := hξ_spec u p h2
        obtain ⟨q₀, hq₀, hqv, huv, hp⟩ := hpolL pL hpL_props.1 u p hL_u
        have hne : q₀.var ≠ piv := by
          intro h; rw [← hqv, h] at huv
          simp only [isUnivVar, isExistVar, beq_iff_eq] at huv hpiv_ex; rw [huv] at hpiv_ex; cases hpiv_ex
        have hqb : q₀ ∈ base := List.mem_append_left _ (List.mem_filter.mpr ⟨hq₀, bne_iff_ne.mpr hne⟩)
        simpa only [hqv] using hlift_base hqb (hqv ▸ huv) hp
  have hlkp_δ : ∀ u p, irmLookup (irmBoolAnnot δ) u = some p →
      ∃ q ∈ D, q.var = u ∧ isUnivVar Φ.qprefix u = true ∧ (q.pol = .star ∨ ldPolDual q.pol = p) := by
    intro u p hu
    rw [irmLookup_irmBoolAnnot', Option.map_eq_some_iff] at hu
    obtain ⟨b, hb, rfl⟩ := hu
    dsimp only [irLookup] at hb
    rw [Option.map_eq_some_iff] at hb
    obtain ⟨⟨a1, a2⟩, hfd, ha2⟩ := hb
    have hm := List.mem_of_find?_eq_some hfd
    have hbu : a1 = u := beq_iff_eq.mp (List.find?_some (p := fun (y : Nat × Bool) => y.1 == u) hfd)
    dsimp only at ha2; subst hbu ha2
    rcases List.mem_filterMap.mp hm with ⟨q, hq, hres⟩
    by_cases huq : isUnivVar Φ.qprefix q.var
    · simp only [huq, ↓reduceIte] at hres
      injection hres with hpair
      have hqv : q.var = a1 := congrArg Prod.fst hpair
      have hqb : (match q.pol with | .pos => false | .neg => true | .star => false) = a2 :=
        congrArg Prod.snd hpair
      refine ⟨q, hq, hqv, hqv ▸ huq, ?_⟩
      cases hpq : q.pol with
      | star => exact Or.inl rfl
      | pos => right; rw [← hqb, hpq]; rfl
      | neg => right; rw [← hqb, hpq]; rfl
    · have huf : isUnivVar Φ.qprefix q.var = false := Bool.eq_false_iff.mpr huq
      simp only [huf, Bool.false_eq_true, ↓reduceIte] at hres; cases hres
  have hunif : IRMClauseUniformAt Φ.qprefix D cInst := by
    refine ⟨hcInst_wf, ?_, ?_, ?_, ?_⟩
    · intro l hl
      dsimp only [cInst, irmInstClause] at hl
      rcases List.mem_map.mp hl with ⟨lRes, hlRes, rfl⟩
      dsimp only [cRes] at hlRes
      rcases List.mem_append.mp hlRes with hL | hR
      · rcases List.mem_map.mp hL with ⟨l₀, hl₀, rfl⟩
        obtain ⟨q, hqL, hqv, hqp⟩ := htoDL l₀ (List.mem_filter.mp hl₀).1
        have hne : q.var ≠ piv := hqv.symm ▸ hcL_ne_piv l₀ hl₀
        have hex_q : isExistVar Φ.qprefix q.var = true := by
          rw [hqv]
          exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwfL l₀ (List.mem_filter.mp hl₀).1)).1
        exact ⟨q, hDeq ▸ (exist_mem_ldMergeClauses_iff hndL hndR hcomp hex_q).mpr (Or.inl ⟨hqL, hne⟩), hqv, hqp⟩
      · rcases List.mem_map.mp hR with ⟨l₀, hl₀, rfl⟩
        obtain ⟨q, hqR, hqv, hqp⟩ := htoDR l₀ (List.mem_filter.mp hl₀).1
        have hne : q.var ≠ piv := hqv.symm ▸ hcR_ne_piv l₀ hl₀
        have hex_q : isExistVar Φ.qprefix q.var = true := by
          rw [hqv]
          exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwfR l₀ (List.mem_filter.mp hl₀).1)).1
        exact ⟨q, hDeq ▸ (exist_mem_ldMergeClauses_iff hndL hndR hcomp hex_q).mpr (Or.inr ⟨hqR, hne⟩), hqv, hqp⟩
    · intro q hq hexq
      rcases (exist_mem_ldMergeClauses_iff hndL hndR hcomp hexq).mp (hDeq ▸ hq) with
        ⟨hqL, hne⟩ | ⟨hqR, hne⟩
      · obtain ⟨α, hmem⟩ := hfromDL q hqL hexq
        have hne_pL : (⟨q.var, q.pol == .pos, α⟩ : IRMLit) != pL := by
          refine bne_iff_ne.mpr fun h => hne ?_
          have := congrArg IRMLit.var h
          simpa [hpL_props.2.1] using this
        have hmem_f : (⟨q.var, q.pol == .pos, α⟩ : IRMLit) ∈ cL.filter (· != pL) :=
          List.mem_filter.mpr ⟨hmem, hne_pL⟩
        have hmem_res : irmInstLitLD Φ.qprefix σ ⟨q.var, q.pol == .pos, α⟩ ∈ cRes :=
          List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem_f, rfl⟩)
        exact ⟨_, List.mem_map.mpr ⟨_, hmem_res, rfl⟩⟩
      · obtain ⟨α, hmem⟩ := hfromDR q hqR hexq
        have hne_pR : (⟨q.var, q.pol == .pos, α⟩ : IRMLit) != pR := by
          refine bne_iff_ne.mpr fun h => hne ?_
          have := congrArg IRMLit.var h
          simpa [hpR_props.2.1] using this
        have hmem_f : (⟨q.var, q.pol == .pos, α⟩ : IRMLit) ∈ cR.filter (· != pR) :=
          List.mem_filter.mpr ⟨hmem, hne_pR⟩
        have hmem_res : irmInstLitLD Φ.qprefix ξ ⟨q.var, q.pol == .pos, α⟩ ∈ cRes :=
          List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem_f, rfl⟩)
        exact ⟨_, List.mem_map.mpr ⟨_, hmem_res, rfl⟩⟩
    · intro l hl u
      dsimp only [cInst, irmInstClause] at hl
      rcases List.mem_map.mp hl with ⟨lRes, hlRes, rfl⟩
      dsimp only [irmInstLit, irmInstAnnot]
      rw [irmLookup_irmCanonAnnot' Φ.wf_prefix]
      by_cases hcond : isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix lRes.var)
      · obtain ⟨huv, hlt⟩ := Bool.and_eq_true_iff.mp hcond
        simp only [hcond, ↓reduceIte, irmLookup_append']
        constructor
        · intro hsome
          cases h1 : irmLookup lRes.annot u with
          | some p1 =>
              obtain ⟨q, hqD, hqv, _⟩ := hRes_pol lRes hlRes u p1 h1
              exact ⟨huv, of_decide_eq_true hlt, q, hqD, hqv⟩
          | none =>
              rw [h1] at hsome
              obtain ⟨p2, hp2⟩ := Option.isSome_iff_exists.mp hsome
              obtain ⟨q, hqD, hqv, _⟩ := hlkp_δ u p2 hp2
              exact ⟨huv, of_decide_eq_true hlt, q, hqD, hqv⟩
        · rintro ⟨_, _, q, hqD, rfl⟩
          have hmem_δ : (q.var, match q.pol with | .pos => false | .neg => true | .star => false) ∈ δ :=
            List.mem_filterMap.mpr ⟨q, hqD, by simp [huv]⟩
          cases h1 : irmLookup lRes.annot q.var with
          | some p1 => rfl
          | none =>
              cases h2 : irmLookup (irmBoolAnnot δ) q.var with
              | some p2 => rfl
              | none =>
                  exfalso
                  rw [irmLookup_irmBoolAnnot', Option.map_eq_none_iff] at h2
                  dsimp only [irLookup] at h2
                  rw [Option.map_eq_none_iff] at h2
                  have hbad := List.find?_eq_none.mp h2 _ hmem_δ
                  simp at hbad
      · have hcf : (isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix lRes.var)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
        rintro ⟨huv, hlt, _⟩
        rw [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt⟩] at hcf; cases hcf
    · intro l hl u p hlu
      dsimp only [cInst, irmInstClause] at hl
      rcases List.mem_map.mp hl with ⟨lRes, hlRes, rfl⟩
      dsimp only [irmInstLit, irmInstAnnot] at hlu
      rw [irmLookup_irmCanonAnnot' Φ.wf_prefix] at hlu
      by_cases hcond : isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix lRes.var)
      · simp only [hcond, ↓reduceIte, irmLookup_append'] at hlu
        cases h1 : irmLookup lRes.annot u with
        | some p1 =>
            rw [h1] at hlu; injection hlu with hpeq; subst hpeq
            exact hRes_pol lRes hlRes u p1 h1
        | none =>
            rw [h1] at hlu
            exact hlkp_δ u p hlu
      · have hcf : (isUnivVar Φ.qprefix u && decide (levelOf Φ.qprefix u < levelOf Φ.qprefix lRes.var)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hlu; cases hlu
  have hne2 : irSteps ++ [sRes, sInst] ≠ [] := by simp
  have hlast2 : ((irSteps ++ [sRes, sInst]).getLast hne2).clause = cInst := by simp [sInst, IRMStep.clause]
  have hdedup := irmDedupLoop_spec hndD cInst.length cInst (irSteps ++ [sRes, sInst])
    (Nat.le_refl _) hne2 hlast2 hval2 hunif
  dsimp only [res] at hdedup ⊢
  rcases hdedup with ⟨hne3, ⟨ext3, hext3⟩, hlast3, hval3, hlen3, hfp3, hunif3⟩
  have hlen_cL : cL.length ≤ D_L.length := c_length_le_of_rep ⟨hwfL, hndL, hEWL, htoDL, hfromDL, hfpL, hpolL⟩
  have hlen_cR : cR.length ≤ D_R.length := c_length_le_of_rep ⟨hwfR, hndR, hEWR, htoDR, hfromDR, hfpR, hpolR⟩
  have hcInst_len : cInst.length ≤ cL.length + cR.length := by
    dsimp only [cInst, irmInstClause, cRes, irmInstClauseLD]
    simp only [List.length_map, List.length_append]
    have h1 := List.length_filter_le (· != pL) cL
    have h2 := List.length_filter_le (· != pR) cR
    omega
  have hsteps_len : (irSteps ++ [sRes, sInst]).length = irSteps.length + 2 := by simp
  refine ⟨hne3, ⟨sRes :: sInst :: ext3, by rw [hext3, List.append_assoc]; rfl⟩, hlast3, hval3, by omega,
    ⟨hunif3.1, hndD, hEWD, hunif3.2.1, hunif3.2.2.1, hfp3, hunif3.2.2.2.2⟩⟩

private theorem foldl_litCost_mem (ss : List LDStep) (s : LDStep) (hs : s ∈ ss) :
    s.litCost ≤ ss.foldl (fun acc x => acc + x.litCost) 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  have h1 := foldl_litCost_single ss 0 i hi
  omega

private theorem translateLDToIRMAcc_spec {Φ : PCNF} (allLD : List LDStep) :
    ∀ (rem pfx : List LDStep) (irSteps : List IRMStep) (stepMap : List Nat),
      pfx ++ rem = allLD →
      ldStepsValid Φ (pfx.map LDStep.clause) rem = true →
      stepMap.length = pfx.length →
      irmStepsValid Φ [] irSteps = true →
      (∀ k (hk : k < pfx.length),
        ∃ (m : Nat) (hm : m < irSteps.length),
          stepMap[k]? = some m ∧ IRMRepresentsLD Φ.qprefix (pfx[k]'hk).clause (irSteps[m]'hm).clause) →
      let res := translateLDToIRMAcc Φ rem (irSteps, stepMap)
      res.2.length = stepMap.length + rem.length ∧
      irmStepsValid Φ [] res.1 = true ∧
      res.1.length ≤ irSteps.length + rem.length * allLD.foldl (fun acc s => acc + s.litCost) 0 ∧
      (∀ k (hk : k < allLD.length),
        ∃ (m : Nat) (hm : m < res.1.length),
          res.2[k]? = some m ∧ IRMRepresentsLD Φ.qprefix (allLD[k]'hk).clause (res.1[m]'hm).clause) := by
  intro rem
  induction rem with
  | nil =>
      intro pfx irSteps stepMap hall hval_ld hlen_map hval_irm hrep_map
      dsimp only [translateLDToIRMAcc]
      rw [List.append_nil] at hall
      subst hall
      exact ⟨by simp [hlen_map], hval_irm, by simp, hrep_map⟩
  | cons s rest ih =>
      intro pfx irSteps stepMap hall hval_ld hlen_map hval_irm hrep_map
      dsimp only [ldStepsValid] at hval_ld
      obtain ⟨hs_val, hrest_val⟩ := Bool.and_eq_true_iff.mp hval_ld
      have hs_mem : s ∈ allLD := by rw [← hall]; exact List.mem_append_right _ List.mem_cons_self
      have hlit_s : s.litCost ≤ allLD.foldl (fun acc x => acc + x.litCost) 0 :=
        foldl_litCost_mem allLD s hs_mem
      have hall' : (pfx ++ [s]) ++ rest = allLD := by simpa [List.append_assoc] using hall
      have hrest_val' : ldStepsValid Φ ((pfx ++ [s]).map LDStep.clause) rest = true := by
        simpa [List.map_append, List.map_singleton] using hrest_val
      have hlen_pfx' : (pfx ++ [s]).length = pfx.length + 1 := by simp
      have extend_rep : ∀ {stepsOut : List IRMStep} {mNew : Nat} (hmNew : mNew < stepsOut.length),
          (∃ ext, stepsOut = irSteps ++ ext) →
          IRMRepresentsLD Φ.qprefix s.clause (stepsOut[mNew]'hmNew).clause →
          ∀ k (hk : k < (pfx ++ [s]).length),
            ∃ (m : Nat) (hm : m < stepsOut.length),
              getElem? (stepMap ++ [mNew]) k = some m ∧
              IRMRepresentsLD Φ.qprefix (getElem (pfx ++ [s]) k hk).clause (stepsOut[m]'hm).clause := by
        intro stepsOut mNew hmNew ⟨ext, hext⟩ hrep_new k hk
        by_cases hk_lt : k < pfx.length
        · obtain ⟨m, hm, hget, hrep_m⟩ := hrep_map k hk_lt
          have hm_out : m < stepsOut.length := by rw [hext, List.length_append]; omega
          have hstep_eq : (stepsOut[m]'hm_out).clause = (irSteps[m]'hm).clause := by
            have : stepsOut[m]'hm_out = irSteps[m]'hm := by
              simp only [hext, List.getElem_append_left hm]
            rw [this]
          have hpfx_eq : getElem (pfx ++ [s]) k hk = pfx[k]'hk_lt := by
            simp only [List.getElem_append_left hk_lt]
          refine ⟨m, hm_out, ?_, by rw [hpfx_eq, hstep_eq]; exact hrep_m⟩
          rw [List.getElem?_append_left (by omega)]
          exact hget
        · have hkeq : k = pfx.length := by rw [hlen_pfx'] at hk; omega
          subst hkeq
          have hpfx_eq : getElem (pfx ++ [s]) pfx.length hk = s := by
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          refine ⟨mNew, hmNew, ?_, by rw [hpfx_eq]; exact hrep_new⟩
          rw [List.getElem?_append_right (by omega), hlen_map, Nat.sub_self]
          rfl
      cases hs_eq : s with
      | axiomClause raw =>
          dsimp only [translateLDToIRMAcc]
          rw [hs_eq] at hs_val hlit_s
          dsimp only [LDStep.isValid] at hs_val
          obtain ⟨hm_raw, hnt_raw⟩ := Bool.and_eq_true_iff.mp hs_val
          have hax := axiomClause_step_rep (of_decide_eq_true hm_raw) hnt_raw hval_irm
          dsimp only at hax
          obtain ⟨hne_out, hext_out, hlast_out, hval_out, hlen_out, hrep_out⟩ := hax
          set ξ₀ := (univLitsFalsifying Φ.qprefix raw).getD []
          set cAx := irmAxiomClause Φ.qprefix raw ξ₀
          set sAx := IRMStep.axiomClause raw cAx
          set stepsOut := (irmDedupLoop Φ.qprefix cAx.length cAx (irSteps ++ [sAx])).2
          have hm_lt : stepsOut.length - 1 < stepsOut.length :=
            Nat.sub_lt (List.length_pos_of_ne_nil hne_out) Nat.one_pos
          have hlast_clause : (stepsOut[stepsOut.length - 1]'hm_lt).clause =
              (irmDedupLoop Φ.qprefix cAx.length cAx (irSteps ++ [sAx])).1 := by
            rw [← List.getLast_eq_getElem hne_out]
            obtain ⟨_, hl⟩ := hlast_out
            exact hl
          have hrep_s : IRMRepresentsLD Φ.qprefix s.clause (stepsOut[stepsOut.length - 1]'hm_lt).clause := by
            rw [hlast_clause, hs_eq]; exact hrep_out
          have hrec := ih (pfx ++ [s]) stepsOut (stepMap ++ [stepsOut.length - 1]) hall' hrest_val'
            (by simp [hlen_map]) hval_out (extend_rep hm_lt hext_out hrep_s)
          dsimp only at hrec
          rcases hrec with ⟨hl1, hv1, hb1, hr1⟩
          refine ⟨by rw [hl1]; simp; omega, hv1, ?_, hr1⟩
          have hcost : raw.length + 1 ≤ allLD.foldl (fun acc x => acc + x.litCost) 0 := hlit_s
          simp only [List.length_cons]
          calc
            (translateLDToIRMAcc Φ rest (stepsOut, stepMap ++ [stepsOut.length - 1])).1.length
              ≤ stepsOut.length + rest.length * allLD.foldl (fun acc s => acc + s.litCost) 0 := hb1
            _ ≤ irSteps.length + (raw.length + 1) +
                rest.length * allLD.foldl (fun acc s => acc + s.litCost) 0 := by omega
            _ ≤ irSteps.length + (rest.length + 1) * allLD.foldl (fun acc s => acc + s.litCost) 0 := by
                have := Nat.add_one_mul rest.length (allLD.foldl (fun acc s => acc + s.litCost) 0)
                omega
      | univRed u idx D =>
          dsimp only [translateLDToIRMAcc]
          rw [hs_eq] at hs_val
          dsimp only [LDStep.isValid] at hs_val
          cases hget_ld : getElem? (pfx.map LDStep.clause) idx with
          | none => rw [hget_ld] at hs_val; cases hs_val
          | some D₀ =>
              rw [hget_ld] at hs_val
              simp only [Bool.and_eq_true] at hs_val
              obtain ⟨⟨hu, hlev⟩, hDeq⟩ := hs_val
              have hidx_lt : idx < pfx.length := by
                have := (List.getElem?_eq_some_iff.mp hget_ld).1
                rw [List.length_map] at this; exact this
              have hD₀_eq : (pfx[idx]'hidx_lt).clause = D₀ := by
                have := (List.getElem?_eq_some_iff.mp hget_ld).2
                rw [List.getElem_map] at this; exact this
              obtain ⟨m, hm, hget_map, hrep_m⟩ := hrep_map idx hidx_lt
              have hm_eq : stepMap[idx]?.getD 0 = m := by rw [hget_map]; rfl
              have hrep_D : IRMRepresentsLD Φ.qprefix D (irSteps[m]'hm).clause :=
                univRed_step_rep (hD₀_eq ▸ hrep_m) hu (fun q hq => List.all_eq_true.mp hlev q hq)
                  (of_decide_eq_true hDeq)
              have hrep_s : IRMRepresentsLD Φ.qprefix s.clause (irSteps[m]'hm).clause := by
                rw [hs_eq]; exact hrep_D
              have hrep_out' : ∀ k (hk : k < (pfx ++ [s]).length),
                  ∃ (m' : Nat) (hm' : m' < irSteps.length),
                    getElem? (stepMap ++ [stepMap[idx]?.getD 0]) k = some m' ∧
                    IRMRepresentsLD Φ.qprefix (getElem (pfx ++ [s]) k hk).clause (irSteps[m']'hm').clause := by
                rw [hm_eq]; exact extend_rep (mNew := m) hm ⟨[], by simp⟩ hrep_s
              have hrec := ih (pfx ++ [s]) irSteps (stepMap ++ [stepMap[idx]?.getD 0]) hall' hrest_val'
                (by simp [hlen_map]) hval_irm hrep_out'
              rcases hrec with ⟨hl1, hv1, hb1, hr1⟩
              refine ⟨by rw [hl1]; simp; omega, hv1, ?_, hr1⟩
              simp only [List.length_cons]
              have hle_mul : rest.length * allLD.foldl (fun acc s => acc + s.litCost) 0 ≤
                  (rest.length + 1) * allLD.foldl (fun acc s => acc + s.litCost) 0 :=
                Nat.mul_le_mul_right _ (Nat.le_succ _)
              omega
      | ldResolve piv iL iR D =>
          dsimp only [translateLDToIRMAcc]
          rw [hs_eq] at hs_val
          dsimp only [LDStep.isValid] at hs_val
          cases hgetL : getElem? (pfx.map LDStep.clause) iL with
          | none => rw [hgetL] at hs_val; cases hs_val
          | some D_L =>
              cases hgetR : getElem? (pfx.map LDStep.clause) iR with
              | none => rw [hgetL, hgetR] at hs_val; cases hs_val
              | some D_R =>
                  rw [hgetL, hgetR] at hs_val
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_val
                  obtain ⟨⟨⟨⟨⟨⟨hpiv_ex, hpiv_L⟩, hpiv_R⟩, hcL_all⟩, hcR_all⟩, hcomp⟩, hDeq⟩ := hs_val
                  have hiL_lt : iL < pfx.length := by
                    have := (List.getElem?_eq_some_iff.mp hgetL).1
                    rw [List.length_map] at this; exact this
                  have hiR_lt : iR < pfx.length := by
                    have := (List.getElem?_eq_some_iff.mp hgetR).1
                    rw [List.length_map] at this; exact this
                  have hDL_eq : (pfx[iL]'hiL_lt).clause = D_L := by
                    have := (List.getElem?_eq_some_iff.mp hgetL).2
                    rw [List.getElem_map] at this; exact this
                  have hDR_eq : (pfx[iR]'hiR_lt).clause = D_R := by
                    have := (List.getElem?_eq_some_iff.mp hgetR).2
                    rw [List.getElem_map] at this; exact this
                  have hiLR_ne : iL ≠ iR := by
                    intro heq; subst heq
                    have hDL_R : D_L = D_R := hDL_eq.symm.trans hDR_eq
                    rw [← hDL_R] at hpiv_R
                    have hbad := List.all_eq_true.mp hcL_all ⟨piv, .neg⟩ hpiv_R
                    simp at hbad
                  obtain ⟨mL, hmL, hmapL, hrepL⟩ := hrep_map iL hiL_lt
                  obtain ⟨mR, hmR, hmapR, hrepR⟩ := hrep_map iR hiR_lt
                  have hmL_eq : stepMap[iL]?.getD 0 = mL := by rw [hmapL]; rfl
                  have hmR_eq : stepMap[iR]?.getD 0 = mR := by rw [hmapR]; rfl
                  set cL := (irSteps[mL]'hmL).clause
                  set cR := (irSteps[mR]'hmR).clause
                  have hcL_opt : (irSteps[mL]?.map IRMStep.clause).getD [] = cL := by
                    rw [List.getElem?_eq_getElem hmL]; rfl
                  have hcR_opt : (irSteps[mR]?.map IRMStep.clause).getD [] = cR := by
                    rw [List.getElem?_eq_getElem hmR]; rfl
                  have hstep_res := ldResolve_step_rep hval_irm hmL rfl hmR rfl
                    (hDL_eq ▸ hrepL) (hDR_eq ▸ hrepR) hpiv_ex hpiv_L hpiv_R hcL_all hcR_all hcomp hDeq
                  dsimp only at hstep_res
                  obtain ⟨hne_out, hext_out, hlast_out, hval_out, hlen_out, hrep_out⟩ := hstep_res
                  let pL := (cL.find? (fun l => l.var == piv && l.sign == true)).getD ⟨piv, true, []⟩
                  let pR := (cR.find? (fun l => l.var == piv && l.sign == false)).getD ⟨piv, false, []⟩
                  let τ := irmSplitTau pL.annot pR.annot
                  let ξ := irmSplitExt pL.annot pR.annot
                  let σ := irmSplitExt pR.annot pL.annot
                  let cRes :=
                    irmInstClauseLD Φ.qprefix σ (cL.filter (· != pL)) ++
                    irmInstClauseLD Φ.qprefix ξ (cR.filter (· != pR))
                  let sRes := IRMStep.resolve piv τ ξ σ mL mR cRes
                  let δ := D.filterMap fun q =>
                    if isUnivVar Φ.qprefix q.var then
                      some (q.var, match q.pol with | .pos => false | .neg => true | .star => false)
                    else none
                  let cInst := irmInstClause Φ.qprefix δ cRes
                  let sInst := IRMStep.inst irSteps.length δ cInst
                  let stepsOut := (irmDedupLoop Φ.qprefix cInst.length cInst (irSteps ++ [sRes, sInst])).2
                  have hlen_pfx : pfx.length ≤ allLD.length := by
                    rw [← hall, List.length_append]; omega
                  have hpair := ldClause_pair_litCost_le_litSize (steps := allLD)
                    (prevLD := pfx.map LDStep.clause) (by rw [List.length_map]; exact hlen_pfx)
                    (fun k hk => by
                      rw [List.length_map] at hk
                      rw [List.getElem_map]
                      exact congrArg LDStep.clause (by
                        simp only [← hall, List.getElem_append_left hk]))
                    (by rw [List.length_map]; exact hiL_lt) (by rw [List.length_map]; exact hiR_lt) hiLR_ne
                  simp only [List.getElem_map] at hpair
                  rw [hDL_eq, hDR_eq] at hpair
                  have hm_lt : stepsOut.length - 1 < stepsOut.length :=
                    Nat.sub_lt (List.length_pos_of_ne_nil hne_out) Nat.one_pos
                  have hlast_clause : (stepsOut[stepsOut.length - 1]'hm_lt).clause =
                      (irmDedupLoop Φ.qprefix cInst.length cInst (irSteps ++ [sRes, sInst])).1 := by
                    rw [← List.getLast_eq_getElem hne_out]
                    obtain ⟨_, hl⟩ := hlast_out
                    exact hl
                  have hrep_s : IRMRepresentsLD Φ.qprefix s.clause (stepsOut[stepsOut.length - 1]'hm_lt).clause := by
                    rw [hlast_clause, hs_eq]; exact hrep_out
                  have hrec := ih (pfx ++ [s]) stepsOut (stepMap ++ [stepsOut.length - 1]) hall' hrest_val'
                    (by simp [hlen_map]) hval_out (extend_rep hm_lt hext_out hrep_s)
                  rcases hrec with ⟨hl1, hv1, hb1, hr1⟩
                  have hb2 : (translateLDToIRMAcc Φ rest (stepsOut, stepMap ++ [stepsOut.length - 1])).1.length ≤
                      irSteps.length + (rest.length + 1) * allLD.foldl (fun acc s => acc + s.litCost) 0 := by
                    have hso : stepsOut.length ≤ irSteps.length + D_L.length + D_R.length + 2 := hlen_out
                    calc
                      (translateLDToIRMAcc Φ rest (stepsOut, stepMap ++ [stepsOut.length - 1])).1.length
                        ≤ stepsOut.length + rest.length * allLD.foldl (fun acc s => acc + s.litCost) 0 := hb1
                      _ ≤ (irSteps.length + D_L.length + D_R.length + 2) +
                            rest.length * allLD.foldl (fun acc s => acc + s.litCost) 0 :=
                          Nat.add_le_add_right hso _
                      _ ≤ irSteps.length + (rest.length + 1) * allLD.foldl (fun acc s => acc + s.litCost) 0 := by
                          have := Nat.add_one_mul rest.length (allLD.foldl (fun acc s => acc + s.litCost) 0)
                          omega
                  simp only [hmL_eq, hmR_eq, hcL_opt, hcR_opt]
                  exact ⟨by rw [hl1]; simp; omega, hv1, hb2, hr1⟩

/-- **`LD-Q-Res ≤_p IR(M)-calc` (Beyersdorff–Chew–Janota 2015/2019):**
Every `LD-Q-Res` refutation `π` of a `PCNF` `Φ` translates into an `IR(M)-calc` refutation `π'`
of size at most `(π.litSize + 2) * π.size + 1`. -/
theorem irmCalc_p_simulates_ldQRes {Φ : PCNF} (π : LDQResProof Φ) :
    ∃ π' : IRMCalcProof Φ, π'.size ≤ (π.litSize + 2) * π.size + 1 := by
  have htr := translateLDToIRMAcc_spec π.steps π.steps [] [] []
    rfl π.valid rfl (by simp [irmStepsValid]) (fun k hk => by cases hk)
  rcases htr with ⟨hlen_map, hval, hlen_bound, hrep⟩
  set rawRes := translateLDToIRMAcc Φ π.steps ([], [])
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  obtain ⟨m, hm, _, hrep_m⟩ := hrep (π.steps.length - 1) hlast_idx
  have hlast_empty : (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
    rw [← List.getLast_eq_getElem π.nonempty]
    exact π.concludes_empty
  rw [hlast_empty] at hrep_m
  have hm_nil : (rawRes.1[m]'hm).clause = [] :=
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (c_length_le_of_rep hrep_m))
  let finStep : IRMStep := .inst m [] []
  let finSteps : List IRMStep := rawRes.1 ++ [finStep]
  have hfin_ne : finSteps ≠ [] := by simp [finSteps]
  have hfin_last : (finSteps.getLast hfin_ne).clause = [] := by simp [finSteps, finStep, IRMStep.clause]
  have hfin_val1 : finStep.isValid Φ (rawRes.1.map IRMStep.clause) = true := by
    dsimp only [finStep, IRMStep.isValid]
    have hget : getElem? (rawRes.1.map IRMStep.clause) m = some [] := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hm]
      exact congrArg some hm_nil
    rw [hget]
    rfl
  have hfin_val : irmStepsValid Φ [] finSteps = true :=
    irmStepsValid_append' hval (by simp [irmStepsValid, hfin_val1])
  refine ⟨⟨finSteps, hfin_ne, hfin_val, hfin_last⟩, ?_⟩
  dsimp only [IRMCalcProof.size, finSteps, LDQResProof.size, LDQResProof.litSize] at hlen_bound ⊢
  rw [List.length_nil, Nat.zero_add] at hlen_bound
  rw [List.length_append, List.length_singleton]
  have hmul : π.steps.length * π.litSize ≤ (π.litSize + 2) * π.steps.length := by
    rw [Nat.mul_comm π.steps.length]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ 2)
  dsimp only [LDQResProof.litSize] at hmul
  omega

/-! ## Section 2: `IR(M)-calc` Winning Universal Strategy Extraction & Soundness -/

/-- State of one `IR(M)-calc` derivation step during causal prefix evaluation: residual
annotated clause `core` (`none` once satisfied/vacuous) and optional `lock` direction for a
resolved step (`false` = left parent, `true` = right parent). -/
structure IRMStepState where
  -- Residual live existential literals with remaining annotations (`none` if satisfied).
  core : Option IRMClause
  -- Optional parent lock once a resolution branch is selected (`false` = left, `true` = right).
  lock : Option Bool
  deriving DecidableEq, Repr

/-- Match one `IR(M)` annotation polarity `p` against universal assignment bit `b`. -/
def irmMatchPol (p : LDPol) (b : Bool) : Bool :=
  match p with
  | .pos => b
  | .neg => !b
  | .star => true

/-- Check whether literal `l`'s annotation matches universal variable `v₀ := b`. -/
def irmLitMatchesUniv (v₀ : Nat) (b : Bool) (l : IRMLit) : Bool :=
  match irmLookup l.annot v₀ with
  | none => true
  | some p => irmMatchPol p b

/-- Check whether literal `l`'s canonical annotation agrees with partial assignment `a` on all
universal variables strictly below prefix depth `t`. -/
def irmLitMatchesAssign (P : Prefix) (t : Nat) (a : QAssign) (l : IRMLit) : Bool :=
  l.annot.all fun p =>
    if decide (levelOf P p.1 < t) then irmMatchPol p.2 (a p.1) else true

/-- Same-domain `.star`-refinement check: `α` has the exact same variable domain as `τP` and
every entry `(u, p) ∈ α` satisfies `τP(u) = .star` or `p = τP(u)`. -/
def irmAnnotRefines (α τP : List (Nat × LDPol)) : Bool :=
  decide (α.map Prod.fst = τP.map Prod.fst) &&
    α.all fun p =>
      match irmLookup τP p.1 with
      | some pt => pt == .star || p.2 == pt
      | none => false

/-- Check whether residual literal `l` matches a resolution pivot `⟨piv, sign, τP⟩` via
same-domain `.star`-refinement. -/
def irmIsPivotMatch (piv : Nat) (sign : Bool) (τP : List (Nat × LDPol)) (l : IRMLit) : Bool :=
  l.var == piv && l.sign == sign && irmAnnotRefines l.annot τP

/-- Specialize merged universal annotations strictly below depth `tNext` to their assigned
truth values under `a'`. -/
def irmRestrictExt (P : Prefix) (tNext : Nat) (a' : QAssign)
    (ext : List (Nat × LDPol)) : List (Nat × LDPol) :=
  ext.map fun p =>
    if levelOf P p.1 < tNext then
      match p.2 with
      | .star => (p.1, if a' p.1 then .pos else .neg)
      | _ => p
    else p

/-- Apply an unlocked-to-locked branch extension `ext` to residual parent clause `d`, preserving
an empty residual clause and filtering nonempty instantiations against assignment `a'` up to
depth `tNext`. -/
def irmApplyLockClause (P : Prefix) (tNext : Nat) (a' : QAssign)
    (ext : List (Nat × LDPol)) (d : IRMClause) : Option IRMClause :=
  if d.isEmpty then some []
  else
    let d' := (irmInstClauseLD P (irmRestrictExt P tNext a' ext) d).filter
      (irmLitMatchesAssign P tNext a')
    if d'.isEmpty then none else some d'

/-- Initialize one `IRMStepState` at round `0` from previously initialized states `acc`. -/
def stepInitIRMState (P : Prefix) (acc : List IRMStepState) : IRMStep → IRMStepState
  | .axiomClause _ c => ⟨some c, none⟩
  | .inst idx ξ _ =>
      ⟨((acc[idx]?).bind IRMStepState.core).map (irmInstClause P ξ), none⟩
  | .merge idx _ _ _ _ _ => ⟨(acc[idx]?).bind IRMStepState.core, none⟩
  | .resolve piv τ ξ σ iL iR _ =>
      let τL := irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)
      let τR := irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)
      let a₀ : QAssign := fun _ => false
      match (acc[iL]?).bind IRMStepState.core, (acc[iR]?).bind IRMStepState.core with
      | some dL, some dR =>
          if !(dL.any (irmIsPivotMatch piv true τL)) then
            ⟨irmApplyLockClause P 0 a₀ σ dL, some false⟩
          else if !(dR.any (irmIsPivotMatch piv false τR)) then
            ⟨irmApplyLockClause P 0 a₀ ξ dR, some true⟩
          else
            ⟨some (irmInstClauseLD P σ (dL.filter (fun l => !irmIsPivotMatch piv true τL l)) ++
                   irmInstClauseLD P ξ (dR.filter (fun l => !irmIsPivotMatch piv false τR l))),
             none⟩
      | some dL, none =>
          if !(dL.any (irmIsPivotMatch piv true τL)) then
            ⟨irmApplyLockClause P 0 a₀ σ dL, some false⟩
          else ⟨none, none⟩
      | none, some dR =>
          if !(dR.any (irmIsPivotMatch piv false τR)) then
            ⟨irmApplyLockClause P 0 a₀ ξ dR, some true⟩
          else ⟨none, none⟩
      | none, none => ⟨none, none⟩

/-- Build the round-`0` `IRMStepState` list for an `IR(M)-calc` proof. -/
def initIRMState (P : Prefix) (steps : List IRMStep) : List IRMStepState :=
  steps.foldl (fun acc s => acc ++ [stepInitIRMState P acc s]) []

/-- Update one `IRMStepState` when advancing to depth `tNext` with updated assignment `a'` setting
variable `v₀ := b`. -/
def stepRestrictIRMState (P : Prefix) (tNext : Nat) (a' : QAssign) (v₀ : Nat) (b : Bool)
    (acc : List IRMStepState) (s : IRMStep) (prevSt : IRMStepState) : IRMStepState :=
  match s with
  | .axiomClause raw _ =>
      match prevSt.core with
      | none => ⟨none, none⟩
      | some dPrev =>
          if ⟨v₀, b⟩ ∈ raw then ⟨none, none⟩
          else if isUnivVar P v₀ then
            if dPrev.isEmpty then ⟨some [], none⟩
            else
              let d' := dPrev.filter (irmLitMatchesAssign P tNext a')
              if d'.isEmpty then ⟨none, none⟩ else ⟨some d', none⟩
          else if dPrev.any (fun l => l.var == v₀ && l.sign == b) then ⟨none, none⟩
          else ⟨some (dPrev.filter (fun l => l.var != v₀)), none⟩
  | .inst idx ξ _ =>
      match prevSt.core, (acc[idx]?).bind IRMStepState.core with
      | none, _ => ⟨none, none⟩
      | _, none => ⟨none, none⟩
      | some _, some d₀' =>
          if d₀'.isEmpty then ⟨some [], none⟩
          else
            let d' := (irmInstClause P ξ d₀').filter (irmLitMatchesAssign P tNext a')
            if d'.isEmpty then ⟨none, none⟩ else ⟨some d', none⟩
  | .merge idx _ _ _ _ _ =>
      match prevSt.core with
      | none => ⟨none, none⟩
      | some _ => ⟨(acc[idx]?).bind IRMStepState.core, none⟩
  | .resolve piv τ ξ σ iL iR _ =>
      match prevSt.core with
      | none => ⟨none, none⟩
      | some _ =>
          match prevSt.lock with
          | some dir =>
              let tgt := if dir then iR else iL
              let ext := if dir then ξ else σ
              match (acc[tgt]?).bind IRMStepState.core with
              | none => ⟨none, none⟩
              | some d => ⟨irmApplyLockClause P tNext a' ext d, some dir⟩
          | none =>
              if piv = v₀ then
                let dir := b
                let tgt := if dir then iR else iL
                let ext := if dir then ξ else σ
                match (acc[tgt]?).bind IRMStepState.core with
                | none => ⟨none, none⟩
                | some d => ⟨irmApplyLockClause P tNext a' ext d, some dir⟩
              else
                let τL := irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)
                let τR := irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)
                match (acc[iL]?).bind IRMStepState.core,
                      (acc[iR]?).bind IRMStepState.core with
                | some dL, some dR =>
                    if !(dL.any (irmIsPivotMatch piv true τL)) then
                      ⟨irmApplyLockClause P tNext a' σ dL, some false⟩
                    else if !(dR.any (irmIsPivotMatch piv false τR)) then
                      ⟨irmApplyLockClause P tNext a' ξ dR, some true⟩
                    else
                      let dL' := irmInstClauseLD P (irmRestrictExt P tNext a' σ)
                        (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
                      let dR' := irmInstClauseLD P (irmRestrictExt P tNext a' ξ)
                        (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
                      if dL'.isEmpty && dR'.isEmpty then ⟨some [], none⟩
                      else
                        let d' := (dL' ++ dR').filter (irmLitMatchesAssign P tNext a')
                        if d'.isEmpty then ⟨none, none⟩ else ⟨some d', none⟩
                | some dL, none =>
                    if !(dL.any (irmIsPivotMatch piv true τL)) then
                      ⟨irmApplyLockClause P tNext a' σ dL, some false⟩
                    else ⟨none, none⟩
                | none, some dR =>
                    if !(dR.any (irmIsPivotMatch piv false τR)) then
                      ⟨irmApplyLockClause P tNext a' ξ dR, some true⟩
                    else ⟨none, none⟩
                | none, none => ⟨none, none⟩

/-- Advance all `IRMStepState`s across one round advancing to `(tNext, a')` on `v₀ := b`. -/
def restrictIRMRound (P : Prefix) (tNext : Nat) (a' : QAssign) (v₀ : Nat) (b : Bool)
    (steps : List IRMStep) (prev : List IRMStepState) : List IRMStepState :=
  (steps.zip prev).foldl
    (fun acc sp => acc ++ [stepRestrictIRMState P tNext a' v₀ b acc sp.1 sp.2]) []

/-- Causal decision rule for universal variable `u` in `IR(M)-calc`: pick `true` iff restricting
`u := true` keeps some derivation step's residual clause equal to `some []`. -/
def evalIRMDecision (P : Prefix) (tNext : Nat) (a : QAssign) (steps : List IRMStep)
    (st : List IRMStepState) (u : Nat) : Bool :=
  (restrictIRMRound P tNext (updateAssign a u true) u true steps st).any
    (fun sk => decide (sk.core = some []))

/-- Causal prefix runner evaluating `evalIRMDecision` from outermost to innermost variable. -/
def runIRMStrategyAux (PFull : Prefix) (steps : List IRMStep) :
    Prefix → Nat → QAssign → List IRMStepState → Nat → QAssign → Bool
  | [], _, _, _, _, _ => false
  | (.exist, x) :: rest, t, a, st, targetU, e =>
      let t' := t + 1
      let a' := updateAssign a x (e x)
      runIRMStrategyAux PFull steps rest t' a'
        (restrictIRMRound PFull t' a' x (e x) steps st) targetU e
  | (.univ, v) :: rest, t, a, st, targetU, e =>
      let t' := t + 1
      let b := evalIRMDecision PFull t' a steps st v
      if targetU = v then b
      else
        let a' := updateAssign a v b
        runIRMStrategyAux PFull steps rest t' a'
          (restrictIRMRound PFull t' a' v b steps st) targetU e

private theorem runIRMStrategyAux_congr (PFull : Prefix) (steps : List IRMStep)
    (P : Prefix) (hnd : (prefixVars P).Nodup)
    (t : Nat) (a : QAssign) (st : List IRMStepState)
    {targetU : Nat} (hu : quantOf P targetU = some .univ)
    {e₁ e₂ : QAssign} (he : AgreeBeforeExist P targetU e₁ e₂) :
    runIRMStrategyAux PFull steps P t a st targetU e₁ =
      runIRMStrategyAux PFull steps P t a st targetU e₂ := by
  induction P generalizing t a st with
  | nil => cases hu
  | cons hd rest ih =>
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨(_ | _), w⟩
      · have htu_ne : targetU ≠ w := fun heq => by
          subst heq; simp only [quantOf, ↓reduceIte] at hu; cases hu
        have hu_rest : quantOf rest targetU = some .univ := by
          simpa only [quantOf, htu_ne, ↓reduceIte] using hu
        have he_w : e₁ w = e₂ w := by
          apply he w (by simp only [quantOf, ↓reduceIte])
          simp only [levelOf, ↓reduceIte, htu_ne]
          omega
        dsimp only [runIRMStrategyAux]
        rw [he_w]
        apply ih hrest_nd (t + 1) (updateAssign a w (e₂ w))
          (restrictIRMRound PFull (t + 1) (updateAssign a w (e₂ w)) w (e₂ w) steps st) hu_rest
        intro x hx hlt
        have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
        apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
        simp only [levelOf, hxw, htu_ne, ↓reduceIte]
        omega
      · dsimp only [runIRMStrategyAux]
        by_cases htu_eq : targetU = w
        · simp only [htu_eq, ↓reduceIte]
        · simp only [htu_eq, ↓reduceIte]
          have hu_rest : quantOf rest targetU = some .univ := by
            simpa only [quantOf, htu_eq, ↓reduceIte] using hu
          apply ih hrest_nd _ _ _ hu_rest
          intro x hx hlt
          have hxw : x ≠ w := fun heq => hw_nin (heq ▸ mem_vars_of_quantOf_eq_some hx)
          apply he x (by simp only [quantOf, hxw, ↓reduceIte]; exact hx)
          simp only [levelOf, hxw, htu_eq, ↓reduceIte]
          omega

/-- **Constructive `IR(M)-calc` Strategy Extractor:**
Extracts a causal `UnivStrategy Φ` directly from any `IRMCalcProof Φ`. -/
def extractIRMCalcStrategy {Φ : PCNF} (π : IRMCalcProof Φ) : UnivStrategy Φ where
  resp u e :=
    runIRMStrategyAux Φ.qprefix π.steps Φ.qprefix 0 (fun _ => false)
      (initIRMState Φ.qprefix π.steps) u e
  respects_prefix _u hu _a₁ _a₂ he :=
    runIRMStrategyAux_congr Φ.qprefix π.steps Φ.qprefix Φ.wf_prefix
      0 (fun _ => false) (initIRMState Φ.qprefix π.steps) hu he

/-- Every step in a valid `irmStepsValid` derivation validates against its prefix clauses. -/
theorem irmStepsValid_indexed {Φ : PCNF} {steps : List IRMStep}
    (hv : irmStepsValid Φ [] steps = true) :
    ∀ (k : Nat) (hk : k < steps.length),
      (steps[k]'hk).isValid Φ ((steps.take k).map IRMStep.clause) = true := by
  suffices hgen : ∀ (ss acc : List IRMStep),
      irmStepsValid Φ (acc.map IRMStep.clause) ss = true →
      ∀ (k : Nat) (hk : k < ss.length),
        (ss[k]'hk).isValid Φ (((acc ++ ss.take k)).map IRMStep.clause) = true by
    intro k hk; simpa using hgen steps [] hv k hk
  intro ss
  induction ss with
  | nil => intro _ _ _ hk; cases hk
  | cons s rest ih =>
      intro acc hval k hk
      dsimp only [irmStepsValid] at hval
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true_iff.mp hval
      cases k with
      | zero => simpa using hs
      | succ k' =>
          have hrest' : irmStepsValid Φ ((acc ++ [s]).map IRMStep.clause) rest = true := by
            simpa [List.map_append, List.map_singleton] using hrest
          simpa [List.take_succ_cons, List.append_assoc] using
            ih (acc ++ [s]) hrest' k' (Nat.lt_of_succ_lt_succ hk)

/-- Existential variables remaining at or above prefix depth `t` with canonical annotations. -/
def irmVarsAbove (P : Prefix) (t : Nat) (d : IRMClause) : Prop :=
  ∀ l ∈ d, isExistVar P l.var = true ∧ t ≤ levelOf P l.var ∧
    l.annot = irmCanonAnnot P l.var l.annot ∧
    ∀ u p, (u, p) ∈ l.annot → isUnivVar P u = true ∧ levelOf P u < levelOf P l.var

/-- Every existential literal `(var, sign)` in `d₁` appears in `d₂`. -/
def irmSubLitSet (d₁ d₂ : IRMClause) : Prop :=
  ∀ l ∈ d₁, ∃ l' ∈ d₂, l'.var = l.var ∧ l'.sign = l.sign

/-- Every entry `(u, p)` of a canonical annotation for `x` is universal strictly left of `x`. -/
theorem irmCanonAnnot_of_canon {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α : List (Nat × LDPol)} (hcan : α = irmCanonAnnot P x α) :
    (∀ u p, (u, p) ∈ α → isUnivVar P u = true ∧ levelOf P u < levelOf P x) := by
  intro u p hu
  rw [hcan] at hu
  rcases List.mem_filterMap.mp hu with ⟨⟨qw, ww⟩, _, hres⟩
  by_cases hc : qw == .univ && decide (levelOf P ww < levelOf P x)
  · simp only [hc, ↓reduceIte] at hres
    cases hlkp : irmLookup α ww with
    | none => rw [hlkp] at hres; cases hres
    | some pw =>
        rw [hlkp] at hres; injection hres with heq
        have hwu : ww = u := congrArg Prod.fst heq
        have hq_mem : (qw, ww) ∈ P := by assumption
        have hq := quantOf_of_mem_prefix' hnd hq_mem
        obtain ⟨hqw, hlt⟩ := Bool.and_eq_true_iff.mp hc
        subst hwu
        exact ⟨by simp [isUnivVar, hq, beq_iff_eq.mp hqw], of_decide_eq_true hlt⟩
  · have hcf : (qw == .univ && decide (levelOf P ww < levelOf P x)) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hres; cases hres

/-- An existential prefix check implies membership in `prefixVars P`. -/
theorem mem_vars_of_isExistVar {P : Prefix} {v : Nat} (h : isExistVar P v = true) :
    v ∈ prefixVars P := by
  cases hq : quantOf P v with
  | none => simp [isExistVar, hq] at h
  | some _ => exact mem_vars_of_quantOf_eq_some hq

/-- A universal prefix check implies membership in `prefixVars P`. -/
theorem mem_vars_of_isUnivVar {P : Prefix} {u : Nat} (h : isUnivVar P u = true) :
    u ∈ prefixVars P := by
  cases hq : quantOf P u with
  | none => simp [isUnivVar, hq] at h
  | some _ => exact mem_vars_of_quantOf_eq_some hq

/-- At depth `0`, `irmLitMatchesAssign` holds for every literal and assignment. -/
theorem irmLitMatchesAssign_zero (P : Prefix) (a : QAssign) (l : IRMLit) :
    irmLitMatchesAssign P 0 a l = true := by
  simp [irmLitMatchesAssign]

/-- `irmLitMatchesAssign` holds at `(t + 1, updateAssign a v₀ b)` iff it holds at `(t, a)` and
`irmLitMatchesUniv v₀ b l = true` when `v₀` sits at depth `t`. -/
theorem irmLitMatchesAssign_step {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    {a : QAssign} {b : Bool} {l : IRMLit}
    (hcan : l.annot = irmCanonAnnot P l.var l.annot) :
    irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l =
      (irmLitMatchesAssign P t a l && irmLitMatchesUniv v₀ b l) := by
  have hiff : irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l = true ↔
      (irmLitMatchesAssign P t a l = true ∧ irmLitMatchesUniv v₀ b l = true) := by
    constructor
    · intro h
      dsimp only [irmLitMatchesAssign] at h ⊢
      have hall := List.all_eq_true.mp h
      constructor
      · rw [List.all_eq_true]
        intro p hp
        have hp_ok := hall p hp
        by_cases hlt : levelOf P p.1 < t
        · have hne : p.1 ≠ v₀ := fun heq => by
            have := congrArg (levelOf P) heq; omega
          have hlt1 : decide (levelOf P p.1 < t + 1) = true := decide_eq_true (by omega)
          simp only [hlt1, ↓reduceIte, updateAssign, hne] at hp_ok
          simpa [decide_eq_true hlt] using hp_ok
        · simp [decide_eq_false hlt]
      · cases hlkp : irmLookup l.annot v₀ with
        | none => simp [irmLitMatchesUniv, hlkp]
        | some pv =>
            have hmem := mem_of_irmLookup_eq_some hlkp
            have hp_ok := hall (v₀, pv) hmem
            have hlt1 : decide (levelOf P v₀ < t + 1) = true := decide_eq_true (by omega)
            simp only [hlt1, ↓reduceIte, updateAssign] at hp_ok
            simpa [irmLitMatchesUniv, hlkp] using hp_ok
    · rintro ⟨ht, hv⟩
      dsimp only [irmLitMatchesAssign] at ht ⊢
      rw [List.all_eq_true]
      intro p hp
      rcases p with ⟨pu, pp⟩
      dsimp only
      by_cases hlt1 : levelOf P pu < t + 1
      · simp only [decide_eq_true hlt1, ↓reduceIte]
        by_cases hpu : pu = v₀
        · subst hpu
          have hcanon_u := (irmLookup_eq_some_of_canon hnd hcan hp).1
          simpa [irmLitMatchesUniv, hcanon_u, updateAssign] using hv
        · have hlt : levelOf P pu < t := by
            have huv := (irmCanonAnnot_of_canon hnd hcan pu pp hp).1
            have hne_lev : levelOf P pu ≠ t := fun heq =>
              hpu (levelOf_inj_of_nodup hnd (mem_vars_of_isUnivVar huv) hv₀_mem (heq.trans hlev.symm))
            omega
          have hp_t := List.all_eq_true.mp ht (pu, pp) hp
          simp only [decide_eq_true hlt, ↓reduceIte] at hp_t
          simpa [updateAssign, hpu] using hp_t
      · simp only [decide_eq_false hlt1, Bool.false_eq_true, ↓reduceIte]
  cases hL : irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l <;>
    cases hR1 : irmLitMatchesAssign P t a l <;>
    cases hR2 : irmLitMatchesUniv v₀ b l <;>
    simp_all

/-- Stepping over an existential variable leaves `irmLitMatchesAssign` unchanged because canonical
annotations contain only universal variables. -/
theorem irmLitMatchesAssign_exist {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    (hnuv : isUnivVar P v₀ = false) {a : QAssign} {b : Bool} {l : IRMLit}
    (hcan : l.annot = irmCanonAnnot P l.var l.annot) :
    irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l = irmLitMatchesAssign P t a l := by
  rw [irmLitMatchesAssign_step hnd hv₀_mem hlev hcan]
  cases hlkp : irmLookup l.annot v₀ with
  | none => simp [irmLitMatchesUniv, hlkp]
  | some p =>
      exfalso
      have huv := (irmCanonAnnot_of_canon hnd hcan v₀ p (mem_of_irmLookup_eq_some hlkp)).1
      rw [hnuv] at huv; cases huv

/-- Dropping `l.var ≠ v₀` from an existential round advances `irmVarsAbove P t` to `t + 1`. -/
theorem irmVarsAbove_dropExist {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    {d : IRMClause} (hva : irmVarsAbove P t d) :
    irmVarsAbove P (t + 1) (d.filter (fun l => l.var != v₀)) := by
  intro l hl
  obtain ⟨hl_m, hne⟩ := List.mem_filter.mp hl
  obtain ⟨hex, hge, hcan, hmem⟩ := hva l hl_m
  have hge' : t + 1 ≤ levelOf P l.var := by
    have hne_lev : levelOf P l.var ≠ t := fun h =>
      (bne_iff_ne.mp hne) (levelOf_inj_of_nodup hnd (mem_vars_of_isExistVar hex) hv₀_mem (h.trans hlev.symm))
    omega
  exact ⟨hex, hge', hcan, hmem⟩

/-- Advancing a universal round keeps `irmVarsAbove P (t + 1)` on any subset of `irmVarsAbove P t`. -/
theorem irmVarsAbove_univStep {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    (huv : isUnivVar P v₀ = true) {d : IRMClause} (hva : irmVarsAbove P t d) :
    irmVarsAbove P (t + 1) d := by
  intro l hl
  obtain ⟨hex, hge, hcan, hmem⟩ := hva l hl
  have hv₀_ne : l.var ≠ v₀ := fun heq => by
    rw [heq] at hex
    simp only [isExistVar, isUnivVar, beq_iff_eq] at hex huv
    rw [hex] at huv; cases huv
  have hge' : t + 1 ≤ levelOf P l.var := by
    have hne_lev : levelOf P l.var ≠ t := fun h =>
      hv₀_ne (levelOf_inj_of_nodup hnd (mem_vars_of_isExistVar hex) hv₀_mem (h.trans hlev.symm))
    omega
  exact ⟨hex, hge', hcan, hmem⟩

/-- Same-domain `.star`-refinement is reflexive for canonical annotations. -/
theorem irmAnnotRefines_refl {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α : List (Nat × LDPol)} (hcan : α = irmCanonAnnot P x α) :
    irmAnnotRefines α α = true := by
  dsimp only [irmAnnotRefines]
  rw [decide_eq_true rfl, Bool.true_and, List.all_eq_true]
  intro p hp
  rw [(irmLookup_eq_some_of_canon hnd hcan hp).1]
  simp

/-- At depth `0`, `irmRestrictExt` is the identity on every annotation list. -/
theorem irmRestrictExt_zero (P : Prefix) (a : QAssign) (ext : List (Nat × LDPol)) :
    irmRestrictExt P 0 a ext = ext := by
  induction ext with
  | nil => rfl
  | cons p tl ih =>
      have hnot : ¬(levelOf P p.1 < 0) := Nat.not_lt_zero _
      simp only [irmRestrictExt, List.map_cons, hnot, ↓reduceIte]
      exact congrArg (p :: ·) ih

/-- Lookup into `irmRestrictExt` specializes `.star` entries below `tNext` to `a u`. -/
theorem irmLookup_irmRestrictExt (P : Prefix) (tNext : Nat) (a : QAssign)
    (ext : List (Nat × LDPol)) (u : Nat) :
    irmLookup (irmRestrictExt P tNext a ext) u =
      (irmLookup ext u).map fun pol =>
        if levelOf P u < tNext then
          match pol with
          | .star => if a u then LDPol.pos else LDPol.neg
          | _ => pol
        else pol := by
  induction ext with
  | nil => rfl
  | cons p tl ih =>
      rcases p with ⟨w, pol⟩
      dsimp only [irmRestrictExt, irmLookup]
      rw [List.map_cons, List.find?_cons, List.find?_cons]
      by_cases hlt : levelOf P w < tNext
      · simp only [hlt, ↓reduceIte]
        have hfst :
            (match pol with
             | .star => (w, if a w then LDPol.pos else LDPol.neg)
             | _ => (w, pol)).1 = w := by
          cases pol <;> rfl
        rw [hfst]
        by_cases hwu : (w == u) = true
        · have heq : w = u := beq_iff_eq.mp hwu
          subst heq
          cases pol <;> simp [hlt]
        · have hwuf : (w == u) = false := Bool.eq_false_iff.mpr hwu
          simp only [hwuf]
          exact ih
      · simp only [hlt, ↓reduceIte]
        by_cases hwu : (w == u) = true
        · have heq : w = u := beq_iff_eq.mp hwu
          subst heq
          simp [hlt]
        · have hwuf : (w == u) = false := Bool.eq_false_iff.mpr hwu
          simp only [hwuf]
          exact ih

/-- `irmRestrictExt` preserves canonicalization and refines the original extension. -/
theorem irmAnnotRefines_irmRestrictExt {P : Prefix} (hnd : (prefixVars P).Nodup)
    (tNext : Nat) (a : QAssign) {x : Nat} {ext : List (Nat × LDPol)}
    (hcan : ext = irmCanonAnnot P x ext) :
    irmRestrictExt P tNext a ext = irmCanonAnnot P x (irmRestrictExt P tNext a ext) ∧
      irmAnnotRefines (irmRestrictExt P tNext a ext) ext = true := by
  have hfst_of : ∀ xs : List (Nat × LDPol),
      (irmRestrictExt P tNext a xs).map Prod.fst = xs.map Prod.fst := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p tl ih =>
        rcases p with ⟨w, pol⟩
        dsimp only [irmRestrictExt]
        rw [List.map_cons, List.map_cons, List.map_cons]
        by_cases hlt : levelOf P w < tNext
        · simp only [hlt, ↓reduceIte]
          have : (match pol with
                  | .star => (w, if a w then LDPol.pos else LDPol.neg)
                  | _ => (w, pol)).1 = w := by cases pol <;> rfl
          rw [this]; exact congrArg (w :: ·) ih
        · simp only [hlt, ↓reduceIte]; exact congrArg (w :: ·) ih
  have hfst := hfst_of ext
  have hcan' : irmRestrictExt P tNext a ext = irmCanonAnnot P x (irmRestrictExt P tNext a ext) := by
    conv_lhs => rw [hcan]
    dsimp only [irmCanonAnnot]
    have hgen : ∀ (P' : Prefix),
        irmRestrictExt P tNext a (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup ext u).map (u, ·)
          else none) =
        P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup (irmRestrictExt P tNext a ext) u).map (u, ·)
          else none := by
      intro P'
      induction P' with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨q, u⟩
          dsimp only [List.filterMap]
          by_cases hc : q == .univ && decide (levelOf P u < levelOf P x)
          · simp only [hc, ↓reduceIte]
            rw [irmLookup_irmRestrictExt]
            cases hlkp : irmLookup ext u with
            | none => exact ih
            | some pol =>
                dsimp only [Option.map_some, irmRestrictExt]
                rw [List.map_cons]
                by_cases hlt : levelOf P u < tNext
                · simp only [hlt, ↓reduceIte]
                  cases pol <;> exact congrArg (_ :: ·) ih
                · simp only [hlt, ↓reduceIte]
                  exact congrArg ((u, pol) :: ·) ih
          · have hcf : (q == .univ && decide (levelOf P u < levelOf P x)) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]
            exact ih
    exact hgen P
  refine ⟨hcan', ?_⟩
  dsimp only [irmAnnotRefines]
  rw [decide_eq_true hfst, Bool.true_and, List.all_eq_true]
  intro p hp
  have hp_mem : p ∈ irmRestrictExt P tNext a ext := hp
  dsimp only [irmRestrictExt] at hp_mem
  obtain ⟨⟨u, pol⟩, hu_mem, hpeq⟩ := List.mem_map.mp hp_mem
  have hlkp := (irmLookup_eq_some_of_canon hnd hcan hu_mem).1
  by_cases hlt : levelOf P u < tNext
  · simp only [hlt, ↓reduceIte] at hpeq
    cases pol with
    | pos => dsimp only at hpeq; subst hpeq; simp [hlkp]
    | neg => dsimp only at hpeq; subst hpeq; simp [hlkp]
    | star => dsimp only at hpeq; subst hpeq; simp [hlkp]
  · simp only [hlt, ↓reduceIte] at hpeq
    subst hpeq; simp [hlkp]
