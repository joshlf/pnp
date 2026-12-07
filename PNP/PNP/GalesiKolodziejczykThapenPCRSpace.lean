/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlackboardProofSpaceCore

/-!
# Galesi–Kołodziejczyk–Thapen `PCR` Space vs. Resolution Width & Bonacina Quadratic Total Space

Formalizes the Galesi–Kołodziejczyk–Thapen (FOCS 2019 / Theory of Computing 21(6), 2025) forcing
over Atserias–Dalmau families and its two flagship width-to-space lower bounds over `[propext, Quot.sound,
Classical.choice]`, building on the blackboard `ResSpaceProof` / `PCRSpaceProof` infrastructure of
`PNP.BlackboardProofSpaceCore` and the `cslib-frontier` propositional Resolution space formalization
(`CslibFrontier/Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace}.lean`):

1. **Width-`W` Resolution vs. Atserias–Dalmau Duplicator Families (`GKT25 §3`):**
   - `DerivableW`, `ADFamily`, and `ad_or_dagRes_of_cnfWidth_le`: any `k`-CNF `F` (`cnfWidth F ≤ W`)
     either admits a `DAGResProof F` of width `≤ W`, or admits a nonempty width-`(W + 1)`
     Atserias–Dalmau family `ℋ`.
2. **AD Forcing for Polynomial Calculus (`GKT25 §4–5`):**
   - Term-support forcing `forcesZero`, `forcesOne`, `decidesTerm`, configuration forcing `forcesCfg`,
     `forcesNotCfg`, extension to total Boolean assignments (`ad_extend_total_assignment`), and
     interval-guarantee invariance (`gkt_interval_invariant`).
   - `pcr_term_space_bounds_res_width` and `pcr_monomial_space_bounds_res_width`: any `k`-CNF with a
     `PCRSpaceProof` of term (or monomial) space `≤ s` over any `[Field F]` admits a `DAGResProof`
     of width `≤ 2 * s * (s + 1) + k` (equivalently, Resolution width `> 2 * s * (s + 1) + k` forces
     `PCR` monomial space `> s` over every field).
3. **Bonacina's Quadratic Total Space Lower Bound (`GKT25 Theorem 3.4 / Corollary 3.5`):**
   - `res_total_space_quadratic_in_width`: if every `DAGResProof` of a `k`-CNF `F` has width `≥ w`
     (`w ≥ k`), then every `ResSpaceProof` of `F` requires total literal space `≥ (w - k) ^ 2 / 8`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GalesiKolodziejczykThapenPCRSpace

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.IdealProofSystem
open PNP.DAGResolutionWidthSize PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore

/-! ## Section 1: Partial Assignments, `Atserias–Dalmau` Families, & Width-`W` Completeness -/

/-- Number of variables assigned by a partial assignment `ρ : PartialAssign n`. -/
noncomputable def paCard {n : Nat} (ρ : PartialAssign n) : Nat := by
  classical
  exact (Finset.univ.filter (fun v : Fin n => (ρ v).isSome)).card

/-- Partial-assignment extension order: `paSub ρ₁ ρ₂` means `ρ₂` agrees with `ρ₁` everywhere `ρ₁` is set. -/
def paSub {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ v b, ρ₁ v = some b → ρ₂ v = some b

/-- Reflexivity of `paSub`. -/
theorem paSub_refl {n : Nat} (ρ : PartialAssign n) : paSub ρ ρ :=
  fun _ _ h => h

/-- Transitivity of `paSub`. -/
theorem paSub_trans {n : Nat} {ρ₁ ρ₂ ρ₃ : PartialAssign n}
    (h12 : paSub ρ₁ ρ₂) (h23 : paSub ρ₂ ρ₃) : paSub ρ₁ ρ₃ :=
  fun v b hv => h23 v b (h12 v b hv)

/-- `emptyAssign n` is below every partial assignment under `paSub`. -/
theorem emptyAssign_paSub {n : Nat} (ρ : PartialAssign n) : paSub (emptyAssign n) ρ := by
  intro v b hv
  cases hv

/-- Cardinality of `emptyAssign n` is `0`. -/
@[simp] theorem paCard_emptyAssign (n : Nat) : paCard (emptyAssign n) = 0 := by
  classical
  simp [paCard, emptyAssign]

/-- `paCard` is monotone under `paSub`. -/
theorem paCard_le_of_paSub {n : Nat} {ρ₁ ρ₂ : PartialAssign n} (h : paSub ρ₁ ρ₂) :
    paCard ρ₁ ≤ paCard ρ₂ := by
  classical
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hv ⊢
  obtain ⟨b, hb⟩ := hv
  exact ⟨b, h v b hb⟩

/-- Delete variable `v` from partial assignment `ρ`. -/
def eraseVar {n : Nat} (ρ : PartialAssign n) (v : Fin n) : PartialAssign n :=
  fun u => if u = v then none else ρ u

/-- `eraseVar ρ v` is a sub-assignment of `ρ`. -/
theorem eraseVar_paSub {n : Nat} (ρ : PartialAssign n) (v : Fin n) : paSub (eraseVar ρ v) ρ := by
  intro u b hu
  dsimp only [eraseVar] at hu
  by_cases huv : u = v
  · simp [huv] at hu
  · simp [huv] at hu; exact hu

/-- `paSub ρ (assignSet ρ v b)` holds whenever `ρ v = none`. -/
theorem paSub_assignSet_of_none {n : Nat} {ρ : PartialAssign n} {v : Fin n} (b : Bool)
    (hv : ρ v = none) : paSub ρ (assignSet ρ v b) := by
  intro u c hu
  dsimp only [assignSet]
  split_ifs with huv
  · subst huv; rw [hv] at hu; cases hu
  · exact hu

/-- `assignSet ρ v b` assigns at most one more variable than `ρ`. -/
theorem paCard_assignSet_le {n : Nat} (ρ : PartialAssign n) (v : Fin n) (b : Bool) :
    paCard (assignSet ρ v b) ≤ paCard ρ + 1 := by
  classical
  dsimp only [paCard]
  have hsub : (Finset.univ.filter (fun u : Fin n => (assignSet ρ v b u).isSome)) ⊆
      insert v (Finset.univ.filter (fun u : Fin n => (ρ u).isSome)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hu ⊢
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      dsimp only [assignSet] at hu
      simp [huv] at hu
      exact hu
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Partial assignment `ρ` falsifies clause `c` iff every literal of `c` is set opposite by `ρ`. -/
def paFalsifies {n : Nat} (ρ : PartialAssign n) (c : Clause n) : Prop :=
  ∀ l ∈ c, ρ l.var = some (!l.sign)

/-- Canonical clause whose falsifying partial assignment is `ρ`: `{ ⟨v, !b⟩ | ρ v = some b }`. -/
def clauseOfPartial {n : Nat} (ρ : PartialAssign n) : Clause n :=
  (List.finRange n).filterMap fun v =>
    match ρ v with
    | none => none
    | some b => some ⟨v, !b⟩

/-- Characterization of literal membership in `clauseOfPartial ρ`. -/
theorem mem_clauseOfPartial_iff {n : Nat} (ρ : PartialAssign n) (l : Lit n) :
    l ∈ clauseOfPartial ρ ↔ ρ l.var = some (!l.sign) := by
  dsimp only [clauseOfPartial]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, _, hv⟩
    cases hrv : ρ v with
    | none => rw [hrv] at hv; cases hv
    | some b =>
        rw [hrv] at hv
        simp only [Option.some.injEq] at hv
        rw [← hv]
        simp [hrv]
  · intro hl
    refine ⟨l.var, List.mem_finRange l.var, ?_⟩
    rw [hl]
    simp

/-- `clauseOfPartial (emptyAssign n)` is `[]`. -/
theorem clauseOfPartial_emptyAssign (n : Nat) :
    clauseOfPartial (emptyAssign n) = [] := by
  dsimp only [clauseOfPartial, emptyAssign]
  induction List.finRange n with
  | nil => rfl
  | cons v vs ih => simp [List.filterMap_cons, ih]

/-- `clauseOfPartial ρ` has no duplicate literals. -/
theorem nodup_clauseOfPartial {n : Nat} (ρ : PartialAssign n) :
    (clauseOfPartial ρ).Nodup := by
  suffices hgen : ∀ (xs : List (Fin n)), xs.Nodup →
      (xs.filterMap fun v =>
        match ρ v with
        | none => none
        | some b => (some ⟨v, !b⟩ : Option (Lit n))).Nodup from
    hgen (List.finRange n) (List.nodup_finRange n)
  intro xs
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons v vs ih =>
      intro hnd
      obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      have ih' := ih hvs_nd
      dsimp only [List.filterMap_cons]
      cases hrv : ρ v with
      | none => exact ih'
      | some b =>
          refine List.nodup_cons.mpr ⟨?_, ih'⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨u, hu, heq⟩ := hmem
          cases hru : ρ u with
          | none => rw [hru] at heq; cases heq
          | some c =>
              rw [hru] at heq
              simp only [Option.some.injEq, Lit.mk.injEq] at heq
              exact hv_nin (heq.1 ▸ hu)

/-- Distinct variables in `clauseOfPartial ρ` map into `{ v | (ρ v).isSome }`, so its width is `paCard ρ`. -/
theorem clauseWidth_clauseOfPartial {n : Nat} (ρ : PartialAssign n) :
    clauseWidth (clauseOfPartial ρ) = paCard ρ := by
  classical
  have h1 : clauseWidth (clauseOfPartial ρ) = (clauseOfPartial ρ).toFinset.card := by
    have hto : (clauseOfPartial ρ).toFinset = (dedupLits (clauseOfPartial ρ)).toFinset := by
      ext l
      simp [mem_dedupLits]
    have hcard := List.toFinset_card_of_nodup (nodup_dedupLits (clauseOfPartial ρ))
    rw [hto]
    exact hcard.symm
  rw [h1, paCard]
  apply Finset.card_bij (fun l _ => l.var)
  · intro l hl
    rw [List.mem_toFinset, mem_clauseOfPartial_iff] at hl
    simp [hl]
  · intro l₁ hl₁ l₂ hl₂ hvar
    rw [List.mem_toFinset, mem_clauseOfPartial_iff] at hl₁ hl₂
    rw [hvar] at hl₁
    have heqb : (!l₁.sign) = (!l₂.sign) := Option.some.inj (hl₁.symm.trans hl₂)
    have hbs : l₁.sign = l₂.sign := Bool.not_inj heqb
    cases l₁; cases l₂; simp only [Lit.mk.injEq] at hvar ⊢; exact ⟨hvar, hbs⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hv
    obtain ⟨b, hb⟩ := hv
    refine ⟨⟨v, !b⟩, ?_, rfl⟩
    rw [List.mem_toFinset, mem_clauseOfPartial_iff]
    simp [hb]

/-- Restrict partial assignment `ρ` to variables appearing in a list `vs : List (Fin n)`. -/
def restrictToVars {n : Nat} (ρ : PartialAssign n) (vs : List (Fin n)) : PartialAssign n :=
  fun v => if v ∈ vs then ρ v else none

/-- `restrictToVars ρ vs` is a sub-assignment of `ρ`. -/
theorem restrictToVars_paSub {n : Nat} (ρ : PartialAssign n) (vs : List (Fin n)) :
    paSub (restrictToVars ρ vs) ρ := by
  intro v b hv
  dsimp only [restrictToVars] at hv
  split_ifs at hv
  exact hv

/-- `paCard (restrictToVars ρ vs) ≤ vs.length`. -/
theorem paCard_restrictToVars_le {n : Nat} (ρ : PartialAssign n) (vs : List (Fin n)) :
    paCard (restrictToVars ρ vs) ≤ vs.length := by
  classical
  dsimp only [paCard]
  have hsub : (Finset.univ.filter (fun v : Fin n => (restrictToVars ρ vs v).isSome)) ⊆ vs.toFinset := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    dsimp only [restrictToVars] at hv
    split_ifs at hv with hmem
    · exact List.mem_toFinset.mpr hmem
    · cases hv
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le vs)

/-- Restricting a partial assignment to `{v} ∪ vs` only adds at most `vs.length` variables over `ρ`. -/
def extendRestrictToVars {n : Nat} (α β : PartialAssign n) (vs : List (Fin n)) : PartialAssign n :=
  fun v => if (α v).isSome ∨ v ∈ vs then β v else none

/-- When `paSub α β`, `paSub α (extendRestrictToVars α β vs)` holds. -/
theorem paSub_extendRestrictToVars {n : Nat} {α β : PartialAssign n} (vs : List (Fin n))
    (h : paSub α β) : paSub α (extendRestrictToVars α β vs) := by
  intro v b hv
  dsimp only [extendRestrictToVars]
  simp only [hv, Option.isSome_some, true_or, ↓reduceIte]
  exact h v b hv

/-- `extendRestrictToVars α β vs` is always a sub-assignment of `β`. -/
theorem extendRestrictToVars_paSub {n : Nat} (α β : PartialAssign n) (vs : List (Fin n)) :
    paSub (extendRestrictToVars α β vs) β := by
  intro v b hv
  dsimp only [extendRestrictToVars] at hv
  split_ifs at hv
  exact hv

/-- `paCard (extendRestrictToVars α β vs) ≤ paCard α + vs.length`. -/
theorem paCard_extendRestrictToVars_le {n : Nat} (α β : PartialAssign n) (vs : List (Fin n)) :
    paCard (extendRestrictToVars α β vs) ≤ paCard α + vs.length := by
  classical
  dsimp only [paCard]
  have hsub : (Finset.univ.filter (fun v : Fin n => (extendRestrictToVars α β vs v).isSome)) ⊆
      (Finset.univ.filter (fun v : Fin n => (α v).isSome)) ∪ vs.toFinset := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      List.mem_toFinset] at hv ⊢
    dsimp only [extendRestrictToVars] at hv
    split_ifs at hv with hcond
    · exact hcond
    · cases hv
  calc
    (Finset.univ.filter (fun v : Fin n => (extendRestrictToVars α β vs v).isSome)).card
        ≤ ((Finset.univ.filter (fun v : Fin n => (α v).isSome)) ∪ vs.toFinset).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun v : Fin n => (α v).isSome)).card + vs.toFinset.card :=
          Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter (fun v : Fin n => (α v).isSome)).card + vs.length :=
          Nat.add_le_add_left (List.toFinset_card_le vs) _

/-- Atserias–Dalmau width-`W` Duplicator family for a CNF `cnf` (`GKT25 Definition 3.1`). -/
structure ADFamily (n W : Nat) (cnf : CNF n) where
  mem : PartialAssign n → Prop
  empty_mem : mem (emptyAssign n)
  card_le : ∀ {ρ}, mem ρ → paCard ρ ≤ W
  sub_closed : ∀ {ρ ρ'}, mem ρ → paSub ρ' ρ → mem ρ'
  extend_var : ∀ {ρ}, mem ρ → paCard ρ < W → ∀ v : Fin n,
    ∃ ρ', mem ρ' ∧ paSub ρ ρ' ∧ (ρ' v).isSome
  no_falsified_clause : ∀ {ρ}, mem ρ → ∀ c ∈ cnf, ¬ paFalsifies ρ c

/-- Iterated extension of `ρ` inside `ℋ : ADFamily n W cnf` to decide all variables in `vs`. -/
theorem ADFamily.extend_vars {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf) :
    ∀ (vs : List (Fin n)) {ρ : PartialAssign n}, ℋ.mem ρ → paCard ρ + vs.length ≤ W →
      ∃ β : PartialAssign n, ℋ.mem β ∧ paSub ρ β ∧
        paCard β ≤ paCard ρ + vs.length ∧ ∀ v ∈ vs, (β v).isSome := by
  intro vs
  induction vs with
  | nil =>
      intro ρ hρ _
      refine ⟨ρ, hρ, paSub_refl ρ, Nat.le_refl _, fun _ h => by cases h⟩
  | cons v vs ih =>
      intro ρ hρ hbound
      simp only [List.length_cons] at hbound
      have hlt : paCard ρ < W := by omega
      obtain ⟨ρ₁, hρ₁, hsub1, hv1⟩ := ℋ.extend_var hρ hlt v
      let ρ₁' := extendRestrictToVars ρ ρ₁ [v]
      have hρ₁' : ℋ.mem ρ₁' := ℋ.sub_closed hρ₁ (extendRestrictToVars_paSub ρ ρ₁ [v])
      have hsub1' : paSub ρ ρ₁' := paSub_extendRestrictToVars [v] hsub1
      have hcard1' : paCard ρ₁' ≤ paCard ρ + 1 := paCard_extendRestrictToVars_le ρ ρ₁ [v]
      have hv1' : (ρ₁' v).isSome := by
        dsimp only [ρ₁', extendRestrictToVars]
        simp only [List.mem_cons_self, or_true, ↓reduceIte]
        exact hv1
      have hbound' : paCard ρ₁' + vs.length ≤ W := by omega
      obtain ⟨β, hβ, hsub2, hcard2, hvs⟩ := ih hρ₁' hbound'
      refine ⟨β, hβ, paSub_trans hsub1' hsub2, ?_, fun u hu => ?_⟩
      · simp only [List.length_cons]; omega
      · rcases List.mem_cons.mp hu with rfl | hmem
        · simp only [Option.isSome_iff_exists] at hv1' ⊢
          obtain ⟨b, hb⟩ := hv1'
          exact ⟨b, hsub2 u b hb⟩
        · exact hvs u hmem

/-- Every `ρ ∈ ℋ` in an Atserias–Dalmau family for a `k`-CNF (`k ≤ W`) can be extended within `ℋ`
to satisfy some literal of any clause `c ∈ cnf` whenever `paCard ρ + k ≤ W`. -/
theorem ADFamily.extend_satisfies_clause {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    {ρ : PartialAssign n} (hρ : ℋ.mem ρ) {c : Clause n} (hc : c ∈ cnf)
    (hbound : paCard ρ + clauseWidth c ≤ W) :
    ∃ l ∈ c, ∃ β : PartialAssign n, ℋ.mem β ∧ paSub ρ β ∧
      paCard β ≤ paCard ρ + 1 ∧ β l.var = some l.sign := by
  let vs := (dedupLits c).map Lit.var
  have hlen : vs.length ≤ clauseWidth c := by
    dsimp only [vs, clauseWidth]
    rw [List.length_map]
  obtain ⟨γ, hγ, hsubγ, _, hvs⟩ := ℋ.extend_vars vs hρ (by omega)
  have hnf : ¬ paFalsifies γ c := ℋ.no_falsified_clause hγ c hc
  dsimp only [paFalsifies] at hnf
  have hex : ∃ l ∈ c, γ l.var ≠ some (!l.sign) := by
    by_contra hno
    apply hnf
    intro l hl
    by_contra hne
    exact hno ⟨l, hl, hne⟩
  obtain ⟨l, hl, hne⟩ := hex
  have hl_mem : l.var ∈ vs := List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
  have hsome := hvs l.var hl_mem
  rw [Option.isSome_iff_exists] at hsome
  obtain ⟨b, hb⟩ := hsome
  have hbeq : b = l.sign := by
    cases hb1 : b <;> cases hl1 : l.sign <;> simp_all
  subst hbeq
  let β := extendRestrictToVars ρ γ [l.var]
  refine ⟨l, hl, β, ℋ.sub_closed hγ (extendRestrictToVars_paSub ρ γ [l.var]),
    paSub_extendRestrictToVars [l.var] hsubγ, paCard_extendRestrictToVars_le ρ γ [l.var], ?_⟩
  dsimp only [β, extendRestrictToVars]
  simp only [List.mem_cons_self, or_true, ↓reduceIte]
  exact hb

/-- Prover's width-`W` Resolution derivability of `clauseOfPartial ρ` from `cnf`. -/
inductive DerivableW {n : Nat} (cnf : CNF n) (W : Nat) : PartialAssign n → Prop where
  | ax (ρ : PartialAssign n) (hcard : paCard ρ ≤ W) (c : Clause n) (hc : c ∈ cnf)
      (hfals : paFalsifies ρ c) : DerivableW cnf W ρ
  | weak (ρ : PartialAssign n) (hcard : paCard ρ ≤ W) (ρ' : PartialAssign n)
      (hsub : paSub ρ' ρ) (hd : DerivableW cnf W ρ') : DerivableW cnf W ρ
  | res (ρ : PartialAssign n) (hcard : paCard ρ ≤ W) (v : Fin n)
      (ρT ρF : PartialAssign n) (hTv : ρT v = some true) (hFv : ρF v = some false)
      (hT : paSub (eraseVar ρT v) ρ) (hF : paSub (eraseVar ρF v) ρ)
      (hdT : DerivableW cnf W ρT) (hdF : DerivableW cnf W ρF) : DerivableW cnf W ρ

/-- Shift literal/clause indices inside a `DAGResStep` by offset `off`. -/
private def shiftStep {n : Nat} (off : Nat) : DAGResStep n → DAGResStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken (idx + off) c
  | .resolve v iL iR c => .resolve v (iL + off) (iR + off) c

/-- Shifting a `DAGResStep` preserves its derived clause. -/
@[simp] private theorem shiftStep_clause {n : Nat} (off : Nat) (s : DAGResStep n) :
    (shiftStep off s).clause = s.clause := by
  cases s <;> rfl

/-- Shifting a valid `DAGResStep` sequence by `prefix.length` preserves validity over `prefix ++ prev`. -/
private theorem dagStepsValid_shiftStep {n : Nat} {cnf : CNF n}
    (pref : List (Clause n)) :
    ∀ (prev : List (Clause n)) (ss : List (DAGResStep n)),
      dagStepsValid cnf prev ss = true →
      dagStepsValid cnf (pref ++ prev) (ss.map (shiftStep pref.length)) = true := by
  intro prev ss
  induction ss generalizing prev with
  | nil => intro _; rfl
  | cons s ss ih =>
      intro hv
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, shiftStep_clause, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c => exact hv.1
        | weaken idx c =>
            dsimp only [shiftStep, DAGResStep.isValid] at hv ⊢
            let pp := pref ++ prev
            have hget : pp[idx + pref.length]? = prev[idx]? := by
              dsimp only [pp]
              rw [Nat.add_comm idx pref.length]
              exact (List.getElem?_append_right (Nat.le_add_right _ _)).trans (by simp)
            dsimp only [pp] at hget
            rw [hget]
            exact hv.1
        | resolve v iL iR c =>
            dsimp only [shiftStep, DAGResStep.isValid] at hv ⊢
            let pp := pref ++ prev
            have hL : pp[iL + pref.length]? = prev[iL]? := by
              dsimp only [pp]
              rw [Nat.add_comm iL pref.length]
              exact (List.getElem?_append_right (Nat.le_add_right _ _)).trans (by simp)
            have hR : pp[iR + pref.length]? = prev[iR]? := by
              dsimp only [pp]
              rw [Nat.add_comm iR pref.length]
              exact (List.getElem?_append_right (Nat.le_add_right _ _)).trans (by simp)
            dsimp only [pp] at hL hR
            rw [hL, hR]
            exact hv.1
      · have hih := ih (prev ++ [s.clause]) hv.2
        simpa only [List.append_assoc] using hih

/-- Concatenating two valid step sequences (shifting the second by `s₁.length`) preserves validity. -/
private theorem dagStepsValid_append_shift {n : Nat} {cnf : CNF n}
    {prev : List (Clause n)} {s₁ s₂ : List (DAGResStep n)}
    (h1 : dagStepsValid cnf prev s₁ = true)
    (h2 : dagStepsValid cnf [] s₂ = true) :
    dagStepsValid cnf prev (s₁ ++ s₂.map (shiftStep (prev ++ s₁.map DAGResStep.clause).length)) = true := by
  have helper : ∀ (p : List (Clause n)) (a b : List (DAGResStep n)),
      dagStepsValid cnf p a = true →
      dagStepsValid cnf (p ++ a.map DAGResStep.clause) b = true →
      dagStepsValid cnf p (a ++ b) = true := by
    intro p a
    induction a generalizing p with
    | nil => intro b _ hb; simpa using hb
    | cons x xs ih =>
        intro b hax hb
        simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hax ⊢
        refine ⟨hax.1, ih (p ++ [x.clause]) b hax.2 ?_⟩
        simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using hb
  apply helper prev s₁ _ h1
  have hsh := dagStepsValid_shiftStep (prev ++ s₁.map DAGResStep.clause) [] s₂ h2
  simpa only [List.append_nil, List.length_append, List.length_map] using hsh

/-- Width of a shifted step list equals the original width. -/
private theorem dagStepsWidth_map_shift {n : Nat} (off : Nat) (ss : List (DAGResStep n)) :
    dagStepsWidth (ss.map (shiftStep off)) = dagStepsWidth ss := by
  suffices h : ∀ (xs : List (DAGResStep n)) (init : Nat),
      (xs.map (shiftStep off)).foldl (fun m s => max m (clauseWidth s.clause)) init =
      xs.foldl (fun m s => max m (clauseWidth s.clause)) init from
    h ss 0
  intro xs
  induction xs with
  | nil => intro init; rfl
  | cons x xs ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, shiftStep_clause]
      exact ih _

/-- Any clause `c` falsified by `ρ` has `clauseWidth c ≤ paCard ρ`. -/
private theorem clauseWidth_le_paCard_of_paFalsifies {n : Nat} {ρ : PartialAssign n} {c : Clause n}
    (hf : paFalsifies ρ c) : clauseWidth c ≤ paCard ρ := by
  rw [← clauseWidth_clauseOfPartial ρ]
  apply clauseWidth_subset_le
  intro l hl
  exact (mem_clauseOfPartial_iff ρ l).mpr (hf l hl)

/-- Construct a `DAGResStep` derivation of `clauseOfPartial ρ` of width `≤ W` from `DerivableW cnf W ρ`. -/
private theorem derivableW_to_dagSteps {n : Nat} {cnf : CNF n} {W : Nat} {ρ : PartialAssign n}
    (hd : DerivableW cnf W ρ) :
    ∃ (steps : List (DAGResStep n)) (ne : steps ≠ []),
      dagStepsValid cnf [] steps = true ∧
      dagStepsWidth steps ≤ W ∧
      (steps.getLast ne).clause = clauseOfPartial ρ := by
  induction hd with
  | ax ρ hcard c hc hfals =>
      let steps : List (DAGResStep n) := [DAGResStep.axiomClause c, DAGResStep.weaken 0 (clauseOfPartial ρ)]
      have hne : steps ≠ [] := by simp [steps]
      refine ⟨steps, hne, ?_, ?_, rfl⟩
      · simp only [steps, dagStepsValid, DAGResStep.isValid, decide_eq_true_eq, List.getElem?_cons_zero,
          List.nil_append, DAGResStep.clause, Bool.and_true, Bool.and_eq_true, List.all_eq_true]
        exact ⟨hc, fun l hl => (mem_clauseOfPartial_iff ρ l).mpr (hfals l hl)⟩
      · apply dagStepsWidth_le_of_all
        intro s hs
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · dsimp only [DAGResStep.clause]
          exact le_trans (clauseWidth_le_paCard_of_paFalsifies hfals) hcard
        · dsimp only [DAGResStep.clause]
          rw [clauseWidth_clauseOfPartial]
          exact hcard
  | weak ρ hcard ρ' hsub _ ih =>
      obtain ⟨s₁, hne1, hv1, hw1, hlast1⟩ := ih
      have hpos : 0 < s₁.length := List.length_pos_of_ne_nil hne1
      let idx := s₁.length - 1
      let s₂ := s₁ ++ [DAGResStep.weaken idx (clauseOfPartial ρ)]
      have hne2 : s₂ ≠ [] := by simp [s₂]
      refine ⟨s₂, hne2, ?_, ?_, ?_⟩
      · have hv_step : dagStepsValid cnf (s₁.map DAGResStep.clause)
            [DAGResStep.weaken idx (clauseOfPartial ρ)] = true := by
          simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
          let cs₁ := s₁.map DAGResStep.clause
          have hget : cs₁[idx]? = some (clauseOfPartial ρ') := by
            dsimp only [cs₁]
            rw [List.getElem?_eq_getElem (by simp [idx]; exact hpos)]
            congr 1
            simp only [List.getElem_map, idx]
            rw [← hlast1, List.getLast_eq_getElem]
          dsimp only [cs₁] at hget
          rw [hget, List.all_eq_true]
          intro l hl
          rw [decide_eq_true_eq, mem_clauseOfPartial_iff]
          rw [mem_clauseOfPartial_iff] at hl
          exact hsub l.var (!l.sign) hl
        have helper : ∀ (p : List (Clause n)) (a b : List (DAGResStep n)),
            dagStepsValid cnf p a = true →
            dagStepsValid cnf (p ++ a.map DAGResStep.clause) b = true →
            dagStepsValid cnf p (a ++ b) = true := by
          intro p a
          induction a generalizing p with
          | nil => intro b _ hb; simpa using hb
          | cons x xs ihx =>
              intro b hax hb
              simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hax ⊢
              refine ⟨hax.1, ihx (p ++ [x.clause]) b hax.2 ?_⟩
              simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using hb
        exact helper [] s₁ _ hv1 (by simpa using hv_step)
      · apply dagStepsWidth_le_of_all
        intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact le_trans (clauseWidth_le_dagStepsWidth hs1) hw1
        · obtain rfl := List.mem_singleton.mp hs2
          dsimp only [DAGResStep.clause]
          rw [clauseWidth_clauseOfPartial]
          exact hcard
      · dsimp only [s₂]; rw [List.getLast_append_singleton]; rfl
  | res ρ hcard v ρT ρF hTv hFv hT hF _ _ ihT ihF =>
      obtain ⟨sT, hneT, hvT, hwT, hlastT⟩ := ihT
      obtain ⟨sF, hneF, hvF, hwF, hlastF⟩ := ihF
      have hposT : 0 < sT.length := List.length_pos_of_ne_nil hneT
      have hposF : 0 < sF.length := List.length_pos_of_ne_nil hneF
      let off := sT.length
      let sF' := sF.map (shiftStep off)
      let iL := off + (sF.length - 1)
      let iR := sT.length - 1
      let step := DAGResStep.resolve v iL iR (clauseOfPartial ρ)
      let steps := sT ++ sF' ++ [step]
      have hne : steps ≠ [] := by simp [steps]
      refine ⟨steps, hne, ?_, ?_, ?_⟩
      · have hv12 : dagStepsValid cnf [] (sT ++ sF') = true := by
          have h := dagStepsValid_append_shift (prev := []) hvT hvF
          simpa [off, sF'] using h
        have hv_step : dagStepsValid cnf ((sT ++ sF').map DAGResStep.clause) [step] = true := by
          simp only [dagStepsValid, Bool.and_true, step, DAGResStep.isValid]
          let csBoth := (sT ++ sF').map DAGResStep.clause
          have hL : csBoth[iL]? = some (clauseOfPartial ρF) := by
            dsimp only [csBoth]
            rw [List.map_append, List.getElem?_append_right (by simp [iL, off])]
            have hidx : iL - (sT.map DAGResStep.clause).length = sF.length - 1 := by
              simp [iL, off]
            rw [hidx, List.getElem?_eq_getElem (by simp [sF']; omega)]
            congr 1
            simp only [sF', List.getElem_map, shiftStep_clause]
            rw [← hlastF, List.getLast_eq_getElem]
          have hR : csBoth[iR]? = some (clauseOfPartial ρT) := by
            dsimp only [csBoth]
            rw [List.map_append, List.getElem?_append_left (by simp [iR]; omega)]
            rw [List.getElem?_eq_getElem (by simp [iR]; omega)]
            congr 1
            simp only [List.getElem_map, iR]
            rw [← hlastT, List.getLast_eq_getElem]
          dsimp only [csBoth] at hL hR
          rw [hL, hR]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [mem_clauseOfPartial_iff]; simpa using hFv
          · rw [mem_clauseOfPartial_iff]; simpa using hTv
          · intro lt hlt
            rw [mem_clauseOfPartial_iff] at hlt
            by_cases hvar : lt.var = v
            · left
              have hsgn : lt.sign = true := by
                rw [hvar, hFv] at hlt
                have hopt := Option.some.inj hlt
                cases hls : lt.sign with
                | true => rfl
                | false => rw [hls] at hopt; simp at hopt
              cases lt; simp only [Lit.mk.injEq] at hvar ⊢; exact ⟨hvar, hsgn⟩
            · right
              rw [mem_clauseOfPartial_iff]
              apply hF lt.var (!lt.sign)
              dsimp only [eraseVar]
              simp only [hvar, ↓reduceIte]
              exact hlt
          · intro lt hlt
            rw [mem_clauseOfPartial_iff] at hlt
            by_cases hvar : lt.var = v
            · left
              have hsgn : lt.sign = false := by
                rw [hvar, hTv] at hlt
                have hopt := Option.some.inj hlt
                cases hls : lt.sign with
                | true => rw [hls] at hopt; simp at hopt
                | false => rfl
              cases lt; simp only [Lit.mk.injEq] at hvar ⊢; exact ⟨hvar, hsgn⟩
            · right
              rw [mem_clauseOfPartial_iff]
              apply hT lt.var (!lt.sign)
              dsimp only [eraseVar]
              simp only [hvar, ↓reduceIte]
              exact hlt
        have helper : ∀ (p : List (Clause n)) (a b : List (DAGResStep n)),
            dagStepsValid cnf p a = true →
            dagStepsValid cnf (p ++ a.map DAGResStep.clause) b = true →
            dagStepsValid cnf p (a ++ b) = true := by
          intro p a
          induction a generalizing p with
          | nil => intro b _ hb; simpa using hb
          | cons x xs ihx =>
              intro b hax hb
              simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hax ⊢
              refine ⟨hax.1, ihx (p ++ [x.clause]) b hax.2 ?_⟩
              simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using hb
        simpa [steps, List.append_assoc] using helper [] (sT ++ sF') [step] hv12 (by simpa using hv_step)
      · apply dagStepsWidth_le_of_all
        intro s hs
        simp only [steps, List.mem_append, List.mem_singleton] at hs
        rcases hs with (hsT | hsF) | rfl
        · exact le_trans (clauseWidth_le_dagStepsWidth hsT) hwT
        · have hle := clauseWidth_le_dagStepsWidth hsF
          rw [dagStepsWidth_map_shift] at hle
          exact le_trans hle hwF
        · dsimp only [step, DAGResStep.clause]
          rw [clauseWidth_clauseOfPartial]
          exact hcard
      · dsimp only [steps]; rw [List.getLast_append_singleton]; rfl

/-- Any `DerivableW cnf W (emptyAssign n)` yields a `DAGResProof cnf` of width `≤ W`. -/
theorem derivableW_empty_to_dagRes {n : Nat} {cnf : CNF n} {W : Nat}
    (hd : DerivableW cnf W (emptyAssign n)) :
    ∃ π : DAGResProof cnf, π.width ≤ W := by
  obtain ⟨steps, hne, hv, hw, hlast⟩ := derivableW_to_dagSteps hd
  refine ⟨⟨steps, hv, hne, ?_⟩, hw⟩
  rw [hlast, clauseOfPartial_emptyAssign]

/-- **GKT25 Lemma 3.2 (Atserias–Dalmau Completeness Dichotomy):**
For any `cnf : CNF n` with `cnfWidth cnf ≤ W`, either `cnf` admits a `DAGResProof` of width `≤ W`,
or `cnf` admits a width-`(W + 1)` Atserias–Dalmau Duplicator family. -/
theorem ad_or_dagRes_of_cnfWidth_le {n : Nat} {cnf : CNF n} {W : Nat}
    (hk : cnfWidth cnf ≤ W) :
    (∃ π : DAGResProof cnf, π.width ≤ W) ∨ Nonempty (ADFamily n (W + 1) cnf) := by
  by_cases hder : DerivableW cnf W (emptyAssign n)
  · exact Or.inl (derivableW_empty_to_dagRes hder)
  · right
    refine ⟨{
      mem := fun ρ => paCard ρ ≤ W + 1 ∧ ∀ ρ', paSub ρ' ρ → paCard ρ' ≤ W → ¬ DerivableW cnf W ρ'
      empty_mem := by
        refine ⟨by rw [paCard_emptyAssign]; exact Nat.zero_le _, fun ρ' hsub _ hd => ?_⟩
        have heq : ρ' = emptyAssign n := by
          funext v
          cases hrv : ρ' v with
          | none => rfl
          | some b => exact False.elim (by cases (hsub v b hrv))
        rw [heq] at hd
        exact hder hd
      card_le := fun h => h.1
      sub_closed := fun h hsub =>
        ⟨le_trans (paCard_le_of_paSub hsub) h.1, fun ρ'' hsub' => h.2 ρ'' (paSub_trans hsub' hsub)⟩
      extend_var := by
        intro ρ ⟨hcard, hnd⟩ hlt v
        by_cases hset : (ρ v).isSome
        · exact ⟨ρ, ⟨hcard, hnd⟩, paSub_refl ρ, hset⟩
        · have hnone : ρ v = none := by
            cases hrv : ρ v with
            | none => rfl
            | some b => simp [hrv] at hset
          have hcard_le_W : paCard ρ ≤ W := by omega
          let ρT := assignSet ρ v true
          let ρF := assignSet ρ v false
          have hcardT : paCard ρT ≤ W + 1 := le_trans (paCard_assignSet_le ρ v true) (by omega)
          have hcardF : paCard ρF ≤ W + 1 := le_trans (paCard_assignSet_le ρ v false) (by omega)
          by_cases hbadT : ∃ ρ', paSub ρ' ρT ∧ paCard ρ' ≤ W ∧ DerivableW cnf W ρ'
          · by_cases hbadF : ∃ ρ', paSub ρ' ρF ∧ paCard ρ' ≤ W ∧ DerivableW cnf W ρ'
            · exfalso
              obtain ⟨ρ'₁, hsub1, hc1, hd1⟩ := hbadT
              obtain ⟨ρ'₂, hsub2, hc2, hd2⟩ := hbadF
              have hv1 : ρ'₁ v = some true := by
                cases hrv1 : ρ'₁ v with
                | some b =>
                    have h := hsub1 v b hrv1
                    dsimp only [ρT, assignSet] at h
                    simp at h
                    rw [← h]
                | none =>
                    exfalso
                    apply hnd ρ'₁ (fun u b hu => ?_) hc1 hd1
                    have hu_ne : u ≠ v := fun huv => by subst huv; rw [hrv1] at hu; cases hu
                    have h := hsub1 u b hu
                    dsimp only [ρT, assignSet] at h
                    simp [hu_ne] at h
                    exact h
              have hv2 : ρ'₂ v = some false := by
                cases hrv2 : ρ'₂ v with
                | some b =>
                    have h := hsub2 v b hrv2
                    dsimp only [ρF, assignSet] at h
                    simp at h
                    rw [← h]
                | none =>
                    exfalso
                    apply hnd ρ'₂ (fun u b hu => ?_) hc2 hd2
                    have hu_ne : u ≠ v := fun huv => by subst huv; rw [hrv2] at hu; cases hu
                    have h := hsub2 u b hu
                    dsimp only [ρF, assignSet] at h
                    simp [hu_ne] at h
                    exact h
              have he1 : paSub (eraseVar ρ'₁ v) ρ := by
                intro u b hu
                dsimp only [eraseVar] at hu
                by_cases huv : u = v
                · simp [huv] at hu
                · simp [huv] at hu
                  have h := hsub1 u b hu
                  dsimp only [ρT, assignSet] at h
                  simp [huv] at h
                  exact h
              have he2 : paSub (eraseVar ρ'₂ v) ρ := by
                intro u b hu
                dsimp only [eraseVar] at hu
                by_cases huv : u = v
                · simp [huv] at hu
                · simp [huv] at hu
                  have h := hsub2 u b hu
                  dsimp only [ρF, assignSet] at h
                  simp [huv] at h
                  exact h
              exact hnd ρ (paSub_refl ρ) hcard_le_W
                (DerivableW.res ρ hcard_le_W v ρ'₁ ρ'₂ hv1 hv2 he1 he2 hd1 hd2)
            · refine ⟨ρF, ⟨hcardF, fun ρ' h1 h2 hd' => hbadF ⟨ρ', h1, h2, hd'⟩⟩,
                paSub_assignSet_of_none false hnone, ?_⟩
              simp [ρF, assignSet]
          · refine ⟨ρT, ⟨hcardT, fun ρ' h1 h2 hd' => hbadT ⟨ρ', h1, h2, hd'⟩⟩,
              paSub_assignSet_of_none true hnone, ?_⟩
            simp [ρT, assignSet]
      no_falsified_clause := by
        intro ρ ⟨_, hnd⟩ c hc hfals
        let vs := (dedupLits c).map Lit.var
        let ρ' := restrictToVars ρ vs
        have hcard' : paCard ρ' ≤ W := by
          have h1 : paCard ρ' ≤ vs.length := paCard_restrictToVars_le ρ vs
          have h2 : vs.length ≤ cnfWidth cnf := by
            dsimp only [vs]
            rw [List.length_map]
            exact clauseWidth_le_cnfWidth hc
          exact le_trans h1 (le_trans h2 hk)
        have hfals' : paFalsifies ρ' c := by
          intro l hl
          dsimp only [ρ', restrictToVars]
          have hmem_v : l.var ∈ vs := List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
          simp only [hmem_v, ↓reduceIte]
          exact hfals l hl
        exact hnd ρ' (restrictToVars_paSub ρ vs) hcard'
          (DerivableW.ax ρ' hcard' c hc hfals')
    }⟩

/-- Every unsatisfiable CNF of width `≤ 1` admits a `DAGResProof` of width `≤ cnfWidth cnf`. -/
theorem dagRes_of_cnfWidth_le_one {n : Nat} {cnf : CNF n}
    (hunsat : CNF.Unsatisfiable cnf) (hk : cnfWidth cnf ≤ 1) :
    ∃ π : DAGResProof cnf, π.width ≤ cnfWidth cnf := by
  by_cases hnil : [] ∈ cnf
  · let π : DAGResProof cnf := {
      steps := [DAGResStep.axiomClause []]
      valid := by simp [dagStepsValid, DAGResStep.isValid, hnil]
      nonempty := by simp
      last_nil := rfl
    }
    exact ⟨π, by
      have : π.width ≤ 0 := dagStepsWidth_le_of_all fun s hs => by
        obtain rfl := List.mem_singleton.mp hs; rfl
      omega⟩
  · have hpos : ∀ c ∈ cnf, c ≠ [] := fun c hc heq => hnil (heq ▸ hc)
    have hunit : ∀ c ∈ cnf, ∃ l : Lit n, l ∈ c ∧ ∀ lt ∈ c, lt = l := by
      intro c hc
      have hwc : clauseWidth c ≤ 1 := le_trans (clauseWidth_le_cnfWidth hc) hk
      cases hcl : c with
      | nil => exact False.elim (hpos c hc hcl)
      | cons l ls =>
          refine ⟨l, List.mem_cons_self, fun lt hlt => ?_⟩
          by_contra hne
          have hsub : clauseWidth [l, lt] ≤ clauseWidth (l :: ls) := by
            apply clauseWidth_subset_le
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_cons_self
            · exact hlt
          have h2 : clauseWidth [l, lt] = 2 := by
            dsimp only [clauseWidth, dedupLits, memBool, List.any_cons, List.any_nil]
            have hfl : decide (l = lt) = false := decide_eq_false (Ne.symm hne)
            simp [hfl]
          rw [hcl] at hwc
          omega
    have hex_pair : ∃ (v : Fin n) (cL cR : Clause n),
        cL ∈ cnf ∧ cR ∈ cnf ∧
        (∀ lt ∈ cL, lt = ⟨v, true⟩) ∧ (∀ lt ∈ cR, lt = ⟨v, false⟩) ∧
        ⟨v, true⟩ ∈ cL ∧ ⟨v, false⟩ ∈ cR := by
      by_contra hno
      let a : Assignment n := fun v =>
        if ∃ c ∈ cnf, ⟨v, true⟩ ∈ c then true else false
      have hsat : CNF.eval cnf a = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        obtain ⟨l, hl_mem, hl_all⟩ := hunit c hc
        rw [Clause.eval_eq_true_iff]
        refine ⟨l, hl_mem, ?_⟩
        dsimp only [Lit.eval]
        cases hsgn : l.sign with
        | true =>
            have hex : ∃ c ∈ cnf, ⟨l.var, true⟩ ∈ c := ⟨c, hc, hsgn ▸ hl_mem⟩
            simp [a, hex]
        | false =>
            have hno_pos : ¬ ∃ c' ∈ cnf, ⟨l.var, true⟩ ∈ c' := by
              rintro ⟨c', hc', hl'⟩
              obtain ⟨l', hl'_mem, hl'_all⟩ := hunit c' hc'
              have heq_l' : l' = ⟨l.var, true⟩ := (hl'_all ⟨l.var, true⟩ hl').symm
              have hL_all : ∀ lt ∈ c', lt = ⟨l.var, true⟩ := fun lt hlt => heq_l' ▸ hl'_all lt hlt
              have heq_l : l = ⟨l.var, false⟩ := by cases l; cases hsgn; rfl
              have hR_all : ∀ lt ∈ c, lt = ⟨l.var, false⟩ := fun lt hlt => heq_l ▸ hl_all lt hlt
              exact hno ⟨l.var, c', c, hc', hc, hL_all, hR_all, hl', hsgn ▸ hl_mem⟩
            simp [a, hno_pos]
      have hfalse := hunsat a
      rw [hsat] at hfalse
      cases hfalse
    obtain ⟨v, cL, cR, hcL, hcR, hL_all, hR_all, hL_mem, hR_mem⟩ := hex_pair
    let steps : List (DAGResStep n) :=
      [DAGResStep.axiomClause cL, DAGResStep.axiomClause cR, DAGResStep.resolve v 0 1 []]
    let π : DAGResProof cnf := {
      steps := steps
      valid := by
        simp only [steps, dagStepsValid, DAGResStep.isValid, List.nil_append, DAGResStep.clause,
          List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          Bool.and_true]
        refine ⟨hcL, hcR, ⟨⟨⟨hL_mem, hR_mem⟩, fun lt hlt => Or.inl (hL_all lt hlt)⟩,
          fun lt hlt => Or.inl (hR_all lt hlt)⟩⟩
      nonempty := by simp [steps]
      last_nil := rfl
    }
    have hc1 : 1 ≤ cnfWidth cnf := by
      have h1 : 1 ≤ clauseWidth cL := by
        have hsub : clauseWidth [⟨v, true⟩] ≤ clauseWidth cL :=
          clauseWidth_subset_le fun x hx => (List.mem_singleton.mp hx) ▸ hL_mem
        exact hsub
      exact le_trans h1 (clauseWidth_le_cnfWidth hcL)
    refine ⟨π, dagStepsWidth_le_of_all fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hs
    · exact clauseWidth_le_cnfWidth hcL
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact clauseWidth_le_cnfWidth hcR
      · obtain rfl := List.mem_singleton.mp hs; exact Nat.zero_le _

/-! ## Section 2: `AD` Forcing for `PCR` Terms, Polynomials, & Configurations (`GKT25 §4`) -/

/-- Whether partial assignment `α` sets twin variable `u : Fin (2 * n)` (`X_v` or `X̄_v`) to `0`
under the `PCR` falsity encoding (`pcrBoolAssign`). -/
def twinVarFalsified {n : Nat} (α : PartialAssign n) (u : Fin (2 * n)) : Prop :=
  if h : u.val < n then α ⟨u.val, h⟩ = some false
  else α ⟨u.val - n, by have := u.isLt; omega⟩ = some true

/-- `twinVarFalsified` is monotone under partial-assignment extension `paSub α β`. -/
theorem twinVarFalsified_mono {n : Nat} {α β : PartialAssign n} (hsub : paSub α β)
    {u : Fin (2 * n)} (h : twinVarFalsified α u) : twinVarFalsified β u := by
  dsimp only [twinVarFalsified] at h ⊢
  by_cases hlt : u.val < n
  · simp only [hlt, ↓reduceDIte] at h ⊢; exact hsub _ false h
  · simp only [hlt, ↓reduceDIte] at h ⊢; exact hsub _ true h

/-- Extending a partial assignment `α` by a single variable to falsify `u` whenever possible. -/
theorem exists_extend_falsify_twinVar {n : Nat} (α β : PartialAssign n) (hsub : paSub α β)
    {u : Fin (2 * n)} (hf : twinVarFalsified β u) :
    ∃ γ : PartialAssign n, paSub α γ ∧ paSub γ β ∧ paCard γ ≤ paCard α + 1 ∧
      twinVarFalsified γ u := by
  by_cases hu : u.val < n
  · let v : Fin n := ⟨u.val, hu⟩
    let γ := extendRestrictToVars α β [v]
    refine ⟨γ, paSub_extendRestrictToVars [v] hsub, extendRestrictToVars_paSub α β [v],
      paCard_extendRestrictToVars_le α β [v], ?_⟩
    dsimp only [twinVarFalsified] at hf ⊢
    simp only [hu, ↓reduceDIte] at hf ⊢
    change extendRestrictToVars α β [v] v = some false
    dsimp only [extendRestrictToVars]
    split_ifs with hcond
    · exact hf
    · exfalso; exact hcond (Or.inr List.mem_cons_self)
  · let v : Fin n := ⟨u.val - n, by have := u.isLt; omega⟩
    let γ := extendRestrictToVars α β [v]
    refine ⟨γ, paSub_extendRestrictToVars [v] hsub, extendRestrictToVars_paSub α β [v],
      paCard_extendRestrictToVars_le α β [v], ?_⟩
    dsimp only [twinVarFalsified] at hf ⊢
    simp only [hu, ↓reduceDIte] at hf ⊢
    change extendRestrictToVars α β [v] v = some true
    dsimp only [extendRestrictToVars]
    split_ifs with hcond
    · exact hf
    · exfalso; exact hcond (Or.inr List.mem_cons_self)

/-- Under any total extension `a` of `α`, `twinVarFalsified α u` implies `pcrBoolAssign F a u = 0`. -/
theorem pcrBoolAssign_eq_zero_of_twinVarFalsified {F : Type} [CommRing F] {n : Nat}
    {α : PartialAssign n} {a : Assignment n} (ha : ∀ v b, α v = some b → a v = b)
    {u : Fin (2 * n)} (hf : twinVarFalsified α u) :
    pcrBoolAssign F a u = 0 := by
  dsimp only [twinVarFalsified] at hf
  dsimp only [pcrBoolAssign]
  by_cases hu : u.val < n
  · simp only [hu, ↓reduceDIte] at hf ⊢
    rw [ha _ false hf]; simp
  · simp only [hu, ↓reduceDIte] at hf ⊢
    rw [ha _ true hf]; simp

/-- `α` forces term `t : Finset (Fin (2 * n))` to `0` iff `α` falsifies some twin variable in `t`. -/
def forcesZero {n : Nat} (α : PartialAssign n) (t : Finset (Fin (2 * n))) : Prop :=
  ∃ u ∈ t, twinVarFalsified α u

/-- `α` forces term `t` to `1` over `ℋ` iff no `β ∈ ℋ` extending `α` forces `t` to `0`. -/
def forcesOne {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    (α : PartialAssign n) (t : Finset (Fin (2 * n))) : Prop :=
  ∀ β, ℋ.mem β → paSub α β → ¬ forcesZero β t

/-- `α` decides term `t` over `ℋ` (`GKT25 Definition 4.1`). -/
def decidesTerm {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    (α : PartialAssign n) (t : Finset (Fin (2 * n))) : Prop :=
  forcesZero α t ∨ forcesOne ℋ α t

/-- `forcesZero` is preserved under extensions `paSub α β`. -/
theorem forcesZero_mono {n : Nat} {α β : PartialAssign n} (h : paSub α β)
    {t : Finset (Fin (2 * n))} (hz : forcesZero α t) : forcesZero β t := by
  obtain ⟨u, hu, hf⟩ := hz
  exact ⟨u, hu, twinVarFalsified_mono h hf⟩

/-- `forcesOne` is preserved under extensions `paSub α β`. -/
theorem forcesOne_mono {n W : Nat} {cnf : CNF n} {ℋ : ADFamily n W cnf}
    {α β : PartialAssign n} (h : paSub α β) {t : Finset (Fin (2 * n))}
    (ho : forcesOne ℋ α t) : forcesOne ℋ β t :=
  fun γ hγ hβγ => ho γ hγ (paSub_trans h hβγ)

/-- `decidesTerm` is preserved under extensions `paSub α β`. -/
theorem decidesTerm_mono {n W : Nat} {cnf : CNF n} {ℋ : ADFamily n W cnf}
    {α β : PartialAssign n} (h : paSub α β) {t : Finset (Fin (2 * n))}
    (hd : decidesTerm ℋ α t) : decidesTerm ℋ β t :=
  hd.elim (fun hz => Or.inl (forcesZero_mono h hz)) (fun ho => Or.inr (forcesOne_mono h ho))

/-- When `ℋ.mem α`, `forcesZero α t` and `forcesOne ℋ α t` are mutually exclusive. -/
theorem forcesZero_not_forcesOne {n W : Nat} {cnf : CNF n} {ℋ : ADFamily n W cnf}
    {α : PartialAssign n} (hα : ℋ.mem α) {t : Finset (Fin (2 * n))}
    (hz : forcesZero α t) (ho : forcesOne ℋ α t) : False :=
  ho α hα (paSub_refl α) hz

/-- Forcing-induced evaluation of a sparse polynomial `p` under `α` (`t ↦ 0` if `forcesZero α t` else `1`). -/
noncomputable def evalForced {F : Type} [CommRing F] {n : Nat} (α : PartialAssign n)
    (p : SparsePoly F (2 * n)) : F := by
  classical
  exact ∑ m ∈ (sparsePolyToMvPoly p).support,
    (sparsePolyToMvPoly p).coeff m * (if forcesZero α m.support then 0 else 1)

/-- `α` decides polynomial `p` over `ℋ` iff it decides every term support in `pcrPolyTerms p`. -/
def decidesPoly {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    (α : PartialAssign n) (p : SparsePoly F (2 * n)) : Prop :=
  ∀ t ∈ pcrPolyTerms p, decidesTerm ℋ α t

/-- Distinct term supports occurring across all polynomials in configuration `cfg`. -/
noncomputable def cfgTerms {F : Type} [CommRing F] {m : Nat} (cfg : List (SparsePoly F m)) :
    Finset (Finset (Fin m)) := by
  classical
  exact cfg.foldr (fun p acc => pcrPolyTerms p ∪ acc) ∅

/-- `cfgPCRTermSpace cfg = (cfgTerms cfg).card`. -/
theorem cfgPCRTermSpace_eq_card_cfgTerms {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) :
    cfgPCRTermSpace cfg = (cfgTerms cfg).card := rfl

/-- Every term of any `p ∈ cfg` belongs to `cfgTerms cfg`. -/
theorem pcrPolyTerms_subset_cfgTerms {F : Type} [CommRing F] {m : Nat}
    {cfg : List (SparsePoly F m)} {p : SparsePoly F m} (hp : p ∈ cfg) :
    pcrPolyTerms p ⊆ cfgTerms cfg := by
  induction cfg with
  | nil => cases hp
  | cons q qs ih =>
      rcases List.mem_cons.mp hp with rfl | hmem
      · intro t ht; exact Finset.mem_union_left _ ht
      · intro t ht; exact Finset.mem_union_right _ (ih hmem ht)

/-- `α` decides configuration `cfg` iff `α` decides every term in `cfgTerms cfg` (`GKT25 Definition 4.2`). -/
def decidesCfg {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    (α : PartialAssign n) (cfg : List (SparsePoly F (2 * n))) : Prop :=
  ∀ t ∈ cfgTerms cfg, decidesTerm ℋ α t

/-- `α` forces `cfg = 0` iff `α` decides `cfg` and evaluates every `p ∈ cfg` to `0` (`evalForced α p = 0`). -/
def forcesCfg {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    (α : PartialAssign n) (cfg : List (SparsePoly F (2 * n))) : Prop :=
  decidesCfg ℋ α cfg ∧ ∀ p ∈ cfg, evalForced α p = 0

/-- `α` forces `¬ cfg` iff `α` decides `cfg` and evaluates some `p ∈ cfg` to `≠ 0`. -/
def forcesNotCfg {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    (α : PartialAssign n) (cfg : List (SparsePoly F (2 * n))) : Prop :=
  decidesCfg ℋ α cfg ∧ ∃ p ∈ cfg, evalForced α p ≠ 0

/-- `evalForced α p` agrees with `evalForced β p` whenever `ℋ.mem β`, `paSub α β`, and `decidesPoly ℋ α p`. -/
theorem evalForced_eq_of_decides {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    {ℋ : ADFamily n W cnf} {α β : PartialAssign n} (hβ : ℋ.mem β) (hsub : paSub α β)
    {p : SparsePoly F (2 * n)} (hdec : decidesPoly ℋ α p) :
    evalForced β p = evalForced α p := by
  classical
  dsimp only [evalForced]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_term : m.support ∈ pcrPolyTerms p := Finset.mem_image_of_mem Finsupp.support hm
  rcases hdec m.support hm_term with hz | ho
  · have hz' := forcesZero_mono hsub hz
    simp [hz, hz']
  · have hnz1 : ¬ forcesZero α m.support := fun hz =>
      ho α (ℋ.sub_closed hβ hsub) (paSub_refl α) hz
    have hnz2 : ¬ forcesZero β m.support := ho β hβ hsub
    simp [hnz1, hnz2]

/-- `decidesCfg`, `forcesCfg`, and `forcesNotCfg` are preserved under `ℋ`-extensions (`GKT25 §4`). -/
theorem decidesCfg_mono {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    {ℋ : ADFamily n W cnf} {α β : PartialAssign n} (hsub : paSub α β)
    {cfg : List (SparsePoly F (2 * n))} (hd : decidesCfg ℋ α cfg) : decidesCfg ℋ β cfg :=
  fun t ht => decidesTerm_mono hsub (hd t ht)

/-- `forcesCfg` is preserved under extensions `β ∈ ℋ` of `α`. -/
theorem forcesCfg_mono {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    {ℋ : ADFamily n W cnf} {α β : PartialAssign n} (hβ : ℋ.mem β) (hsub : paSub α β)
    {cfg : List (SparsePoly F (2 * n))} (hf : forcesCfg ℋ α cfg) : forcesCfg ℋ β cfg := by
  refine ⟨decidesCfg_mono hsub hf.1, fun p hp => ?_⟩
  rw [evalForced_eq_of_decides hβ hsub (fun t ht => hf.1 t (pcrPolyTerms_subset_cfgTerms hp ht))]
  exact hf.2 p hp

/-- `forcesNotCfg` is preserved under extensions `β ∈ ℋ` of `α`. -/
theorem forcesNotCfg_mono {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    {ℋ : ADFamily n W cnf} {α β : PartialAssign n} (hβ : ℋ.mem β) (hsub : paSub α β)
    {cfg : List (SparsePoly F (2 * n))} (hf : forcesNotCfg ℋ α cfg) : forcesNotCfg ℋ β cfg := by
  refine ⟨decidesCfg_mono hsub hf.1, ?_⟩
  obtain ⟨p, hp, hne⟩ := hf.2
  refine ⟨p, hp, ?_⟩
  rw [evalForced_eq_of_decides hβ hsub (fun t ht => hf.1 t (pcrPolyTerms_subset_cfgTerms hp ht))]
  exact hne

/-- `GKT25 Lemma 4.4`: an assignment cannot force both `cfg` and `¬ cfg`. -/
theorem forcesCfg_not_forcesNotCfg {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) (α : PartialAssign n) (cfg : List (SparsePoly F (2 * n)))
    (h1 : forcesCfg ℋ α cfg) (h2 : forcesNotCfg ℋ α cfg) : False := by
  obtain ⟨p, hp, hne⟩ := h2.2
  exact hne (h1.2 p hp)

/-- Any `α ∈ ℋ` deciding `cfg` forces either `cfg` or `¬ cfg`. -/
theorem decidesCfg_forces_or_forcesNot {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) (α : PartialAssign n) (cfg : List (SparsePoly F (2 * n)))
    (hd : decidesCfg ℋ α cfg) : forcesCfg ℋ α cfg ∨ forcesNotCfg ℋ α cfg := by
  classical
  by_cases hall : ∀ p ∈ cfg, evalForced α p = 0
  · exact Or.inl ⟨hd, hall⟩
  · right
    refine ⟨hd, ?_⟩
    by_contra hno
    apply hall
    intro p hp
    by_contra hne
    exact hno ⟨p, hp, hne⟩

/-- **GKT25 Lemma 4.6 (Total Boolean Extension of Forced Terms):**
If `ℋ.mem α`, `paCard α < W`, and `α` decides every term in `T`, then `α` extends to a total
Boolean assignment `a : Assignment n` that agrees with `evalForced α p` on every polynomial
`p` whose terms lie in `T`. -/
theorem ad_extend_total_assignment {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) {α : PartialAssign n} (hα : ℋ.mem α) (hlt : paCard α < W)
    (T : Finset (Finset (Fin (2 * n)))) (hdec : ∀ t ∈ T, decidesTerm ℋ α t) :
    ∃ a : Assignment n,
      (∀ v b, α v = some b → a v = b) ∧
      ∀ p : SparsePoly F (2 * n), pcrPolyTerms p ⊆ T →
        MvPolynomial.eval (pcrBoolAssign F a) (sparsePolyToMvPoly p) = evalForced α p := by
  classical
  let a : Assignment n := fun v =>
    match α v with
    | some b => b
    | none =>
        if ∃ t ∈ T, forcesOne ℋ α t ∧ (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) ∈ t then true
        else false
  have ha_ext : ∀ v b, α v = some b → a v = b := by
    intro v b hv
    dsimp only [a]
    rw [hv]
  have hterm_val : ∀ (m : Fin (2 * n) →₀ Nat), m.support ∈ T →
      MvPolynomial.eval (pcrBoolAssign F a) (MvPolynomial.monomial m ((1 : F))) =
        if forcesZero α m.support then 0 else 1 := by
    intro m hmT
    rw [MvPolynomial.eval_monomial, one_mul]
    rcases hdec m.support hmT with hz | ho
    · simp only [hz, ↓reduceIte]
      obtain ⟨u, hu, hf⟩ := hz
      have hpos : m u ≠ 0 := Finsupp.mem_support_iff.mp hu
      have hz0 : pcrBoolAssign F a u = 0 := pcrBoolAssign_eq_zero_of_twinVarFalsified ha_ext hf
      exact Finset.prod_eq_zero hu (by dsimp only; rw [hz0, zero_pow hpos])
    · have hnz : ¬ forcesZero α m.support := fun hz => ho α hα (paSub_refl α) hz
      simp only [hnz, ↓reduceIte]
      apply Finset.prod_eq_one
      intro u hu
      have hu_one : pcrBoolAssign F a u = 1 := by
        dsimp only [pcrBoolAssign]
        by_cases hu_lt : u.val < n
        · simp only [hu_lt, ↓reduceDIte]
          let v : Fin n := ⟨u.val, hu_lt⟩
          have heq : (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) = u := Fin.ext rfl
          have hav : a ⟨u.val, hu_lt⟩ = true := by
            change a v = true
            dsimp only [a]
            cases hrv : α v with
            | some b =>
                cases b with
                | true => rfl
                | false =>
                    exfalso
                    apply ho α hα (paSub_refl α)
                    refine ⟨u, hu, ?_⟩
                    dsimp only [twinVarFalsified]
                    simp only [hu_lt, ↓reduceDIte]
                    exact hrv
            | none =>
                simp only [ite_eq_left_iff]
                intro hno
                exact False.elim (hno ⟨m.support, hmT, ho, heq ▸ hu⟩)
          simp [hav]
        · simp only [hu_lt, ↓reduceDIte]
          let v : Fin n := ⟨u.val - n, by have := u.isLt; omega⟩
          have hav : a ⟨u.val - n, by have := u.isLt; omega⟩ = false := by
            change a v = false
            dsimp only [a]
            cases hrv : α v with
            | some b =>
                cases b with
                | false => rfl
                | true =>
                    exfalso
                    apply ho α hα (paSub_refl α)
                    refine ⟨u, hu, ?_⟩
                    dsimp only [twinVarFalsified]
                    simp only [hu_lt, ↓reduceDIte]
                    exact hrv
            | none =>
                have hno : ¬ ∃ t ∈ T, forcesOne ℋ α t ∧
                    (⟨v.val, by have := v.isLt; omega⟩ : Fin (2 * n)) ∈ t := by
                  rintro ⟨t', ht', ho', hv_in⟩
                  obtain ⟨β, hβ, hsub, hv_some⟩ := ℋ.extend_var hα hlt v
                  rw [Option.isSome_iff_exists] at hv_some
                  obtain ⟨b, hb⟩ := hv_some
                  cases b with
                  | true =>
                      apply ho β hβ hsub
                      refine ⟨u, hu, ?_⟩
                      dsimp only [twinVarFalsified]
                      simp only [hu_lt, ↓reduceDIte]
                      exact hb
                  | false =>
                      apply ho' β hβ hsub
                      refine ⟨⟨v.val, by have := v.isLt; omega⟩, hv_in, ?_⟩
                      dsimp only [twinVarFalsified]
                      simp only [v.isLt, ↓reduceDIte]
                      exact hb
                simp only [ite_eq_right_iff]
                intro hex
                exact False.elim (hno hex)
          simp [hav]
      dsimp only
      rw [hu_one, one_pow]
  refine ⟨a, ha_ext, fun p hpT => ?_⟩
  dsimp only [evalForced]
  conv_lhs => rw [MvPolynomial.as_sum (p := sparsePolyToMvPoly p)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm_term : m.support ∈ T := hpT (Finset.mem_image_of_mem Finsupp.support hm)
  have h1 := hterm_val m hm_term
  rw [MvPolynomial.eval_monomial] at h1 ⊢
  rw [one_mul] at h1
  rw [h1]

/-- **GKT25 Lemma 4.7 (`PCR` Step Soundness Under Forcing):**
If `cnfWidth cnf ≤ k`, `s.Valid cnf cfg`, `ℋ.mem α`, and `paCard α + k < W` (e.g. `paCard α ≤ W - k - 1`,
Wait: for `ADFamily n (W + 1) cnf`, `paCard α + k ≤ W` implies `paCard α + k < W + 1`), then we cannot
have both `forcesCfg ℋ α cfg` and `forcesNotCfg ℋ α (s.next cfg)`. -/
theorem pcrStep_no_flip {F : Type} [CommRing F] {n W k : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) (hk : cnfWidth cnf ≤ k)
    {cfg : List (SparsePoly F (2 * n))} {s : PCRSpaceStep F n} (hs : s.Valid cnf cfg)
    {α : PartialAssign n} (hα : ℋ.mem α) (hbound : paCard α + max 1 k < W)
    (hbefore : forcesCfg ℋ α cfg) (hafter : forcesNotCfg ℋ α (s.next cfg)) : False := by
  classical
  let T : Finset (Finset (Fin (2 * n))) := cfgTerms cfg ∪ cfgTerms (s.next cfg)
  have finish_with_ext : ∀ (α₀ : PartialAssign n), ℋ.mem α₀ → paSub α α₀ → paCard α₀ < W →
      (∀ (a : Assignment n), (∀ v b, α₀ v = some b → a v = b) →
        (∀ q ∈ cfg, MvPolynomial.eval (pcrBoolAssign F a) (sparsePolyToMvPoly q) = 0) →
        ∀ q ∈ s.next cfg, MvPolynomial.eval (pcrBoolAssign F a) (sparsePolyToMvPoly q) = 0) → False := by
    intro α₀ hα₀ hsub hlt0 himp
    have hdecT : ∀ t ∈ T, decidesTerm ℋ α₀ t := by
      intro t ht
      rcases Finset.mem_union.mp ht with h1 | h2
      · exact decidesTerm_mono hsub (hbefore.1 t h1)
      · exact decidesTerm_mono hsub (hafter.1 t h2)
    obtain ⟨a, ha_ext, ha_eval⟩ := ad_extend_total_assignment (F := F) ℋ hα₀ hlt0 T hdecT
    have hzero_before : ∀ q ∈ cfg, MvPolynomial.eval (pcrBoolAssign F a) (sparsePolyToMvPoly q) = 0 := by
      intro q hq
      have hsub_q : pcrPolyTerms q ⊆ T :=
        Finset.Subset.trans (pcrPolyTerms_subset_cfgTerms hq) Finset.subset_union_left
      rw [ha_eval q hsub_q,
        evalForced_eq_of_decides hα₀ hsub (fun t ht => hbefore.1 t (pcrPolyTerms_subset_cfgTerms hq ht))]
      exact hbefore.2 q hq
    have hzero_after := himp a ha_ext hzero_before
    obtain ⟨p_bad, hp_bad, hne_bad⟩ := hafter.2
    have hsub_p : pcrPolyTerms p_bad ⊆ T :=
      Finset.Subset.trans (pcrPolyTerms_subset_cfgTerms hp_bad) Finset.subset_union_right
    have heq := ha_eval p_bad hsub_p
    rw [hzero_after p_bad hp_bad,
      evalForced_eq_of_decides hα₀ hsub (fun t ht => hafter.1 t (pcrPolyTerms_subset_cfgTerms hp_bad ht))] at heq
    exact hne_bad heq.symm
  cases s with
  | axiomClause c p =>
      dsimp only [PCRSpaceStep.Valid] at hs
      have hwc : clauseWidth c ≤ k := le_trans (clauseWidth_le_cnfWidth hs.1) hk
      obtain ⟨l, hl, α₀, hα₀, hsub0, hcard0, hlval⟩ :=
        ℋ.extend_satisfies_clause hα hs.1 (by omega)
      refine finish_with_ext α₀ hα₀ hsub0 (by omega) fun a ha_ext ha_cfg q hq => ?_
      dsimp only [PCRSpaceStep.next] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact ha_cfg q h1
      · obtain rfl := List.mem_singleton.mp h2
        rw [hs.2]
        change MvPolynomial.eval₂Hom (RingHom.id F) (pcrBoolAssign F a) (sparsePolyToMvPoly (pcrClausePoly F c)) = 0
        rw [eval₂Hom_sparsePolyToMvPoly, eval_pcrClausePoly]
        have hsat : c.eval a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, by
          dsimp only [Lit.eval]; rw [ha_ext l.var l.sign hlval]; simp⟩
        simp [hsat]
  | zeroStep =>
      refine finish_with_ext α hα (paSub_refl α) (by omega) fun a _ ha_cfg q hq => ?_
      dsimp only [PCRSpaceStep.next] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact ha_cfg q h1
      · obtain rfl := List.mem_singleton.mp h2
        simp [sparsePolyToMvPoly, SparsePoly.evalHom]
  | boolStep v p =>
      dsimp only [PCRSpaceStep.Valid] at hs
      refine finish_with_ext α hα (paSub_refl α) (by omega) fun a _ ha_cfg q hq => ?_
      dsimp only [PCRSpaceStep.next] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact ha_cfg q h1
      · obtain rfl := List.mem_singleton.mp h2
        rw [hs]
        simp only [map_sub, map_pow, MvPolynomial.eval_X]
        exact pcrBoolAssign_sq_sub a v
  | twinStep v p =>
      dsimp only [PCRSpaceStep.Valid] at hs
      refine finish_with_ext α hα (paSub_refl α) (by omega) fun a _ ha_cfg q hq => ?_
      dsimp only [PCRSpaceStep.next] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact ha_cfg q h1
      · obtain rfl := List.mem_singleton.mp h2
        rw [hs]
        simp only [map_sub, map_add, MvPolynomial.eval_X, map_one]
        exact pcrBoolAssign_twin a v
  | linCombStep cA cB i j p =>
      dsimp only [PCRSpaceStep.Valid] at hs
      obtain ⟨hi, hj, hp⟩ := hs
      refine finish_with_ext α hα (paSub_refl α) (by omega) fun a _ ha_cfg q hq => ?_
      dsimp only [PCRSpaceStep.next] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact ha_cfg q h1
      · obtain rfl := List.mem_singleton.mp h2
        rw [hp]
        simp only [map_add, map_mul, MvPolynomial.eval_C]
        rw [ha_cfg _ (List.getElem_mem hi), ha_cfg _ (List.getElem_mem hj), mul_zero, mul_zero, add_zero]
  | mulVarStep v i p =>
      dsimp only [PCRSpaceStep.Valid] at hs
      obtain ⟨hi, hp⟩ := hs
      refine finish_with_ext α hα (paSub_refl α) (by omega) fun a _ ha_cfg q hq => ?_
      dsimp only [PCRSpaceStep.next] at hq
      rcases List.mem_append.mp hq with h1 | h2
      · exact ha_cfg q h1
      · obtain rfl := List.mem_singleton.mp h2
        rw [hp]
        simp only [map_mul, MvPolynomial.eval_X]
        rw [ha_cfg _ (List.getElem_mem hi), mul_zero]
  | erase keep =>
      dsimp only [PCRSpaceStep.Valid] at hs
      refine finish_with_ext α hα (paSub_refl α) (by omega) fun a _ ha_cfg q hq => ?_
      dsimp only [PCRSpaceStep.next] at hq
      rw [List.mem_map] at hq
      obtain ⟨idx, hidx, rfl⟩ := hq
      have hlt : idx < cfg.length := hs.2 idx hidx
      have hget : cfg.getD idx [] = cfg[idx] := by
        dsimp only [List.getD]
        rw [List.getElem?_eq_getElem hlt]
        rfl
      rw [hget]
      exact ha_cfg _ (List.getElem_mem hlt)

/-! ## Section 3: GKT25 Interval-Guarantee Theorem for `PCR` Term & Monomial Space (`GKT25 §5`) -/

/-- Set of term supports in configuration `cfg` not forced to `0` by partial assignment `α`
(`NZ(M, α)` in `GKT25 §5`). -/
noncomputable def nzTerms {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (α : PartialAssign n) :
    Finset (Finset (Fin (2 * n))) := by
  classical
  exact (cfgTerms cfg).filter (fun t => ¬ forcesZero α t)

/-- `(nzTerms cfg α).card ≤ cfgPCRTermSpace cfg`. -/
theorem card_nzTerms_le_cfgPCRTermSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (α : PartialAssign n) :
    (nzTerms cfg α).card ≤ cfgPCRTermSpace cfg := by
  classical
  rw [cfgPCRTermSpace_eq_card_cfgTerms]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- `nzTerms cfg β ⊆ nzTerms cfg α` whenever `paSub α β`. -/
theorem nzTerms_subset_of_paSub {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) {α β : PartialAssign n} (hsub : paSub α β) :
    nzTerms cfg β ⊆ nzTerms cfg α := by
  classical
  intro t ht
  simp only [nzTerms, Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, fun hz => ht.2 (forcesZero_mono hsub hz)⟩

/-- `α` guarantees `m` non-zeroes in `cfg` over `ℋ` iff every `ℋ`-extension of `α` keeps `≥ m`
terms in `nzTerms cfg β` (`GKT25 Definition 5.1`). -/
def guarantees {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n} (ℋ : ADFamily n W cnf)
    (α : PartialAssign n) (m : Nat) (cfg : List (SparsePoly F (2 * n))) : Prop :=
  ∀ β, ℋ.mem β → paSub α β → m ≤ (nzTerms cfg β).card

/-- `guarantees` is monotone under partial-assignment extension `paSub α α'`. -/
theorem guarantees_mono {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n} {ℋ : ADFamily n W cnf}
    {α α' : PartialAssign n} (hsub : paSub α α') {m : Nat}
    {cfg : List (SparsePoly F (2 * n))} (hg : guarantees ℋ α m cfg) :
    guarantees ℋ α' m cfg :=
  fun β hβ hsub' => hg β hβ (paSub_trans hsub hsub')

/-- **GKT25 Lemma 5.2:** If `|(nzTerms cfg α)| = m` and `α` guarantees `m` non-zeroes in `cfg`,
then `α` decides `cfg`. -/
theorem decidesCfg_of_card_nz_eq_of_guarantees {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) {α : PartialAssign n} (_hα : ℋ.mem α) {m : Nat}
    {cfg : List (SparsePoly F (2 * n))} (hcard : (nzTerms cfg α).card = m)
    (hg : guarantees ℋ α m cfg) : decidesCfg ℋ α cfg := by
  classical
  intro t ht
  by_cases hz : forcesZero α t
  · exact Or.inl hz
  · right
    intro β hβ hsub hzβ
    have ht_in : t ∈ nzTerms cfg α := by
      simp only [nzTerms, Finset.mem_filter]
      exact ⟨ht, hz⟩
    have hsub_erase : nzTerms cfg β ⊆ (nzTerms cfg α).erase t := by
      intro t' ht'
      refine Finset.mem_erase.mpr ⟨?_, nzTerms_subset_of_paSub cfg hsub ht'⟩
      intro heq
      subst heq
      simp only [nzTerms, Finset.mem_filter] at ht'
      exact ht'.2 hzβ
    have hcard_lt : (nzTerms cfg β).card < m := by
      have hle := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem ht_in, hcard] at hle
      have hpos : 0 < m := by
        rw [← hcard]
        exact Finset.card_pos.mpr ⟨t, ht_in⟩
      omega
    have hm_le := hg β hβ hsub
    omega

/-- Extend `α ∈ ℋ` to decide all terms in a list `ts ⊆ cfgTerms cfg`, preserving
`paCard + (nzTerms cfg _).card` (`GKT25 Lemma 6.3`). -/
private theorem extend_decides_list {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) (cfg : List (SparsePoly F (2 * n))) :
    ∀ (ts : List (Finset (Fin (2 * n)))), (∀ t ∈ ts, t ∈ cfgTerms cfg) →
      ∀ (α : PartialAssign n), ℋ.mem α →
        ∃ β : PartialAssign n, ℋ.mem β ∧ paSub α β ∧
          (∀ t ∈ ts, decidesTerm ℋ β t) ∧
          paCard β + (nzTerms cfg β).card ≤ paCard α + (nzTerms cfg α).card := by
  intro ts
  induction ts with
  | nil =>
      intro _ α hα
      exact ⟨α, hα, paSub_refl α, (fun _ h => by cases h), Nat.le_refl _⟩
  | cons t ts ih =>
      intro hsub_cfg α hα
      have ht_cfg : t ∈ cfgTerms cfg := hsub_cfg t List.mem_cons_self
      have hts_cfg : ∀ t' ∈ ts, t' ∈ cfgTerms cfg := fun t' ht' =>
        hsub_cfg t' (List.mem_cons_of_mem t ht')
      by_cases hzα : forcesZero α t
      · obtain ⟨β, hβ, hsub2, hdecs, hpot⟩ := ih hts_cfg α hα
        refine ⟨β, hβ, hsub2, ?_, hpot⟩
        intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | hmem
        · exact Or.inl (forcesZero_mono hsub2 hzα)
        · exact hdecs t' hmem
      · by_cases hex : ∃ γ : PartialAssign n, ℋ.mem γ ∧ paSub α γ ∧ forcesZero γ t
        · obtain ⟨γ, hγ, hsubγ, u, hu, hf⟩ := hex
          obtain ⟨α₁, hsub1, hsub1γ, hcard1, hf1⟩ := exists_extend_falsify_twinVar α γ hsubγ hf
          have hα₁ : ℋ.mem α₁ := ℋ.sub_closed hγ hsub1γ
          have hdec1 : decidesTerm ℋ α₁ t := Or.inl ⟨u, hu, hf1⟩
          have hnz_drop : paCard α₁ + (nzTerms cfg α₁).card ≤ paCard α + (nzTerms cfg α).card := by
            classical
            have ht_in : t ∈ nzTerms cfg α := by
              simp only [nzTerms, Finset.mem_filter]
              exact ⟨ht_cfg, hzα⟩
            have hsub_erase : nzTerms cfg α₁ ⊆ (nzTerms cfg α).erase t := by
              intro t' ht'
              refine Finset.mem_erase.mpr ⟨?_, nzTerms_subset_of_paSub cfg hsub1 ht'⟩
              intro heq; subst heq
              simp only [nzTerms, Finset.mem_filter] at ht'
              exact ht'.2 ⟨u, hu, hf1⟩
            have hce := Finset.card_le_card hsub_erase
            rw [Finset.card_erase_of_mem ht_in] at hce
            have hpos : 0 < (nzTerms cfg α).card := Finset.card_pos.mpr ⟨t, ht_in⟩
            omega
          obtain ⟨β, hβ, hsub2, hdecs, hpot⟩ := ih hts_cfg α₁ hα₁
          refine ⟨β, hβ, paSub_trans hsub1 hsub2, ?_, Nat.le_trans hpot hnz_drop⟩
          intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | hmem
          · exact decidesTerm_mono hsub2 hdec1
          · exact hdecs t' hmem
        · have hdec1 : decidesTerm ℋ α t := Or.inr fun γ hγ hsubγ hz => hex ⟨γ, hγ, hsubγ, hz⟩
          obtain ⟨β, hβ, hsub2, hdecs, hpot⟩ := ih hts_cfg α hα
          refine ⟨β, hβ, hsub2, ?_, hpot⟩
          intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | hmem
          · exact decidesTerm_mono hsub2 hdec1
          · exact hdecs t' hmem

/-- **GKT25 Lemma 5.3:** If `cfg` has at most `s` terms and `α ∈ ℋ` guarantees `m` non-zeroes
in `cfg`, then `α` extends to `β ∈ ℋ` deciding `cfg` with `paCard β ≤ paCard α + (s - m)`. -/
theorem extend_decide_of_guarantees {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) {cfg : List (SparsePoly F (2 * n))} {s m : Nat}
    (hs : cfgPCRTermSpace cfg ≤ s) {α : PartialAssign n} (hα : ℋ.mem α)
    (hg : guarantees ℋ α m cfg) :
    ∃ β : PartialAssign n, ℋ.mem β ∧ paSub α β ∧ decidesCfg ℋ β cfg ∧
      paCard β ≤ paCard α + (s - m) := by
  classical
  let ts := (cfgTerms cfg).toList
  have hsub_cfg : ∀ t ∈ ts, t ∈ cfgTerms cfg := fun t ht => Finset.mem_toList.mp ht
  obtain ⟨β, hβ, hsub, hdecs, hpot⟩ := extend_decides_list ℋ cfg ts hsub_cfg α hα
  have hdec : decidesCfg ℋ β cfg := fun t ht => hdecs t (Finset.mem_toList.mpr ht)
  have hm_le : m ≤ (nzTerms cfg β).card := hg β hβ hsub
  have hnz_α : (nzTerms cfg α).card ≤ s := le_trans (card_nzTerms_le_cfgPCRTermSpace cfg α) hs
  have hm_le_s : m ≤ s := le_trans hm_le (le_trans (card_nzTerms_le_cfgPCRTermSpace cfg β) hs)
  refine ⟨β, hβ, hsub, hdec, by omega⟩

/-- Extract a list of Boolean variables covering one falsified twin variable for each term in `zs`. -/
private theorem exists_vars_covering_forcesZero {n : Nat} {γ : PartialAssign n} :
    ∀ (zs : List (Finset (Fin (2 * n)))),
      (∀ t ∈ zs, forcesZero γ t) →
      ∃ vs : List (Fin n), vs.length ≤ zs.length ∧
        ∀ t ∈ zs, forcesZero (restrictToVars γ vs) t := by
  intro zs
  induction zs with
  | nil =>
      intro _
      exact ⟨[], Nat.le_refl 0, fun _ h => by cases h⟩
  | cons t zs ih =>
      intro hzs
      obtain ⟨u, hu, hfu⟩ := hzs t List.mem_cons_self
      obtain ⟨vs, hlen, hcov⟩ := ih fun t' ht' => hzs t' (List.mem_cons_of_mem t ht')
      by_cases hu_lt : u.val < n
      · let v : Fin n := ⟨u.val, hu_lt⟩
        refine ⟨v :: vs, by simp [hlen], fun t' ht' => ?_⟩
        rcases List.mem_cons.mp ht' with rfl | hmem
        · refine ⟨u, hu, ?_⟩
          dsimp only [twinVarFalsified] at hfu ⊢
          simp only [hu_lt, ↓reduceDIte] at hfu ⊢
          dsimp only [restrictToVars]
          have hmv : (⟨u.val, hu_lt⟩ : Fin n) ∈ v :: vs := List.mem_cons_self
          simp only [hmv, ↓reduceIte]
          exact hfu
        · obtain ⟨u', hu', hfu'⟩ := hcov t' hmem
          refine ⟨u', hu', twinVarFalsified_mono (fun w b hw => ?_) hfu'⟩
          dsimp only [restrictToVars] at hw ⊢
          split_ifs at hw with hmw
          have hmw' : w ∈ v :: vs := List.mem_cons_of_mem v hmw
          simp only [hmw', ↓reduceIte]
          exact hw
      · let v : Fin n := ⟨u.val - n, by have := u.isLt; omega⟩
        refine ⟨v :: vs, by simp [hlen], fun t' ht' => ?_⟩
        rcases List.mem_cons.mp ht' with rfl | hmem
        · refine ⟨u, hu, ?_⟩
          dsimp only [twinVarFalsified] at hfu ⊢
          simp only [hu_lt, ↓reduceDIte] at hfu ⊢
          dsimp only [restrictToVars]
          have hmv : (⟨u.val - n, by have := u.isLt; omega⟩ : Fin n) ∈ v :: vs := List.mem_cons_self
          simp only [hmv, ↓reduceIte]
          exact hfu
        · obtain ⟨u', hu', hfu'⟩ := hcov t' hmem
          refine ⟨u', hu', twinVarFalsified_mono (fun w b hw => ?_) hfu'⟩
          dsimp only [restrictToVars] at hw ⊢
          split_ifs at hw with hmw
          have hmw' : w ∈ v :: vs := List.mem_cons_of_mem v hmw
          simp only [hmw', ↓reduceIte]
          exact hw

/-- **GKT25 Lemma 5.4:** If `cfg` has at most `s` terms, `α ⊑ γ` in `ℋ`, and `|NZ(cfg, γ)| = m`,
then there is an intermediate `β` (`α ⊑ β ⊑ γ`, hence `β ∈ ℋ`) with `|NZ(cfg, β)| = m` and
`paCard β ≤ paCard α + (s - m)`. Moreover, if `α` guarantees `m` non-zeroes in `cfg`, then `β`
decides `cfg` and forces the same polarity on `cfg` as `γ`. -/
theorem shrink_of_card_nz_eq {F : Type} [CommRing F] {n W : Nat} {cnf : CNF n}
    (ℋ : ADFamily n W cnf) {cfg : List (SparsePoly F (2 * n))} {s m : Nat}
    (hs : cfgPCRTermSpace cfg ≤ s) {α γ : PartialAssign n}
    (_hα : ℋ.mem α) (hγ : ℋ.mem γ) (hsub : paSub α γ)
    (hcardγ : (nzTerms cfg γ).card = m) :
    ∃ β : PartialAssign n, ℋ.mem β ∧ paSub α β ∧ paSub β γ ∧
      (nzTerms cfg β).card = m ∧ paCard β ≤ paCard α + (s - m) := by
  classical
  let Z := (cfgTerms cfg).filter (fun t => forcesZero γ t)
  have hpart : (nzTerms cfg γ).card + Z.card = (cfgTerms cfg).card := by
    dsimp only [nzTerms, Z]
    have hsplit := Finset.card_filter_add_card_filter_not (s := cfgTerms cfg)
      (p := fun t => ¬ forcesZero γ t)
    simpa only [not_not] using hsplit
  have hZ_le : Z.card ≤ s - m := by
    rw [← cfgPCRTermSpace_eq_card_cfgTerms] at hpart
    omega
  have hZ_fz : ∀ t ∈ Z.toList, forcesZero γ t := fun t ht =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp ht)).2
  obtain ⟨vs, hlen, hcov⟩ := exists_vars_covering_forcesZero Z.toList hZ_fz
  let β := extendRestrictToVars α γ vs
  have hsub1 : paSub α β := paSub_extendRestrictToVars vs hsub
  have hsub2 : paSub β γ := extendRestrictToVars_paSub α γ vs
  have hβ : ℋ.mem β := ℋ.sub_closed hγ hsub2
  have hcard_β : paCard β ≤ paCard α + (s - m) := by
    have h1 : paCard β ≤ paCard α + vs.length := paCard_extendRestrictToVars_le α γ vs
    have h2 : vs.length ≤ Z.card := by simpa only [Finset.length_toList] using hlen
    omega
  have hfz_eq : ∀ t ∈ cfgTerms cfg, forcesZero β t ↔ forcesZero γ t := by
    intro t ht
    constructor
    · exact forcesZero_mono hsub2
    · intro hfz
      have htZ : t ∈ Z.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨ht, hfz⟩)
      refine forcesZero_mono (fun w b hw => ?_) (hcov t htZ)
      dsimp only [restrictToVars] at hw
      split_ifs at hw with hmw
      dsimp only [β, extendRestrictToVars]
      simp only [hmw, or_true, ↓reduceIte]
      exact hw
  have hnz_eq : nzTerms cfg β = nzTerms cfg γ := by
    ext t
    simp only [nzTerms, Finset.mem_filter]
    constructor
    · rintro ⟨ht, hnz⟩
      exact ⟨ht, fun hfz => hnz ((hfz_eq t ht).mpr hfz)⟩
    · rintro ⟨ht, hnz⟩
      exact ⟨ht, fun hfz => hnz ((hfz_eq t ht).mp hfz)⟩
  refine ⟨β, hβ, hsub1, hsub2, ?_, hcard_β⟩
  rw [hnz_eq]
  exact hcardγ

/-- Generic helper: any list element's `f`-value is bounded by `foldl (fun acc x => max acc (f x)) init`. -/
private theorem gkt_mem_le_foldl_max {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α} (_hx : x ∈ xs) (init : Nat),
      f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  intro xs
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
      intro x hx init
      have hinit : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun acc z => max acc (f z)) a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs' ihz =>
            intro a
            exact le_trans (Nat.le_max_left _ _) (ihz _)
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (Nat.le_max_right _ _) (hinit ys _)
      · exact ih hmem _

/-- `pcrSpaceTrace` length equals `steps.length + 1`. -/
private theorem pcrSpaceTrace_length {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (steps : List (PCRSpaceStep F n)) :
    (pcrSpaceTrace cfg steps).length = steps.length + 1 := by
  induction steps generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [pcrSpaceTrace, List.length_cons, ih]

/-- Indexing at `0` in `pcrSpaceTrace` yields the initial configuration `cfg`. -/
private theorem pcrSpaceTrace_getElem_zero {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (steps : List (PCRSpaceStep F n)) :
    let tr := pcrSpaceTrace cfg steps
    tr[0]'(by rw [pcrSpaceTrace_length]; omega) = cfg := by
  cases steps <;> rfl

/-- Indexing at `steps.length` in `pcrSpaceTrace` yields `pcrSpaceRun cfg steps`. -/
private theorem pcrSpaceTrace_getElem_last {F : Type} {n : Nat} :
    ∀ (steps : List (PCRSpaceStep F n)) (cfg : List (SparsePoly F (2 * n))),
      let tr := pcrSpaceTrace cfg steps
      tr[steps.length]'(by rw [pcrSpaceTrace_length]; omega) = pcrSpaceRun cfg steps := by
  intro steps
  induction steps with
  | nil => intro cfg; rfl
  | cons s ss ih =>
      intro cfg
      simp only [pcrSpaceTrace, List.length_cons, List.getElem_cons_succ, pcrSpaceRun]
      exact ih (s.next cfg)

/-- Consecutive elements of `pcrSpaceTrace` along a valid trace satisfy `steps[ℓ].Valid` and `.next`. -/
private theorem pcrSpaceTrace_step_spec {F : Type} [CommRing F] {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (PCRSpaceStep F n)) (cfg : List (SparsePoly F (2 * n))),
      pcrSpaceValid cnf cfg steps →
      ∀ (ℓ : Nat) (hℓ : ℓ < steps.length),
        let tr := pcrSpaceTrace cfg steps
        (steps[ℓ]'hℓ).Valid cnf (tr[ℓ]'(by rw [pcrSpaceTrace_length]; omega)) ∧
        tr[ℓ + 1]'(by rw [pcrSpaceTrace_length]; omega) =
          (steps[ℓ]'hℓ).next (tr[ℓ]'(by rw [pcrSpaceTrace_length]; omega)) := by
  intro steps
  induction steps with
  | nil => intro _ _ ℓ hℓ; cases hℓ
  | cons s ss ih =>
      intro cfg hv ℓ hℓ
      dsimp only [pcrSpaceValid] at hv
      cases ℓ with
      | zero =>
          refine ⟨?_, ?_⟩
          · simp only [List.getElem_cons_zero, pcrSpaceTrace]; exact hv.1
          · dsimp only [pcrSpaceTrace]
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact pcrSpaceTrace_getElem_zero (s.next cfg) ss
      | succ ℓ' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hℓ
          simp only [List.getElem_cons_succ, pcrSpaceTrace]
          exact ih (s.next cfg) hv.2 ℓ' hℓ

/-- Sum `4 * ∑ r ∈ Finset.range m, (s - r)` satisfies `4 * (...) + 4 * (s - m)` step equation. -/
private theorem four_sum_step (s m : Nat) (_hm : m < s) :
    4 * (∑ r ∈ Finset.range m, (s - r)) + 4 * (s - m) =
      4 * (∑ r ∈ Finset.range (m + 1), (s - r)) := by
  rw [Finset.sum_range_succ, Nat.mul_add]

/-- Total bound at `m = s`: `4 * ∑ r ∈ Finset.range s, (s - r) = 2 * s * (s + 1)`. -/
private theorem four_sum_total (s : Nat) :
    4 * (∑ r ∈ Finset.range s, (s - r)) = 2 * s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
      have hshift : ∑ r ∈ Finset.range (k + 1), (k + 1 - r) =
          (k + 1) + ∑ r ∈ Finset.range k, (k - r) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.add_comm]
      rw [hshift, Nat.mul_add, ih]
      ring

/-- **GKT25 Lemma 5.5 (Main Interval-Guarantee Invariant):**
Along a normalized `PCR` trace `[𝕄₀, ..., 𝕄_T]` of term space `≤ s` (`𝕄₀ = []`, `𝕄_T = [1]`),
over a width-`(W + 1)` AD family `ℋ` with `2 * s * (s + 1) + k ≤ W` and `cnfWidth cnf ≤ k`,
for every `m ≤ s` there exist `α ∈ ℋ` and interval `[i, j] ⊆ [0, T]` such that:
1. `forcesCfg ℋ α 𝕄_i` and `forcesNotCfg ℋ α 𝕄_j`,
2. `∀ ℓ ∈ [i, j], guarantees ℋ α m 𝕄_ℓ`,
3. `paCard α ≤ 4 * ∑ r ∈ Finset.range m, (s - r)`. -/
private theorem gkt_interval_invariant {F : Type} [Field F] {n W k s : Nat} {cnf : CNF n}
    (ℋ : ADFamily n (W + 1) cnf) (hk : cnfWidth cnf ≤ k) (hk1 : 1 ≤ k)
    (hW : 2 * s * (s + 1) + k ≤ W)
    (steps : List (PCRSpaceStep F n)) (hv : pcrSpaceValid cnf [] steps)
    (hs : pcrTraceTermSpace [] steps ≤ s)
    (h_end : ∃ p_end, pcrSpaceRun [] steps = [p_end] ∧ sparsePolyToMvPoly p_end = 1) :
    ∀ m ≤ s, ∃ (α : PartialAssign n) (i j : Nat)
      (hi : i < (pcrSpaceTrace [] steps).length) (hj : j < (pcrSpaceTrace [] steps).length),
      let tr := pcrSpaceTrace [] steps
      i ≤ j ∧ ℋ.mem α ∧
      forcesCfg ℋ α (tr[i]'hi) ∧
      forcesNotCfg ℋ α (tr[j]'hj) ∧
      (∀ ℓ (hℓ : ℓ < tr.length), i ≤ ℓ → ℓ ≤ j →
        guarantees ℋ α m (tr[ℓ]'hℓ)) ∧
      paCard α ≤ 4 * (∑ r ∈ Finset.range m, (s - r)) := by
  classical
  let tr := pcrSpaceTrace ([] : List (SparsePoly F (2 * n))) steps
  have htr_len : tr.length = steps.length + 1 := pcrSpaceTrace_length [] steps
  have htr_space : ∀ ℓ (hℓ : ℓ < tr.length), cfgPCRTermSpace (tr[ℓ]'hℓ) ≤ s := by
    intro ℓ hℓ
    exact le_trans (gkt_mem_le_foldl_max cfgPCRTermSpace (List.getElem_mem hℓ) 0) hs
  intro m
  induction m with
  | zero =>
      intro _
      have hi0 : 0 < tr.length := by rw [htr_len]; omega
      have hjT : steps.length < tr.length := by rw [htr_len]; omega
      refine ⟨emptyAssign n, 0, steps.length, hi0, hjT, Nat.zero_le _, ℋ.empty_mem, ?_, ?_,
        (fun _ _ _ _ _ _ _ => Nat.zero_le _), by simp⟩
      · have h0 : tr[0]'hi0 = [] := pcrSpaceTrace_getElem_zero [] steps
        rw [h0]
        refine ⟨fun t ht => ?_, fun p hp => by cases hp⟩
        simp [cfgTerms] at ht
      · obtain ⟨p_end, hrun, hp1⟩ := h_end
        have hT : tr[steps.length]'hjT = [p_end] := by
          rw [pcrSpaceTrace_getElem_last steps [], hrun]
        rw [hT]
        have hterms : cfgTerms [p_end] = ({∅} : Finset (Finset (Fin (2 * n)))) := by
          ext t
          simp only [cfgTerms, List.foldr_cons, List.foldr_nil, Finset.union_empty,
            pcrPolyTerms, pcrPolyMonomials, hp1, MvPolynomial.support_one, Finset.image_singleton,
            Finsupp.support_zero, Finset.mem_singleton]
        refine ⟨fun t ht => ?_, p_end, List.mem_cons_self, ?_⟩
        · rw [hterms, Finset.mem_singleton] at ht
          subst ht
          right
          intro β _ _ ⟨u, hu, _⟩
          cases hu
        · dsimp only [evalForced]
          rw [hp1, MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one]
          simp only [↓reduceIte]
          have hnz : ¬ forcesZero (emptyAssign n) (0 : Fin (2 * n) →₀ Nat).support := by
            simp only [Finsupp.support_zero]
            rintro ⟨u, hu, _⟩
            cases hu
          have hnz0 : ¬ forcesZero (emptyAssign n) ∅ := by
            simpa only [Finsupp.support_zero] using hnz
          simp [hnz0]
  | succ m ih =>
      intro hm_le
      have hm_lt : m < s := hm_le
      obtain ⟨α, i, j, hi, hj, hij, hα, hfi, hfj, hguar, hcard⟩ := ih (Nat.le_of_lt hm_lt)
      change forcesCfg ℋ α (tr[i]'hi) at hfi
      change forcesNotCfg ℋ α (tr[j]'hj) at hfj
      change ∀ ℓ (hℓ : ℓ < tr.length), i ≤ ℓ → ℓ ≤ j → guarantees ℋ α m (tr[ℓ]'hℓ) at hguar
      have hcard_step : paCard α + 4 * (s - m) ≤ W - k := by
        have hsum_le : 4 * (∑ r ∈ Finset.range (m + 1), (s - r)) ≤ 2 * s * (s + 1) := by
          rw [← four_sum_total s]
          apply Nat.mul_le_mul_left 4
          have : Finset.range (m + 1) ⊆ Finset.range s :=
            Finset.range_mono (Nat.succ_le_of_lt hm_lt)
          exact Finset.sum_le_sum_of_subset this
        have htot4 : paCard α + 4 * (s - m) ≤ 2 * s * (s + 1) := by
          calc
            paCard α + 4 * (s - m)
                ≤ 4 * (∑ r ∈ Finset.range m, (s - r)) + 4 * (s - m) := Nat.add_le_add_right hcard _
            _ = 4 * (∑ r ∈ Finset.range (m + 1), (s - r)) := four_sum_step s m hm_lt
            _ ≤ 2 * s * (s + 1) := hsum_le
        omega
      let Sa := (Finset.Icc i j).filter fun ℓ =>
        ∃ hℓ : ℓ < tr.length, ∃ β : PartialAssign n,
          ℋ.mem β ∧ paSub α β ∧ (nzTerms (tr[ℓ]'hℓ) β).card = m ∧
          forcesCfg ℋ β (tr[ℓ]'hℓ)
      have hleft : ∃ (α' : PartialAssign n) (i' : Nat) (hi' : i' < tr.length),
          i ≤ i' ∧ i' ≤ j ∧ ℋ.mem α' ∧ paSub α α' ∧
          paCard α' ≤ paCard α + 2 * (s - m) ∧
          forcesCfg ℋ α' (tr[i']'hi') ∧
          ∀ ℓ (hℓ : ℓ < tr.length), i' ≤ ℓ → ℓ ≤ j →
            ∀ β, ℋ.mem β → paSub α' β → (nzTerms (tr[ℓ]'hℓ) β).card = m →
              ¬ forcesCfg ℋ β (tr[ℓ]'hℓ) := by
        by_cases hSa : Sa.Nonempty
        · let ℓ₀ := Sa.max' hSa
          have hℓ₀_mem : ℓ₀ ∈ Sa := Finset.max'_mem Sa hSa
          have hℓ₀_ge : i ≤ ℓ₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ₀_mem).1).1
          have hℓ₀_le : ℓ₀ ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ₀_mem).1).2
          obtain ⟨hℓ₀_lt, β, hβ, hsub_αβ, hnzβ, hfβ⟩ := (Finset.mem_filter.mp hℓ₀_mem).2
          have hℓ₀_lt_j : ℓ₀ < j := by
            by_contra hge
            have heq : ℓ₀ = j := by omega
            have htr_eq : tr[ℓ₀]'hℓ₀_lt = tr[j]'hj := by congr 1
            have hfβ' : forcesCfg ℋ β (tr[j]'hj) := htr_eq ▸ hfβ
            have hfnot := forcesNotCfg_mono hβ hsub_αβ hfj
            exact forcesCfg_not_forcesNotCfg ℋ β _ hfβ' hfnot
          have hℓ₁_lt : ℓ₀ + 1 < tr.length := Nat.lt_of_le_of_lt hℓ₀_lt_j hj
          have hj_le_steps : j ≤ steps.length := by rw [htr_len] at hj; omega
          have hℓ₀_steps : ℓ₀ < steps.length := Nat.lt_of_lt_of_le hℓ₀_lt_j hj_le_steps
          obtain ⟨β₁, hβ₁, hsub_αβ1, hsub_β1β, hnz_β1, hcard_β1⟩ :=
            shrink_of_card_nz_eq ℋ (htr_space ℓ₀ hℓ₀_lt) hα hβ hsub_αβ hnzβ
          have hg_ℓ₀ : guarantees ℋ β₁ m (tr[ℓ₀]'hℓ₀_lt) :=
            guarantees_mono hsub_αβ1 (hguar ℓ₀ hℓ₀_lt hℓ₀_ge hℓ₀_le)
          have hdec_β1 : decidesCfg ℋ β₁ (tr[ℓ₀]'hℓ₀_lt) :=
            decidesCfg_of_card_nz_eq_of_guarantees ℋ hβ₁ hnz_β1 hg_ℓ₀
          have hf_β1 : forcesCfg ℋ β₁ (tr[ℓ₀]'hℓ₀_lt) := by
            rcases decidesCfg_forces_or_forcesNot ℋ β₁ (tr[ℓ₀]'hℓ₀_lt) hdec_β1 with h1 | h2
            · exact h1
            · exact False.elim (forcesCfg_not_forcesNotCfg ℋ β _ hfβ
                (forcesNotCfg_mono hβ hsub_β1β h2))
          have hg_ℓ₁ : guarantees ℋ β₁ m (tr[ℓ₀ + 1]'hℓ₁_lt) :=
            guarantees_mono hsub_αβ1 (hguar (ℓ₀ + 1) hℓ₁_lt (by omega) hℓ₀_lt_j)
          obtain ⟨α', hα', hsub_β1α', hdec_α', hcard_α'⟩ :=
            extend_decide_of_guarantees ℋ (htr_space (ℓ₀ + 1) hℓ₁_lt) hβ₁ hg_ℓ₁
          obtain ⟨hs_val, hs_next⟩ := pcrSpaceTrace_step_spec steps [] hv ℓ₀ hℓ₀_steps
          have htr_ℓ₀_next : tr[ℓ₀ + 1]'hℓ₁_lt = (steps[ℓ₀]'hℓ₀_steps).next (tr[ℓ₀]'hℓ₀_lt) :=
            hs_next
          have hf_α'_ℓ₀ : forcesCfg ℋ α' (tr[ℓ₀]'hℓ₀_lt) :=
            forcesCfg_mono hα' hsub_β1α' hf_β1
          have hbound_α' : paCard α' + max 1 k < W + 1 := by
            have hle : paCard α' ≤ paCard α + 2 * (s - m) := by omega
            have hmax : max 1 k = k := Nat.max_eq_right hk1
            rw [hmax]
            omega
          have hf_α' : forcesCfg ℋ α' (tr[ℓ₀ + 1]'hℓ₁_lt) := by
            rcases decidesCfg_forces_or_forcesNot ℋ α' (tr[ℓ₀ + 1]'hℓ₁_lt) hdec_α' with h1 | h2
            · exact h1
            · exfalso
              rw [htr_ℓ₀_next] at h2
              exact pcrStep_no_flip ℋ hk hs_val hα' hbound_α' hf_α'_ℓ₀ h2
          refine ⟨α', ℓ₀ + 1, hℓ₁_lt, by omega, hℓ₀_lt_j, hα',
            paSub_trans hsub_αβ1 hsub_β1α', by omega, hf_α', fun ℓ hℓ hge hle β' hβ' hsub' hnz' hf' => ?_⟩
          have hmem_Sa : ℓ ∈ Sa := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩,
             ⟨hℓ, β', hβ', paSub_trans (paSub_trans hsub_αβ1 hsub_β1α') hsub', hnz', hf'⟩⟩
          have hle_max := Finset.le_max' Sa ℓ hmem_Sa
          change ℓ ≤ ℓ₀ at hle_max
          omega
        · refine ⟨α, i, hi, Nat.le_refl i, hij, hα, paSub_refl α, by omega, hfi,
            fun ℓ hℓ hge hle β' hβ' hsub' hnz' hf' => ?_⟩
          apply hSa
          exact ⟨ℓ, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hge, hle⟩, ⟨hℓ, β', hβ', hsub', hnz', hf'⟩⟩⟩
      obtain ⟨α', i', hi', hii', hij', hα', hsub_αα', hcard_α', hfi', hno_left⟩ := hleft
      let Sc := (Finset.Icc i' j).filter fun ℓ =>
        ∃ hℓ : ℓ < tr.length, ∃ β : PartialAssign n,
          ℋ.mem β ∧ paSub α' β ∧ (nzTerms (tr[ℓ]'hℓ) β).card = m
      have hright : ∃ (α'' : PartialAssign n) (j' : Nat) (hj' : j' < tr.length),
          i' ≤ j' ∧ j' ≤ j ∧ ℋ.mem α'' ∧ paSub α' α'' ∧
          paCard α'' ≤ paCard α' + 2 * (s - m) ∧
          forcesNotCfg ℋ α'' (tr[j']'hj') ∧
          ∀ ℓ (hℓ : ℓ < tr.length), i' ≤ ℓ → ℓ ≤ j' →
            ∀ γ, ℋ.mem γ → paSub α'' γ → (nzTerms (tr[ℓ]'hℓ) γ).card ≠ m := by
        by_cases hSc : Sc.Nonempty
        · let ℓ₁ := Sc.min' hSc
          have hℓ₁_mem : ℓ₁ ∈ Sc := Finset.min'_mem Sc hSc
          have hℓ₁_ge : i' ≤ ℓ₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ₁_mem).1).1
          have hℓ₁_le : ℓ₁ ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ₁_mem).1).2
          obtain ⟨hℓ₁_lt, β, hβ, hsub_αβ, hnzβ⟩ := (Finset.mem_filter.mp hℓ₁_mem).2
          obtain ⟨β₁, hβ₁, hsub_αβ1, hsub_β1β, hnz_β1, hcard_β1⟩ :=
            shrink_of_card_nz_eq ℋ (htr_space ℓ₁ hℓ₁_lt) hα' hβ hsub_αβ hnzβ
          have hg_ℓ₁ : guarantees ℋ β₁ m (tr[ℓ₁]'hℓ₁_lt) :=
            guarantees_mono (paSub_trans hsub_αα' hsub_αβ1) (hguar ℓ₁ hℓ₁_lt (by omega) hℓ₁_le)
          have hdec_β1 : decidesCfg ℋ β₁ (tr[ℓ₁]'hℓ₁_lt) :=
            decidesCfg_of_card_nz_eq_of_guarantees ℋ hβ₁ hnz_β1 hg_ℓ₁
          have hfnot_β1 : forcesNotCfg ℋ β₁ (tr[ℓ₁]'hℓ₁_lt) := by
            rcases decidesCfg_forces_or_forcesNot ℋ β₁ (tr[ℓ₁]'hℓ₁_lt) hdec_β1 with h1 | h2
            · exact False.elim (hno_left ℓ₁ hℓ₁_lt hℓ₁_ge hℓ₁_le β₁ hβ₁ hsub_αβ1 hnz_β1 h1)
            · exact h2
          have hi'_lt_ℓ₁ : i' < ℓ₁ := by
            by_contra hle
            have heq : ℓ₁ = i' := by omega
            have htr_eq : tr[ℓ₁]'hℓ₁_lt = tr[i']'hi' := by congr 1
            have hfnot' : forcesNotCfg ℋ β₁ (tr[i']'hi') := htr_eq ▸ hfnot_β1
            have hf_β1 := forcesCfg_mono hβ₁ hsub_αβ1 hfi'
            exact forcesCfg_not_forcesNotCfg ℋ β₁ _ hf_β1 hfnot'
          have hℓ₀_lt : ℓ₁ - 1 < tr.length := by omega
          have hℓ₀_steps : ℓ₁ - 1 < steps.length := by rw [htr_len] at hℓ₁_lt; omega
          have hg_ℓ₀ : guarantees ℋ β₁ m (tr[ℓ₁ - 1]'hℓ₀_lt) :=
            guarantees_mono (paSub_trans hsub_αα' hsub_αβ1) (hguar (ℓ₁ - 1) hℓ₀_lt (by omega) (by omega))
          obtain ⟨α'', hα'', hsub_β1α'', hdec_α'', hcard_α''⟩ :=
            extend_decide_of_guarantees ℋ (htr_space (ℓ₁ - 1) hℓ₀_lt) hβ₁ hg_ℓ₀
          obtain ⟨hs_val, hs_next⟩ := pcrSpaceTrace_step_spec steps [] hv (ℓ₁ - 1) hℓ₀_steps
          have hstep_idx : (ℓ₁ - 1) + 1 = ℓ₁ := by omega
          have htr_next : tr[ℓ₁]'hℓ₁_lt = (steps[ℓ₁ - 1]'hℓ₀_steps).next (tr[ℓ₁ - 1]'hℓ₀_lt) := by
            simpa [hstep_idx] using hs_next
          have hfnot_α''_ℓ₁ : forcesNotCfg ℋ α'' (tr[ℓ₁]'hℓ₁_lt) :=
            forcesNotCfg_mono hα'' hsub_β1α'' hfnot_β1
          have hbound_α'' : paCard α'' + max 1 k < W + 1 := by
            have hle : paCard α'' ≤ paCard α + 4 * (s - m) := by omega
            have hmax : max 1 k = k := Nat.max_eq_right hk1
            rw [hmax]
            omega
          have hfnot_α'' : forcesNotCfg ℋ α'' (tr[ℓ₁ - 1]'hℓ₀_lt) := by
            rcases decidesCfg_forces_or_forcesNot ℋ α'' (tr[ℓ₁ - 1]'hℓ₀_lt) hdec_α'' with h1 | h2
            · exfalso
              rw [htr_next] at hfnot_α''_ℓ₁
              exact pcrStep_no_flip ℋ hk hs_val hα'' hbound_α'' h1 hfnot_α''_ℓ₁
            · exact h2
          refine ⟨α'', ℓ₁ - 1, hℓ₀_lt, by omega, by omega, hα'',
            paSub_trans hsub_αβ1 hsub_β1α'', by omega, hfnot_α'',
            fun ℓ hℓ hge hle γ hγ hsub' hnz' => ?_⟩
          have hmem_Sc : ℓ ∈ Sc := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hge, by omega⟩,
             ⟨hℓ, γ, hγ, paSub_trans (paSub_trans hsub_αβ1 hsub_β1α'') hsub', hnz'⟩⟩
          have hmin_le := Finset.min'_le Sc ℓ hmem_Sc
          change ℓ₁ ≤ ℓ at hmin_le
          omega
        · refine ⟨α', j, hj, hij', Nat.le_refl j, hα', paSub_refl α', by omega,
            forcesNotCfg_mono hα' hsub_αα' hfj,
            fun ℓ hℓ hge hle γ hγ hsub' hnz' => ?_⟩
          apply hSc
          exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hle⟩, ⟨hℓ, γ, hγ, hsub', hnz'⟩⟩⟩
      obtain ⟨α'', j', hj', hij'', hjj', hα'', hsub_α'α'', hcard_α'', hfj', hno_right⟩ := hright
      have hfi'' : forcesCfg ℋ α'' (tr[i']'hi') := forcesCfg_mono hα'' hsub_α'α'' hfi'
      refine ⟨α'', i', j', hi', hj', hij'', hα'', hfi'', hfj', ?_, ?_⟩
      · intro ℓ hℓ hge hle γ hγ hsubγ
        have hm_ge := hguar ℓ hℓ (le_trans hii' hge) (le_trans hle hjj') γ hγ
          (paSub_trans hsub_αα' (paSub_trans hsub_α'α'' hsubγ))
        have hm_ne := hno_right ℓ hℓ hge hle γ hγ hsubγ
        dsimp only [tr] at hm_ge hm_ne
        omega
      · have hle_step : paCard α'' ≤ paCard α + 4 * (s - m) := by omega
        calc
          paCard α'' ≤ paCard α + 4 * (s - m) := hle_step
          _ ≤ 4 * (∑ r ∈ Finset.range m, (s - r)) + 4 * (s - m) := Nat.add_le_add_right hcard _
          _ = 4 * (∑ r ∈ Finset.range (m + 1), (s - r)) := four_sum_step s m hm_lt

/-- Helper lemma: appending `.erase [idx]` preserves validity and bounds term space by `pcrTermSpace π`. -/
private theorem pcrSpaceProof_normalized_trace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : PCRSpaceProof F cnf) :
    ∃ (steps : List (PCRSpaceStep F n)) (p_end : SparsePoly F (2 * n)),
      pcrSpaceValid cnf [] steps ∧
      pcrTraceTermSpace [] steps ≤ pcrTermSpace π ∧
      pcrSpaceRun [] steps = [p_end] ∧
      sparsePolyToMvPoly p_end = 1 ∧
      1 ≤ pcrTermSpace π := by
  obtain ⟨p_end, hp_mem, hp_one⟩ := π.derives_one
  obtain ⟨idx, hidx, hp_get⟩ := List.mem_iff_getElem.mp hp_mem
  let er : PCRSpaceStep F n := PCRSpaceStep.erase [idx]
  let steps := π.steps ++ [er]
  have hv_er : pcrSpaceValid cnf (pcrSpaceRun [] π.steps) [er] := by
    simp only [pcrSpaceValid, PCRSpaceStep.Valid, er]
    refine ⟨⟨List.nodup_singleton idx, fun i hi => ?_⟩, trivial⟩
    obtain rfl := List.mem_singleton.mp hi
    exact hidx
  have hv : pcrSpaceValid cnf [] steps :=
    (pcrSpaceValid_append cnf [] π.steps [er]).mpr ⟨π.valid, hv_er⟩
  have hrun : pcrSpaceRun [] steps = [p_end] := by
    rw [pcrSpaceRun_append]
    simp only [pcrSpaceRun, PCRSpaceStep.next, er, List.map_cons, List.map_nil]
    have hget : (pcrSpaceRun [] π.steps).getD idx [] = p_end := by
      dsimp only [List.getD]
      rw [List.getElem?_eq_getElem hidx, ← hp_get]
      rfl
    rw [hget]
  have h1_le : 1 ≤ pcrTermSpace π := by
    have hrun_mem : pcrSpaceRun [] π.steps ∈ pcrSpaceTrace [] π.steps := by
      rw [← pcrSpaceTrace_getElem_last π.steps []]
      exact List.getElem_mem _
    have hle := gkt_mem_le_foldl_max cfgPCRTermSpace hrun_mem 0
    have h1_cfg : 1 ≤ cfgPCRTermSpace (pcrSpaceRun [] π.steps) := by
      rw [cfgPCRTermSpace_eq_card_cfgTerms]
      apply Finset.card_pos.mpr
      refine ⟨∅, pcrPolyTerms_subset_cfgTerms hp_mem ?_⟩
      simp only [pcrPolyTerms, pcrPolyMonomials, hp_one, MvPolynomial.support_one,
        Finset.image_singleton, Finsupp.support_zero, Finset.mem_singleton]
    exact le_trans h1_cfg hle
  have hspace : pcrTraceTermSpace [] steps ≤ pcrTermSpace π := by
    apply pcrTraceTermSpace_le
    intro m hm
    rcases mem_pcrSpaceTrace_append [] π.steps [er] hm with hL | hR
    · exact gkt_mem_le_foldl_max cfgPCRTermSpace hL 0
    · simp only [pcrSpaceTrace, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · have hrun_mem : pcrSpaceRun [] π.steps ∈ pcrSpaceTrace [] π.steps := by
          rw [← pcrSpaceTrace_getElem_last π.steps []]
          exact List.getElem_mem _
        exact gkt_mem_le_foldl_max cfgPCRTermSpace hrun_mem 0
      · have hnext : er.next (pcrSpaceRun [] π.steps) = [p_end] := by
          simpa [steps, pcrSpaceRun_append, pcrSpaceRun] using hrun
        rw [hnext]
        have hsub : cfgTerms [p_end] ⊆ cfgTerms (pcrSpaceRun [] π.steps) := by
          intro t ht
          simp only [cfgTerms, List.foldr_cons, List.foldr_nil, Finset.union_empty] at ht
          exact pcrPolyTerms_subset_cfgTerms hp_mem ht
        have hle1 : cfgPCRTermSpace [p_end] ≤ cfgPCRTermSpace (pcrSpaceRun [] π.steps) := by
          rw [cfgPCRTermSpace_eq_card_cfgTerms, cfgPCRTermSpace_eq_card_cfgTerms]
          exact Finset.card_le_card hsub
        have hrun_mem : pcrSpaceRun [] π.steps ∈ pcrSpaceTrace [] π.steps := by
          rw [← pcrSpaceTrace_getElem_last π.steps []]
          exact List.getElem_mem _
        exact le_trans hle1 (gkt_mem_le_foldl_max cfgPCRTermSpace hrun_mem 0)
  exact ⟨steps, p_end, hv, hspace, hrun, hp_one, h1_le⟩

/-- **GKT25 Main Theorem (`pcrTermSpace` → `DAGResProof.width`):**
Over EVERY field `[Field F]`, if a `k`-CNF `cnf` (`cnfWidth cnf ≤ k`) admits a `PCRSpaceProof F cnf`
of term space `pcrTermSpace π ≤ s`, then `cnf` admits a `DAGResProof cnf` of width
`≤ 2 * s * (s + 1) + k`. -/
theorem pcr_term_space_bounds_res_width (F : Type) [Field F] {n : Nat} {cnf : CNF n} (k s : Nat)
    (hk : cnfWidth cnf ≤ k) (π : PCRSpaceProof F cnf) (hs : pcrTermSpace π ≤ s) :
    ∃ π_res : DAGResProof cnf, π_res.width ≤ 2 * s * (s + 1) + k := by
  by_cases hlow : cnfWidth cnf ≤ 1
  · obtain ⟨π_res, hw⟩ := dagRes_of_cnfWidth_le_one (pcrSpace_sound π) hlow
    exact ⟨π_res, by omega⟩
  · have hk2 : 2 ≤ cnfWidth cnf := by omega
    have hk1 : 1 ≤ k := by omega
    let W := 2 * s * (s + 1) + k
    have hkW : cnfWidth cnf ≤ W := le_trans hk (Nat.le_add_left k _)
    rcases ad_or_dagRes_of_cnfWidth_le hkW with hres | hfam
    · exact hres
    · obtain ⟨ℋ⟩ := hfam
      exfalso
      obtain ⟨steps, p_end, hv, hspace, hrun, hp1, _⟩ := pcrSpaceProof_normalized_trace π
      have hs_steps : pcrTraceTermSpace [] steps ≤ s := le_trans hspace hs
      obtain ⟨α, i, j, hi, hj, hij, hα, hfi, hfj, hguar, hcard⟩ :=
        gkt_interval_invariant ℋ hk hk1 (Nat.le_refl W) steps hv hs_steps
          ⟨p_end, hrun, hp1⟩ s (Nat.le_refl s)
      let tr := pcrSpaceTrace ([] : List (SparsePoly F (2 * n))) steps
      change forcesCfg ℋ α (tr[i]'hi) at hfi
      change forcesNotCfg ℋ α (tr[j]'hj) at hfj
      change ∀ ℓ (hℓ : ℓ < tr.length), i ≤ ℓ → ℓ ≤ j → guarantees ℋ α s (tr[ℓ]'hℓ) at hguar
      have htr_len : tr.length = steps.length + 1 := pcrSpaceTrace_length [] steps
      have hj_le_steps : j ≤ steps.length := by rw [htr_len] at hj; omega
      have hcard_W : paCard α + max 1 k < W + 1 := by
        rw [four_sum_total s] at hcard
        rw [Nat.max_eq_right hk1]
        dsimp only [W]
        omega
      have hforces_all : ∀ d : Nat, i + d ≤ j →
          ∃ hlt : i + d < tr.length, forcesCfg ℋ α (tr[i + d]'hlt) := by
        intro d
        induction d with
        | zero =>
            intro _
            exact ⟨hi, hfi⟩
        | succ d ih =>
            intro hle
            obtain ⟨hlt_d, hf_d⟩ := ih (Nat.le_trans (Nat.le_succ (i + d)) hle)
            have hlt_s : i + d + 1 < tr.length := Nat.lt_of_le_of_lt hle hj
            have hd_steps : i + d < steps.length := Nat.lt_of_lt_of_le hle hj_le_steps
            have hguar_s : guarantees ℋ α s (tr[i + d + 1]'hlt_s) :=
              hguar (i + d + 1) hlt_s (by omega) hle
            have hle_s : (nzTerms (tr[i + d + 1]'hlt_s) α).card ≤ s := by
              have hsp : cfgPCRTermSpace (tr[i + d + 1]'hlt_s) ≤ s :=
                le_trans (gkt_mem_le_foldl_max cfgPCRTermSpace (List.getElem_mem hlt_s) 0) hs_steps
              exact le_trans (card_nzTerms_le_cfgPCRTermSpace _ α) hsp
            have hge_s : s ≤ (nzTerms (tr[i + d + 1]'hlt_s) α).card := hguar_s α hα (paSub_refl α)
            have hnz_eq : (nzTerms (tr[i + d + 1]'hlt_s) α).card = s := by omega
            have hdec_s := decidesCfg_of_card_nz_eq_of_guarantees ℋ hα hnz_eq hguar_s
            obtain ⟨hs_val, hs_next⟩ := pcrSpaceTrace_step_spec steps [] hv (i + d) hd_steps
            refine ⟨hlt_s, ?_⟩
            rcases decidesCfg_forces_or_forcesNot ℋ α (tr[i + d + 1]'hlt_s) hdec_s with h1 | h2
            · exact h1
            · exfalso
              change tr[i + d + 1]'hlt_s = (steps[i + d]'hd_steps).next (tr[i + d]'hlt_d) at hs_next
              rw [hs_next] at h2
              exact pcrStep_no_flip ℋ hk hs_val hα hcard_W hf_d h2
      obtain ⟨hlt_j, hfj_ok⟩ := hforces_all (j - i) (by omega)
      have heq_j : i + (j - i) = j := by omega
      have hfj_eq : forcesCfg ℋ α (tr[j]'hj) := by
        simpa [heq_j] using hfj_ok
      exact forcesCfg_not_forcesNotCfg ℋ α _ hfj_eq hfj

/-- **GKT25 Main Theorem (`pcrMonomialSpace` → `DAGResProof.width`):**
Since `pcrTermSpace π ≤ pcrMonomialSpace π`, any `k`-CNF `cnf` (`cnfWidth cnf ≤ k`) with a
`PCRSpaceProof F cnf` of monomial space `≤ s` over any `[Field F]` admits a `DAGResProof cnf`
of width `≤ 2 * s * (s + 1) + k`. -/
theorem pcr_monomial_space_bounds_res_width (F : Type) [Field F] {n : Nat} {cnf : CNF n} (k s : Nat)
    (hk : cnfWidth cnf ≤ k) (π : PCRSpaceProof F cnf) (hs : pcrMonomialSpace π ≤ s) :
    ∃ π_res : DAGResProof cnf, π_res.width ≤ 2 * s * (s + 1) + k :=
  pcr_term_space_bounds_res_width F k s hk π (le_trans (pcrTermSpace_le_pcrMonomialSpace π) hs)

/-- Contrapositive width-to-`PCR`-space lower bound (`GKT25 Corollary`): if every `DAGResProof cnf`
has width `> 2 * s * (s + 1) + k` (`cnfWidth cnf ≤ k`), then every `PCRSpaceProof F cnf` over
any `[Field F]` requires `s < pcrTermSpace π` and `s < pcrMonomialSpace π`. -/
theorem res_width_gt_implies_pcr_monomial_space_gt (F : Type) [Field F] {n : Nat} {cnf : CNF n}
    (k s : Nat) (hk : cnfWidth cnf ≤ k)
    (hw : ∀ π_res : DAGResProof cnf, 2 * s * (s + 1) + k < π_res.width)
    (π : PCRSpaceProof F cnf) :
    s < pcrTermSpace π ∧ s < pcrMonomialSpace π := by
  have h1 : s < pcrTermSpace π := by
    by_contra hle
    have hsp : pcrTermSpace π ≤ s := by omega
    obtain ⟨π_res, hres⟩ := pcr_term_space_bounds_res_width F k s hk π hsp
    have hgt := hw π_res
    omega
  exact ⟨h1, Nat.lt_of_lt_of_le h1 (pcrTermSpace_le_pcrMonomialSpace π)⟩

/-! ## Section 4: Bonacina's Quadratic Total Space Lower Bound (`GKT25 Theorem 3.4 / Corollary 3.5`) -/

/-- `resSpaceTrace` length equals `steps.length + 1`. -/
private theorem resSpaceTrace_length {n : Nat} (cfg : List (Clause n))
    (steps : List (ResSpaceStep n)) :
    (resSpaceTrace cfg steps).length = steps.length + 1 := by
  induction steps generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [resSpaceTrace, List.length_cons, ih]

/-- Indexing at `0` in `resSpaceTrace` yields `cfg`. -/
private theorem resSpaceTrace_getElem_zero {n : Nat} (cfg : List (Clause n))
    (steps : List (ResSpaceStep n)) :
    let tr := resSpaceTrace cfg steps
    tr[0]'(by rw [resSpaceTrace_length]; omega) = cfg := by
  cases steps <;> rfl

/-- Indexing at `steps.length` in `resSpaceTrace` yields `resSpaceRun cfg steps`. -/
private theorem resSpaceTrace_getElem_last {n : Nat} :
    ∀ (steps : List (ResSpaceStep n)) (cfg : List (Clause n)),
      let tr := resSpaceTrace cfg steps
      tr[steps.length]'(by rw [resSpaceTrace_length]; omega) = resSpaceRun cfg steps := by
  intro steps
  induction steps with
  | nil => intro cfg; rfl
  | cons s ss ih =>
      intro cfg
      simp only [resSpaceTrace, List.length_cons, List.getElem_cons_succ, resSpaceRun]
      exact ih (s.next cfg)

/-- Consecutive configurations in `resSpaceTrace` along a valid trace satisfy `.isValid` and `.next`. -/
private theorem resSpaceTrace_step_spec {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (ResSpaceStep n)) (cfg : List (Clause n)),
      resSpaceValid cnf cfg steps = true →
      ∀ (ℓ : Nat) (hℓ : ℓ < steps.length),
        let tr := resSpaceTrace cfg steps
        (steps[ℓ]'hℓ).isValid cnf (tr[ℓ]'(by rw [resSpaceTrace_length]; omega)) = true ∧
        tr[ℓ + 1]'(by rw [resSpaceTrace_length]; omega) =
          (steps[ℓ]'hℓ).next (tr[ℓ]'(by rw [resSpaceTrace_length]; omega)) := by
  intro steps
  induction steps with
  | nil => intro _ _ ℓ hℓ; cases hℓ
  | cons s ss ih =>
      intro cfg hv ℓ hℓ
      simp only [resSpaceValid, Bool.and_eq_true] at hv
      cases ℓ with
      | zero =>
          refine ⟨?_, ?_⟩
          · simp only [List.getElem_cons_zero, resSpaceTrace]; exact hv.1
          · dsimp only [resSpaceTrace]
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            exact resSpaceTrace_getElem_zero (s.next cfg) ss
      | succ ℓ' =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hℓ
          simp only [List.getElem_cons_succ, resSpaceTrace]
          exact ih (s.next cfg) hv.2 ℓ' hℓ

/-- If `cfgResTotalSpace cfg = 0`, then every clause `c ∈ cfg` is `[]`. -/
private theorem eq_nil_of_cfgResTotalSpace_eq_zero {n : Nat} {cfg : List (Clause n)}
    (h0 : cfgResTotalSpace cfg = 0) {c : Clause n} (hc : c ∈ cfg) : c = [] := by
  classical
  dsimp only [cfgResTotalSpace] at h0
  have hmem : clauseSet c ∈ (cfg.map clauseSet).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hsum := Finset.sum_eq_zero_iff.mp h0 (clauseSet c) hmem
  have hempty : clauseSet c = ∅ := Finset.card_eq_zero.mp hsum
  cases hcl : c with
  | nil => rfl
  | cons l ls =>
      exfalso
      have hl : l ∈ clauseSet c := by simp [clauseSet, hcl]
      rw [hempty] at hl
      cases hl

/-- Any `ResSpaceProof` of total space `0` forces `[] ∈ cnf`. -/
private theorem mem_cnf_of_resTotalSpace_zero {n : Nat} {cnf : CNF n} :
    ∀ (cfg : List (Clause n)) (steps : List (ResSpaceStep n)),
      (∀ c ∈ cfg, c = [] ∧ [] ∈ cnf) →
      resSpaceValid cnf cfg steps = true →
      resTraceTotalSpace cfg steps = 0 →
      ∀ c ∈ resSpaceRun cfg steps, c = [] ∧ [] ∈ cnf := by
  intro cfg steps
  induction steps generalizing cfg with
  | nil => intro h _ _; exact h
  | cons s ss ih =>
      intro hcfg hv htot
      simp only [resSpaceValid, Bool.and_eq_true] at hv
      have hnext0 : cfgResTotalSpace (s.next cfg) = 0 := by
        have hmem : s.next cfg ∈ resSpaceTrace cfg (s :: ss) := by
          simp only [resSpaceTrace]
          exact List.mem_cons_of_mem cfg (by cases ss <;> simp [resSpaceTrace])
        have hle := gkt_mem_le_foldl_max cfgResTotalSpace hmem 0
        change cfgResTotalSpace (s.next cfg) ≤ resTraceTotalSpace cfg (s :: ss) at hle
        omega
      have hss0 : resTraceTotalSpace (s.next cfg) ss = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply resTraceTotalSpace_le
        intro m hm
        have hm' : m ∈ resSpaceTrace cfg (s :: ss) := List.mem_cons_of_mem cfg hm
        have hle := gkt_mem_le_foldl_max cfgResTotalSpace hm' 0
        change cfgResTotalSpace m ≤ resTraceTotalSpace cfg (s :: ss) at hle
        omega
      refine ih (s.next cfg) (fun c hc => ?_) hv.2 hss0
      cases s with
      | axiomClause c₀ =>
          have hc₀_cnf : c₀ ∈ cnf := of_decide_eq_true hv.1
          have hc₀_nil : c₀ = [] := eq_nil_of_cfgResTotalSpace_eq_zero hnext0
            (by simp [ResSpaceStep.next])
          rcases List.mem_append.mp hc with h1 | h2
          · exact hcfg c h1
          · obtain rfl := List.mem_singleton.mp h2
            rw [hc₀_nil] at hc₀_cnf
            exact ⟨hc₀_nil, hc₀_cnf⟩
      | weaken idx c₀ =>
          dsimp only [ResSpaceStep.isValid] at hv
          rcases hget : cfg[idx]? with _ | d
          · rw [hget] at hv; cases hv.1
          · have hd_cnf : [] ∈ cnf := (hcfg d (List.mem_of_getElem? hget)).2
            have hc_nil : c = [] := eq_nil_of_cfgResTotalSpace_eq_zero hnext0 hc
            exact ⟨hc_nil, hd_cnf⟩
      | resolve v iL iR c₀ =>
          dsimp only [ResSpaceStep.isValid] at hv
          rcases hL : cfg[iL]? with _ | cL
          · rw [hL] at hv; cases hv.1
          · rcases hR : cfg[iR]? with _ | cR
            · rw [hL, hR] at hv; cases hv.1
            · exfalso
              rw [hL, hR] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
              have hcL_nil := (hcfg cL (List.mem_of_getElem? hL)).1
              rw [hcL_nil] at hv
              cases hv.1.1.1.1
      | erase keep =>
          dsimp only [ResSpaceStep.isValid] at hv
          have hk_lt : ∀ i ∈ keep, i < cfg.length := fun i hi =>
            of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hv.1).2 i hi)
          dsimp only [ResSpaceStep.next] at hc
          rw [List.mem_map] at hc
          obtain ⟨i, hi, rfl⟩ := hc
          have hlt := hk_lt i hi
          have hget : cfg.getD i [] = cfg[i] := by
            dsimp only [List.getD]
            rw [List.getElem?_eq_getElem hlt]
            rfl
          rw [hget]
          exact hcfg _ (List.getElem_mem hlt)

/-- Quadratic denominator inequality: `d ^ 2 / 8 < (d / 4 + 1) * (d / 2 + 1)` for every `d : Nat`. -/
private theorem div_eight_lt_quartic_prod (d : Nat) :
    d ^ 2 / 8 < (d / 4 + 1) * (d / 2 + 1) := by
  have h1 : d + 1 ≤ 4 * (d / 4 + 1) := by omega
  have h2 : d + 1 ≤ 2 * (d / 2 + 1) := by omega
  have hmul : (d + 1) * (d + 1) ≤ (4 * (d / 4 + 1)) * (2 * (d / 2 + 1)) :=
    Nat.mul_le_mul h1 h2
  have h8 : 8 * ((d / 4 + 1) * (d / 2 + 1)) = (4 * (d / 4 + 1)) * (2 * (d / 2 + 1)) := by ring
  have hlt : d ^ 2 < 8 * ((d / 4 + 1) * (d / 2 + 1)) := by
    have hsq : d ^ 2 = d * d := Nat.pow_two d
    nlinarith
  exact Nat.div_lt_of_lt_mul hlt

/-- Partial assignment `α` satisfies clause `c` iff some literal of `c` is set true by `α`. -/
private def paSatisfies {n : Nat} (α : PartialAssign n) (c : Clause n) : Prop :=
  ∃ l ∈ c, α l.var = some l.sign

/-- `paSatisfies` is monotone under partial-assignment extension `paSub α β`. -/
private theorem paSatisfies_mono {n : Nat} {α β : PartialAssign n} (hsub : paSub α β)
    {c : Clause n} (hs : paSatisfies α c) : paSatisfies β c := by
  obtain ⟨l, hl, hv⟩ := hs
  exact ⟨l, hl, hsub l.var l.sign hv⟩

/-- If `paSatisfies α c` fails and `α` sets every variable of `c`, then `paFalsifies α c`. -/
private theorem paFalsifies_of_all_set_not_paSatisfies {n : Nat} {α : PartialAssign n} {c : Clause n}
    (hset : ∀ l ∈ c, (α l.var).isSome) (hns : ¬ paSatisfies α c) : paFalsifies α c := by
  intro l hl
  have hs := hset l hl
  rw [Option.isSome_iff_exists] at hs
  obtain ⟨b, hb⟩ := hs
  have hne : b ≠ l.sign := fun heq => hns ⟨l, hl, heq ▸ hb⟩
  have hnot : b = !l.sign := by cases hb1 : b <;> cases hl1 : l.sign <;> simp_all
  exact hnot ▸ hb

/-- **Bonacina's Quadratic Total Space Lower Bound (`GKT25 Theorem 3.4 / Corollary 3.5`):**
If `cnfWidth cnf ≤ k`, `k ≤ w`, and every `DAGResProof cnf` has width `≥ w`, then every
`ResSpaceProof cnf` requires total literal space `resTotalSpace π ≥ (w - k) ^ 2 / 8`. -/
theorem res_total_space_quadratic_in_width {n : Nat} {cnf : CNF n} (k w : Nat)
    (hk : cnfWidth cnf ≤ k) (hkw : k ≤ w) (hw : ∀ π : DAGResProof cnf, w ≤ π.width)
    (π : ResSpaceProof cnf) :
    (w - k) ^ 2 / 8 ≤ resTotalSpace π := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨π_dag, hwid⟩ := dagRes_of_cnfWidth_le_one (resSpace_sound π) (by omega)
    have hle := hw π_dag
    have hw0 : w = 0 := by omega
    simp [hw0]
  · have hk1 : 1 ≤ k := by omega
    by_cases hsmall : w - k ≤ 2
    · have h0 : (w - k) ^ 2 / 8 = 0 := by
        have hlt : (w - k) ^ 2 < 8 := by nlinarith
        exact Nat.div_eq_of_lt hlt
      rw [h0]
      exact Nat.zero_le _
    · by_cases hthree : w - k = 3
      · rw [hthree]
        have h1 : 3 ^ 2 / 8 = 1 := rfl
        rw [h1]
        by_contra hlt
        have h0 : resTotalSpace π = 0 := by omega
        have hnil_cnf : [] ∈ cnf :=
          (mem_cnf_of_resTotalSpace_zero [] π.steps (fun _ h => by cases h) π.valid h0 [] π.derives_nil).2
        let π_dag : DAGResProof cnf := {
          steps := [DAGResStep.axiomClause []]
          valid := by simp [dagStepsValid, DAGResStep.isValid, hnil_cnf]
          nonempty := by simp
          last_nil := rfl
        }
        have hwid : π_dag.width ≤ 0 := dagStepsWidth_le_of_all fun s hs => by
          obtain rfl := List.mem_singleton.mp hs; rfl
        have hge := hw π_dag
        omega
      · have hd4 : 4 ≤ w - k := by omega
        let d := w - k
        let m := d / 4
        let s := d / 2
        let W := w - 1
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hW_succ : W + 1 = w := by dsimp only [W]; omega
        have hkW : cnfWidth cnf ≤ W := by dsimp only [W]; omega
        have hno_dag : ¬ ∃ π_dag : DAGResProof cnf, π_dag.width ≤ W := by
          rintro ⟨π_dag, hwid⟩
          have := hw π_dag
          omega
        rcases ad_or_dagRes_of_cnfWidth_le hkW with hyes | hfam
        · exact False.elim (hno_dag hyes)
        · obtain ⟨ℋ₀⟩ := hfam
          have ℋ : ADFamily n w cnf := hW_succ ▸ ℋ₀
          by_contra htot_lt
          have htot_bound : resTotalSpace π < (m + 1) * (s + 1) :=
            lt_trans (Nat.lt_of_not_ge htot_lt) (div_eight_lt_quartic_prod d)
          let tr := resSpaceTrace ([] : List (Clause n)) π.steps
          have htr_len : tr.length = π.steps.length + 1 := resSpaceTrace_length [] π.steps
          have hwide_cnt : ∀ ℓ (hℓ : ℓ < tr.length),
              ((tr[ℓ]'hℓ).map clauseSet |>.toFinset |>.filter (fun S => m < S.card)).card ≤ s := by
            intro ℓ hℓ
            let wide := (tr[ℓ]'hℓ).map clauseSet |>.toFinset |>.filter (fun S => m < S.card)
            have hmul : wide.card * (m + 1) ≤ ∑ S ∈ wide, S.card := by
              calc
                wide.card * (m + 1) = ∑ _ ∈ wide, (m + 1) := by simp [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ S ∈ wide, S.card := Finset.sum_le_sum fun S hS =>
                    (Finset.mem_filter.mp hS).2
            have hsum_le : ∑ S ∈ wide, S.card ≤ cfgResTotalSpace (tr[ℓ]'hℓ) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            have hcfg_le := cfgResTotalSpace_le_resTotalSpace π (List.getElem_mem hℓ)
            have htot_m : wide.card * (m + 1) < (s + 1) * (m + 1) := by
              calc
                wide.card * (m + 1) ≤ cfgResTotalSpace (tr[ℓ]'hℓ) := le_trans hmul hsum_le
                _ ≤ resTotalSpace π := hcfg_le
                _ < (m + 1) * (s + 1) := htot_bound
                _ = (s + 1) * (m + 1) := Nat.mul_comm _ _
            have hlt_s : wide.card < s + 1 := Nat.lt_of_mul_lt_mul_right htot_m
            exact Nat.le_of_lt_succ hlt_s
          let narrowBad := (Finset.range tr.length).filter fun ℓ =>
            ∃ hℓ : ℓ < tr.length, ∃ C ∈ tr[ℓ]'hℓ, clauseWidth C ≤ m ∧
              ∃ α : PartialAssign n, ℋ.mem α ∧ paFalsifies α C
          have hT_lt : π.steps.length < tr.length := by rw [htr_len]; omega
          have hT_bad : π.steps.length ∈ narrowBad := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hT_lt, hT_lt, [], ?_, Nat.zero_le m,
              emptyAssign n, ℋ.empty_mem, fun _ h => by cases h⟩
            rw [resSpaceTrace_getElem_last π.steps []]
            exact π.derives_nil
          let j := narrowBad.min' ⟨π.steps.length, hT_bad⟩
          have hj_mem : j ∈ narrowBad := Finset.min'_mem narrowBad ⟨π.steps.length, hT_bad⟩
          obtain ⟨hj_lt, C, hC_mem, hC_wid, α_raw, hα_raw, hC_fals⟩ := (Finset.mem_filter.mp hj_mem).2
          let vsC := (dedupLits C).map Lit.var
          let α := restrictToVars α_raw vsC
          have hα : ℋ.mem α := ℋ.sub_closed hα_raw (restrictToVars_paSub α_raw vsC)
          have hα_card : paCard α ≤ m := by
            have h1 : paCard α ≤ vsC.length := paCard_restrictToVars_le α_raw vsC
            have h2 : vsC.length = clauseWidth C := by
              dsimp only [vsC, clauseWidth]
              exact List.length_map _
            omega
          have hα_fals : paFalsifies α C := fun l hl => by
            dsimp only [α, restrictToVars]
            have hm : l.var ∈ vsC := List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
            simp only [hm, ↓reduceIte]
            exact hC_fals l hl
          have hj_pos : 0 < j := by
            by_contra h0
            have heq : j = 0 := by omega
            have h0lt : 0 < tr.length := by rw [htr_len]; omega
            have hC0 : C ∈ tr[0]'h0lt := by simpa [heq] using hC_mem
            rw [resSpaceTrace_getElem_zero [] π.steps] at hC0
            cases hC0
          have hj_steps : j - 1 < π.steps.length := by rw [htr_len] at hj_lt; omega
          have hj1_lt : j - 1 < tr.length := by omega
          obtain ⟨hsj_val, hsj_next⟩ := resSpaceTrace_step_spec π.steps [] π.valid (j - 1) hj_steps
          have htr_j : tr[j]'hj_lt = (π.steps[j - 1]'hj_steps).next (tr[j - 1]'hj1_lt) := by
            have heq : (j - 1) + 1 = j := by omega
            simpa [heq] using hsj_next
          have hj_min : ∀ ℓ (hℓ : ℓ < tr.length), ℓ < j → ∀ D ∈ tr[ℓ]'hℓ, clauseWidth D ≤ m →
              ∀ γ, ℋ.mem γ → ¬ paFalsifies γ D := by
            intro ℓ hℓ hℓj D hD hDm γ hγ hDfals
            have hmem : ℓ ∈ narrowBad := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hℓ, hℓ, D, hD, hDm, γ, hγ, hDfals⟩
            have hle := Finset.min'_le narrowBad ℓ hmem
            change j ≤ ℓ at hle
            omega
          let trj := tr[j - 1]'hj1_lt
          have hex_wide_fals : ∃ (α₀ : PartialAssign n) (G : Clause n),
              ℋ.mem α₀ ∧ paCard α₀ ≤ m + 1 ∧ G ∈ trj ∧
              m < clauseWidth G ∧ paFalsifies α₀ G := by
            rw [htr_j] at hC_mem
            cases hst : π.steps[j - 1]'hj_steps with
            | axiomClause c₀ =>
                rw [hst] at hsj_val hC_mem
                rcases List.mem_append.mp hC_mem with h1 | h2
                · exact False.elim (hj_min (j - 1) hj1_lt (by omega) C h1 hC_wid α hα hα_fals)
                · obtain rfl := List.mem_singleton.mp h2
                  exact False.elim (ℋ.no_falsified_clause hα C (of_decide_eq_true hsj_val) hα_fals)
            | weaken idx c₀ =>
                rw [hst] at hsj_val hC_mem
                rcases List.mem_append.mp hC_mem with h1 | h2
                · exact False.elim (hj_min (j - 1) hj1_lt (by omega) C h1 hC_wid α hα hα_fals)
                · obtain rfl := List.mem_singleton.mp h2
                  dsimp only [ResSpaceStep.isValid] at hsj_val
                  change (match trj[idx]? with
                    | none => false
                    | some c₀ => c₀.all fun lt => decide (lt ∈ C)) = true at hsj_val
                  rcases hget : trj[idx]? with _ | D₀
                  · rw [hget] at hsj_val; cases hsj_val
                  · rw [hget] at hsj_val
                    have hsub : ∀ lt ∈ D₀, lt ∈ C := fun lt hlt =>
                      of_decide_eq_true (List.all_eq_true.mp hsj_val lt hlt)
                    have hDm : clauseWidth D₀ ≤ m := le_trans (clauseWidth_subset_le hsub) hC_wid
                    have hDf : paFalsifies α D₀ := fun lt hlt => hα_fals lt (hsub lt hlt)
                    exact False.elim (hj_min (j - 1) hj1_lt (by omega) D₀
                      (List.mem_of_getElem? hget) hDm α hα hDf)
            | erase keep =>
                rw [hst] at hsj_val hC_mem
                dsimp only [ResSpaceStep.isValid] at hsj_val
                have hk_lt : ∀ i ∈ keep, i < trj.length := fun i hi =>
                  of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hsj_val).2 i hi)
                dsimp only [ResSpaceStep.next] at hC_mem
                rw [List.mem_map] at hC_mem
                obtain ⟨idx, hidx, rfl⟩ := hC_mem
                have hlt := hk_lt idx hidx
                have hget : trj.getD idx [] = trj[idx] := by
                  dsimp only [List.getD]
                  rw [List.getElem?_eq_getElem hlt]
                  rfl
                rw [hget] at hC_wid hα_fals
                exact False.elim (hj_min (j - 1) hj1_lt (by omega) _
                  (List.getElem_mem hlt) hC_wid α hα hα_fals)
            | resolve v iL iR c₀ =>
                rw [hst] at hsj_val hC_mem
                rcases List.mem_append.mp hC_mem with h1 | h2
                · exact False.elim (hj_min (j - 1) hj1_lt (by omega) C h1 hC_wid α hα hα_fals)
                · obtain rfl := List.mem_singleton.mp h2
                  dsimp only [ResSpaceStep.isValid] at hsj_val
                  change (match trj[iL]?, trj[iR]? with | some cL, some cR => _ | _, _ => false) = true at hsj_val
                  rcases hL : trj[iL]? with _ | cL
                  · rw [hL] at hsj_val; cases hsj_val
                  · rcases hR : trj[iR]? with _ | cR
                    · rw [hL, hR] at hsj_val; cases hsj_val
                    · rw [hL, hR] at hsj_val
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hsj_val
                      obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hsj_val
                      have hα_lt_w : paCard α < w := by
                        dsimp only [m, d] at hα_card
                        have hle_m : m ≤ d / 4 := Nat.le_refl _
                        omega
                      obtain ⟨α₁, hα₁, hsub_α1, hv1⟩ := ℋ.extend_var hα hα_lt_w v
                      let α₀ := extendRestrictToVars α α₁ [v]
                      have hα₀ : ℋ.mem α₀ := ℋ.sub_closed hα₁ (extendRestrictToVars_paSub α α₁ [v])
                      have hsub_α0 : paSub α α₀ := paSub_extendRestrictToVars [v] hsub_α1
                      have hcard_α0 : paCard α₀ ≤ m + 1 := by
                        have hlen1 : ([v] : List (Fin n)).length = 1 := rfl
                        have hle1 := paCard_extendRestrictToVars_le α α₁ [v]
                        rw [hlen1] at hle1
                        exact le_trans hle1 (Nat.add_le_add_right hα_card 1)
                      have hv0 : (α₀ v).isSome := by
                        dsimp only [α₀, extendRestrictToVars]
                        have hmv : v ∈ [v] := List.mem_cons_self
                        simp only [hmv, or_true, ↓reduceIte]
                        exact hv1
                      rw [Option.isSome_iff_exists] at hv0
                      obtain ⟨b, hb⟩ := hv0
                      cases b with
                      | true =>
                          have hR_fals : paFalsifies α₀ cR := by
                            intro lt hlt
                            rcases hsubR lt hlt with rfl | hin
                            · exact hb
                            · exact hsub_α0 lt.var (!lt.sign) (hα_fals lt hin)
                          have hR_wide : m < clauseWidth cR := by
                            by_contra hnm
                            exact hj_min (j - 1) hj1_lt (by omega) cR (List.mem_of_getElem? hR)
                              (by omega) α₀ hα₀ hR_fals
                          exact ⟨α₀, cR, hα₀, hcard_α0, List.mem_of_getElem? hR, hR_wide, hR_fals⟩
                      | false =>
                          have hL_fals : paFalsifies α₀ cL := by
                            intro lt hlt
                            rcases hsubL lt hlt with rfl | hin
                            · exact hb
                            · exact hsub_α0 lt.var (!lt.sign) (hα_fals lt hin)
                          have hL_wide : m < clauseWidth cL := by
                            by_contra hnm
                            exact hj_min (j - 1) hj1_lt (by omega) cL (List.mem_of_getElem? hL)
                              (by omega) α₀ hα₀ hL_fals
                          exact ⟨α₀, cL, hα₀, hcard_α0, List.mem_of_getElem? hL, hL_wide, hL_fals⟩
          obtain ⟨α₀, G, hα₀, hcard_α₀, hG_mem, hG_wide, hG_fals⟩ := hex_wide_fals
          let goodWide := (Finset.range j).filter fun i =>
            ∃ hi : i < tr.length, ∃ β : PartialAssign n,
              ℋ.mem β ∧ paSub α₀ β ∧ ∀ D ∈ tr[i]'hi, m < clauseWidth D → paSatisfies β D
          have h0_lt : 0 < tr.length := by rw [htr_len]; omega
          have h0_good : 0 ∈ goodWide := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_pos, h0_lt, α₀, hα₀, paSub_refl α₀, ?_⟩
            intro D hD _
            rw [resSpaceTrace_getElem_zero [] π.steps] at hD
            cases hD
          let i := goodWide.max' ⟨0, h0_good⟩
          have hi_mem : i ∈ goodWide := Finset.max'_mem goodWide ⟨0, h0_good⟩
          have hi_lt_j : i < j := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
          obtain ⟨hi_lt, β, hβ, hsub_α0β, hsat_wide⟩ := (Finset.mem_filter.mp hi_mem).2
          have hi_ne_j1 : i ≠ j - 1 := by
            intro heq
            have hG_mem_i : G ∈ tr[i]'hi_lt := by simpa [heq] using hG_mem
            have hG_sat := hsat_wide G hG_mem_i hG_wide
            obtain ⟨l, hl, hlv⟩ := hG_sat
            have h1 := hsub_α0β l.var (!l.sign) (hG_fals l hl)
            rw [hlv] at h1
            cases h2 : l.sign <;> simp_all
          have hi_lt_j1 : i + 1 < j := by omega
          have hi_steps : i < π.steps.length := by rw [htr_len] at hj_lt; omega
          have hi1_lt : i + 1 < tr.length := by omega
          -- Shrink β beyond α₀ to one satisfying variable per wide clause-set in tr[i]
          let wideSetFin := (tr[i]'hi_lt).map clauseSet |>.toFinset |>.filter (fun S => m < S.card)
          have hex_vars_wide : ∃ vs : List (Fin n), vs.length ≤ wideSetFin.card ∧
              ∀ S ∈ wideSetFin, ∀ D ∈ tr[i]'hi_lt, clauseSet D = S →
                paSatisfies (extendRestrictToVars α₀ β vs) D := by
            have hgen : ∀ (Ss : List (Finset (Lit n))), (∀ S ∈ Ss, S ∈ wideSetFin) →
                ∃ vs : List (Fin n), vs.length ≤ Ss.length ∧
                  ∀ S ∈ Ss, ∀ D ∈ tr[i]'hi_lt, clauseSet D = S →
                    paSatisfies (extendRestrictToVars α₀ β vs) D := by
              intro Ss
              induction Ss with
              | nil => intro _; exact ⟨[], Nat.le_refl 0, fun _ h => by cases h⟩
              | cons S Ss ih =>
                  intro hSs
                  have hS_in : S ∈ wideSetFin := hSs S List.mem_cons_self
                  have hS_mem : S ∈ ((tr[i]'hi_lt).map clauseSet).toFinset :=
                    (Finset.mem_filter.mp hS_in).1
                  have hS_wide : m < S.card := (Finset.mem_filter.mp hS_in).2
                  rw [List.mem_toFinset, List.mem_map] at hS_mem
                  obtain ⟨D₀, hD₀, hD₀_eq⟩ := hS_mem
                  rw [← hD₀_eq, card_clauseSet_eq_clauseWidth] at hS_wide
                  obtain ⟨l, hl, hlv⟩ := hsat_wide D₀ hD₀ hS_wide
                  obtain ⟨vs, hlen, hcov⟩ := ih fun S' hS' => hSs S' (List.mem_cons_of_mem S hS')
                  refine ⟨l.var :: vs, by simp [hlen], fun S' hS' D hD heq => ?_⟩
                  rcases List.mem_cons.mp hS' with rfl | hmem
                  · have hl_set : l ∈ clauseSet D := by
                      rw [heq, ← hD₀_eq]; exact List.mem_toFinset.mpr hl
                    have hl_D : l ∈ D := List.mem_toFinset.mp hl_set
                    refine ⟨l, hl_D, ?_⟩
                    dsimp only [extendRestrictToVars]
                    have hmv : l.var ∈ l.var :: vs := List.mem_cons_self
                    simp only [hmv, or_true, ↓reduceIte]
                    exact hlv
                  · obtain ⟨l', hl', hlv'⟩ := hcov S' hmem D hD heq
                    refine ⟨l', hl', ?_⟩
                    dsimp only [extendRestrictToVars] at hlv' ⊢
                    split_ifs at hlv' with hc
                    · have hc' : (α₀ l'.var).isSome ∨ l'.var ∈ l.var :: vs := by
                        rcases hc with h1 | h2
                        · exact Or.inl h1
                        · exact Or.inr (List.mem_cons_of_mem _ h2)
                      simp only [hc', ↓reduceIte]
                      exact hlv'
            obtain ⟨vs, hlen, hcov⟩ := hgen wideSetFin.toList fun S hS => Finset.mem_toList.mp hS
            refine ⟨vs, by simpa using hlen, fun S hS => hcov S (Finset.mem_toList.mpr hS)⟩
          obtain ⟨vs, hvs_len, hvs_cov⟩ := hex_vars_wide
          let β' := extendRestrictToVars α₀ β vs
          have hβ' : ℋ.mem β' := ℋ.sub_closed hβ (extendRestrictToVars_paSub α₀ β vs)
          have hsub_α0β' : paSub α₀ β' := paSub_extendRestrictToVars vs hsub_α0β
          have hcard_β' : paCard β' ≤ m + 1 + s := by
            have h1 : paCard β' ≤ paCard α₀ + vs.length := paCard_extendRestrictToVars_le α₀ β vs
            have h2 : wideSetFin.card ≤ s := hwide_cnt i hi_lt
            omega
          have hsat_β' : ∀ D ∈ tr[i]'hi_lt, m < clauseWidth D → paSatisfies β' D := by
            intro D hD hDw
            have hS : clauseSet D ∈ wideSetFin := by
              refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨D, hD, rfl⟩), ?_⟩
              rw [card_clauseSet_eq_clauseWidth]
              exact hDw
            exact hvs_cov (clauseSet D) hS D hD rfl
          have hno_ext_good : ∀ γ, ℋ.mem γ → paSub β' γ →
              ¬ ∀ D ∈ tr[i + 1]'hi1_lt, m < clauseWidth D → paSatisfies γ D := by
            intro γ hγ hsubγ hsatγ
            have hmem : i + 1 ∈ goodWide := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hi_lt_j1, hi1_lt, γ, hγ, paSub_trans hsub_α0β' hsubγ, hsatγ⟩
            have hle := Finset.min'_le goodWide (i + 1)
            have hle_max := Finset.le_max' goodWide (i + 1) hmem
            change i + 1 ≤ i at hle_max
            omega
          obtain ⟨hsi_val, hsi_next⟩ := resSpaceTrace_step_spec π.steps [] π.valid i hi_steps
          have htr_i1 : tr[i + 1]'hi1_lt = (π.steps[i]'hi_steps).next (tr[i]'hi_lt) := hsi_next
          have hm_s_k : m + 1 + s + k ≤ w := by
            dsimp only [m, s, d]
            omega
          have h2m_s : 2 * m + s + 1 ≤ w := by
            dsimp only [m, s, d]
            omega
          -- Helper: extend β' across narrow premise variables of D₀ ∈ tr[i] without falsifying it
          have narrow_extend_sat : ∀ (γ₀ : PartialAssign n) (D₀ : Clause n),
              ℋ.mem γ₀ → paSub β' γ₀ → paCard γ₀ + clauseWidth D₀ ≤ w →
              D₀ ∈ tr[i]'hi_lt → clauseWidth D₀ ≤ m →
              ∃ γ : PartialAssign n, ℋ.mem γ ∧ paSub γ₀ γ ∧ paSatisfies γ D₀ := by
            intro γ₀ D₀ hγ₀ hsub0 hbd hD₀ hD₀m
            let vsD := (dedupLits D₀).map Lit.var
            have hlenD : vsD.length ≤ clauseWidth D₀ := by simp [vsD, clauseWidth]
            obtain ⟨γ, hγ, hsubγ, _, hvs⟩ := ℋ.extend_vars vsD hγ₀ (by omega)
            have hnf : ¬ paFalsifies γ D₀ := hj_min i hi_lt hi_lt_j D₀ hD₀ hD₀m γ hγ
            have hset : ∀ l ∈ D₀, (γ l.var).isSome := fun l hl =>
              hvs l.var (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩)
            have hsat : paSatisfies γ D₀ := by
              by_contra hns
              exact hnf (paFalsifies_of_all_set_not_paSatisfies hset hns)
            exact ⟨γ, hγ, hsubγ, hsat⟩
          let tri := tr[i]'hi_lt
          cases hst : π.steps[i]'hi_steps with
          | erase keep =>
              apply hno_ext_good β' hβ' (paSub_refl β')
              intro D hD hDw
              rw [htr_i1, hst] at hD
              rw [hst] at hsi_val
              dsimp only [ResSpaceStep.isValid] at hsi_val
              have hk_lt : ∀ idx ∈ keep, idx < tri.length := fun idx hidx =>
                of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hsi_val).2 idx hidx)
              dsimp only [ResSpaceStep.next] at hD
              rw [List.mem_map] at hD
              obtain ⟨idx, hidx, rfl⟩ := hD
              have hlt := hk_lt idx hidx
              have hget : tri.getD idx [] = tri[idx] := by
                dsimp only [List.getD]; rw [List.getElem?_eq_getElem hlt]; rfl
              rw [hget] at hDw ⊢
              exact hsat_β' _ (List.getElem_mem hlt) hDw
          | axiomClause c₀ =>
              rw [hst] at hsi_val
              have hc₀ : c₀ ∈ cnf := of_decide_eq_true hsi_val
              have hwc₀ : clauseWidth c₀ ≤ k := le_trans (clauseWidth_le_cnfWidth hc₀) hk
              obtain ⟨l, hl, γ, hγ, hsubγ, _, hlval⟩ :=
                ℋ.extend_satisfies_clause hβ' hc₀ (by omega)
              apply hno_ext_good γ hγ hsubγ
              intro D hD hDw
              rw [htr_i1, hst] at hD
              rcases List.mem_append.mp hD with h1 | h2
              · exact paSatisfies_mono hsubγ (hsat_β' D h1 hDw)
              · obtain rfl := List.mem_singleton.mp h2
                exact ⟨l, hl, hlval⟩
          | weaken idx c₀ =>
              rw [hst] at hsi_val
              dsimp only [ResSpaceStep.isValid] at hsi_val
              change (match tri[idx]? with
                | none => false
                | some d => d.all fun lt => decide (lt ∈ c₀)) = true at hsi_val
              rcases hget : tri[idx]? with _ | D₀
              · rw [hget] at hsi_val; cases hsi_val
              · rw [hget] at hsi_val
                have hsub : ∀ lt ∈ D₀, lt ∈ c₀ := fun lt hlt =>
                  of_decide_eq_true (List.all_eq_true.mp hsi_val lt hlt)
                by_cases hwideD₀ : m < clauseWidth D₀
                · apply hno_ext_good β' hβ' (paSub_refl β')
                  intro D hD hDw
                  rw [htr_i1, hst] at hD
                  rcases List.mem_append.mp hD with h1 | h2
                  · exact hsat_β' D h1 hDw
                  · obtain rfl := List.mem_singleton.mp h2
                    obtain ⟨l, hl, hlv⟩ := hsat_β' D₀ (List.mem_of_getElem? hget) hwideD₀
                    exact ⟨l, hsub l hl, hlv⟩
                · obtain ⟨γ, hγ, hsubγ, l, hl, hlv⟩ := narrow_extend_sat β' D₀ hβ' (paSub_refl β')
                    (by omega) (List.mem_of_getElem? hget) (by omega)
                  apply hno_ext_good γ hγ hsubγ
                  intro D hD hDw
                  rw [htr_i1, hst] at hD
                  rcases List.mem_append.mp hD with h1 | h2
                  · exact paSatisfies_mono hsubγ (hsat_β' D h1 hDw)
                  · obtain rfl := List.mem_singleton.mp h2
                    exact ⟨l, hsub l hl, hlv⟩
          | resolve y iL iR c₀ =>
              rw [hst] at hsi_val
              dsimp only [ResSpaceStep.isValid] at hsi_val
              change (match tri[iL]?, tri[iR]? with | some pL, some pR => _ | _, _ => false) = true at hsi_val
              rcases hL : tri[iL]? with _ | pL
              · rw [hL] at hsi_val; cases hsi_val
              · rcases hR : tri[iR]? with _ | pR
                · rw [hL, hR] at hsi_val; cases hsi_val
                · rw [hL, hR] at hsi_val
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at hsi_val
                  obtain ⟨⟨⟨hyL, hyR⟩, hsubL⟩, hsubR⟩ := hsi_val
                  have hlt_w : paCard β' < w := by omega
                  obtain ⟨β₁, hβ₁, hsub_β1, hy1⟩ := ℋ.extend_var hβ' hlt_w y
                  let β₀ := extendRestrictToVars β' β₁ [y]
                  have hβ₀ : ℋ.mem β₀ := ℋ.sub_closed hβ₁ (extendRestrictToVars_paSub β' β₁ [y])
                  have hsub_β0 : paSub β' β₀ := paSub_extendRestrictToVars [y] hsub_β1
                  have hcard_β0 : paCard β₀ ≤ m + s + 2 := by
                    have h1 : paCard β₀ ≤ paCard β' + 1 := paCard_extendRestrictToVars_le β' β₁ [y]
                    omega
                  have hy0 : (β₀ y).isSome := by
                    dsimp only [β₀, extendRestrictToVars]
                    have hmy : y ∈ [y] := List.mem_cons_self
                    simp only [hmy, or_true, ↓reduceIte]
                    exact hy1
                  rw [Option.isSome_iff_exists] at hy0
                  obtain ⟨b, hb⟩ := hy0
                  cases b with
                  | true =>
                      -- β₀ sets y = true, falsifying ⟨y, false⟩ ∈ pR
                      by_cases hpR_wide : m < clauseWidth pR
                      · apply hno_ext_good β₀ hβ₀ hsub_β0
                        intro D hD hDw
                        rw [htr_i1, hst] at hD
                        rcases List.mem_append.mp hD with h1 | h2
                        · exact paSatisfies_mono hsub_β0 (hsat_β' D h1 hDw)
                        · obtain rfl := List.mem_singleton.mp h2
                          obtain ⟨l, hl, hlv⟩ := paSatisfies_mono hsub_β0
                            (hsat_β' pR (List.mem_of_getElem? hR) hpR_wide)
                          rcases hsubR l hl with rfl | hin
                          · rw [hb] at hlv; cases hlv
                          · exact ⟨l, hin, hlv⟩
                      · -- pR is narrow; y is already set in β₀, so ≤ m - 1 other vars remain
                        let fltR := (dedupLits pR).filter (fun l => decide (l.var ≠ y))
                        let vsR := fltR.map Lit.var
                        have hlenR : vsR.length ≤ clauseWidth pR - 1 := by
                          dsimp only [vsR, clauseWidth]
                          rw [List.length_map]
                          have h1 : clauseWidth fltR + 1 ≤ clauseWidth (dedupLits pR) :=
                            clauseWidth_filter_lt_of_mem (mem_dedupLits.mpr hyR) (by simp)
                          have hnd : fltR.Nodup := (nodup_dedupLits pR).filter _
                          have hcl1 : clauseWidth fltR = fltR.length := by
                            have hto : fltR.toFinset = (dedupLits fltR).toFinset := by
                              ext x; simp [mem_dedupLits]
                            dsimp only [clauseWidth]
                            have hc1 := List.toFinset_card_of_nodup hnd
                            have hc2 := List.toFinset_card_of_nodup (nodup_dedupLits fltR)
                            rw [← hc1, ← hc2, hto]
                          have hcl2 : clauseWidth (dedupLits pR) = (dedupLits pR).length := by
                            dsimp only [clauseWidth]
                            have hto : (dedupLits pR).toFinset = (dedupLits (dedupLits pR)).toFinset := by
                              ext x; simp [mem_dedupLits]
                            have hc1 := List.toFinset_card_of_nodup (nodup_dedupLits pR)
                            have hc2 := List.toFinset_card_of_nodup (nodup_dedupLits (dedupLits pR))
                            rw [← hc1, ← hc2, hto]
                          omega
                        obtain ⟨γ, hγ, hsubγ, _, hvs⟩ := ℋ.extend_vars vsR hβ₀ (by omega)
                        have hsetR : ∀ l ∈ pR, (γ l.var).isSome := by
                          intro l hl
                          by_cases hly : l.var = y
                          · rw [hly, Option.isSome_iff_exists]
                            exact ⟨true, hsubγ y true hb⟩
                          · exact hvs l.var (List.mem_map.mpr ⟨l,
                              List.mem_filter.mpr ⟨mem_dedupLits.mpr hl, decide_eq_true hly⟩, rfl⟩)
                        have hnfR : ¬ paFalsifies γ pR :=
                          hj_min i hi_lt hi_lt_j pR (List.mem_of_getElem? hR) (by omega) γ hγ
                        have hsatR : paSatisfies γ pR := by
                          by_contra hns
                          exact hnfR (paFalsifies_of_all_set_not_paSatisfies hsetR hns)
                        obtain ⟨l, hl, hlv⟩ := hsatR
                        apply hno_ext_good γ hγ (paSub_trans hsub_β0 hsubγ)
                        intro D hD hDw
                        rw [htr_i1, hst] at hD
                        rcases List.mem_append.mp hD with h1 | h2
                        · exact paSatisfies_mono (paSub_trans hsub_β0 hsubγ) (hsat_β' D h1 hDw)
                        · obtain rfl := List.mem_singleton.mp h2
                          rcases hsubR l hl with rfl | hin
                          · have hyγ := hsubγ y true hb; rw [hyγ] at hlv; cases hlv
                          · exact ⟨l, hin, hlv⟩
                  | false =>
                      -- β₀ sets y = false, falsifying ⟨y, true⟩ ∈ pL
                      by_cases hpL_wide : m < clauseWidth pL
                      · apply hno_ext_good β₀ hβ₀ hsub_β0
                        intro D hD hDw
                        rw [htr_i1, hst] at hD
                        rcases List.mem_append.mp hD with h1 | h2
                        · exact paSatisfies_mono hsub_β0 (hsat_β' D h1 hDw)
                        · obtain rfl := List.mem_singleton.mp h2
                          obtain ⟨l, hl, hlv⟩ := paSatisfies_mono hsub_β0
                            (hsat_β' pL (List.mem_of_getElem? hL) hpL_wide)
                          rcases hsubL l hl with rfl | hin
                          · rw [hb] at hlv; cases hlv
                          · exact ⟨l, hin, hlv⟩
                      · let fltL := (dedupLits pL).filter (fun l => decide (l.var ≠ y))
                        let vsL := fltL.map Lit.var
                        have hlenL : vsL.length ≤ clauseWidth pL - 1 := by
                          dsimp only [vsL, clauseWidth]
                          rw [List.length_map]
                          have h1 : clauseWidth fltL + 1 ≤ clauseWidth (dedupLits pL) :=
                            clauseWidth_filter_lt_of_mem (mem_dedupLits.mpr hyL) (by simp)
                          have hnd : fltL.Nodup := (nodup_dedupLits pL).filter _
                          have hcl1 : clauseWidth fltL = fltL.length := by
                            have hto : fltL.toFinset = (dedupLits fltL).toFinset := by
                              ext x; simp [mem_dedupLits]
                            dsimp only [clauseWidth]
                            have hc1 := List.toFinset_card_of_nodup hnd
                            have hc2 := List.toFinset_card_of_nodup (nodup_dedupLits fltL)
                            rw [← hc1, ← hc2, hto]
                          have hcl2 : clauseWidth (dedupLits pL) = (dedupLits pL).length := by
                            dsimp only [clauseWidth]
                            have hto : (dedupLits pL).toFinset = (dedupLits (dedupLits pL)).toFinset := by
                              ext x; simp [mem_dedupLits]
                            have hc1 := List.toFinset_card_of_nodup (nodup_dedupLits pL)
                            have hc2 := List.toFinset_card_of_nodup (nodup_dedupLits (dedupLits pL))
                            rw [← hc1, ← hc2, hto]
                          omega
                        obtain ⟨γ, hγ, hsubγ, _, hvs⟩ := ℋ.extend_vars vsL hβ₀ (by omega)
                        have hsetL : ∀ l ∈ pL, (γ l.var).isSome := by
                          intro l hl
                          by_cases hly : l.var = y
                          · rw [hly, Option.isSome_iff_exists]
                            exact ⟨false, hsubγ y false hb⟩
                          · exact hvs l.var (List.mem_map.mpr ⟨l,
                              List.mem_filter.mpr ⟨mem_dedupLits.mpr hl, decide_eq_true hly⟩, rfl⟩)
                        have hnfL : ¬ paFalsifies γ pL :=
                          hj_min i hi_lt hi_lt_j pL (List.mem_of_getElem? hL) (by omega) γ hγ
                        have hsatL : paSatisfies γ pL := by
                          by_contra hns
                          exact hnfL (paFalsifies_of_all_set_not_paSatisfies hsetL hns)
                        obtain ⟨l, hl, hlv⟩ := hsatL
                        apply hno_ext_good γ hγ (paSub_trans hsub_β0 hsubγ)
                        intro D hD hDw
                        rw [htr_i1, hst] at hD
                        rcases List.mem_append.mp hD with h1 | h2
                        · exact paSatisfies_mono (paSub_trans hsub_β0 hsubγ) (hsat_β' D h1 hDw)
                        · obtain rfl := List.mem_singleton.mp h2
                          rcases hsubL l hl with rfl | hin
                          · have hyγ := hsubγ y false hb; rw [hyγ] at hlv; cases hlv
                          · exact ⟨l, hin, hlv⟩

end PNP.GalesiKolodziejczykThapenPCRSpace


