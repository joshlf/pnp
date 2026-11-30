import PNP.IRMStrategyExtraction

/-!
# `IR(M)-calc` Round Invariant, Initialization & Restriction Helpers

Defines the causal round invariant `irmRoundInv` for `extractIRMCalcStrategy`, proves
round-0 initialization (`initIRMState_inv`), and establishes annotation, instantiation,
domain-homogeneity, and step-extension lemmas used in existential and universal round
restriction (`PNP.IRMCircuitExtraction`).
-/

namespace PNP.IRMRoundInv

open PNP.OracleCircuit
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.IRMStrategyExtraction

/-! ## Section 1: `IR(M)-calc` Round Invariant & Annotation Structural Lemmas -/

/-- Every universal variable `u` strictly below depth `t` has uniform presence across `d`:
either all literals in `d` carry an annotation at `u` or none do. -/
def irmUnivHomog (P : Prefix) (t : Nat) (d : IRMClause) : Prop :=
  ∀ u : Nat, isUnivVar P u = true → levelOf P u < t →
    (∀ l ∈ d, (irmLookup l.annot u).isSome = true) ∨
    (∀ l ∈ d, irmLookup l.annot u = none)

/-- Two clauses agree on `(var, sign)` pairs at or above prefix depth `t` (with `dK` containing
only literals present in `c`). -/
def irmSameLitSetAbove (P : Prefix) (t : Nat) (dK c : IRMClause) : Prop :=
  irmSubLitSet dK c ∧
    ∀ lc ∈ c, t ≤ levelOf P lc.var → ∃ l ∈ dK, l.var = lc.var ∧ l.sign = lc.sign

/-- Upward same-domain `.star`-refinement: every literal in `d₁` refines a matching literal in
`d₂`. -/
def irmClauseRefines (d₁ d₂ : IRMClause) : Prop :=
  ∀ l ∈ d₁, ∃ l' ∈ d₂, l'.var = l.var ∧ l'.sign = l.sign ∧ irmAnnotRefines l.annot l'.annot = true

/-- Every live state `st[k].core.isSome = true` is backed by a live axiom step `j ≤ k`. -/
def irmStateHasLiveAxiom (steps : List IRMStep) (st : List IRMStepState) : Prop :=
  ∀ (k : Nat) (_hk : k < steps.length) (hk' : k < st.length),
    (st[k]'hk').core.isSome = true →
    ∃ (j : Nat) (_hj : j ≤ k) (hj' : j < steps.length) (hj'' : j < st.length)
      (raw : QClause) (c : IRMClause),
      steps[j]'hj' = .axiomClause raw c ∧ (st[j]'hj'').core.isSome = true

/-- Complete round invariant for causal `IR(M)-calc` strategy extraction at prefix depth `t`
under partial assignment `a`. -/
def irmRoundInv (Φ : PCNF) (t : Nat) (a : QAssign) (steps : List IRMStep)
    (st : List IRMStepState) : Prop :=
  ∃ hlen : st.length = steps.length,
  irmStateHasLiveAxiom steps st ∧
  ∀ (k : Nat) (hk : k < steps.length),
    let s := steps[k]'hk
    let cK := s.clause
    let sk := st[k]'(hlen ▸ hk)
    (irmClauseWF Φ.qprefix cK = true) ∧
    (∀ dK, sk.core = some dK →
      irmVarsAbove Φ.qprefix t dK ∧
      (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix t a l = true) ∧
      irmUnivHomog Φ.qprefix t dK ∧
      irmClauseRefines dK cK) ∧
    (∀ raw c, s = .axiomClause raw c →
      raw ∈ Φ.matrix ∧ sk.lock = none ∧
      (∃ ξ, univLitsFalsifying Φ.qprefix raw = some ξ ∧
        irmClauseEq c (irmAxiomClause Φ.qprefix raw ξ) = true) ∧
      (sk.core.isSome = true →
        (∀ ql ∈ raw, levelOf Φ.qprefix ql.var < t → ql.eval a = false) ∧
        ∃ dK, sk.core = some dK ∧ irmSameLitSetAbove Φ.qprefix t dK c)) ∧
    (∀ idx ξ c, s = .inst idx ξ c →
      ∃ hidx : idx < k, sk.lock = none ∧
      irmClauseEq c (irmInstClause Φ.qprefix ξ (steps[idx]'(Nat.lt_trans hidx hk)).clause) = true ∧
      (sk.core.isSome = true →
        ∃ d₀, (st[idx]'(hlen ▸ Nat.lt_trans hidx hk)).core = some d₀ ∧
          sk.core =
            (if d₀.isEmpty then some []
             else
               let d' := (irmInstClause Φ.qprefix ξ d₀).filter
                 (irmLitMatchesAssign Φ.qprefix t a)
               if d'.isEmpty then none else some d'))) ∧
    (∀ idx v sgn τ₁ τ₂ c, s = .merge idx v sgn τ₁ τ₂ c →
      ∃ hidx : idx < k, sk.lock = none ∧
      irmClauseRefines (steps[idx]'(Nat.lt_trans hidx hk)).clause c ∧
      sk.core = (st[idx]'(hlen ▸ Nat.lt_trans hidx hk)).core) ∧
    (∀ piv τ ξ σ iL iR c, s = .resolve piv τ ξ σ iL iR c →
      ∃ hiL : iL < k, ∃ hiR : iR < k,
      isExistVar Φ.qprefix piv = true ∧
      irmResolveDomainsOK Φ.qprefix piv τ ξ σ = true ∧
      let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
      let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
      ⟨piv, true, τL⟩ ∈ (steps[iL]'(Nat.lt_trans hiL hk)).clause ∧
      ⟨piv, false, τR⟩ ∈ (steps[iR]'(Nat.lt_trans hiR hk)).clause ∧
      irmClauseEq c
        (irmInstClauseLD Φ.qprefix σ
           ((steps[iL]'(Nat.lt_trans hiL hk)).clause.filter (· != ⟨piv, true, τL⟩)) ++
         irmInstClauseLD Φ.qprefix ξ
           ((steps[iR]'(Nat.lt_trans hiR hk)).clause.filter (· != ⟨piv, false, τR⟩))) = true ∧
      (sk.lock = none → sk.core.isSome = true →
        t ≤ levelOf Φ.qprefix piv ∧
        ∃ dL dR,
          (st[iL]'(hlen ▸ Nat.lt_trans hiL hk)).core = some dL ∧
          (st[iR]'(hlen ▸ Nat.lt_trans hiR hk)).core = some dR ∧
          dL.any (irmIsPivotMatch piv true τL) = true ∧
          dR.any (irmIsPivotMatch piv false τR) = true ∧
          let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
            (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
          let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
            (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
          sk.core = some (if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')) ∧
      (sk.lock = some false →
        sk.core.isSome = true →
        ∃ dL, (st[iL]'(hlen ▸ Nat.lt_trans hiL hk)).core = some dL ∧
          irmClauseRefines dL
            ((steps[iL]'(Nat.lt_trans hiL hk)).clause.filter (· != ⟨piv, true, τL⟩)) ∧
          sk.core = irmApplyLockClause Φ.qprefix t a σ dL) ∧
      (sk.lock = some true →
        sk.core.isSome = true →
        ∃ dR, (st[iR]'(hlen ▸ Nat.lt_trans hiR hk)).core = some dR ∧
          irmClauseRefines dR
            ((steps[iR]'(Nat.lt_trans hiR hk)).clause.filter (· != ⟨piv, false, τR⟩)) ∧
          sk.core = irmApplyLockClause Φ.qprefix t a ξ dR))

/-- `irLookup` on `univLitsFalsifying` characterizes universal literals occurring in `raw`. -/
theorem irLookup_univLitsFalsifying {P : Prefix} {raw : QClause} {ξ : List (Nat × Bool)}
    (hξ : univLitsFalsifying P raw = some ξ) (u : Nat) (b : Bool) :
    irLookup ξ u = some b ↔ isUnivVar P u = true ∧ ⟨u, !b⟩ ∈ raw := by
  induction raw generalizing ξ u b with
  | nil =>
      simp only [univLitsFalsifying, Option.some.injEq] at hξ
      subst hξ; simp [irLookup]
  | cons hd tl ih =>
      rcases hd with ⟨hv, hs⟩
      dsimp only [univLitsFalsifying] at hξ
      cases htl : univLitsFalsifying P tl with
      | none => rw [htl] at hξ; cases hξ
      | some acc =>
          rw [htl] at hξ
          by_cases huv : isUnivVar P hv = true
          · simp only [huv, ↓reduceIte] at hξ
            cases hacc : irLookup acc hv with
            | none =>
                rw [hacc] at hξ
                injection hξ with heq
                subst heq
                simp only [irLookup, List.find?_cons]
                by_cases hveq : hv == u
                · have hvu : hv = u := beq_iff_eq.mp hveq
                  subst hvu
                  simp only [beq_self_eq_true, Option.map_some, Option.some.injEq, List.mem_cons]
                  constructor
                  · rintro rfl; exact ⟨huv, Or.inl (by cases hs <;> rfl)⟩
                  · rintro ⟨_, hmem⟩
                    rcases hmem with hhead | htail
                    · injection hhead with _ hsign
                      cases hs <;> cases b <;> simp at hsign ⊢
                    · have hdup := (ih htl hv b).mpr ⟨huv, htail⟩
                      rw [hacc] at hdup; cases hdup
                · have hvf : (hv == u) = false := Bool.eq_false_iff.mpr hveq
                  simp only [hvf]
                  change irLookup acc u = some b ↔ isUnivVar P u = true ∧ ⟨u, !b⟩ ∈ ⟨hv, hs⟩ :: tl
                  rw [ih htl u b, List.mem_cons]
                  constructor
                  · rintro ⟨hu, hmem⟩; exact ⟨hu, Or.inr hmem⟩
                  · rintro ⟨hu, hhead | htail⟩
                    · exfalso; injection hhead with hvar _; exact hveq (beq_iff_eq.mpr hvar.symm)
                    · exact ⟨hu, htail⟩
            | some b₀ =>
                rw [hacc] at hξ
                by_cases hbeq : (b₀ == !hs) = true
                · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hξ
                  subst hξ
                  rw [ih htl u b, List.mem_cons]
                  constructor
                  · rintro ⟨hu, hm⟩; exact ⟨hu, Or.inr hm⟩
                  · rintro ⟨hu, hhead | htail⟩
                    · injection hhead with hvar hsign
                      subst hvar
                      have hb0_eq : b₀ = !hs := beq_iff_eq.mp hbeq
                      have hb_eq : b = b₀ := by
                        cases hs <;> cases b <;> simp at hsign hb0_eq ⊢ <;> exact hb0_eq
                      subst hb_eq
                      exact (ih htl u b).mp hacc
                    · exact ⟨hu, htail⟩
                · have hbf : (b₀ == !hs) = false := Bool.eq_false_iff.mpr hbeq
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hξ; cases hξ
          · have huf : isUnivVar P hv = false := Bool.eq_false_iff.mpr huv
            simp only [huf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hξ
            subst hξ
            rw [ih htl u b, List.mem_cons]
            constructor
            · rintro ⟨hu, hm⟩; exact ⟨hu, Or.inr hm⟩
            · rintro ⟨hu, hhead | htail⟩
              · exfalso; injection hhead with hvar _; rw [hvar, huf] at hu; cases hu
              · exact ⟨hu, htail⟩

/-- Lookup in `irmBoolAnnot τ` lifts Boolean lookup on `τ`. -/
theorem irmLookup_irmBoolAnnot_iff (ξ : List (Nat × Bool)) (u : Nat) (b : Bool) :
    irmLookup (irmBoolAnnot ξ) u = some (ldPolOfBool b) ↔ irLookup ξ u = some b := by
  induction ξ with
  | nil => simp [irmBoolAnnot, irmLookup, irLookup]
  | cons hd tl ih =>
      rcases hd with ⟨v, s⟩
      by_cases hvu : v == u
      · cases s <;> cases b <;> simp [irmBoolAnnot, irmLookup, irLookup, hvu, ldPolOfBool]
      · have hvf : (v == u) = false := Bool.eq_false_iff.mpr hvu
        simp only [irmBoolAnnot, List.map_cons, irmLookup, irLookup, List.find?_cons, hvf]
        exact ih

private theorem irmLookup_canon_mem_dom {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x u : Nat} {α : List (Nat × LDPol)} :
    (irmLookup (irmCanonAnnot P x α) u).isSome = true ↔
      isUnivVar P u = true ∧ levelOf P u < levelOf P x ∧ (irmLookup α u).isSome = true := by
  rw [irmLookup_irmCanonAnnot' hnd]
  by_cases hc : (isUnivVar P u && decide (levelOf P u < levelOf P x)) = true
  · obtain ⟨huv, hlt⟩ := Bool.and_eq_true_iff.mp hc
    simp only [hc, ↓reduceIte]
    exact ⟨fun h => ⟨huv, of_decide_eq_true hlt, h⟩, fun h => h.2.2⟩
  · have hcf : (isUnivVar P u && decide (levelOf P u < levelOf P x)) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨huv, hlt, _⟩
    exact hc (Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt⟩)

/-- Same-domain `.star`-refinement `irmAnnotRefines` is transitive. -/
theorem irmAnnotRefines_trans {α β γ : List (Nat × LDPol)}
    (h1 : irmAnnotRefines α β = true) (h2 : irmAnnotRefines β γ = true) :
    irmAnnotRefines α γ = true := by
  dsimp only [irmAnnotRefines] at h1 h2 ⊢
  obtain ⟨hd1, ha1⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hd2, ha2⟩ := Bool.and_eq_true_iff.mp h2
  have hd1' : α.map Prod.fst = β.map Prod.fst := of_decide_eq_true hd1
  have hd2' : β.map Prod.fst = γ.map Prod.fst := of_decide_eq_true hd2
  rw [decide_eq_true (hd1'.trans hd2'), Bool.true_and, List.all_eq_true]
  intro p hp
  have hm1 := List.all_eq_true.mp ha1 p hp
  cases hl1 : irmLookup β p.1 with
  | none => rw [hl1] at hm1; cases hm1
  | some pb =>
      rw [hl1] at hm1
      have hmem_pb := mem_of_irmLookup_eq_some hl1
      have hm2 := List.all_eq_true.mp ha2 (p.1, pb) hmem_pb
      cases hl2 : irmLookup γ p.1 with
      | none => rw [hl2] at hm2; cases hm2
      | some pc =>
          rw [hl2] at hm2
          dsimp only at hm1 hm2 ⊢
          rcases Bool.or_eq_true_iff.mp hm2 with hstar2 | heq2
          · simp [hstar2]
          · have heq2' : pb = pc := beq_iff_eq.mp heq2
            subst heq2'
            rcases Bool.or_eq_true_iff.mp hm1 with hstar1 | heq1
            · simp [hstar1]
            · simp [heq1]

private theorem irmAnnotRefines_irmInstAnnot {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α β : List (Nat × LDPol)} {ξ : List (Nat × Bool)}
    (href : irmAnnotRefines α β = true)
    (hcanα : α = irmCanonAnnot P x α) (hcanβ : β = irmCanonAnnot P x β) :
    irmAnnotRefines (irmInstAnnot P x α ξ) (irmInstAnnot P x β ξ) = true := by
  dsimp only [irmAnnotRefines] at href ⊢
  obtain ⟨hdom, hall⟩ := Bool.and_eq_true_iff.mp href
  have hdom' : α.map Prod.fst = β.map Prod.fst := of_decide_eq_true hdom
  have hdom_mem : ∀ u, (irmLookup α u).isSome = true ↔ (irmLookup β u).isSome = true := by
    intro u
    constructor <;> intro h
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hu_mem : u ∈ α.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [hdom'] at hu_mem
      obtain ⟨⟨w, pw⟩, hmem, hw⟩ := List.mem_map.mp hu_mem
      dsimp only at hw; subst hw
      rw [(irmLookup_eq_some_of_canon hnd hcanβ hmem).1]
      rfl
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hu_mem : u ∈ β.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [← hdom'] at hu_mem
      obtain ⟨⟨w, pw⟩, hmem, hw⟩ := List.mem_map.mp hu_mem
      dsimp only at hw; subst hw
      rw [(irmLookup_eq_some_of_canon hnd hcanα hmem).1]
      rfl
  have hcan1 : irmInstAnnot P x α ξ = irmCanonAnnot P x (irmInstAnnot P x α ξ) :=
    (irmCanonAnnot_idem' hnd x _).symm
  have hcan2 : irmInstAnnot P x β ξ = irmCanonAnnot P x (irmInstAnnot P x β ξ) :=
    (irmCanonAnnot_idem' hnd x _).symm
  have hsame_fst : (irmInstAnnot P x α ξ).map Prod.fst = (irmInstAnnot P x β ξ).map Prod.fst := by
    dsimp only [irmInstAnnot]
    clear hall hdom hdom'
    have hgen : ∀ (P' : Prefix),
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup (α ++ irmBoolAnnot ξ) u).map (u, ·)
          else none).map Prod.fst =
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup (β ++ irmBoolAnnot ξ) u).map (u, ·)
          else none).map Prod.fst := by
      intro P'
      induction P' with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨q, w⟩
          dsimp only [List.filterMap]
          by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
          · simp only [hc, ↓reduceIte]
            rw [irmLookup_append', irmLookup_append']
            cases hα : irmLookup α w with
            | none =>
                have hβ : irmLookup β w = none := by
                  cases h : irmLookup β w with
                  | none => rfl
                  | some pb =>
                      exfalso
                      have hs := (hdom_mem w).mpr (by rw [h]; rfl)
                      rw [hα] at hs; cases hs
                rw [hβ]
                cases hξ : irmLookup (irmBoolAnnot ξ) w
                · simp only [Option.map_none]; exact ih
                · simp only [Option.map_some, List.map_cons]; exact congrArg (w :: ·) ih
            | some pa =>
                have hβs : (irmLookup β w).isSome = true := (hdom_mem w).mp (by rw [hα]; rfl)
                obtain ⟨pb, hβ⟩ := Option.isSome_iff_exists.mp hβs
                rw [hβ]
                simp only [Option.map_some, List.map_cons]; exact congrArg (w :: ·) ih
          · have hcf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hgen P
  rw [decide_eq_true hsame_fst, Bool.true_and, List.all_eq_true]
  intro p hp
  have hp_lt := irmCanonAnnot_of_canon hnd hcan1 p.1 p.2 hp
  have hl1 := (irmLookup_eq_some_of_canon hnd hcan1 hp).1
  dsimp only [irmInstAnnot] at hl1 ⊢
  rw [irmLookup_irmCanonAnnot' hnd] at hl1 ⊢
  have hcond : (isUnivVar P p.1 && decide (levelOf P p.1 < levelOf P x)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hp_lt.1, decide_eq_true hp_lt.2⟩
  simp only [hcond, ↓reduceIte, irmLookup_append'] at hl1 ⊢
  cases hα : irmLookup α p.1 with
  | none =>
      have hβ : irmLookup β p.1 = none := by
        cases h : irmLookup β p.1 with
        | none => rfl
        | some pb =>
            exfalso
            have hs := (hdom_mem p.1).mpr (by rw [h]; rfl)
            rw [hα] at hs; cases hs
      rw [hα] at hl1; rw [hβ]
      dsimp only at hl1 ⊢
      rw [hl1]; simp
  | some pa =>
      rw [hα] at hl1
      dsimp only at hl1
      injection hl1 with hpa; subst hpa
      have hβs : (irmLookup β p.1).isSome = true := (hdom_mem p.1).mp (by rw [hα]; rfl)
      obtain ⟨pb, hβ⟩ := Option.isSome_iff_exists.mp hβs
      rw [hβ]
      dsimp only
      have hm := List.all_eq_true.mp hall (p.1, p.2) (mem_of_irmLookup_eq_some hα)
      rw [hβ] at hm; exact hm

private theorem irmAnnotRefines_irmInstAnnotLD {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α β : List (Nat × LDPol)} {σ : List (Nat × LDPol)}
    (href : irmAnnotRefines α β = true)
    (hcanα : α = irmCanonAnnot P x α) (hcanβ : β = irmCanonAnnot P x β) :
    irmAnnotRefines (irmInstAnnotLD P x α σ) (irmInstAnnotLD P x β σ) = true := by
  dsimp only [irmAnnotRefines] at href ⊢
  obtain ⟨hdom, hall⟩ := Bool.and_eq_true_iff.mp href
  have hdom' : α.map Prod.fst = β.map Prod.fst := of_decide_eq_true hdom
  have hdom_mem : ∀ u, (irmLookup α u).isSome = true ↔ (irmLookup β u).isSome = true := by
    intro u
    constructor <;> intro h
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hu_mem : u ∈ α.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [hdom'] at hu_mem
      obtain ⟨⟨w, pw⟩, hmem, hw⟩ := List.mem_map.mp hu_mem
      dsimp only at hw; subst hw
      rw [(irmLookup_eq_some_of_canon hnd hcanβ hmem).1]
      rfl
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hu_mem : u ∈ β.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [← hdom'] at hu_mem
      obtain ⟨⟨w, pw⟩, hmem, hw⟩ := List.mem_map.mp hu_mem
      dsimp only at hw; subst hw
      rw [(irmLookup_eq_some_of_canon hnd hcanα hmem).1]
      rfl
  have hcan1 : irmInstAnnotLD P x α σ = irmCanonAnnot P x (irmInstAnnotLD P x α σ) :=
    (irmCanonAnnot_idem' hnd x _).symm
  have hsame_fst : (irmInstAnnotLD P x α σ).map Prod.fst = (irmInstAnnotLD P x β σ).map Prod.fst := by
    dsimp only [irmInstAnnotLD]
    have hgen : ∀ (P' : Prefix),
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup (α ++ σ) u).map (u, ·)
          else none).map Prod.fst =
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup (β ++ σ) u).map (u, ·)
          else none).map Prod.fst := by
      intro P'
      induction P' with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨q, w⟩
          dsimp only [List.filterMap]
          by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
          · simp only [hc, ↓reduceIte]
            rw [irmLookup_append', irmLookup_append']
            cases hα : irmLookup α w with
            | none =>
                have hβ : irmLookup β w = none := by
                  cases h : irmLookup β w with
                  | none => rfl
                  | some pb =>
                      exfalso
                      have hs := (hdom_mem w).mpr (by rw [h]; rfl)
                      rw [hα] at hs; cases hs
                rw [hβ]
                cases hσ : irmLookup σ w
                · simp only [Option.map_none]; exact ih
                · simp only [Option.map_some, List.map_cons]; exact congrArg (w :: ·) ih
            | some pa =>
                have hβs : (irmLookup β w).isSome = true := (hdom_mem w).mp (by rw [hα]; rfl)
                obtain ⟨pb, hβ⟩ := Option.isSome_iff_exists.mp hβs
                rw [hβ]
                simp only [Option.map_some, List.map_cons]; exact congrArg (w :: ·) ih
          · have hcf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hgen P
  rw [decide_eq_true hsame_fst, Bool.true_and, List.all_eq_true]
  intro p hp
  have hp_lt := irmCanonAnnot_of_canon hnd hcan1 p.1 p.2 hp
  have hl1 := (irmLookup_eq_some_of_canon hnd hcan1 hp).1
  dsimp only [irmInstAnnotLD] at hl1 ⊢
  rw [irmLookup_irmCanonAnnot' hnd] at hl1 ⊢
  have hcond : (isUnivVar P p.1 && decide (levelOf P p.1 < levelOf P x)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hp_lt.1, decide_eq_true hp_lt.2⟩
  simp only [hcond, ↓reduceIte, irmLookup_append'] at hl1 ⊢
  cases hα : irmLookup α p.1 with
  | none =>
      have hβ : irmLookup β p.1 = none := by
        cases h : irmLookup β p.1 with
        | none => rfl
        | some pb =>
            exfalso
            have hs := (hdom_mem p.1).mpr (by rw [h]; rfl)
            rw [hα] at hs; cases hs
      rw [hα] at hl1; rw [hβ]
      dsimp only at hl1 ⊢
      rw [hl1]; simp
  | some pa =>
      rw [hα] at hl1
      dsimp only at hl1
      injection hl1 with hpa; subst hpa
      have hβs : (irmLookup β p.1).isSome = true := (hdom_mem p.1).mp (by rw [hα]; rfl)
      obtain ⟨pb, hβ⟩ := Option.isSome_iff_exists.mp hβs
      rw [hβ]
      dsimp only
      have hm := List.all_eq_true.mp hall (p.1, p.2) (mem_of_irmLookup_eq_some hα)
      rw [hβ] at hm; exact hm

private theorem irmLookup_filterMap_prefix'' (P : Prefix) (hnd : (prefixVars P).Nodup)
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

private theorem irmLookup_irmMergeAnnot' {P : Prefix} (hnd : (prefixVars P).Nodup)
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
  rw [h1, irmLookup_filterMap_prefix'' P hnd]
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

private theorem irmCanonAnnot_irmMergeAnnot' {P : Prefix} (hnd : (prefixVars P).Nodup)
    (x : Nat) (τ₁ τ₂ : List (Nat × LDPol)) :
    irmMergeAnnot P x τ₁ τ₂ = irmCanonAnnot P x (irmMergeAnnot P x τ₁ τ₂) := by
  dsimp only [irmCanonAnnot, irmMergeAnnot]
  have hgen : ∀ (P' : Prefix), (∀ q w, (q, w) ∈ P' → quantOf P w = some q) →
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then
          match irmLookup τ₁ u, irmLookup τ₂ u with
          | some p₁, some p₂ => some (u, mergeLDPol p₁ p₂)
          | _, _ => none
        else none) =
      P'.filterMap (fun (q, u) =>
        if q == .univ && decide (levelOf P u < levelOf P x) then
          (irmLookup (irmMergeAnnot P x τ₁ τ₂) u).map (u, ·)
        else none) := by
    intro P' hsub
    induction P' with
    | nil => rfl
    | cons hd tl ih =>
        rcases hd with ⟨q, w⟩
        have htl := ih fun q' w' hm => hsub q' w' (List.mem_cons_of_mem _ hm)
        dsimp only [List.filterMap]
        by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
        · simp only [hc, ↓reduceIte]
          have hq := hsub q w List.mem_cons_self
          have huv : isUnivVar P w = true := by
            simp [isUnivVar, hq, beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).1]
          have hlt := (Bool.and_eq_true_iff.mp hc).2
          rw [irmLookup_irmMergeAnnot' hnd]
          simp only [Bool.and_eq_true_iff.mpr ⟨huv, hlt⟩, ↓reduceIte]
          cases irmLookup τ₁ w <;> cases irmLookup τ₂ w <;> simp only [Option.map_none, Option.map_some]
          · exact htl
          · exact htl
          · exact htl
          · exact congrArg ((w, _) :: ·) htl
        · have hcf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          exact htl
  exact hgen P fun q w hm => quantOf_of_mem_prefix' hnd hm

private theorem irmAnnotRefines_irmMergeAnnot {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {τ₁ τ₂ : List (Nat × LDPol)}
    (hsame : irmSameDomain P x τ₁ τ₂ = true) :
    irmAnnotRefines τ₁ (irmMergeAnnot P x τ₁ τ₂) = true ∧
    irmAnnotRefines τ₂ (irmMergeAnnot P x τ₁ τ₂) = true := by
  dsimp only [irmSameDomain] at hsame
  simp only [Bool.and_eq_true] at hsame
  rcases hsame with ⟨⟨hc1, hc2⟩, h3⟩
  have hc1' : τ₁ = irmCanonAnnot P x τ₁ := of_decide_eq_true hc1
  have hc2' : τ₂ = irmCanonAnnot P x τ₂ := of_decide_eq_true hc2
  have hd' : τ₁.map Prod.fst = τ₂.map Prod.fst := of_decide_eq_true h3
  have hdom_mem : ∀ u, (irmLookup τ₁ u).isSome = true ↔ (irmLookup τ₂ u).isSome = true := by
    intro u
    constructor <;> intro h
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hm : u ∈ τ₁.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [hd'] at hm
      obtain ⟨⟨w, pw⟩, hmw, hw⟩ := List.mem_map.mp hm
      dsimp only at hw; subst hw
      rw [(irmLookup_eq_some_of_canon hnd hc2' hmw).1]; rfl
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hm : u ∈ τ₂.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [← hd'] at hm
      obtain ⟨⟨w, pw⟩, hmw, hw⟩ := List.mem_map.mp hm
      dsimp only at hw; subst hw
      rw [(irmLookup_eq_some_of_canon hnd hc1' hmw).1]; rfl
  have hsame_fst : (irmMergeAnnot P x τ₁ τ₂).map Prod.fst = τ₁.map Prod.fst := by
    conv_rhs => rw [hc1']
    dsimp only [irmMergeAnnot, irmCanonAnnot]
    clear hc1 hc2 h3 hc1' hc2' hd'
    have hgen : ∀ (P' : Prefix),
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            match irmLookup τ₁ u, irmLookup τ₂ u with
            | some p₁, some p₂ => some (u, mergeLDPol p₁ p₂)
            | _, _ => none
          else none).map Prod.fst =
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup τ₁ u).map (u, ·)
          else none).map Prod.fst := by
      intro P'
      induction P' with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨q, w⟩
          dsimp only [List.filterMap]
          by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
          · simp only [hc, ↓reduceIte]
            cases hl1 : irmLookup τ₁ w with
            | none => simp only [Option.map_none]; exact ih
            | some p1 =>
                have hs2 : (irmLookup τ₂ w).isSome = true := (hdom_mem w).mp (by rw [hl1]; rfl)
                obtain ⟨p2, hl2⟩ := Option.isSome_iff_exists.mp hs2
                rw [hl2]
                simp only [Option.map_some, List.map_cons]
                exact congrArg (w :: ·) ih
          · have hcf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hgen P
  have hmerge_pol : ∀ p₁ p₂ : LDPol,
      (mergeLDPol p₁ p₂ == .star || p₁ == mergeLDPol p₁ p₂) = true ∧
      (mergeLDPol p₁ p₂ == .star || p₂ == mergeLDPol p₁ p₂) = true := by
    intro p₁ p₂; cases p₁ <;> cases p₂ <;> simp [mergeLDPol]
  constructor
  · dsimp only [irmAnnotRefines]
    rw [decide_eq_true hsame_fst.symm, Bool.true_and, List.all_eq_true]
    intro p hp
    have hl1 := (irmLookup_eq_some_of_canon hnd hc1' hp).1
    have hlt := irmCanonAnnot_of_canon hnd hc1' p.1 p.2 hp
    have hs2 : (irmLookup τ₂ p.1).isSome = true := (hdom_mem p.1).mp (by rw [hl1]; rfl)
    obtain ⟨p2, hl2⟩ := Option.isSome_iff_exists.mp hs2
    rw [irmLookup_irmMergeAnnot' hnd]
    simp only [Bool.and_eq_true_iff.mpr ⟨hlt.1, decide_eq_true hlt.2⟩, ↓reduceIte, hl1, hl2]
    exact (hmerge_pol p.2 p2).1
  · dsimp only [irmAnnotRefines]
    rw [decide_eq_true (hd'.symm.trans hsame_fst.symm), Bool.true_and, List.all_eq_true]
    intro p hp
    have hl2 := (irmLookup_eq_some_of_canon hnd hc2' hp).1
    have hlt := irmCanonAnnot_of_canon hnd hc2' p.1 p.2 hp
    have hs1 : (irmLookup τ₁ p.1).isSome = true := (hdom_mem p.1).mpr (by rw [hl2]; rfl)
    obtain ⟨p1, hl1⟩ := Option.isSome_iff_exists.mp hs1
    rw [irmLookup_irmMergeAnnot' hnd]
    simp only [Bool.and_eq_true_iff.mpr ⟨hlt.1, decide_eq_true hlt.2⟩, ↓reduceIte, hl1, hl2]
    exact (hmerge_pol p1 p.2).2

/-! ## Section 2: Round-0 Initialization Invariant -/

/-- `irmClauseEq` gives bidirectional literal membership. -/
theorem irmClauseEq_mem {c₁ c₂ : IRMClause} (h : irmClauseEq c₁ c₂ = true) :
    (∀ l ∈ c₁, l ∈ c₂) ∧ (∀ l ∈ c₂, l ∈ c₁) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨fun l hl => of_decide_eq_true (List.all_eq_true.mp h1 l hl),
    fun l hl => of_decide_eq_true (List.all_eq_true.mp h2 l hl)⟩

/-- Every literal in a well-formed `IRMClause` is existential with canonical annotation. -/
theorem irmClauseWF_props {P : Prefix} {c : IRMClause} (hwf : irmClauseWF P c = true) :
    ∀ l ∈ c, isExistVar P l.var = true ∧ l.annot = irmCanonAnnot P l.var l.annot := by
  intro l hl
  obtain ⟨hex, hcan⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hwf l hl)
  exact ⟨hex, of_decide_eq_true hcan⟩

private theorem irmVarsAbove_zero_of_wf {P : Prefix} (hnd : (prefixVars P).Nodup)
    {c : IRMClause} (hwf : irmClauseWF P c = true) : irmVarsAbove P 0 c := by
  intro l hl
  obtain ⟨hex, hcan⟩ := irmClauseWF_props hwf l hl
  exact ⟨hex, Nat.zero_le _, hcan, irmCanonAnnot_of_canon hnd hcan⟩

/-- Clause refinement is reflexive on well-formed clauses. -/
theorem irmClauseRefines_refl {P : Prefix} (hnd : (prefixVars P).Nodup)
    {c : IRMClause} (hwf : irmClauseWF P c = true) : irmClauseRefines c c := by
  intro l hl
  exact ⟨l, hl, rfl, rfl, irmAnnotRefines_refl hnd (irmClauseWF_props hwf l hl).2⟩

/-- Clause refinement `irmClauseRefines` is transitive. -/
theorem irmClauseRefines_trans {d₁ d₂ d₃ : IRMClause}
    (h1 : irmClauseRefines d₁ d₂) (h2 : irmClauseRefines d₂ d₃) : irmClauseRefines d₁ d₃ := by
  intro l hl
  obtain ⟨l₂, hl₂, hv1, hs1, ha1⟩ := h1 l hl
  obtain ⟨l₃, hl₃, hv2, hs2, ha2⟩ := h2 l₂ hl₂
  exact ⟨l₃, hl₃, hv2.trans hv1, hs2.trans hs1, irmAnnotRefines_trans ha1 ha2⟩

/-- Subset inclusion preserves `irmClauseRefines` on the left. -/
theorem irmClauseRefines_of_subset {d₁ d₂ c : IRMClause}
    (h : irmClauseRefines d₂ c) (hsub : ∀ l ∈ d₁, l ∈ d₂) : irmClauseRefines d₁ c :=
  fun l hl => h l (hsub l hl)

/-- If `d` refines `c` and contains no pivot match for `⟨piv, sgn, τP⟩`, then `d` refines
`c.filter (· != ⟨piv, sgn, τP⟩)`. -/
theorem irmClauseRefines_filter_ne_of_noMatch {d c : IRMClause} {piv : Nat} {sgn : Bool}
    {τP : List (Nat × LDPol)} (href : irmClauseRefines d c)
    (hnom : d.any (irmIsPivotMatch piv sgn τP) = false) :
    irmClauseRefines d (c.filter (· != ⟨piv, sgn, τP⟩)) := by
  intro l hl
  obtain ⟨lc, hlc, hv, hs, ha⟩ := href l hl
  refine ⟨lc, List.mem_filter.mpr ⟨hlc, bne_iff_ne.mpr fun heq => ?_⟩, hv, hs, ha⟩
  subst heq
  have hm : irmIsPivotMatch piv sgn τP l = true := by
    dsimp only [irmIsPivotMatch]; simp only [Bool.and_eq_true]
    exact ⟨⟨beq_iff_eq.mpr hv.symm, beq_iff_eq.mpr hs.symm⟩, ha⟩
  have hany := List.any_eq_true.mpr ⟨l, hl, hm⟩
  rw [hany] at hnom; cases hnom

private theorem irmRoundInv_zero_append {Φ : PCNF} {steps : List IRMStep}
    {s : IRMStep} (hv_s : s.isValid Φ (steps.map IRMStep.clause) = true)
    (hinv : irmRoundInv Φ 0 (fun _ => false) steps (initIRMState Φ.qprefix steps)) :
    irmRoundInv Φ 0 (fun _ => false) (steps ++ [s])
      (initIRMState Φ.qprefix (steps ++ [s])) := by
  have hinit_app : initIRMState Φ.qprefix (steps ++ [s]) =
      initIRMState Φ.qprefix steps ++
        [stepInitIRMState Φ.qprefix (initIRMState Φ.qprefix steps) s] := by
    simp [initIRMState, List.foldl_append]
  rw [hinit_app]
  obtain ⟨hlen, hax, hstep⟩ := hinv
  let st := initIRMState Φ.qprefix steps
  let sn := stepInitIRMState Φ.qprefix st s
  have hlen' : (st ++ [sn]).length = (steps ++ [s]).length := by
    dsimp only [st]; simp only [List.length_append, List.length_singleton, hlen]
  let steps' := steps ++ [s]
  let st' := st ++ [sn]
  have hget_lt : ∀ (j : Nat) (hj : j < steps.length),
      steps'[j]'(Nat.lt_trans hj (by dsimp only [steps']; simp)) = steps[j]'hj ∧
      st'[j]'(hlen' ▸ Nat.lt_trans hj (by simp)) =
        st[j]'(hlen ▸ hj) := by
    intro j hj
    exact ⟨by dsimp only [steps']; exact List.getElem_append_left hj,
      by dsimp only [st']; exact List.getElem_append_left (hlen ▸ hj)⟩
  have hax' : irmStateHasLiveAxiom (steps ++ [s]) (st ++ [sn]) := by
    intro k hk hk' hlive
    by_cases hlt : k < steps.length
    · obtain ⟨hs_eq, hst_eq⟩ := hget_lt k hlt
      rw [hst_eq] at hlive
      obtain ⟨j, hj_le, hj1, hj2, raw, c, hax_j, hlive_j⟩ := hax k hlt (hlen ▸ hlt) hlive
      have hsj := hget_lt j hj1
      have h1 := hsj.1; have h2 := hsj.2; dsimp only [steps'] at h1; dsimp only [st] at h2
      exact ⟨j, hj_le, Nat.lt_trans hj1 (by simp), hlen' ▸ Nat.lt_trans hj1 (by simp), raw, c,
        h1.trans hax_j, (congrArg (fun x : IRMStepState => x.core.isSome) h2).trans hlive_j⟩
    · have hk_eq : k = steps.length := by
        simp only [List.length_append, List.length_singleton] at hk; omega
      subst hk_eq
      have hsn_live : sn.core.isSome = true := by
        rw [List.getElem_append_right (by dsimp only [st]; omega)] at hlive
        simpa [st, hlen] using hlive
      cases hs_case : s with
      | axiomClause raw c =>
          refine ⟨steps.length, Nat.le_refl _, by simp, by simp [st, hlen], raw, c,
            by simp, ?_⟩
          rw [List.getElem_append_right (by dsimp only [st]; omega)]
          simpa [st, hlen, sn, hs_case] using hsn_live
      | inst idx ξ c =>
          rw [hs_case] at hv_s
          dsimp only [IRMStep.isValid] at hv_s
          dsimp only [sn] at hsn_live
          rw [hs_case] at hsn_live
          dsimp only [stepInitIRMState] at hsn_live
          cases hg : st[idx]? with
          | none => rw [hg] at hsn_live; cases hsn_live
          | some stIdx =>
              have hidx_lt : idx < st.length := (List.getElem?_eq_some_iff.mp hg).1
              have hidx_eq : st[idx]'hidx_lt = stIdx := (List.getElem?_eq_some_iff.mp hg).2
              have hstIdx_live : stIdx.core.isSome = true := by
                rw [hg] at hsn_live
                cases hc0 : stIdx.core <;> simp [hc0] at hsn_live ⊢
              rw [← hidx_eq] at hstIdx_live
              obtain ⟨j, hj_le, hj1, hj2, raw, cj, hax_j, hlive_j⟩ :=
                hax idx (hlen ▸ hidx_lt) hidx_lt hstIdx_live
              exact ⟨j, Nat.le_trans hj_le (Nat.le_of_lt (hlen ▸ hidx_lt)),
                Nat.lt_trans hj1 (by simp), hlen' ▸ Nat.lt_trans hj1 (by simp), raw, cj,
                (List.getElem_append_left hj1).trans hax_j,
                (congrArg (fun x : IRMStepState => x.core.isSome)
                  (List.getElem_append_left (hlen ▸ hj1))).trans hlive_j⟩
      | merge idx v sgn τ₁ τ₂ c =>
          rw [hs_case] at hv_s
          dsimp only [sn] at hsn_live
          rw [hs_case] at hsn_live
          dsimp only [stepInitIRMState] at hsn_live
          cases hg : st[idx]? with
          | none => rw [hg] at hsn_live; cases hsn_live
          | some stIdx =>
              have hidx_lt : idx < st.length := (List.getElem?_eq_some_iff.mp hg).1
              have hidx_eq : st[idx]'hidx_lt = stIdx := (List.getElem?_eq_some_iff.mp hg).2
              have hstIdx_live : stIdx.core.isSome = true := by
                rw [hg] at hsn_live; simpa using hsn_live
              rw [← hidx_eq] at hstIdx_live
              obtain ⟨j, hj_le, hj1, hj2, raw, cj, hax_j, hlive_j⟩ :=
                hax idx (hlen ▸ hidx_lt) hidx_lt hstIdx_live
              exact ⟨j, Nat.le_trans hj_le (Nat.le_of_lt (hlen ▸ hidx_lt)),
                Nat.lt_trans hj1 (by simp), hlen' ▸ Nat.lt_trans hj1 (by simp), raw, cj,
                (List.getElem_append_left hj1).trans hax_j,
                (congrArg (fun x : IRMStepState => x.core.isSome)
                  (List.getElem_append_left (hlen ▸ hj1))).trans hlive_j⟩
      | resolve piv τ ξ σ iL iR c =>
          rw [hs_case] at hv_s
          dsimp only [sn] at hsn_live
          rw [hs_case] at hsn_live
          dsimp only [stepInitIRMState] at hsn_live
          dsimp only [IRMStep.isValid] at hv_s
          cases hiL : (let cls := steps.map IRMStep.clause; cls[iL]?) with
          | none =>
              rw [hiL] at hv_s; simp only [Bool.and_false] at hv_s; cases hv_s
          | some cL =>
              cases hiR : (let cls := steps.map IRMStep.clause; cls[iR]?) with
              | none =>
                  rw [hiL, hiR] at hv_s; simp only [Bool.and_false] at hv_s; cases hv_s
              | some cR =>
                  have hiL_lt : iL < st.length := by
                    have := (List.getElem?_eq_some_iff.mp hiL).1
                    rw [List.length_map, ← hlen] at this; exact this
                  have hiR_lt : iR < st.length := by
                    have := (List.getElem?_eq_some_iff.mp hiR).1
                    rw [List.length_map, ← hlen] at this; exact this
                  have hiL_get : st[iL]? = some (st[iL]'hiL_lt) := List.getElem?_eq_getElem hiL_lt
                  have hiR_get : st[iR]? = some (st[iR]'hiR_lt) := List.getElem?_eq_getElem hiR_lt
                  dsimp only [Option.bind] at hsn_live
                  rw [hiL_get, hiR_get] at hsn_live
                  dsimp only [Option.bind] at hsn_live
                  cases hdL : (st[iL]'hiL_lt).core with
                  | none =>
                      cases hdR : (st[iR]'hiR_lt).core with
                      | none => rw [hdL, hdR] at hsn_live; cases hsn_live
                      | some dR =>
                          have hstR_live : (st[iR]'hiR_lt).core.isSome = true := by rw [hdR]; rfl
                          obtain ⟨j, hj_le, hj1, hj2, raw, cj, hax_j, hlive_j⟩ :=
                            hax iR (hlen ▸ hiR_lt) hiR_lt hstR_live
                          exact ⟨j, Nat.le_trans hj_le (Nat.le_of_lt (hlen ▸ hiR_lt)),
                            Nat.lt_trans hj1 (by simp), hlen' ▸ Nat.lt_trans hj1 (by simp), raw, cj,
                            (List.getElem_append_left hj1).trans hax_j,
                            (congrArg (fun x : IRMStepState => x.core.isSome)
                  (List.getElem_append_left (hlen ▸ hj1))).trans hlive_j⟩
                  | some dL =>
                      have hstL_live : (st[iL]'hiL_lt).core.isSome = true := by rw [hdL]; rfl
                      obtain ⟨j, hj_le, hj1, hj2, raw, cj, hax_j, hlive_j⟩ :=
                        hax iL (hlen ▸ hiL_lt) hiL_lt hstL_live
                      exact ⟨j, Nat.le_trans hj_le (Nat.le_of_lt (hlen ▸ hiL_lt)),
                        Nat.lt_trans hj1 (by simp), hlen' ▸ Nat.lt_trans hj1 (by simp), raw, cj,
                        (List.getElem_append_left hj1).trans hax_j,
                        (congrArg (fun x : IRMStepState => x.core.isSome)
                  (List.getElem_append_left (hlen ▸ hj1))).trans hlive_j⟩
  refine ⟨hlen', hax', fun k hk => ?_⟩
  by_cases hk_lt : k < steps.length
  · obtain ⟨hs_eq, hst_eq⟩ := hget_lt k hk_lt
    have hprev := hstep k hk_lt
    dsimp only at hprev ⊢
    rw [hs_eq, hst_eq]
    refine ⟨hprev.1, hprev.2.1, hprev.2.2.1, ?_, ?_, ?_⟩
    · intro idx ξ c hmeq
      obtain ⟨hidx, hloc, hceq, himp⟩ := hprev.2.2.2.1 idx ξ c hmeq
      have hsI := (hget_lt idx (Nat.lt_trans hidx hk_lt)).1
      refine ⟨hidx, hloc, hsI.symm ▸ hceq, fun hlive => ?_⟩
      obtain ⟨d₀, hd₀, hcore⟩ := himp hlive
      have hd₀' : st'[idx]'(hlen' ▸ Nat.lt_trans hidx hk) = st[idx]'(hlen ▸ Nat.lt_trans hidx hk_lt) := by
        dsimp only [st']; exact List.getElem_append_left (hlen ▸ Nat.lt_trans hidx hk_lt)
      exact ⟨d₀, hd₀'.symm ▸ hd₀, hcore⟩
    · intro idx v sgn τ₁ τ₂ c hmeq
      obtain ⟨hidx, hloc, hrefc, hcore⟩ := hprev.2.2.2.2.1 idx v sgn τ₁ τ₂ c hmeq
      have hsI := (hget_lt idx (Nat.lt_trans hidx hk_lt)).1
      have hd₀' : st'[idx]'(hlen' ▸ Nat.lt_trans hidx hk) = st[idx]'(hlen ▸ Nat.lt_trans hidx hk_lt) := by
        dsimp only [st']; exact List.getElem_append_left (hlen ▸ Nat.lt_trans hidx hk_lt)
      exact ⟨hidx, hloc, hsI.symm ▸ hrefc, hcore.trans (congrArg IRMStepState.core hd₀'.symm)⟩
    · intro piv τ ξ σ iL iR c hmeq
      obtain ⟨hiL, hiR, hex, hdom, hpL, hpR, hceq, hunlock, hlockF, hlockT⟩ :=
        hprev.2.2.2.2.2 piv τ ξ σ iL iR c hmeq
      have hsL := (hget_lt iL (Nat.lt_trans hiL hk_lt)).1
      have hsR := (hget_lt iR (Nat.lt_trans hiR hk_lt)).1
      have hstL := (hget_lt iL (Nat.lt_trans hiL hk_lt)).2
      have hstR := (hget_lt iR (Nat.lt_trans hiR hk_lt)).2
      refine ⟨hiL, hiR, hex, hdom, hsL.symm ▸ hpL, hsR.symm ▸ hpR,
        hsL.symm ▸ hsR.symm ▸ hceq, ?_, ?_, ?_⟩
      · intro hl hlv; obtain ⟨ht, dL, dR, h1, h2, h3, h4, h5⟩ := hunlock hl hlv
        exact ⟨ht, dL, dR, hstL.symm ▸ h1, hstR.symm ▸ h2, h3, h4, h5⟩
      · intro hl hlv; obtain ⟨dL, h1, h2, h3⟩ := hlockF hl hlv
        exact ⟨dL, hstL.symm ▸ h1, hsL.symm ▸ h2, h3⟩
      · intro hl hlv; obtain ⟨dR, h1, h2, h3⟩ := hlockT hl hlv
        exact ⟨dR, hstR.symm ▸ h1, hsR.symm ▸ h2, h3⟩
  · have hk_eq : k = steps.length := by
      simp only [List.length_append, List.length_singleton] at hk; omega
    subst hk_eq
    have hs_eq : steps'[steps.length]'hk = s := by dsimp only [steps']; simp
    have hst_eq : st'[steps.length]'(hlen' ▸ hk) = sn := by
      dsimp only [st']; rw [List.getElem_append_right (by dsimp only [st]; omega)]; simp [st, hlen]
    dsimp only
    rw [hs_eq, hst_eq]
    dsimp only [sn]
    cases s with
    | axiomClause raw c =>
        dsimp only [IRMStep.isValid, IRMStep.clause] at hv_s
        obtain ⟨hmem_raw, hwf, huf⟩ := by simpa only [Bool.and_eq_true, Bool.and_assoc] using hv_s
        have hraw : raw ∈ Φ.matrix := of_decide_eq_true hmem_raw
        refine ⟨hwf, ?_, ?_, fun _ _ _ h => (by cases h), fun _ _ _ _ _ _ h => (by cases h),
          fun _ _ _ _ _ _ _ h => (by cases h)⟩
        · intro dK hdK
          have hdc : dK = c := by simpa [stepInitIRMState] using hdK.symm
          subst hdc
          exact ⟨irmVarsAbove_zero_of_wf Φ.wf_prefix hwf,
            fun l _ => irmLitMatchesAssign_zero Φ.qprefix _ l,
            fun u _ hlt => False.elim (Nat.not_lt_zero _ hlt),
            irmClauseRefines_refl Φ.wf_prefix hwf⟩
        · intro raw' c' heq; injection heq with hr hc; subst hr; subst hc
          have hax_eq : ∃ ξ, univLitsFalsifying Φ.qprefix raw = some ξ ∧
              irmClauseEq c (irmAxiomClause Φ.qprefix raw ξ) = true := by
            cases h : univLitsFalsifying Φ.qprefix raw with
            | none => rw [h] at huf; cases huf
            | some ξ => rw [h] at huf; exact ⟨ξ, rfl, huf⟩
          refine ⟨hraw, by simp [stepInitIRMState], hax_eq, fun _ => ?_⟩
          refine ⟨fun _ _ hlt => False.elim (Nat.not_lt_zero _ hlt), c,
            by simp [stepInitIRMState],
            ⟨fun l hl => ⟨l, hl, rfl, rfl⟩, fun lc hl _ => ⟨lc, hl, rfl, rfl⟩⟩⟩
    | inst idx ξ c =>
        dsimp only [IRMStep.isValid, IRMStep.clause] at hv_s
        obtain ⟨hwf, hprev_idx⟩ := Bool.and_eq_true_iff.mp hv_s
        cases hg : (let cls := steps.map IRMStep.clause; cls[idx]?) with
        | none => rw [hg] at hprev_idx; cases hprev_idx
        | some c₀ =>
            rw [hg] at hprev_idx
            have hidx_lt : idx < steps.length := by
              have := (List.getElem?_eq_some_iff.mp hg).1; rwa [List.length_map] at this
            have hc₀_eq : (steps[idx]'hidx_lt).clause = c₀ := by
              simpa [List.getElem_map] using (List.getElem?_eq_some_iff.mp hg).2
            have hst_idx_get : st[idx]? = some (st[idx]'(hlen ▸ hidx_lt)) :=
              List.getElem?_eq_getElem (hlen ▸ hidx_lt)
            have hprev_props := hstep idx hidx_lt
            have hce := irmClauseEq_mem hprev_idx
            refine ⟨hwf, ?_, fun _ _ h => (by cases h), ?_, fun _ _ _ _ _ _ h => (by cases h),
              fun _ _ _ _ _ _ _ h => (by cases h)⟩
            · intro dK hdK
              dsimp only [stepInitIRMState] at hdK
              have hst_idx : st[idx]?.bind IRMStepState.core = (st[idx]'(hlen ▸ hidx_lt)).core := by
                rw [hst_idx_get]; rfl
              rw [hst_idx] at hdK
              cases hd₀ : (st[idx]'(hlen ▸ hidx_lt)).core with
              | none => rw [hd₀] at hdK; cases hdK
              | some d₀ =>
                  rw [hd₀] at hdK
                  injection hdK with hdc; subst hdc
                  obtain ⟨hva0, _, _, href0⟩ := hprev_props.2.1 d₀ hd₀
                  refine ⟨?_, fun l _ => irmLitMatchesAssign_zero Φ.qprefix _ l,
                    fun u _ hlt => False.elim (Nat.not_lt_zero _ hlt), ?_⟩
                  · intro l hl
                    rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                    obtain ⟨hex0, hge0, _, _⟩ := hva0 l₀ hl₀
                    exact ⟨hex0, hge0, (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm,
                      irmCanonAnnot_of_canon Φ.wf_prefix (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm⟩
                  · intro l hl
                    rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                    obtain ⟨lc, hlc, hlv, hls, hla⟩ := href0 l₀ hl₀
                    have hlc_wf := irmClauseWF_props hprev_props.1 lc (hc₀_eq ▸ hlc)
                    have hl0_wf := hva0 l₀ hl₀
                    have hm : irmInstLit Φ.qprefix ξ lc ∈ irmInstClause Φ.qprefix ξ c₀ :=
                      List.mem_map.mpr ⟨lc, hc₀_eq ▸ hlc, rfl⟩
                    refine ⟨irmInstLit Φ.qprefix ξ lc, hce.2 _ hm, hlv, hls, ?_⟩
                    dsimp only [irmInstLit]
                    rw [hlv]
                    exact irmAnnotRefines_irmInstAnnot Φ.wf_prefix hla hl0_wf.2.2.1 (hlv ▸ hlc_wf.2)
            · intro idx' ξ' c' heq; injection heq with hi hξ hc; subst hi; subst hξ; subst hc
              refine ⟨hidx_lt, by simp [stepInitIRMState],
                by rw [List.getElem_append_left hidx_lt, hc₀_eq]; exact hprev_idx,
                fun hlive => ?_⟩
              have hst_idx : st[idx]?.bind IRMStepState.core = (st[idx]'(hlen ▸ hidx_lt)).core := by
                rw [hst_idx_get]; rfl
              rw [List.getElem_append_left (hlen ▸ hidx_lt)]
              dsimp only [stepInitIRMState] at hlive ⊢
              rw [hst_idx] at hlive ⊢
              cases hd₀ : (st[idx]'(hlen ▸ hidx_lt)).core with
              | none => rw [hd₀] at hlive; cases hlive
              | some d₀ =>
                  refine ⟨d₀, rfl, ?_⟩
                  cases hd₀_e : d₀.isEmpty
                  · simp only [List.isEmpty_eq_false_iff] at hd₀_e
                    have hne : (irmInstClause Φ.qprefix ξ d₀).isEmpty = false := by
                      simp [irmInstClause, List.isEmpty_eq_false_iff, hd₀_e]
                    have hfilt : (irmInstClause Φ.qprefix ξ d₀).filter
                        (irmLitMatchesAssign Φ.qprefix 0 (fun _ => false)) =
                        irmInstClause Φ.qprefix ξ d₀ := by
                      rw [List.filter_eq_self]
                      intro l _; exact irmLitMatchesAssign_zero Φ.qprefix _ l
                    simp [hfilt, hne]
                  · simp [List.isEmpty_iff.mp hd₀_e, irmInstClause]
    | merge idx v sgn τ₁ τ₂ c =>
        
        dsimp only [IRMStep.isValid, IRMStep.clause] at hv_s
        obtain ⟨_, hsame, hwf, hprev_idx⟩ := by
          simpa only [Bool.and_eq_true, Bool.and_assoc] using hv_s
        cases hg : (let cls := steps.map IRMStep.clause; cls[idx]?) with
        | none => rw [hg] at hprev_idx; cases hprev_idx
        | some c₀ =>
            rw [hg] at hprev_idx
            obtain ⟨hp1, hp2, hceq⟩ := by
              simpa [Bool.and_assoc] using hprev_idx
            have hidx_lt : idx < steps.length := by
              have := (List.getElem?_eq_some_iff.mp hg).1; rwa [List.length_map] at this
            have hc₀_eq : (steps[idx]'hidx_lt).clause = c₀ := by
              simpa [List.getElem_map] using (List.getElem?_eq_some_iff.mp hg).2
            have hst_idx_get : st[idx]? = some (st[idx]'(hlen ▸ hidx_lt)) :=
              List.getElem?_eq_getElem (hlen ▸ hidx_lt)
            have hprev_props := hstep idx hidx_lt
            have hce := irmClauseEq_mem hceq
            have hmerge_ref := irmAnnotRefines_irmMergeAnnot Φ.wf_prefix hsame
            have href_c0_c : irmClauseRefines c₀ c := by
              intro lc hlc
              have hlc_wf := irmClauseWF_props hprev_props.1 lc (hc₀_eq ▸ hlc)
              let p₁ : IRMLit := ⟨v, sgn, τ₁⟩
              let p₂ : IRMLit := ⟨v, sgn, τ₂⟩
              let pM : IRMLit := ⟨v, sgn, irmMergeAnnot Φ.qprefix v τ₁ τ₂⟩
              by_cases h1 : lc = p₁
              · refine ⟨pM, hce.2 _ (by simp [pM]), ?_, ?_, ?_⟩
                · rw [h1]
                · rw [h1]
                · rw [h1]; exact hmerge_ref.1
              · by_cases h2 : lc = p₂
                · refine ⟨pM, hce.2 _ (by simp [pM]), ?_, ?_, ?_⟩
                  · rw [h2]
                  · rw [h2]
                  · rw [h2]; exact hmerge_ref.2
                · have hin : lc ∈ c₀.filter (fun l => l != p₁ && l != p₂) ++ [pM] :=
                    List.mem_append_left _ (List.mem_filter.mpr ⟨hlc,
                      Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr h1, bne_iff_ne.mpr h2⟩⟩)
                  exact ⟨lc, hce.2 _ hin, rfl, rfl, irmAnnotRefines_refl Φ.wf_prefix hlc_wf.2⟩
            refine ⟨hwf, ?_, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), ?_,
              fun _ _ _ _ _ _ _ h => (by cases h)⟩
            · intro dK hdK
              have hst_idx : st[idx]?.bind IRMStepState.core = (st[idx]'(hlen ▸ hidx_lt)).core := by
                rw [hst_idx_get]; rfl
              dsimp only [stepInitIRMState] at hdK
              rw [hst_idx] at hdK
              obtain ⟨hva0, hm0, hom0, href0⟩ := hprev_props.2.1 dK hdK
              exact ⟨hva0, hm0, hom0, irmClauseRefines_trans href0 (hc₀_eq ▸ href_c0_c)⟩
            · intro idx' v' sgn' τ₁' τ₂' c' heq
              injection heq with hi _ _ _ _ hc'
              subst hi; subst hc'
              refine ⟨hidx_lt, by simp [stepInitIRMState], ?_, ?_⟩
              · rw [List.getElem_append_left hidx_lt, hc₀_eq]; exact href_c0_c
              · have hst_idx : st[idx]?.bind IRMStepState.core = (st[idx]'(hlen ▸ hidx_lt)).core := by
                  rw [hst_idx_get]; rfl
                rw [List.getElem_append_left (hlen ▸ hidx_lt)]
                dsimp only [stepInitIRMState]
                rw [hst_idx]
    | resolve piv τ ξ σ iL iR c =>
        
        dsimp only [IRMStep.isValid, IRMStep.clause] at hv_s
        obtain ⟨hex_piv, hdom_ok, hwf, hres_rest⟩ := by
          simpa only [Bool.and_eq_true, Bool.and_assoc] using hv_s
        cases hiL : (let cls := steps.map IRMStep.clause; cls[iL]?) with
        | none => rw [hiL] at hres_rest; cases hres_rest
        | some cL =>
            cases hiR : (let cls := steps.map IRMStep.clause; cls[iR]?) with
            | none => rw [hiL, hiR] at hres_rest; cases hres_rest
            | some cR =>
                rw [hiL, hiR] at hres_rest
                obtain ⟨hpL_m, hpR_m, hceq⟩ := by
                  simpa only [Bool.and_eq_true, Bool.and_assoc] using hres_rest
                have hpL : ⟨piv, true, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)⟩ ∈ cL :=
                  of_decide_eq_true hpL_m
                have hpR : ⟨piv, false, irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)⟩ ∈ cR :=
                  of_decide_eq_true hpR_m
                have hiL_lt : iL < steps.length := by
                  have := (List.getElem?_eq_some_iff.mp hiL).1; rwa [List.length_map] at this
                have hiR_lt : iR < steps.length := by
                  have := (List.getElem?_eq_some_iff.mp hiR).1; rwa [List.length_map] at this
                have hcL_eq : (steps[iL]'hiL_lt).clause = cL := by
                  simpa [List.getElem_map] using (List.getElem?_eq_some_iff.mp hiL).2
                have hcR_eq : (steps[iR]'hiR_lt).clause = cR := by
                  simpa [List.getElem_map] using (List.getElem?_eq_some_iff.mp hiR).2
                have hstL_get : st[iL]? = some (st[iL]'(hlen ▸ hiL_lt)) :=
                  List.getElem?_eq_getElem (hlen ▸ hiL_lt)
                have hstR_get : st[iR]? = some (st[iR]'(hlen ▸ hiR_lt)) :=
                  List.getElem?_eq_getElem (hlen ▸ hiR_lt)
                have hprevL := hstep iL hiL_lt
                have hprevR := hstep iR hiR_lt
                have hce := irmClauseEq_mem hceq
                let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
                let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
                let pL : IRMLit := ⟨piv, true, τL⟩
                let pR : IRMLit := ⟨piv, false, τR⟩
                refine ⟨hwf, ?_, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h),
                  fun _ _ _ _ _ _ h => (by cases h), ?_⟩
                · intro dK hdK
                  have hdK_va_ref : irmVarsAbove Φ.qprefix 0 dK ∧ irmClauseRefines dK c := by
                    have hwfL := hprevL.1
                    have hwfR := hprevR.1
                    have href_subL : ∀ dL, (st[iL]'(hlen ▸ hiL_lt)).core = some dL →
                        ∀ l ∈ dL, (!irmIsPivotMatch piv true τL l) = true →
                        ∃ lc ∈ cL.filter (· != pL), lc.var = l.var ∧ lc.sign = l.sign ∧
                          irmAnnotRefines l.annot lc.annot = true := by
                      intro dL hdL l hl hnotm
                      obtain ⟨lc, hlc, hlv, hls, hla⟩ := (hprevL.2.1 dL hdL).2.2.2 l hl
                      rw [hcL_eq] at hlc
                      refine ⟨lc, List.mem_filter.mpr ⟨hlc, bne_iff_ne.mpr fun heq => ?_⟩, hlv, hls, hla⟩
                      have hlv' : l.var = piv := hlv.symm.trans (congrArg IRMLit.var heq)
                      have hls' : l.sign = true := hls.symm.trans (congrArg IRMLit.sign heq)
                      have hla' : irmAnnotRefines l.annot τL = true := by rw [heq] at hla; exact hla
                      have hm : irmIsPivotMatch piv true τL l = true := by
                        simp [irmIsPivotMatch, hlv', hls', hla']
                      rw [hm] at hnotm; cases hnotm
                    have href_subR : ∀ dR, (st[iR]'(hlen ▸ hiR_lt)).core = some dR →
                        ∀ l ∈ dR, (!irmIsPivotMatch piv false τR l) = true →
                        ∃ lc ∈ cR.filter (· != pR), lc.var = l.var ∧ lc.sign = l.sign ∧
                          irmAnnotRefines l.annot lc.annot = true := by
                      intro dR hdR l hl hnotm
                      obtain ⟨lc, hlc, hlv, hls, hla⟩ := (hprevR.2.1 dR hdR).2.2.2 l hl
                      rw [hcR_eq] at hlc
                      refine ⟨lc, List.mem_filter.mpr ⟨hlc, bne_iff_ne.mpr fun heq => ?_⟩, hlv, hls, hla⟩
                      have hlv' : l.var = piv := hlv.symm.trans (congrArg IRMLit.var heq)
                      have hls' : l.sign = false := hls.symm.trans (congrArg IRMLit.sign heq)
                      have hla' : irmAnnotRefines l.annot τR = true := by rw [heq] at hla; exact hla
                      have hm : irmIsPivotMatch piv false τR l = true := by
                        simp [irmIsPivotMatch, hlv', hls', hla']
                      rw [hm] at hnotm; cases hnotm
                    have hinstL : ∀ (sub : IRMClause) (hva : irmVarsAbove Φ.qprefix 0 sub)
                        (hsub : ∀ l ∈ sub, ∃ lc ∈ cL.filter (· != pL), lc.var = l.var ∧ lc.sign = l.sign ∧
                          irmAnnotRefines l.annot lc.annot = true),
                        irmVarsAbove Φ.qprefix 0 (irmInstClauseLD Φ.qprefix σ sub) ∧
                        irmClauseRefines (irmInstClauseLD Φ.qprefix σ sub) c := by
                      intro sub hva hsub
                      constructor
                      · intro l hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                        obtain ⟨hex0, hge0, _, _⟩ := hva l₀ hl₀
                        exact ⟨hex0, hge0, (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm,
                          irmCanonAnnot_of_canon Φ.wf_prefix (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm⟩
                      · intro l hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                        obtain ⟨lc, hlc, hlv, hls, hla⟩ := hsub l₀ hl₀
                        have hlc_mem : lc ∈ cL := (List.mem_filter.mp hlc).1
                        have hlc_wf := irmClauseWF_props hwfL lc (hcL_eq ▸ hlc_mem)
                        have hl0_wf := hva l₀ hl₀
                        have hm : irmInstLitLD Φ.qprefix σ lc ∈
                            irmInstClauseLD Φ.qprefix σ (cL.filter (· != pL)) ++
                            irmInstClauseLD Φ.qprefix ξ (cR.filter (· != pR)) :=
                          List.mem_append_left _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩)
                        refine ⟨irmInstLitLD Φ.qprefix σ lc, hce.2 _ hm, hlv, hls, ?_⟩
                        dsimp only [irmInstLitLD]; rw [hlv]
                        exact irmAnnotRefines_irmInstAnnotLD Φ.wf_prefix hla hl0_wf.2.2.1 (hlv ▸ hlc_wf.2)
                    have hinstR : ∀ (sub : IRMClause) (hva : irmVarsAbove Φ.qprefix 0 sub)
                        (hsub : ∀ l ∈ sub, ∃ lc ∈ cR.filter (· != pR), lc.var = l.var ∧ lc.sign = l.sign ∧
                          irmAnnotRefines l.annot lc.annot = true),
                        irmVarsAbove Φ.qprefix 0 (irmInstClauseLD Φ.qprefix ξ sub) ∧
                        irmClauseRefines (irmInstClauseLD Φ.qprefix ξ sub) c := by
                      intro sub hva hsub
                      constructor
                      · intro l hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                        obtain ⟨hex0, hge0, _, _⟩ := hva l₀ hl₀
                        exact ⟨hex0, hge0, (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm,
                          irmCanonAnnot_of_canon Φ.wf_prefix (irmCanonAnnot_idem' Φ.wf_prefix l₀.var _).symm⟩
                      · intro l hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                        obtain ⟨lc, hlc, hlv, hls, hla⟩ := hsub l₀ hl₀
                        have hlc_mem : lc ∈ cR := (List.mem_filter.mp hlc).1
                        have hlc_wf := irmClauseWF_props hwfR lc (hcR_eq ▸ hlc_mem)
                        have hl0_wf := hva l₀ hl₀
                        have hm : irmInstLitLD Φ.qprefix ξ lc ∈
                            irmInstClauseLD Φ.qprefix σ (cL.filter (· != pL)) ++
                            irmInstClauseLD Φ.qprefix ξ (cR.filter (· != pR)) :=
                          List.mem_append_right _ (List.mem_map.mpr ⟨lc, hlc, rfl⟩)
                        refine ⟨irmInstLitLD Φ.qprefix ξ lc, hce.2 _ hm, hlv, hls, ?_⟩
                        dsimp only [irmInstLitLD]; rw [hlv]
                        exact irmAnnotRefines_irmInstAnnotLD Φ.wf_prefix hla hl0_wf.2.2.1 (hlv ▸ hlc_wf.2)
                    have happlyL : ∀ dL, (st[iL]'(hlen ▸ hiL_lt)).core = some dL →
                        (!(dL.any (irmIsPivotMatch piv true τL))) = true →
                        irmApplyLockClause Φ.qprefix 0 (fun _ => false) σ dL = some dK →
                        irmVarsAbove Φ.qprefix 0 dK ∧ irmClauseRefines dK c := by
                      intro dL hdL hnom happ
                      have hvaL := (hprevL.2.1 dL hdL).1
                      have hnot_m : ∀ l ∈ dL, (!irmIsPivotMatch piv true τL l) = true := by
                        intro l hl
                        cases hpm : irmIsPivotMatch piv true τL l
                        · rfl
                        · exfalso; have ha : dL.any (irmIsPivotMatch piv true τL) = true :=
                            List.any_eq_true.mpr ⟨l, hl, hpm⟩
                          rw [ha] at hnom; cases hnom
                      dsimp only [irmApplyLockClause] at happ
                      rw [irmRestrictExt_zero] at happ
                      by_cases he : dL.isEmpty
                      · simp only [he, ↓reduceIte, Option.some.injEq] at happ; subst happ
                        exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
                      · have hef : dL.isEmpty = false := Bool.eq_false_iff.mpr he
                        have hfilt : (irmInstClauseLD Φ.qprefix σ dL).filter
                            (irmLitMatchesAssign Φ.qprefix 0 (fun _ => false)) =
                            irmInstClauseLD Φ.qprefix σ dL := by
                          rw [List.filter_eq_self]; intro l _; exact irmLitMatchesAssign_zero Φ.qprefix _ l
                        simp only [hef, Bool.false_eq_true, ↓reduceIte, hfilt] at happ
                        have hne : (irmInstClauseLD Φ.qprefix σ dL).isEmpty = false := by
                          cases dL with | nil => cases hef | cons _ _ => rfl
                        simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at happ
                        subst happ
                        exact hinstL dL hvaL fun l hl => href_subL dL hdL l hl (hnot_m l hl)
                    have happlyR : ∀ dR, (st[iR]'(hlen ▸ hiR_lt)).core = some dR →
                        (!(dR.any (irmIsPivotMatch piv false τR))) = true →
                        irmApplyLockClause Φ.qprefix 0 (fun _ => false) ξ dR = some dK →
                        irmVarsAbove Φ.qprefix 0 dK ∧ irmClauseRefines dK c := by
                      intro dR hdR hnom happ
                      have hvaR := (hprevR.2.1 dR hdR).1
                      have hnot_m : ∀ l ∈ dR, (!irmIsPivotMatch piv false τR l) = true := by
                        intro l hl
                        cases hpm : irmIsPivotMatch piv false τR l
                        · rfl
                        · exfalso; have ha : dR.any (irmIsPivotMatch piv false τR) = true :=
                            List.any_eq_true.mpr ⟨l, hl, hpm⟩
                          rw [ha] at hnom; cases hnom
                      dsimp only [irmApplyLockClause] at happ
                      rw [irmRestrictExt_zero] at happ
                      by_cases he : dR.isEmpty
                      · simp only [he, ↓reduceIte, Option.some.injEq] at happ; subst happ
                        exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
                      · have hef : dR.isEmpty = false := Bool.eq_false_iff.mpr he
                        have hfilt : (irmInstClauseLD Φ.qprefix ξ dR).filter
                            (irmLitMatchesAssign Φ.qprefix 0 (fun _ => false)) =
                            irmInstClauseLD Φ.qprefix ξ dR := by
                          rw [List.filter_eq_self]; intro l _; exact irmLitMatchesAssign_zero Φ.qprefix _ l
                        simp only [hef, Bool.false_eq_true, ↓reduceIte, hfilt] at happ
                        have hne : (irmInstClauseLD Φ.qprefix ξ dR).isEmpty = false := by
                          cases dR with | nil => cases hef | cons _ _ => rfl
                        simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at happ
                        subst happ
                        exact hinstR dR hvaR fun l hl => href_subR dR hdR l hl (hnot_m l hl)
                    have hstL_b : st[iL]?.bind IRMStepState.core =
                        (st[iL]'(hlen ▸ hiL_lt)).core := by rw [hstL_get]; rfl
                    have hstR_b : st[iR]?.bind IRMStepState.core =
                        (st[iR]'(hlen ▸ hiR_lt)).core := by rw [hstR_get]; rfl
                    dsimp only [stepInitIRMState] at hdK
                    rw [hstL_b, hstR_b] at hdK
                    cases hdL : (st[iL]'(hlen ▸ hiL_lt)).core with
                    | none =>
                        cases hdR : (st[iR]'(hlen ▸ hiR_lt)).core with
                        | none => rw [hdL, hdR] at hdK; cases hdK
                        | some dR =>
                            rw [hdL, hdR] at hdK; dsimp only at hdK
                            by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                            · simp only [τR, hnomR, ↓reduceIte] at hdK
                              exact happlyR dR hdR hnomR hdK
                            · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                Bool.eq_false_iff.mpr hnomR
                              simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte] at hdK; cases hdK
                    | some dL =>
                        cases hdR : (st[iR]'(hlen ▸ hiR_lt)).core with
                        | none =>
                            rw [hdL, hdR] at hdK; dsimp only at hdK
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · simp only [τL, hnomL, ↓reduceIte] at hdK
                              exact happlyL dL hdL hnomL hdK
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hdK; cases hdK
                        | some dR =>
                            rw [hdL, hdR] at hdK; dsimp only at hdK
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · simp only [τL, hnomL, ↓reduceIte] at hdK
                              exact happlyL dL hdL hnomL hdK
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hdK
                              by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                              · simp only [τR, hnomR, ↓reduceIte] at hdK
                                exact happlyR dR hdR hnomR hdK
                              · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                  Bool.eq_false_iff.mpr hnomR
                                simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdK
                                subst hdK
                                have hvaL : irmVarsAbove Φ.qprefix 0
                                    (dL.filter fun l => !irmIsPivotMatch piv true τL l) := fun l hl =>
                                  (hprevL.2.1 dL hdL).1 l (List.mem_filter.mp hl).1
                                have hvaR : irmVarsAbove Φ.qprefix 0
                                    (dR.filter fun l => !irmIsPivotMatch piv false τR l) := fun l hl =>
                                  (hprevR.2.1 dR hdR).1 l (List.mem_filter.mp hl).1
                                have hsubL' : ∀ l ∈ dL.filter (fun l => !irmIsPivotMatch piv true τL l),
                                    ∃ lc ∈ cL.filter (· != pL), lc.var = l.var ∧ lc.sign = l.sign ∧
                                      irmAnnotRefines l.annot lc.annot = true := fun l hl =>
                                  href_subL dL hdL l (List.mem_filter.mp hl).1 (List.mem_filter.mp hl).2
                                have hsubR' : ∀ l ∈ dR.filter (fun l => !irmIsPivotMatch piv false τR l),
                                    ∃ lc ∈ cR.filter (· != pR), lc.var = l.var ∧ lc.sign = l.sign ∧
                                      irmAnnotRefines l.annot lc.annot = true := fun l hl =>
                                  href_subR dR hdR l (List.mem_filter.mp hl).1 (List.mem_filter.mp hl).2
                                obtain ⟨hvaL', hrefL'⟩ := hinstL _ hvaL hsubL'
                                obtain ⟨hvaR', hrefR'⟩ := hinstR _ hvaR hsubR'
                                refine ⟨fun l hl => (List.mem_append.mp hl).elim (hvaL' l) (hvaR' l),
                                  fun l hl => (List.mem_append.mp hl).elim (hrefL' l) (hrefR' l)⟩
                  exact ⟨hdK_va_ref.1, fun l _ => irmLitMatchesAssign_zero Φ.qprefix _ l,
                    fun u _ hlt => False.elim (Nat.not_lt_zero _ hlt), hdK_va_ref.2⟩
                · intro piv' τ' ξ' σ' iL' iR' c' heq
                  injection heq with hpiv hτ hξ hσ hiL' hiR' hc'
                  subst hpiv; subst hτ; subst hξ; subst hσ; subst hiL'; subst hiR'; subst hc'
                  refine ⟨hiL_lt, hiR_lt, hex_piv, hdom_ok,
                    by rw [List.getElem_append_left hiL_lt, hcL_eq]; exact hpL,
                    by rw [List.getElem_append_left hiR_lt, hcR_eq]; exact hpR,
                    by rw [List.getElem_append_left hiL_lt, List.getElem_append_left hiR_lt,
                         hcL_eq, hcR_eq]; exact hceq,
                    ?_, ?_, ?_⟩
                  · intro hlock_none hlive
                    have hstL_b : st[iL]?.bind IRMStepState.core =
                        (st[iL]'(hlen ▸ hiL_lt)).core := by rw [hstL_get]; rfl
                    have hstR_b : st[iR]?.bind IRMStepState.core =
                        (st[iR]'(hlen ▸ hiR_lt)).core := by rw [hstR_get]; rfl
                    rw [List.getElem_append_left (hlen ▸ hiL_lt), List.getElem_append_left (hlen ▸ hiR_lt)]
                    dsimp only [stepInitIRMState] at hlock_none hlive ⊢
                    rw [hstL_b, hstR_b] at hlock_none hlive ⊢
                    cases hdL : (st[iL]'(hlen ▸ hiL_lt)).core with
                    | none =>
                        cases hdR : (st[iR]'(hlen ▸ hiR_lt)).core with
                        | none => rw [hdL, hdR] at hlive; cases hlive
                        | some dR =>
                            rw [hdL, hdR] at hlock_none hlive
                            by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                            · simp only [τR, hnomR, ↓reduceIte] at hlock_none; cases hlock_none
                            · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                Bool.eq_false_iff.mpr hnomR
                              simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte] at hlive; cases hlive
                    | some dL =>
                        cases hdR : (st[iR]'(hlen ▸ hiR_lt)).core with
                        | none =>
                            rw [hdL, hdR] at hlock_none hlive
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · simp only [τL, hnomL, ↓reduceIte] at hlock_none; cases hlock_none
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hlive; cases hlive
                        | some dR =>
                            rw [hdL, hdR] at hlock_none hlive
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · simp only [τL, hnomL, ↓reduceIte] at hlock_none; cases hlock_none
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hlock_none hlive ⊢
                              by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                              · simp only [τR, hnomR, ↓reduceIte] at hlock_none; cases hlock_none
                              · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                  Bool.eq_false_iff.mpr hnomR
                                simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte] at hlock_none hlive ⊢
                                have hmL : dL.any (irmIsPivotMatch piv true τL) = true := by
                                  cases h : dL.any (irmIsPivotMatch piv true τL)
                                  · rw [h] at hnomLf; cases hnomLf
                                  · rfl
                                have hmR : dR.any (irmIsPivotMatch piv false τR) = true := by
                                  cases h : dR.any (irmIsPivotMatch piv false τR)
                                  · rw [h] at hnomRf; cases hnomRf
                                  · rfl
                                refine ⟨Nat.zero_le _, dL, dR, rfl, rfl, hmL, hmR, ?_⟩
                                rw [irmRestrictExt_zero, irmRestrictExt_zero]
                                split_ifs with he
                                · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp he
                                  rw [List.isEmpty_iff.mp h1, List.isEmpty_iff.mp h2]; rfl
                                · rfl
                  · intro hlockF hlive
                    have hstL_b : st[iL]?.bind IRMStepState.core =
                        (st[iL]'(hlen ▸ hiL_lt)).core := by rw [hstL_get]; rfl
                    have hstR_b : st[iR]?.bind IRMStepState.core =
                        (st[iR]'(hlen ▸ hiR_lt)).core := by rw [hstR_get]; rfl
                    rw [List.getElem_append_left (hlen ▸ hiL_lt)]
                    dsimp only [stepInitIRMState] at hlockF hlive ⊢
                    rw [hstL_b, hstR_b] at hlockF hlive ⊢
                    cases hdL : (st[iL]'(hlen ▸ hiL_lt)).core with
                    | none =>
                        cases hdR : (st[iR]'(hlen ▸ hiR_lt)).core with
                        | none => rw [hdL, hdR] at hlive; cases hlive
                        | some dR =>
                            rw [hdL, hdR] at hlockF hlive
                            by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                            · simp only [τR, hnomR, ↓reduceIte] at hlockF; cases hlockF
                            · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                Bool.eq_false_iff.mpr hnomR
                              simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte] at hlive; cases hlive
                    | some dL =>
                        cases hdR : (st[iR]'(hlen ▸ hiR_lt)).core with
                        | none =>
                            rw [hdL, hdR] at hlockF hlive
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · have hnomLf' : dL.any (irmIsPivotMatch piv true τL) = false := by
                                cases h : dL.any (irmIsPivotMatch piv true τL)
                                · rfl
                                · rw [h] at hnomL; cases hnomL
                              have hrefL' := irmClauseRefines_filter_ne_of_noMatch
                                (hprevL.2.1 dL hdL).2.2.2 hnomLf'
                              rw [List.getElem_append_left hiL_lt]
                              exact ⟨dL, rfl, hrefL', by simp only [τL, hnomL, ↓reduceIte]⟩
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hlive; cases hlive
                        | some dR =>
                            rw [hdL, hdR] at hlockF hlive
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · have hnomLf' : dL.any (irmIsPivotMatch piv true τL) = false := by
                                cases h : dL.any (irmIsPivotMatch piv true τL)
                                · rfl
                                · rw [h] at hnomL; cases hnomL
                              have hrefL' := irmClauseRefines_filter_ne_of_noMatch
                                (hprevL.2.1 dL hdL).2.2.2 hnomLf'
                              rw [List.getElem_append_left hiL_lt]
                              exact ⟨dL, rfl, hrefL', by simp only [τL, hnomL, ↓reduceIte]⟩
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hlockF hlive
                              by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                              · simp only [τR, hnomR, ↓reduceIte] at hlockF; cases hlockF
                              · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                  Bool.eq_false_iff.mpr hnomR
                                simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte] at hlockF; cases hlockF
                  · intro hlockT hlive
                    have hstL_b : st[iL]?.bind IRMStepState.core =
                        (st[iL]'(hlen ▸ hiL_lt)).core := by rw [hstL_get]; rfl
                    have hstR_b : st[iR]?.bind IRMStepState.core =
                        (st[iR]'(hlen ▸ hiR_lt)).core := by rw [hstR_get]; rfl
                    rw [List.getElem_append_left (hlen ▸ hiR_lt)]
                    dsimp only [stepInitIRMState] at hlockT hlive ⊢
                    rw [hstL_b, hstR_b] at hlockT hlive ⊢
                    cases hdR : (st[iR]'(hlen ▸ hiR_lt)).core with
                    | none =>
                        cases hdL : (st[iL]'(hlen ▸ hiL_lt)).core with
                        | none => rw [hdL, hdR] at hlive; cases hlive
                        | some dL =>
                            rw [hdL, hdR] at hlockT hlive
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · simp only [τL, hnomL, ↓reduceIte] at hlockT; cases hlockT
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hlive; cases hlive
                    | some dR =>
                        cases hdL : (st[iL]'(hlen ▸ hiL_lt)).core with
                        | none =>
                            rw [hdL, hdR] at hlockT hlive
                            by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                            · have hnomRf' : dR.any (irmIsPivotMatch piv false τR) = false := by
                                cases h : dR.any (irmIsPivotMatch piv false τR)
                                · rfl
                                · rw [h] at hnomR; cases hnomR
                              have hrefR' := irmClauseRefines_filter_ne_of_noMatch
                                (hprevR.2.1 dR hdR).2.2.2 hnomRf'
                              rw [List.getElem_append_left hiR_lt]
                              exact ⟨dR, rfl, hrefR', by simp only [τR, hnomR, ↓reduceIte]⟩
                            · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                Bool.eq_false_iff.mpr hnomR
                              simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte] at hlive; cases hlive
                        | some dL =>
                            rw [hdL, hdR] at hlockT hlive
                            by_cases hnomL : (!(dL.any (irmIsPivotMatch piv true τL))) = true
                            · simp only [τL, hnomL, ↓reduceIte] at hlockT; cases hlockT
                            · have hnomLf : (!(dL.any (irmIsPivotMatch piv true τL))) = false :=
                                Bool.eq_false_iff.mpr hnomL
                              simp only [τL, hnomLf, Bool.false_eq_true, ↓reduceIte] at hlockT hlive ⊢
                              by_cases hnomR : (!(dR.any (irmIsPivotMatch piv false τR))) = true
                              · have hnomRf' : dR.any (irmIsPivotMatch piv false τR) = false := by
                                  cases h : dR.any (irmIsPivotMatch piv false τR)
                                  · rfl
                                  · rw [h] at hnomR; cases hnomR
                                have hrefR' := irmClauseRefines_filter_ne_of_noMatch
                                  (hprevR.2.1 dR hdR).2.2.2 hnomRf'
                                rw [List.getElem_append_left hiR_lt]
                                exact ⟨dR, rfl, hrefR', by simp only [τR, hnomR, ↓reduceIte]⟩
                              · have hnomRf : (!(dR.any (irmIsPivotMatch piv false τR))) = false :=
                                  Bool.eq_false_iff.mpr hnomR
                                simp only [τR, hnomRf, Bool.false_eq_true, ↓reduceIte] at hlockT; cases hlockT

/-- Round-0 initialization satisfies `irmRoundInv` and concludes with `some []`. -/
theorem initIRMState_inv {Φ : PCNF} (π : IRMCalcProof Φ) :
    irmRoundInv Φ 0 (fun _ => false) π.steps (initIRMState Φ.qprefix π.steps) ∧
    ∃ m < π.steps.length, ∃ sm : IRMStepState,
      let st0 := initIRMState Φ.qprefix π.steps
      st0[m]? = some sm ∧ sm.core = some [] := by
  have hpref : ∀ (ss : List IRMStep), irmStepsValid Φ [] ss = true →
      irmRoundInv Φ 0 (fun _ => false) ss (initIRMState Φ.qprefix ss) := by
    intro ss hv
    induction ss using List.reverseRecOn with
    | nil =>
        refine ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk),
          fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    | append_singleton xs x ih =>
        have hsplit : irmStepsValid Φ [] xs = true ∧
            x.isValid Φ (xs.map IRMStep.clause) = true := by
          clear ih
          have hgen : ∀ (ys : List IRMStep) (acc : List IRMClause),
              irmStepsValid Φ acc (ys ++ [x]) = true →
              irmStepsValid Φ acc ys = true ∧
              x.isValid Φ (acc ++ ys.map IRMStep.clause) = true := by
            intro ys
            induction ys with
            | nil =>
                intro acc hval
                simp only [List.nil_append, irmStepsValid, Bool.and_true] at hval
                exact ⟨rfl, by simpa only [List.map_nil, List.append_nil] using hval⟩
            | cons y ys' ihy =>
                intro acc hval
                simp only [List.cons_append, irmStepsValid, Bool.and_eq_true] at hval ⊢
                obtain ⟨hy, hrest⟩ := hval
                have hr := ihy (acc ++ [y.clause]) hrest
                simpa [List.append_assoc] using And.intro (And.intro hy hr.1) hr.2
          simpa using hgen xs [] hv
        exact irmRoundInv_zero_append hsplit.2 (ih hsplit.1)
  have hinit_some : ∀ (ss : List IRMStep), irmStepsValid Φ [] ss = true →
      ∀ (k : Nat) (hk : k < ss.length) (hk' : k < (initIRMState Φ.qprefix ss).length),
        let initSt := initIRMState Φ.qprefix ss
        (initSt[k]'hk').core.isSome = true := by
    intro ss hv
    induction ss using List.reverseRecOn with
    | nil => intro _ hk; cases hk
    | append_singleton xs x ih =>
        have hsplit : irmStepsValid Φ [] xs = true ∧
            x.isValid Φ (xs.map IRMStep.clause) = true := by
          clear ih
          have hgen : ∀ (ys : List IRMStep) (acc : List IRMClause),
              irmStepsValid Φ acc (ys ++ [x]) = true →
              irmStepsValid Φ acc ys = true ∧
              x.isValid Φ (acc ++ ys.map IRMStep.clause) = true := by
            intro ys
            induction ys with
            | nil =>
                intro acc hval
                simp only [List.nil_append, irmStepsValid, Bool.and_true] at hval
                exact ⟨rfl, by simpa only [List.map_nil, List.append_nil] using hval⟩
            | cons y ys' ihy =>
                intro acc hval
                simp only [List.cons_append, irmStepsValid, Bool.and_eq_true] at hval ⊢
                obtain ⟨hy, hrest⟩ := hval
                have hr := ihy (acc ++ [y.clause]) hrest
                simpa [List.append_assoc] using And.intro (And.intro hy hr.1) hr.2
          simpa using hgen xs [] hv
        have hinv_xs := hpref xs hsplit.1
        have ih_xs := ih hsplit.1
        have hinit_app : initIRMState Φ.qprefix (xs ++ [x]) =
            initIRMState Φ.qprefix xs ++
              [stepInitIRMState Φ.qprefix (initIRMState Φ.qprefix xs) x] := by
          simp [initIRMState, List.foldl_append]
        intro k hk hk'
        let initXs := initIRMState Φ.qprefix xs
        let initApp := initIRMState Φ.qprefix (xs ++ [x])
        by_cases hk_lt : k < xs.length
        · have hlt' : k < initXs.length := hinv_xs.1 ▸ hk_lt
          have hget : initApp[k]'hk' = initXs[k]'hlt' := by
            simp only [initApp, hinit_app]; exact List.getElem_append_left hlt'
          change (initApp[k]'hk').core.isSome = true
          rw [hget]; exact ih_xs k hk_lt hlt'
        · have hk_eq : k = xs.length := by
            simp only [List.length_append, List.length_singleton] at hk; omega
          subst hk_eq
          have hget : initApp[xs.length]'hk' = stepInitIRMState Φ.qprefix initXs x := by
            simp [initApp, initXs, hinit_app, hinv_xs.1]
          change (initApp[xs.length]'hk').core.isSome = true
          rw [hget]
          have hval_x := hsplit.2
          let cls := xs.map IRMStep.clause
          cases hx : x with
          | axiomClause raw c => simp [stepInitIRMState]
          | inst idx ξ c =>
              rw [hx] at hval_x
              dsimp only [IRMStep.isValid] at hval_x
              have hidx_lt : idx < xs.length := by
                cases hg : cls[idx]? with
                | none => rw [hg] at hval_x; simp at hval_x
                | some _ =>
                    have := (List.getElem?_eq_some_iff.mp hg).1
                    dsimp only [cls] at this; rw [List.length_map] at this; exact this
              have hst_lt : idx < initXs.length := hinv_xs.1 ▸ hidx_lt
              have hs_idx := ih_xs idx hidx_lt hst_lt
              obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp hs_idx
              dsimp only [stepInitIRMState, initXs]
              rw [List.getElem?_eq_getElem hst_lt]
              dsimp only [Option.bind]
              rw [hd₀]; simp
          | merge idx v sgn τ₁ τ₂ c =>
              rw [hx] at hval_x
              dsimp only [IRMStep.isValid] at hval_x
              have hidx_lt : idx < xs.length := by
                cases hg : cls[idx]? with
                | none => rw [hg] at hval_x; simp at hval_x
                | some _ =>
                    have := (List.getElem?_eq_some_iff.mp hg).1
                    dsimp only [cls] at this; rw [List.length_map] at this; exact this
              have hst_lt : idx < initXs.length := hinv_xs.1 ▸ hidx_lt
              have hs_idx := ih_xs idx hidx_lt hst_lt
              obtain ⟨d₀, hd₀⟩ := Option.isSome_iff_exists.mp hs_idx
              dsimp only [stepInitIRMState, initXs]
              rw [List.getElem?_eq_getElem hst_lt]
              dsimp only [Option.bind]
              rw [hd₀]; simp
          | resolve piv τ ξ σ iL iR c =>
              rw [hx] at hval_x
              dsimp only [IRMStep.isValid] at hval_x
              have hiL_lt : iL < xs.length := by
                cases hg : cls[iL]? with
                | none => rw [hg] at hval_x; simp at hval_x
                | some _ =>
                    have := (List.getElem?_eq_some_iff.mp hg).1
                    dsimp only [cls] at this; rw [List.length_map] at this; exact this
              have hiR_lt : iR < xs.length := by
                cases hg : cls[iR]? with
                | none => rw [hg] at hval_x; cases hg2 : cls[iL]? <;> simp_all
                | some _ =>
                    have := (List.getElem?_eq_some_iff.mp hg).1
                    dsimp only [cls] at this; rw [List.length_map] at this; exact this
              have hstL_lt : iL < initXs.length := hinv_xs.1 ▸ hiL_lt
              have hstR_lt : iR < initXs.length := hinv_xs.1 ▸ hiR_lt
              obtain ⟨dL, hdL⟩ := Option.isSome_iff_exists.mp (ih_xs iL hiL_lt hstL_lt)
              obtain ⟨dR, hdR⟩ := Option.isSome_iff_exists.mp (ih_xs iR hiR_lt hstR_lt)
              dsimp only [stepInitIRMState, initXs]
              rw [List.getElem?_eq_getElem hstL_lt, List.getElem?_eq_getElem hstR_lt]
              dsimp only [Option.bind]
              rw [hdL, hdR]
              have happ_some : ∀ ext d,
                  (irmApplyLockClause Φ.qprefix 0 (fun _ => false) ext d).isSome = true := by
                intro ext d
                dsimp only [irmApplyLockClause]
                rw [irmRestrictExt_zero]
                by_cases he : d.isEmpty
                · simp [he]
                · have hef : d.isEmpty = false := Bool.eq_false_iff.mpr he
                  have hfilt : (irmInstClauseLD Φ.qprefix ext d).filter
                      (irmLitMatchesAssign Φ.qprefix 0 (fun _ => false)) =
                      irmInstClauseLD Φ.qprefix ext d := by
                    rw [List.filter_eq_self]; intro l _; exact irmLitMatchesAssign_zero Φ.qprefix _ l
                  have hne : (irmInstClauseLD Φ.qprefix ext d).isEmpty = false := by
                    simp [irmInstClauseLD, List.isEmpty_eq_false_iff] at hef ⊢; exact hef
                  simp [hef, hfilt, hne]
              let τL' := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
              let τR' := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
              by_cases hL : (!(dL.any (irmIsPivotMatch piv true τL'))) = true
              · simp only [τL', hL, ↓reduceIte, happ_some]
              · have hLf : (!(dL.any (irmIsPivotMatch piv true τL'))) = false :=
                  Bool.eq_false_iff.mpr hL
                simp only [τL', hLf, Bool.false_eq_true, ↓reduceIte]
                by_cases hR : (!(dR.any (irmIsPivotMatch piv false τR'))) = true
                · simp only [τR', hR, ↓reduceIte, happ_some]
                · have hRf : (!(dR.any (irmIsPivotMatch piv false τR'))) = false :=
                    Bool.eq_false_iff.mpr hR
                  simp only [τR', hRf, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
  have hinv := hpref π.steps π.valid
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let m := π.steps.length - 1
  have hm_lt : m < π.steps.length := Nat.sub_lt hpos Nat.one_pos
  have hm' : m < (initIRMState Φ.qprefix π.steps).length := hinv.1 ▸ hm_lt
  have hlast_nil : (π.steps[m]'hm_lt).clause = [] := by
    dsimp only [m]; rw [← List.getLast_eq_getElem π.nonempty]; exact π.concludes_empty
  have hprops := hinv.2.2 m hm_lt
  obtain ⟨dK, hcore⟩ := Option.isSome_iff_exists.mp (hinit_some π.steps π.valid m hm_lt hm')
  have href := (hprops.2.1 dK hcore).2.2.2
  rw [hlast_nil] at href
  have hd_nil : dK = [] := by
    cases dK with
    | nil => rfl
    | cons l ls =>
        obtain ⟨lc, hlc, _⟩ := href l List.mem_cons_self
        cases hlc
  subst hd_nil
  let st0 := initIRMState Φ.qprefix π.steps
  have hm'0 : m < st0.length := hm'
  have hcore0 : (st0[m]'hm'0).core = some [] := hcore
  exact ⟨hinv, m, hm_lt, st0[m]'hm'0, List.getElem?_eq_getElem hm'0, hcore0⟩

/-! ## Section 3: Existential & Universal Round Restriction Lemmas -/

/-- When `irLookup τ u = none`, `irmLookup (irmBoolAnnot τ) u = none`. -/
theorem irmLookup_irmBoolAnnot_eq_none {τ : List (Nat × Bool)} {u : Nat}
    (h : irLookup τ u = none) : irmLookup (irmBoolAnnot τ) u = none := by
  induction τ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨w, b⟩
      dsimp only [irLookup] at h
      rw [List.find?_cons] at h
      dsimp only [irmBoolAnnot, irmLookup]
      rw [List.map_cons, List.find?_cons]
      cases hwu : w == u
      · simp only [hwu] at h ⊢
        exact ih h
      · simp only [hwu] at h; cases h

private theorem mem_irmLookup_isSome {xs : List (Nat × LDPol)} {w : Nat} {pw : LDPol}
    (hmem : (w, pw) ∈ xs) : (irmLookup xs w).isSome = true := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
      rcases hd with ⟨x, px⟩
      dsimp only [irmLookup]
      rw [List.find?_cons]
      by_cases hxw : (x == w) = true
      · simp [hxw]
      · have hne : (x, px) ≠ (w, pw) := fun h => hxw (beq_iff_eq.mpr (congrArg Prod.fst h))
        rcases List.mem_cons.mp hmem with heq | htl
        · exact absurd heq.symm hne
        · have hxwf : (x == w) = false := Bool.eq_false_iff.mpr hxw
          simp only [hxwf]
          exact ih htl

/-- Lookup characterization for `irmInstAnnot`. -/
theorem irmLookup_irmInstAnnot_eq {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α : List (Nat × LDPol)} {ξ : List (Nat × Bool)} {u : Nat} :
    irmLookup (irmInstAnnot P x α ξ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then
        match irmLookup α u with
        | some p => some p
        | none => (irLookup ξ u).map ldPolOfBool
      else none := by
  dsimp only [irmInstAnnot]
  rw [irmLookup_irmCanonAnnot' hnd]
  by_cases hc : isUnivVar P u && decide (levelOf P u < levelOf P x)
  · simp only [hc, ↓reduceIte, irmLookup_append']
    cases hα : irmLookup α u with
    | some p => rfl
    | none =>
        cases hb : irLookup ξ u with
        | none =>
            simp only [irmLookup_irmBoolAnnot_eq_none hb, Option.map_none]
        | some b =>
            simp only [(irmLookup_irmBoolAnnot_iff ξ u b).mpr hb, Option.map_some]
  · have hcf : (isUnivVar P u && decide (levelOf P u < levelOf P x)) = false :=
      Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]

/-- Lookup characterization for `irmInstAnnotLD`. -/
theorem irmLookup_irmInstAnnotLD_eq {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α σ : List (Nat × LDPol)} {u : Nat} :
    irmLookup (irmInstAnnotLD P x α σ) u =
      if isUnivVar P u && decide (levelOf P u < levelOf P x) then
        match irmLookup α u with
        | some p => some p
        | none => irmLookup σ u
      else none := by
  dsimp only [irmInstAnnotLD]
  rw [irmLookup_irmCanonAnnot' hnd, irmLookup_append']
  rfl

private theorem irmAnnotRefines_irmInstAnnotLD_right {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α σ₁ σ₂ : List (Nat × LDPol)}
    (href : irmAnnotRefines σ₁ σ₂ = true) :
    irmAnnotRefines (irmInstAnnotLD P x α σ₁) (irmInstAnnotLD P x α σ₂) = true := by
  dsimp only [irmAnnotRefines] at href ⊢
  obtain ⟨hdom, hall⟩ := Bool.and_eq_true_iff.mp href
  have hdom' : σ₁.map Prod.fst = σ₂.map Prod.fst := of_decide_eq_true hdom
  have hdom_mem : ∀ u, (irmLookup σ₁ u).isSome = true ↔ (irmLookup σ₂ u).isSome = true := by
    intro u; constructor <;> intro h
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hu : u ∈ σ₁.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [hdom'] at hu
      obtain ⟨⟨w, pw⟩, hmem, hw⟩ := List.mem_map.mp hu; dsimp only at hw; subst hw
      exact mem_irmLookup_isSome hmem
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      have hu : u ∈ σ₂.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
      rw [← hdom'] at hu
      obtain ⟨⟨w, pw⟩, hmem, hw⟩ := List.mem_map.mp hu; dsimp only at hw; subst hw
      exact mem_irmLookup_isSome hmem
  have hsame_fst : (irmInstAnnotLD P x α σ₁).map Prod.fst = (irmInstAnnotLD P x α σ₂).map Prod.fst := by
    dsimp only [irmInstAnnotLD]
    have hgen : ∀ (P' : Prefix),
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup (α ++ σ₁) u).map (u, ·)
          else none).map Prod.fst =
        (P'.filterMap fun (q, u) =>
          if q == .univ && decide (levelOf P u < levelOf P x) then
            (irmLookup (α ++ σ₂) u).map (u, ·)
          else none).map Prod.fst := by
      intro P'
      induction P' with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨q, w⟩
          dsimp only [List.filterMap]
          by_cases hc : q == .univ && decide (levelOf P w < levelOf P x)
          · simp only [hc, ↓reduceIte]
            rw [irmLookup_append', irmLookup_append']
            cases hα : irmLookup α w with
            | some p => simp only [Option.map_some, List.map_cons]; exact congrArg (w :: ·) ih
            | none =>
                cases h1 : irmLookup σ₁ w with
                | none =>
                    have h2 : irmLookup σ₂ w = none := by
                      cases h : irmLookup σ₂ w with
                      | none => rfl
                      | some q => have hs := (hdom_mem w).mpr (by rw [h]; rfl); rw [h1] at hs; cases hs
                    rw [h2]; simp only [Option.map_none]; exact ih
                | some p1 =>
                    have hs2 := (hdom_mem w).mp (by rw [h1]; rfl)
                    obtain ⟨p2, h2⟩ := Option.isSome_iff_exists.mp hs2
                    rw [h2]; simp only [Option.map_some, List.map_cons]; exact congrArg (w :: ·) ih
          · have hcf : (q == .univ && decide (levelOf P w < levelOf P x)) = false :=
              Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ih
    exact hgen P
  have hcan1 : irmInstAnnotLD P x α σ₁ = irmCanonAnnot P x (irmInstAnnotLD P x α σ₁) :=
    (irmCanonAnnot_idem' hnd x _).symm
  have hcan2 : irmInstAnnotLD P x α σ₂ = irmCanonAnnot P x (irmInstAnnotLD P x α σ₂) :=
    (irmCanonAnnot_idem' hnd x _).symm
  rw [decide_eq_true hsame_fst, Bool.true_and, List.all_eq_true]
  intro p hp
  have hp_lt := irmCanonAnnot_of_canon hnd hcan1 p.1 p.2 hp
  have hl1 := (irmLookup_eq_some_of_canon hnd hcan1 hp).1
  rw [irmLookup_irmInstAnnotLD_eq hnd] at hl1 ⊢
  have hcond : (isUnivVar P p.1 && decide (levelOf P p.1 < levelOf P x)) = true :=
    Bool.and_eq_true_iff.mpr ⟨hp_lt.1, decide_eq_true hp_lt.2⟩
  simp only [hcond, ↓reduceIte] at hl1 ⊢
  cases hα : irmLookup α p.1 with
  | some pa =>
      rw [hα] at hl1; dsimp only at hl1; injection hl1 with hpa; subst hpa; simp
  | none =>
      rw [hα] at hl1; dsimp only at hl1
      have hm := List.all_eq_true.mp hall (p.1, p.2) (mem_of_irmLookup_eq_some hl1)
      exact hm

/-- Two-sided monotonicity of `irmInstAnnotLD` under `irmAnnotRefines`. -/
theorem irmAnnotRefines_irmInstAnnotLD_both {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x : Nat} {α₁ α₂ σ₁ σ₂ : List (Nat × LDPol)}
    (hα : irmAnnotRefines α₁ α₂ = true) (hσ : irmAnnotRefines σ₁ σ₂ = true)
    (hc1 : α₁ = irmCanonAnnot P x α₁) (hc2 : α₂ = irmCanonAnnot P x α₂) :
    irmAnnotRefines (irmInstAnnotLD P x α₁ σ₁) (irmInstAnnotLD P x α₂ σ₂) = true :=
  irmAnnotRefines_trans
    (irmAnnotRefines_irmInstAnnotLD hnd hα hc1 hc2)
    (irmAnnotRefines_irmInstAnnotLD_right hnd hσ)

/-- `irmInstClause` preserves `irmClauseRefines`. -/
theorem irmClauseRefines_inst {P : Prefix} (hnd : (prefixVars P).Nodup)
    {d₁ d₂ : IRMClause} {ξ : List (Nat × Bool)}
    (hva1 : irmVarsAbove P 0 d₁) (hva2 : irmVarsAbove P 0 d₂)
    (href : irmClauseRefines d₁ d₂) :
    irmClauseRefines (irmInstClause P ξ d₁) (irmInstClause P ξ d₂) := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩
  obtain ⟨l₂, hl₂, hv, hs, ha⟩ := href l₁ hl₁
  refine ⟨irmInstLit P ξ l₂, List.mem_map.mpr ⟨l₂, hl₂, rfl⟩, hv, hs, ?_⟩
  dsimp only [irmInstLit]; rw [hv]
  exact irmAnnotRefines_irmInstAnnot hnd ha (hva1 l₁ hl₁).2.2.1 (hv ▸ (hva2 l₂ hl₂).2.2.1)

/-- `irmInstClauseLD` is monotone in both clause and extension under `irmAnnotRefines`. -/
theorem irmClauseRefines_instLD {P : Prefix} (hnd : (prefixVars P).Nodup)
    {d₁ d₂ : IRMClause} {σ₁ σ₂ : List (Nat × LDPol)}
    (hva1 : irmVarsAbove P 0 d₁) (hva2 : irmVarsAbove P 0 d₂)
    (href : irmClauseRefines d₁ d₂) (hσ : irmAnnotRefines σ₁ σ₂ = true) :
    irmClauseRefines (irmInstClauseLD P σ₁ d₁) (irmInstClauseLD P σ₂ d₂) := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨l₁, hl₁, rfl⟩
  obtain ⟨l₂, hl₂, hv, hs, ha⟩ := href l₁ hl₁
  refine ⟨irmInstLitLD P σ₂ l₂, List.mem_map.mpr ⟨l₂, hl₂, rfl⟩, hv, hs, ?_⟩
  dsimp only [irmInstLitLD]; rw [hv]
  exact irmAnnotRefines_irmInstAnnotLD_both hnd ha hσ (hva1 l₁ hl₁).2.2.1 (hv ▸ (hva2 l₂ hl₂).2.2.1)

/-- `irmInstClause` preserves `irmVarsAbove`. -/
theorem irmVarsAbove_instClause {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {d : IRMClause} {ξ : List (Nat × Bool)} (hva : irmVarsAbove P t d) :
    irmVarsAbove P t (irmInstClause P ξ d) := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
  obtain ⟨hex, hge, _, _⟩ := hva l₀ hl₀
  have hcan' := (irmCanonAnnot_idem' hnd l₀.var (l₀.annot ++ irmBoolAnnot ξ)).symm
  exact ⟨hex, hge, hcan', irmCanonAnnot_of_canon hnd hcan'⟩

/-- `irmInstClauseLD` preserves `irmVarsAbove`. -/
theorem irmVarsAbove_instClauseLD {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {d : IRMClause} {σ : List (Nat × LDPol)} (hva : irmVarsAbove P t d) :
    irmVarsAbove P t (irmInstClauseLD P σ d) := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
  obtain ⟨hex, hge, _, _⟩ := hva l₀ hl₀
  have hcan' := (irmCanonAnnot_idem' hnd l₀.var (l₀.annot ++ σ)).symm
  exact ⟨hex, hge, hcan', irmCanonAnnot_of_canon hnd hcan'⟩

/-- `irmVarsAbove` is monotone under weakening the depth threshold. -/
theorem irmVarsAbove_le {P : Prefix} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) {d : IRMClause}
    (hva : irmVarsAbove P t₂ d) : irmVarsAbove P t₁ d := by
  intro l hl
  obtain ⟨hex, hge, hcan, hmem⟩ := hva l hl
  exact ⟨hex, Nat.le_trans hle hge, hcan, hmem⟩

/-- Stepwise unfolding of `restrictIRMRound` on an appended step-state pair. -/
theorem restrictIRMRound_append (P : Prefix) (tNext : Nat) (a' : QAssign)
    (v₀ : Nat) (b : Bool) (ss : List IRMStep) (ps : List IRMStepState)
    (s : IRMStep) (p : IRMStepState) (hlen : ps.length = ss.length) :
    restrictIRMRound P tNext a' v₀ b (ss ++ [s]) (ps ++ [p]) =
      restrictIRMRound P tNext a' v₀ b ss ps ++
        [stepRestrictIRMState P tNext a' v₀ b (restrictIRMRound P tNext a' v₀ b ss ps) s p] := by
  dsimp only [restrictIRMRound]
  rw [List.zip_append (by rw [hlen]), List.zip_cons_cons, List.zip_nil_right, List.foldl_append]
  rfl

/-- Restricting an `irmRoundInv` invariant to a strict prefix preserves `irmRoundInv`. -/
theorem irmRoundInv_prefix {Φ : PCNF} {t : Nat} {a : QAssign}
    {ss : List IRMStep} {ps : List IRMStepState} {s : IRMStep} {p : IRMStepState}
    (hinv : irmRoundInv Φ t a (ss ++ [s]) (ps ++ [p])) :
    irmRoundInv Φ t a ss ps := by
  let ssa := ss ++ [s]
  let psa := ps ++ [p]
  obtain ⟨hlen_app, hax_app, hstep_app⟩ := hinv
  have hlen : ps.length = ss.length := by
    simp only [List.length_append, List.length_singleton] at hlen_app; omega
  have hlt_app : ∀ {i : Nat}, i < ss.length → i < ssa.length := fun hi =>
    Nat.lt_trans hi (by dsimp only [ssa]; simp)
  have hax : irmStateHasLiveAxiom ss ps := by
    intro k hk hk' hlive
    have hk_a : k < ssa.length := hlt_app hk
    have hlive_a : (psa[k]'(hlen_app ▸ hk_a)).core.isSome = true := by
      dsimp only [psa]; rwa [List.getElem_append_left hk']
    obtain ⟨j, hj_le, hj1, hj2, raw, c, hax_j, hlive_j⟩ := hax_app k hk_a (hlen_app ▸ hk_a) hlive_a
    have hj_ss : j < ss.length := Nat.lt_of_le_of_lt hj_le hk
    have hj_ps : j < ps.length := hlen ▸ hj_ss
    exact ⟨j, hj_le, hj_ss, hj_ps, raw, c,
      (List.getElem_append_left hj_ss).symm.trans hax_j,
      (congrArg (fun x : IRMStepState => x.core.isSome) (List.getElem_append_left hj_ps)).symm.trans hlive_j⟩
  refine ⟨hlen, hax, fun k hk => ?_⟩
  have hk_a : k < ssa.length := hlt_app hk
  have hp_k := hstep_app k hk_a
  have hss_k : ssa[k]'hk_a = ss[k]'hk := List.getElem_append_left hk
  have hps_k : psa[k]'(hlen_app ▸ hk_a) = ps[k]'(hlen ▸ hk) :=
    List.getElem_append_left (hlen ▸ hk)
  dsimp only at hp_k ⊢
  rw [hss_k, hps_k] at hp_k
  refine ⟨hp_k.1, hp_k.2.1, hp_k.2.2.1, ?_, ?_, ?_⟩
  · intro idx ξ c heq
    obtain ⟨hidx, hloc, hceq, himp⟩ := hp_k.2.2.2.1 idx ξ c heq
    have hsI : ssa[idx]'(Nat.lt_trans hidx hk_a) = ss[idx]'(Nat.lt_trans hidx hk) :=
      List.getElem_append_left (Nat.lt_trans hidx hk)
    refine ⟨hidx, hloc, hsI ▸ hceq, fun hlive => ?_⟩
    obtain ⟨d₀, hd₀, hcore⟩ := himp hlive
    have hidx_ss : idx < ss.length := Nat.lt_trans hidx hk
    have hd₀' : psa[idx]'(hlen_app ▸ Nat.lt_trans hidx hk_a) = ps[idx]'(hlen ▸ hidx_ss) :=
      List.getElem_append_left (hlen ▸ hidx_ss)
    exact ⟨d₀, hd₀' ▸ hd₀, hcore⟩
  · intro idx v sgn τ₁ τ₂ c heq
    obtain ⟨hidx, hloc, hrefc, hcore⟩ := hp_k.2.2.2.2.1 idx v sgn τ₁ τ₂ c heq
    have hidx_ss : idx < ss.length := Nat.lt_trans hidx hk
    have hsI : ssa[idx]'(Nat.lt_trans hidx hk_a) = ss[idx]'hidx_ss := List.getElem_append_left hidx_ss
    have hd₀' : psa[idx]'(hlen_app ▸ Nat.lt_trans hidx hk_a) = ps[idx]'(hlen ▸ hidx_ss) :=
      List.getElem_append_left (hlen ▸ hidx_ss)
    exact ⟨hidx, hloc, hsI ▸ hrefc, hcore.trans (congrArg IRMStepState.core hd₀')⟩
  · intro piv τ ξ σ iL iR c heq
    obtain ⟨hiL, hiR, hex, hdom, hpL, hpR, hceq, hun, hlf, hlt⟩ := hp_k.2.2.2.2.2 piv τ ξ σ iL iR c heq
    have hiL_ss : iL < ss.length := Nat.lt_trans hiL hk
    have hiR_ss : iR < ss.length := Nat.lt_trans hiR hk
    have hsL : ssa[iL]'(Nat.lt_trans hiL hk_a) = ss[iL]'hiL_ss := List.getElem_append_left hiL_ss
    have hsR : ssa[iR]'(Nat.lt_trans hiR hk_a) = ss[iR]'hiR_ss := List.getElem_append_left hiR_ss
    have hpL' : psa[iL]'(hlen_app ▸ Nat.lt_trans hiL hk_a) = ps[iL]'(hlen ▸ hiL_ss) :=
      List.getElem_append_left (hlen ▸ hiL_ss)
    have hpR' : psa[iR]'(hlen_app ▸ Nat.lt_trans hiR hk_a) = ps[iR]'(hlen ▸ hiR_ss) :=
      List.getElem_append_left (hlen ▸ hiR_ss)
    refine ⟨hiL, hiR, hex, hdom, hsL ▸ hpL, hsR ▸ hpR, hsL ▸ hsR ▸ hceq, ?_, ?_, ?_⟩
    · intro hl hlv; obtain ⟨ht, dL, dR, h1, h2, h3, h4, h5⟩ := hun hl hlv
      exact ⟨ht, dL, dR, hpL' ▸ h1, hpR' ▸ h2, h3, h4, h5⟩
    · intro hl hlv; obtain ⟨dL, h1, h2, h3⟩ := hlf hl hlv
      exact ⟨dL, hpL' ▸ h1, hsL ▸ h2, h3⟩
    · intro hl hlv; obtain ⟨dR, h1, h2, h3⟩ := hlt hl hlv
      exact ⟨dR, hpR' ▸ h1, hsR ▸ h2, h3⟩

private theorem foldl_append_length {α β : Type} (g : List β → α → β)
    (init : List β) (xs : List α) :
    (xs.foldl (fun acc x => acc ++ [g acc x]) init).length = init.length + xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `restrictIRMRound` preserves the proof length when `prev.length = steps.length`. -/
theorem restrictIRMRound_length {P : Prefix} {tNext : Nat} {a' : QAssign}
    {v₀ : Nat} {b : Bool} {steps : List IRMStep} {prev : List IRMStepState}
    (hlen : prev.length = steps.length) :
    (restrictIRMRound P tNext a' v₀ b steps prev).length = steps.length := by
  dsimp only [restrictIRMRound]
  rw [foldl_append_length, List.length_nil, Nat.zero_add, List.length_zip, hlen, Nat.min_self]

/-- Dead (`core = none`) steps stay dead across `restrictIRMRound`. -/
theorem restrictIRMRound_none_of_none {P : Prefix} {tNext : Nat} {a' : QAssign}
    {v₀ : Nat} {b : Bool} {steps : List IRMStep} {prev : List IRMStepState}
    (hlen : prev.length = steps.length) :
    ∀ (k : Nat) (_hk : k < steps.length) (hk1 : k < prev.length)
      (hk2 : k < (restrictIRMRound P tNext a' v₀ b steps prev).length),
      (prev[k]'hk1).core = none →
      let r := restrictIRMRound P tNext a' v₀ b steps prev
      (r[k]'hk2).core = none := by
  induction steps using List.reverseRecOn generalizing prev with
  | nil => intro k hk; cases hk
  | append_singleton xs x ih =>
      cases prev using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton ps p =>
          have hps_len : ps.length = xs.length := by
            simp only [List.length_append, List.length_singleton] at hlen; omega
          have happ := restrictIRMRound_append P tNext a' v₀ b xs ps x p hps_len
          have hrlen := restrictIRMRound_length (P := P) (tNext := tNext) (a' := a')
            (v₀ := v₀) (b := b) hps_len
          intro k hk hk1 hk2 hnone
          by_cases hk_lt : k < xs.length
          · have h1 : k < ps.length := hps_len ▸ hk_lt
            have h2 : k < (restrictIRMRound P tNext a' v₀ b xs ps).length := hrlen ▸ hk_lt
            have ih_k := ih hps_len k hk_lt h1 h2
              ((congrArg IRMStepState.core (List.getElem_append_left h1)).symm.trans hnone)
            let r_app := restrictIRMRound P tNext a' v₀ b (xs ++ [x]) (ps ++ [p])
            let r_xs := restrictIRMRound P tNext a' v₀ b xs ps
            have hget : r_app[k]'hk2 = r_xs[k]'h2 := by
              dsimp only [r_app, r_xs]; simp only [happ]; exact List.getElem_append_left h2
            exact (congrArg IRMStepState.core hget).trans ih_k
          · have hk_eq : k = xs.length := by
              simp only [List.length_append, List.length_singleton] at hk; omega
            subst hk_eq
            have hp_none : p.core = none := by
              simpa [hps_len] using hnone
            let r_app := restrictIRMRound P tNext a' v₀ b (xs ++ [x]) (ps ++ [p])
            have hget : r_app[xs.length]'hk2 =
                stepRestrictIRMState P tNext a' v₀ b (restrictIRMRound P tNext a' v₀ b xs ps) x p := by
              dsimp only [r_app]; simp only [happ]
              rw [List.getElem_append_right (by omega)]
              simp [hrlen]
            change r_app[xs.length].core = none
            rw [hget]
            cases x <;> dsimp only [stepRestrictIRMState] <;> rw [hp_none]

/-- `irmLitMatchesAssign` is monotone downward in depth threshold `t`. -/
theorem irmLitMatchesAssign_of_mono {P : Prefix} {t₁ t₂ : Nat} (hle : t₁ ≤ t₂)
    {a : QAssign} {l : IRMLit}
    (hm : irmLitMatchesAssign P t₂ a l = true) :
    irmLitMatchesAssign P t₁ a l = true := by
  rw [irmLitMatchesAssign, List.all_eq_true] at hm ⊢
  intro p hp
  have hp2 := hm p hp
  by_cases h1 : levelOf P p.1 < t₁
  · have h2 : levelOf P p.1 < t₂ := Nat.lt_of_lt_of_le h1 hle
    simpa [h1, h2] using hp2
  · simp [h1]

/-- `irmLitMatchesAssign` depends only on `a u` for `levelOf P u < t`. -/
theorem irmLitMatchesAssign_congr {P : Prefix}
    {t : Nat} {a₁ a₂ : QAssign} (hag : ∀ u, levelOf P u < t → a₁ u = a₂ u)
    {l : IRMLit} :
    irmLitMatchesAssign P t a₁ l = irmLitMatchesAssign P t a₂ l := by
  dsimp only [irmLitMatchesAssign]
  congr 1; funext p
  by_cases hlt : levelOf P p.1 < t
  · simp only [decide_eq_true hlt, ↓reduceIte, hag p.1 hlt]
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]

/-- `irmInstLitLD` with compatible `irmRestrictExt` preserves `irmLitMatchesAssign`. -/
theorem irmInstLitLD_litMatchesAssign {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {ext : List (Nat × LDPol)} {l : IRMLit}
    (_hl_can : l.annot = irmCanonAnnot P l.var l.annot)
    (hl_match : irmLitMatchesAssign P t a l = true)
    (hext_ok : ∀ u p, (u, p) ∈ ext → levelOf P u < t →
      p = (if a u then .pos else .neg) ∨ p = .star) :
    irmLitMatchesAssign P t a (irmInstLitLD P (irmRestrictExt P t a ext) l) = true := by
  rw [irmLitMatchesAssign, List.all_eq_true]
  intro p hp
  dsimp only [irmInstLitLD, irmInstAnnotLD] at hp
  have hlkp := (irmLookup_eq_some_of_canon hnd (irmCanonAnnot_idem' hnd l.var _).symm hp).1
  rw [irmLookup_irmCanonAnnot' hnd] at hlkp
  by_cases hlt : levelOf P p.1 < t
  · simp only [decide_eq_true hlt, ↓reduceIte]
    have hlt_x : isUnivVar P p.1 && decide (levelOf P p.1 < levelOf P l.var) := by
      cases h : isUnivVar P p.1 && decide (levelOf P p.1 < levelOf P l.var)
      · rw [h] at hlkp; cases hlkp
      · rfl
    simp only [hlt_x, ↓reduceIte, irmLookup_append'] at hlkp
    cases hl : irmLookup l.annot p.1 with
    | some pa =>
        rw [hl] at hlkp; dsimp only at hlkp; injection hlkp with hpa; subst hpa
        rw [irmLitMatchesAssign, List.all_eq_true] at hl_match
        have hpm := hl_match (p.1, p.2) (mem_of_irmLookup_eq_some hl)
        simpa [hlt] using hpm
    | none =>
        rw [hl] at hlkp; dsimp only at hlkp
        rw [irmLookup_irmRestrictExt] at hlkp
        cases he : irmLookup ext p.1 with
        | none => rw [he] at hlkp; cases hlkp
        | some pe =>
            rw [he] at hlkp
            dsimp only [Option.map_some] at hlkp
            injection hlkp with hpe
            simp only [hlt, ↓reduceIte] at hpe
            have hmem := mem_of_irmLookup_eq_some he
            rcases hext_ok p.1 pe hmem hlt with hpeq | hpeq
            · rw [hpeq] at hpe; rw [← hpe]
              cases ha : a p.1 <;> simp [irmMatchPol]
            · rw [hpeq] at hpe; rw [← hpe]
              cases ha : a p.1 <;> simp [irmMatchPol]
  · simp [hlt]

private theorem mem_of_irLookup_some {τ : List (Nat × Bool)} {u : Nat} {b : Bool}
    (h : irLookup τ u = some b) : (u, b) ∈ τ := by
  induction τ with
  | nil => cases h
  | cons hd tl ih =>
      rcases hd with ⟨w, bw⟩
      dsimp only [irLookup] at h
      rw [List.find?_cons] at h
      cases hwu : w == u
      · simp only [hwu] at h
        exact List.mem_cons_of_mem _ (ih h)
      · simp only [hwu] at h
        injection h with heq
        have hwu' : w = u := beq_iff_eq.mp hwu
        subst hwu' heq; exact List.mem_cons_self

private theorem irmExt_matches_of_pivot {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t piv : Nat} {sgn : Bool} {a : QAssign}
    {τ : List (Nat × Bool)} {ext other : List (Nat × LDPol)}
    {pP : IRMLit}
    (hpP_match : irmIsPivotMatch piv sgn (irmCanonAnnot P piv (irmBoolAnnot τ ++ ext)) pP = true)
    (hpP_asg : irmLitMatchesAssign P t a pP = true)
    (hext_can : ext = irmCanonAnnot P piv ext)
    (hdisj_τ : τ.all (fun p => (irmLookup ext p.1).isNone) = true)
    (u : Nat) (pe : LDPol) (hu_mem : (u, pe) ∈ ext) (hlt : levelOf P u < t) :
    pe = (if a u then .pos else .neg) ∨ pe = .star := by
  let _ := other
  have hp_lt := irmCanonAnnot_of_canon hnd hext_can u pe hu_mem
  have hl_ext := (irmLookup_eq_some_of_canon hnd hext_can hu_mem).1
  dsimp only [irmIsPivotMatch] at hpP_match
  have href : irmAnnotRefines pP.annot (irmCanonAnnot P piv (irmBoolAnnot τ ++ ext)) = true :=
    (Bool.and_eq_true_iff.mp hpP_match).2
  have hl_τP : irmLookup (irmCanonAnnot P piv (irmBoolAnnot τ ++ ext)) u = some pe := by
    rw [irmLookup_irmCanonAnnot' hnd]
    have hcond : (isUnivVar P u && decide (levelOf P u < levelOf P piv)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hp_lt.1, decide_eq_true hp_lt.2⟩
    simp only [hcond, ↓reduceIte, irmLookup_append']
    have hnone_τ : irmLookup (irmBoolAnnot τ) u = none := by
      cases h : irmLookup (irmBoolAnnot τ) u with
      | none => rfl
      | some pb =>
          exfalso
          cases h0 : irLookup τ u with
          | none =>
              have hnil := irmLookup_irmBoolAnnot_eq_none h0
              rw [h] at hnil; cases hnil
          | some b =>
              have hm_τ := mem_of_irLookup_some h0
              have hd := List.all_eq_true.mp hdisj_τ (u, b) hm_τ
              rw [hl_ext] at hd; cases hd
    rw [hnone_τ]; exact hl_ext
  dsimp only [irmAnnotRefines] at href
  obtain ⟨hdom, hall⟩ := Bool.and_eq_true_iff.mp href
  have hdom' : pP.annot.map Prod.fst = (irmCanonAnnot P piv (irmBoolAnnot τ ++ ext)).map Prod.fst :=
    of_decide_eq_true hdom
  have hu_in_τP : u ∈ (irmCanonAnnot P piv (irmBoolAnnot τ ++ ext)).map Prod.fst :=
    List.mem_map.mpr ⟨(u, pe), mem_of_irmLookup_eq_some hl_τP, rfl⟩
  rw [← hdom'] at hu_in_τP
  obtain ⟨⟨w, pw⟩, hw_mem, hwu⟩ := List.mem_map.mp hu_in_τP
  dsimp only at hwu; subst hwu
  have hrm := List.all_eq_true.mp hall (w, pw) hw_mem
  rw [hl_τP] at hrm
  dsimp only at hrm
  rw [irmLitMatchesAssign, List.all_eq_true] at hpP_asg
  have hasg := hpP_asg (w, pw) hw_mem
  simp only [decide_eq_true hlt, ↓reduceIte] at hasg
  cases pe with
  | star => exact Or.inr rfl
  | pos =>
      have hpw_eq : pw = .pos := by simpa using hrm
      subst hpw_eq; left
      cases ha : a w <;> simp [irmMatchPol, ha] at hasg ⊢
  | neg =>
      have hpw_eq : pw = .neg := by simpa using hrm
      subst hpw_eq; left
      cases ha : a w <;> simp [irmMatchPol, ha] at hasg ⊢

/-- Clause-level `irmLitMatchesAssign` preservation under `irmInstClauseLD`. -/
theorem irmInstClauseLD_litMatchesAssign {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {ext : List (Nat × LDPol)} {d : IRMClause}
    (hd_va : irmVarsAbove P 0 d)
    (hd_asg : ∀ l ∈ d, irmLitMatchesAssign P t a l = true)
    (hext_ok : ∀ u p, (u, p) ∈ ext → levelOf P u < t →
      p = (if a u then .pos else .neg) ∨ p = .star) :
    ∀ l ∈ irmInstClauseLD P (irmRestrictExt P t a ext) d, irmLitMatchesAssign P t a l = true := by
  intro l hl
  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
  exact irmInstLitLD_litMatchesAssign hnd (hd_va l₀ hl₀).2.2.1 (hd_asg l₀ hl₀) hext_ok

/-- Matching pivot literals ensure extension compatibility up to depth `t`. -/
theorem irmExt_all_ok_from_pivot {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t piv : Nat} {a : QAssign} {τ : List (Nat × Bool)} {ξ σ : List (Nat × LDPol)}
    (hdom : irmResolveDomainsOK P piv τ ξ σ = true) :
    (∀ (pP : IRMLit) (dR : IRMClause),
      irmIsPivotMatch piv false (irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)) pP = true →
      irmLitMatchesAssign P t a pP = true → pP ∈ dR →
      ∀ u p, (u, p) ∈ σ → levelOf P u < t → p = (if a u then .pos else .neg) ∨ p = .star) ∧
    (∀ (pP : IRMLit) (dL : IRMClause),
      irmIsPivotMatch piv true (irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)) pP = true →
      irmLitMatchesAssign P t a pP = true → pP ∈ dL →
      ∀ u p, (u, p) ∈ ξ → levelOf P u < t → p = (if a u then .pos else .neg) ∨ p = .star) := by
  dsimp only [irmResolveDomainsOK] at hdom
  simp only [Bool.and_eq_true] at hdom
  rcases hdom with ⟨⟨⟨⟨_, hξc⟩, hσc⟩, hτdisj⟩, _⟩
  have hξ_can : ξ = irmCanonAnnot P piv ξ := of_decide_eq_true hξc
  have hσ_can : σ = irmCanonAnnot P piv σ := of_decide_eq_true hσc
  have hτ_ξ : τ.all (fun p => (irmLookup ξ p.1).isNone) = true := by
    rw [List.all_eq_true]; intro p hp
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hτdisj p hp)).1
  have hτ_σ : τ.all (fun p => (irmLookup σ p.1).isNone) = true := by
    rw [List.all_eq_true]; intro p hp
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hτdisj p hp)).2
  constructor
  · intro pP _ hm hasg _ u p hu hlt
    exact irmExt_matches_of_pivot hnd hm hasg hσ_can hτ_σ u p hu hlt (other := ξ)
  · intro pP _ hm hasg _ u p hu hlt
    exact irmExt_matches_of_pivot hnd hm hasg hξ_can hτ_ξ u p hu hlt (other := σ)

/-- Extending assignment `a` at an existential variable leaves `irmRestrictExt` unchanged. -/
theorem irmRestrictExt_exist_eq {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    (hnuv : isUnivVar P v₀ = false) (a : QAssign) (b : Bool)
    {piv : Nat} {ext : List (Nat × LDPol)} (hcan : ext = irmCanonAnnot P piv ext) :
    irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext = irmRestrictExt P t a ext := by
  have hmem_lev : ∀ u p, (u, p) ∈ ext → levelOf P u ≠ t := by
    intro u p hu heq
    have huv := (irmCanonAnnot_of_canon hnd hcan u p hu).1
    have hu_mem := mem_vars_of_isUnivVar huv
    have hueq := levelOf_inj_of_nodup hnd hu_mem hv₀_mem (heq.trans hlev.symm)
    rw [hueq, hnuv] at huv; cases huv
  have hgen : ∀ xs : List (Nat × LDPol), (∀ u p, (u, p) ∈ xs → levelOf P u ≠ t) →
      irmRestrictExt P (t + 1) (updateAssign a v₀ b) xs = irmRestrictExt P t a xs := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons q tl ih =>
        rcases q with ⟨u, p⟩
        dsimp only [irmRestrictExt]
        rw [List.map_cons, List.map_cons]
        have hne_t : levelOf P u ≠ t := hxs u p List.mem_cons_self
        have hne_v : u ≠ v₀ := fun h => hne_t (h ▸ hlev)
        have ih' := ih (fun w pw hw => hxs w pw (List.mem_cons_of_mem _ hw))
        by_cases hlt : levelOf P u < t
        · have hlt1 : levelOf P u < t + 1 := Nat.lt_succ_of_lt hlt
          cases p with
          | pos => simp only [hlt, hlt1, ↓reduceIte]; exact congrArg ((u, .pos) :: ·) ih'
          | neg => simp only [hlt, hlt1, ↓reduceIte]; exact congrArg ((u, .neg) :: ·) ih'
          | star =>
              simp only [hlt, hlt1, ↓reduceIte, updateAssign, hne_v]
              exact congrArg (_ :: ·) ih'
        · have hnlt1 : ¬(levelOf P u < t + 1) := by omega
          simp only [hlt, hnlt1, ↓reduceIte]
          exact congrArg ((u, p) :: ·) ih'
  exact hgen ext hmem_lev

/-- Advancing across an existential depth preserves `irmUnivHomog`. -/
theorem irmUnivHomog_mono_exist {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    (hnuv : isUnivVar P v₀ = false) {d : IRMClause} (hhom : irmUnivHomog P t d) :
    irmUnivHomog P (t + 1) d := by
  intro u huv hlt
  have hne : levelOf P u ≠ t := fun h => by
    have hueq := levelOf_inj_of_nodup hnd (mem_vars_of_isUnivVar huv) hv₀_mem (h.trans hlev.symm)
    rw [hueq, hnuv] at huv; cases huv
  exact hhom u huv (by omega)

/-- `irmUnivHomog` is preserved under subclause filtering. -/
theorem irmUnivHomog_sub {P : Prefix} {t : Nat} {d₁ d₂ : IRMClause}
    (hsub : ∀ l ∈ d₁, l ∈ d₂) (hhom : irmUnivHomog P t d₂) : irmUnivHomog P t d₁ := by
  intro u huv hlt
  rcases hhom u huv hlt with hs | hn
  · exact Or.inl (fun l hl => hs l (hsub l hl))
  · exact Or.inr (fun l hl => hn l (hsub l hl))

/-- `irmInstClause` preserves `irmUnivHomog`. -/
theorem irmUnivHomog_instClause {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {d : IRMClause} {ξ : List (Nat × Bool)}
    (hva : irmVarsAbove P t d) (hhom : irmUnivHomog P t d) :
    irmUnivHomog P t (irmInstClause P ξ d) := by
  intro u huv hlt
  rcases hhom u huv hlt with hs | hn
  · left; intro l hl
    rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
    have hge := (hva l₀ hl₀).2.1
    have hlt_x : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge
    dsimp only [irmInstLit, irmInstAnnot]
    rw [irmLookup_irmCanonAnnot' hnd]
    simp only [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_x⟩, ↓reduceIte, irmLookup_append']
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hs l₀ hl₀)
    rw [hp]; rfl
  · cases hir : irLookup ξ u with
    | none =>
        right; intro l hl
        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        have hge := (hva l₀ hl₀).2.1
        have hlt_x : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge
        dsimp only [irmInstLit, irmInstAnnot]
        rw [irmLookup_irmCanonAnnot' hnd]
        simp only [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_x⟩, ↓reduceIte,
          irmLookup_append', hn l₀ hl₀, irmLookup_irmBoolAnnot_eq_none hir]
    | some b =>
        left; intro l hl
        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        have hge := (hva l₀ hl₀).2.1
        have hlt_x : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge
        dsimp only [irmInstLit, irmInstAnnot]
        rw [irmLookup_irmCanonAnnot' hnd]
        simp only [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_x⟩, ↓reduceIte,
          irmLookup_append', hn l₀ hl₀, (irmLookup_irmBoolAnnot_iff ξ u b).mpr hir]
        rfl

/-- `irmInstClauseLD` preserves `irmUnivHomog`. -/
theorem irmUnivHomog_instClauseLD {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {d : IRMClause} {σ : List (Nat × LDPol)}
    (hva : irmVarsAbove P t d) (hhom : irmUnivHomog P t d) :
    irmUnivHomog P t (irmInstClauseLD P σ d) := by
  intro u huv hlt
  rcases hhom u huv hlt with hs | hn
  · left; intro l hl
    rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
    have hge := (hva l₀ hl₀).2.1
    have hlt_x : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge
    dsimp only [irmInstLitLD, irmInstAnnotLD]
    rw [irmLookup_irmCanonAnnot' hnd]
    simp only [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_x⟩, ↓reduceIte, irmLookup_append']
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hs l₀ hl₀)
    rw [hp]; rfl
  · cases hσ : irmLookup σ u with
    | none =>
        right; intro l hl
        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        have hge := (hva l₀ hl₀).2.1
        have hlt_x : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge
        dsimp only [irmInstLitLD, irmInstAnnotLD]
        rw [irmLookup_irmCanonAnnot' hnd]
        simp only [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_x⟩, ↓reduceIte,
          irmLookup_append', hn l₀ hl₀, hσ]
    | some q =>
        left; intro l hl
        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        have hge := (hva l₀ hl₀).2.1
        have hlt_x : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge
        dsimp only [irmInstLitLD, irmInstAnnotLD]
        rw [irmLookup_irmCanonAnnot' hnd]
        simp only [Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_x⟩, ↓reduceIte,
          irmLookup_append', hn l₀ hl₀, hσ]
        rfl

/-- Same-domain refinement preserves variable presence in canonical annotations. -/
theorem irmAnnotRefines_dom_iff {P : Prefix} (hnd : (prefixVars P).Nodup)
    {x y : Nat} {α β : List (Nat × LDPol)}
    (href : irmAnnotRefines α β = true)
    (hca : α = irmCanonAnnot P x α) (hcb : β = irmCanonAnnot P y β) (u : Nat) :
    (irmLookup α u).isSome = true ↔ (irmLookup β u).isSome = true := by
  dsimp only [irmAnnotRefines] at href
  have hdom : α.map Prod.fst = β.map Prod.fst :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp href).1
  constructor <;> intro h
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
    have hm : u ∈ α.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
    rw [hdom] at hm
    obtain ⟨⟨w, pw⟩, hwm, hw⟩ := List.mem_map.mp hm; dsimp only at hw; subst hw
    rw [(irmLookup_eq_some_of_canon hnd hcb hwm).1]; rfl
  · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
    have hm : u ∈ β.map Prod.fst := List.mem_map.mpr ⟨(u, q), mem_of_irmLookup_eq_some hq, rfl⟩
    rw [← hdom] at hm
    obtain ⟨⟨w, pw⟩, hwm, hw⟩ := List.mem_map.mp hm; dsimp only at hw; subst hw
    rw [(irmLookup_eq_some_of_canon hnd hca hwm).1]; rfl

/-- Resolving homogeneous premises preserves `irmUnivHomog` on the resolvent. -/
theorem irmUnivHomog_resolve_append {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t piv : Nat} {τ : List (Nat × Bool)} {ξ σ σ' ξ' : List (Nat × LDPol)}
    {dL dR subL subR : IRMClause}
    (hsubL : ∀ l ∈ subL, l ∈ dL) (hsubR : ∀ l ∈ subR, l ∈ dR)
    (hvaL : irmVarsAbove P t dL) (hvaR : irmVarsAbove P t dR)
    (hhomL : irmUnivHomog P t dL) (hhomR : irmUnivHomog P t dR)
    (hpL_in : ∃ pL ∈ dL, irmIsPivotMatch piv true (irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)) pL = true)
    (hpR_in : ∃ pR ∈ dR, irmIsPivotMatch piv false (irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)) pR = true)
    (hσ_dom : ∀ u, (irmLookup σ' u).isSome = true ↔ (irmLookup σ u).isSome = true)
    (hξ_dom : ∀ u, (irmLookup ξ' u).isSome = true ↔ (irmLookup ξ u).isSome = true)
    (ht_piv : t ≤ levelOf P piv) :
    irmUnivHomog P t (irmInstClauseLD P σ' subL ++ irmInstClauseLD P ξ' subR) := by
  obtain ⟨pL, hpL_mem, hpL_m⟩ := hpL_in
  obtain ⟨pR, hpR_mem, hpR_m⟩ := hpR_in
  have hhom_subL : irmUnivHomog P t subL := irmUnivHomog_sub hsubL hhomL
  have hhom_subR : irmUnivHomog P t subR := irmUnivHomog_sub hsubR hhomR
  have hva_subL : irmVarsAbove P t subL := fun l hl => hvaL l (hsubL l hl)
  have hva_subR : irmVarsAbove P t subR := fun l hl => hvaR l (hsubR l hl)
  have hhom_outL := irmUnivHomog_instClauseLD hnd hva_subL hhom_subL (σ := σ')
  have hhom_outR := irmUnivHomog_instClauseLD hnd hva_subR hhom_subR (σ := ξ')
  have href_L : irmAnnotRefines pL.annot (irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)) = true :=
    (Bool.and_eq_true_iff.mp (by dsimp only [irmIsPivotMatch] at hpL_m; exact hpL_m)).2
  have href_R : irmAnnotRefines pR.annot (irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)) = true :=
    (Bool.and_eq_true_iff.mp (by dsimp only [irmIsPivotMatch] at hpR_m; exact hpR_m)).2
  have hpL_can := (hvaL pL hpL_mem).2.2.1
  have hpR_can := (hvaR pR hpR_mem).2.2.1
  have hτL_can : irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ) =
      irmCanonAnnot P piv (irmCanonAnnot P piv (irmBoolAnnot τ ++ ξ)) :=
    (irmCanonAnnot_idem' hnd piv _).symm
  have hτR_can : irmCanonAnnot P piv (irmBoolAnnot τ ++ σ) =
      irmCanonAnnot P piv (irmCanonAnnot P piv (irmBoolAnnot τ ++ σ)) :=
    (irmCanonAnnot_idem' hnd piv _).symm
  intro u huv hlt
  have hlt_piv : levelOf P u < levelOf P piv := Nat.lt_of_lt_of_le hlt ht_piv
  have hcond : (isUnivVar P u && decide (levelOf P u < levelOf P piv)) = true :=
    Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_piv⟩
  have hdomL := irmAnnotRefines_dom_iff hnd href_L hpL_can hτL_can u
  have hdomR := irmAnnotRefines_dom_iff hnd href_R hpR_can hτR_can u
  rw [irmLookup_irmCanonAnnot' hnd] at hdomL hdomR
  simp only [hcond, ↓reduceIte, irmLookup_append'] at hdomL hdomR
  rcases hhom_outL u huv hlt with hsL | hnL <;> rcases hhom_outR u huv hlt with hsR | hnR
  · exact Or.inl fun l hl => (List.mem_append.mp hl).elim (hsL l) (hsR l)
  · cases hsubR_e : subR with
    | nil =>
        left; intro l hl
        rcases List.mem_append.mp hl with hlL | hlR
        · exact hsL l hlL
        · simp [irmInstClauseLD] at hlR
    | cons r rs =>
        have hr_mem : r ∈ subR := hsubR_e ▸ List.mem_cons_self
        have hnr := hnR (irmInstLitLD P ξ' r) (List.mem_map.mpr ⟨r, hr_mem, rfl⟩)
        have hge_r := (hva_subR r hr_mem).2.1
        have hlt_r : levelOf P u < levelOf P r.var := Nat.lt_of_lt_of_le hlt hge_r
        have hcond_r : (isUnivVar P u && decide (levelOf P u < levelOf P r.var)) = true :=
          Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_r⟩
        dsimp only [irmInstLitLD, irmInstAnnotLD] at hnr
        rw [irmLookup_irmCanonAnnot' hnd] at hnr
        simp only [hcond_r, ↓reduceIte, irmLookup_append'] at hnr
        have hr_none : irmLookup r.annot u = none := by
          cases h : irmLookup r.annot u with
          | none => rfl
          | some _ => rw [h] at hnr; cases hnr
        have hξ'_none : irmLookup ξ' u = none := by
          cases h : irmLookup ξ' u with
          | none => rfl
          | some _ => rw [hr_none, h] at hnr; cases hnr
        have hξ_none : irmLookup ξ u = none := by
          cases h : irmLookup ξ u with
          | none => rfl
          | some q =>
              have h1 := (hξ_dom u).mpr (by rw [h]; rfl)
              rw [hξ'_none] at h1; cases h1
        have hR_all_none : ∀ l ∈ dR, irmLookup l.annot u = none := by
          rcases hhomR u huv hlt with hsR0 | hnR0
          · obtain ⟨_, hp⟩ := Option.isSome_iff_exists.mp (hsR0 r (hsubR r hr_mem))
            rw [hr_none] at hp; cases hp
          · exact hnR0
        have hpR_none := hR_all_none pR hpR_mem
        have hτR_isNone : irmLookup (irmBoolAnnot τ) u = none ∧ irmLookup σ u = none := by
          cases hτ : irmLookup (irmBoolAnnot τ) u <;> cases hσ : irmLookup σ u
          · exact ⟨rfl, rfl⟩
          · have h1 := hdomR.mpr (by rw [hτ, hσ]; rfl); rw [hpR_none] at h1; cases h1
          · have h1 := hdomR.mpr (by rw [hτ]; rfl); rw [hpR_none] at h1; cases h1
          · have h1 := hdomR.mpr (by rw [hτ]; rfl); rw [hpR_none] at h1; cases h1
        have hpL_none : irmLookup pL.annot u = none := by
          cases h : irmLookup pL.annot u with
          | none => rfl
          | some _ =>
              have h1 := hdomL.mp (by rw [h]; rfl)
              rw [hτR_isNone.1, hξ_none] at h1; cases h1
        have hL_all_none : ∀ l ∈ dL, irmLookup l.annot u = none := by
          rcases hhomL u huv hlt with hsL0 | hnL0
          · obtain ⟨_, hp⟩ := Option.isSome_iff_exists.mp (hsL0 pL hpL_mem)
            rw [hpL_none] at hp; cases hp
          · exact hnL0
        have hσ'_none : irmLookup σ' u = none := by
          cases h : irmLookup σ' u with
          | none => rfl
          | some _ =>
              have h1 := (hσ_dom u).mp (by rw [h]; rfl)
              rw [hτR_isNone.2] at h1; cases h1
        rcases hsubL_e : subL with _ | ⟨l₀, ls⟩
        · right; intro l hl
          rcases List.mem_append.mp hl with hlL | hlR
          · simp [irmInstClauseLD] at hlL
          · exact hnR l (hsubR_e.symm ▸ hlR)
        · exfalso
          have hl₀_mem : l₀ ∈ subL := hsubL_e ▸ List.mem_cons_self
          have hsome := hsL (irmInstLitLD P σ' l₀) (List.mem_map.mpr ⟨l₀, hl₀_mem, rfl⟩)
          have hge_l := (hva_subL l₀ hl₀_mem).2.1
          have hlt_l : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge_l
          have hcond_l : (isUnivVar P u && decide (levelOf P u < levelOf P l₀.var)) = true :=
            Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_l⟩
          dsimp only [irmInstLitLD, irmInstAnnotLD] at hsome
          rw [irmLookup_irmCanonAnnot' hnd] at hsome
          simp only [hcond_l, ↓reduceIte, irmLookup_append',
            hL_all_none l₀ (hsubL l₀ hl₀_mem), hσ'_none] at hsome
          cases hsome
  · cases hsubL_e : subL with
    | nil =>
        left; intro l hl
        rcases List.mem_append.mp hl with hlL | hlR
        · simp [irmInstClauseLD] at hlL
        · exact hsR l hlR
    | cons l₀ ls =>
        have hl₀_mem : l₀ ∈ subL := hsubL_e ▸ List.mem_cons_self
        have hnl := hnL (irmInstLitLD P σ' l₀) (List.mem_map.mpr ⟨l₀, hl₀_mem, rfl⟩)
        have hge_l := (hva_subL l₀ hl₀_mem).2.1
        have hlt_l : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge_l
        have hcond_l : (isUnivVar P u && decide (levelOf P u < levelOf P l₀.var)) = true :=
          Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_l⟩
        dsimp only [irmInstLitLD, irmInstAnnotLD] at hnl
        rw [irmLookup_irmCanonAnnot' hnd] at hnl
        simp only [hcond_l, ↓reduceIte, irmLookup_append'] at hnl
        have hl_none : irmLookup l₀.annot u = none := by
          cases h : irmLookup l₀.annot u with
          | none => rfl
          | some _ => rw [h] at hnl; cases hnl
        have hσ'_none : irmLookup σ' u = none := by
          cases h : irmLookup σ' u with
          | none => rfl
          | some _ => rw [hl_none, h] at hnl; cases hnl
        have hσ_none : irmLookup σ u = none := by
          cases h : irmLookup σ u with
          | none => rfl
          | some q =>
              have h1 := (hσ_dom u).mpr (by rw [h]; rfl)
              rw [hσ'_none] at h1; cases h1
        have hL_all_none : ∀ l ∈ dL, irmLookup l.annot u = none := by
          rcases hhomL u huv hlt with hsL0 | hnL0
          · obtain ⟨_, hp⟩ := Option.isSome_iff_exists.mp (hsL0 l₀ (hsubL l₀ hl₀_mem))
            rw [hl_none] at hp; cases hp
          · exact hnL0
        have hpL_none := hL_all_none pL hpL_mem
        have hτL_isNone : irmLookup (irmBoolAnnot τ) u = none ∧ irmLookup ξ u = none := by
          cases hτ : irmLookup (irmBoolAnnot τ) u <;> cases hξ : irmLookup ξ u
          · exact ⟨rfl, rfl⟩
          · have h1 := hdomL.mpr (by rw [hτ, hξ]; rfl); rw [hpL_none] at h1; cases h1
          · have h1 := hdomL.mpr (by rw [hτ]; rfl); rw [hpL_none] at h1; cases h1
          · have h1 := hdomL.mpr (by rw [hτ]; rfl); rw [hpL_none] at h1; cases h1
        have hpR_none : irmLookup pR.annot u = none := by
          cases h : irmLookup pR.annot u with
          | none => rfl
          | some _ =>
              have h1 := hdomR.mp (by rw [h]; rfl)
              rw [hτL_isNone.1, hσ_none] at h1; cases h1
        have hR_all_none : ∀ l ∈ dR, irmLookup l.annot u = none := by
          rcases hhomR u huv hlt with hsR0 | hnR0
          · obtain ⟨_, hp⟩ := Option.isSome_iff_exists.mp (hsR0 pR hpR_mem)
            rw [hpR_none] at hp; cases hp
          · exact hnR0
        have hξ'_none : irmLookup ξ' u = none := by
          cases h : irmLookup ξ' u with
          | none => rfl
          | some _ =>
              have h1 := (hξ_dom u).mp (by rw [h]; rfl)
              rw [hτL_isNone.2] at h1; cases h1
        rcases hsubR_e : subR with _ | ⟨r₀, rs⟩
        · right; intro l hl
          rcases List.mem_append.mp hl with hlL | hlR
          · exact hnL l (hsubL_e.symm ▸ hlL)
          · simp [irmInstClauseLD] at hlR
        · exfalso
          have hr₀_mem : r₀ ∈ subR := hsubR_e ▸ List.mem_cons_self
          have hsome := hsR (irmInstLitLD P ξ' r₀) (List.mem_map.mpr ⟨r₀, hr₀_mem, rfl⟩)
          have hge_r := (hva_subR r₀ hr₀_mem).2.1
          have hlt_r : levelOf P u < levelOf P r₀.var := Nat.lt_of_lt_of_le hlt hge_r
          have hcond_r : (isUnivVar P u && decide (levelOf P u < levelOf P r₀.var)) = true :=
            Bool.and_eq_true_iff.mpr ⟨huv, decide_eq_true hlt_r⟩
          dsimp only [irmInstLitLD, irmInstAnnotLD] at hsome
          rw [irmLookup_irmCanonAnnot' hnd] at hsome
          simp only [hcond_r, ↓reduceIte, irmLookup_append',
            hR_all_none r₀ (hsubR r₀ hr₀_mem), hξ'_none] at hsome
          cases hsome
  · exact Or.inr fun l hl => (List.mem_append.mp hl).elim (hnL l) (hnR l)

/-- Any prefix variable that is not universal is existential. -/
theorem isExistVar_of_not_isUniv {P : Prefix} {v : Nat}
    (hmem : v ∈ prefixVars P) (hnuv : isUnivVar P v = false) : isExistVar P v = true := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (quantOf_isSome_iff_mem_vars.mpr hmem)
  cases q with
  | exist => simp [isExistVar, hq]
  | univ => simp [isUnivVar, hq] at hnuv

/-- `irmIsPivotMatch` transfers across upward same-domain literal refinement. -/
theorem irmAnnotRefines_trans_pivot {piv : Nat} {sgn : Bool}
    {τP : List (Nat × LDPol)} {l' l : IRMLit}
    (hv : l'.var = l.var) (hs : l'.sign = l.sign)
    (ha : irmAnnotRefines l'.annot l.annot = true)
    (hm : irmIsPivotMatch piv sgn τP l = true) :
    irmIsPivotMatch piv sgn τP l' = true := by
  dsimp only [irmIsPivotMatch] at hm ⊢
  simp only [Bool.and_eq_true] at hm ⊢
  exact ⟨⟨hv ▸ hm.1.1, hs ▸ hm.1.2⟩, irmAnnotRefines_trans ha hm.2⟩

/-- On homogeneous clauses, a nonempty `irmInstClause` filter matches every literal. -/
theorem irmInstClause_all_match {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {ξ : List (Nat × Bool)} {d : IRMClause}
    (hva : irmVarsAbove P t d) (hmatch : ∀ l ∈ d, irmLitMatchesAssign P t a l = true)
    (hhom : irmUnivHomog P t d)
    (hne : ((irmInstClause P ξ d).filter (irmLitMatchesAssign P t a)).isEmpty = false) :
    ∀ l ∈ d, irmLitMatchesAssign P t a (irmInstLit P ξ l) = true := by
  rw [List.isEmpty_eq_false_iff_exists_mem] at hne
  obtain ⟨lm, hlm⟩ := hne
  obtain ⟨hlm_m, hlm_a⟩ := List.mem_filter.mp hlm
  rcases List.mem_map.mp hlm_m with ⟨l₀, hl₀, rfl⟩
  intro l hl
  rw [irmLitMatchesAssign, List.all_eq_true]
  intro ⟨u, p⟩ hp
  by_cases hlt : levelOf P u < t
  · simp only [decide_eq_true hlt, ↓reduceIte]
    have hcan_i : irmInstAnnot P l.var l.annot ξ = irmCanonAnnot P l.var (irmInstAnnot P l.var l.annot ξ) :=
      (irmCanonAnnot_idem' hnd l.var _).symm
    have hlt_u := irmCanonAnnot_of_canon hnd hcan_i u p hp
    have hlkp := (irmLookup_eq_some_of_canon hnd hcan_i hp).1
    rw [irmLookup_irmInstAnnot_eq hnd] at hlkp
    have hcond : (isUnivVar P u && decide (levelOf P u < levelOf P l.var)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt_u.2⟩
    simp only [hcond, ↓reduceIte] at hlkp
    rcases hhom u hlt_u.1 hlt with hs | hn
    · obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.mp (hs l hl)
      rw [hpl] at hlkp; dsimp only at hlkp; injection hlkp with heq
      have hml := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hmatch; exact hmatch l hl)
        (u, pl) (mem_of_irmLookup_eq_some hpl)
      rw [← heq]; simpa [hlt] using hml
    · rw [hn l hl] at hlkp
      dsimp only at hlkp
      have hge₀ := (hva l₀ hl₀).2.1
      have hlt₀ : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge₀
      have hcond₀ : (isUnivVar P u && decide (levelOf P u < levelOf P l₀.var)) = true :=
        Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt₀⟩
      have hlkp₀ : irmLookup (irmInstAnnot P l₀.var l₀.annot ξ) u = some p := by
        rw [irmLookup_irmInstAnnot_eq hnd]
        simp only [hcond₀, ↓reduceIte, hn l₀ hl₀]
        exact hlkp
      have hmem₀ := mem_of_irmLookup_eq_some hlkp₀
      have hm₀ := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hlm_a; exact hlm_a)
        (u, p) hmem₀
      simpa [hlt] using hm₀
  · simp [hlt]

/-- On homogeneous clauses, a nonempty `irmInstClauseLD` filter matches every literal. -/
theorem irmInstClauseLD_all_match {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {σ : List (Nat × LDPol)} {d : IRMClause}
    (hva : irmVarsAbove P t d) (hmatch : ∀ l ∈ d, irmLitMatchesAssign P t a l = true)
    (hhom : irmUnivHomog P t d)
    (hne : ((irmInstClauseLD P (irmRestrictExt P t a σ) d).filter
      (irmLitMatchesAssign P t a)).isEmpty = false) :
    ∀ l ∈ d, irmLitMatchesAssign P t a (irmInstLitLD P (irmRestrictExt P t a σ) l) = true := by
  rw [List.isEmpty_eq_false_iff_exists_mem] at hne
  obtain ⟨lm, hlm⟩ := hne
  obtain ⟨hlm_m, hlm_a⟩ := List.mem_filter.mp hlm
  rcases List.mem_map.mp hlm_m with ⟨l₀, hl₀, rfl⟩
  intro l hl
  rw [irmLitMatchesAssign, List.all_eq_true]
  intro ⟨u, p⟩ hp
  by_cases hlt : levelOf P u < t
  · simp only [decide_eq_true hlt, ↓reduceIte]
    have hcan_i : irmInstAnnotLD P l.var l.annot (irmRestrictExt P t a σ) =
        irmCanonAnnot P l.var (irmInstAnnotLD P l.var l.annot (irmRestrictExt P t a σ)) :=
      (irmCanonAnnot_idem' hnd l.var _).symm
    have hlt_u := irmCanonAnnot_of_canon hnd hcan_i u p hp
    have hlkp := (irmLookup_eq_some_of_canon hnd hcan_i hp).1
    rw [irmLookup_irmInstAnnotLD_eq hnd] at hlkp
    have hcond : (isUnivVar P u && decide (levelOf P u < levelOf P l.var)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt_u.2⟩
    simp only [hcond, ↓reduceIte] at hlkp
    rcases hhom u hlt_u.1 hlt with hs | hn
    · obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.mp (hs l hl)
      rw [hpl] at hlkp; dsimp only at hlkp; injection hlkp with heq
      have hml := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hmatch; exact hmatch l hl)
        (u, pl) (mem_of_irmLookup_eq_some hpl)
      rw [← heq]; simpa [hlt] using hml
    · rw [hn l hl] at hlkp
      dsimp only at hlkp
      have hge₀ := (hva l₀ hl₀).2.1
      have hlt₀ : levelOf P u < levelOf P l₀.var := Nat.lt_of_lt_of_le hlt hge₀
      have hcond₀ : (isUnivVar P u && decide (levelOf P u < levelOf P l₀.var)) = true :=
        Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt₀⟩
      have hlkp₀ : irmLookup (irmInstAnnotLD P l₀.var l₀.annot (irmRestrictExt P t a σ)) u = some p := by
        rw [irmLookup_irmInstAnnotLD_eq hnd]
        simp only [hcond₀, ↓reduceIte, hn l₀ hl₀]
        exact hlkp
      have hmem₀ := mem_of_irmLookup_eq_some hlkp₀
      have hm₀ := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hlm_a; exact hlm_a)
        (u, p) hmem₀
      simpa [hlt] using hm₀
  · simp [hlt]

/-- `irmLitMatchesAssign` on `irmInstLit` transfers down along literal refinement. -/
theorem irmInstLit_match_of_refines {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {ξ : List (Nat × Bool)} {l' l : IRMLit}
    (hcan' : l'.annot = irmCanonAnnot P l'.var l'.annot)
    (hcan : l.annot = irmCanonAnnot P l.var l.annot)
    (hm' : irmLitMatchesAssign P t a l' = true)
    (href : irmAnnotRefines l'.annot l.annot = true) (hv : l'.var = l.var)
    (hm_inst : irmLitMatchesAssign P t a (irmInstLit P ξ l) = true) :
    irmLitMatchesAssign P t a (irmInstLit P ξ l') = true := by
  rw [irmLitMatchesAssign, List.all_eq_true]
  intro ⟨u, p⟩ hp
  by_cases hlt : levelOf P u < t
  · simp only [decide_eq_true hlt, ↓reduceIte]
    have hcan_i : irmInstAnnot P l'.var l'.annot ξ =
        irmCanonAnnot P l'.var (irmInstAnnot P l'.var l'.annot ξ) :=
      (irmCanonAnnot_idem' hnd l'.var _).symm
    have hlt_u := irmCanonAnnot_of_canon hnd hcan_i u p hp
    have hlkp := (irmLookup_eq_some_of_canon hnd hcan_i hp).1
    rw [irmLookup_irmInstAnnot_eq hnd] at hlkp
    have hcond : (isUnivVar P u && decide (levelOf P u < levelOf P l'.var)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt_u.2⟩
    simp only [hcond, ↓reduceIte] at hlkp
    cases hl' : irmLookup l'.annot u with
    | some p' =>
        rw [hl'] at hlkp; dsimp only at hlkp; injection hlkp with heq
        have hml := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hm'; exact hm')
          (u, p') (mem_of_irmLookup_eq_some hl')
        rw [← heq]; simpa [hlt] using hml
    | none =>
        rw [hl'] at hlkp; dsimp only at hlkp
        have hnone_l : irmLookup l.annot u = none := by
          cases h : irmLookup l.annot u with
          | none => rfl
          | some _ =>
              have hs := (irmAnnotRefines_dom_iff hnd href hcan' hcan u).mpr (by rw [h]; rfl)
              rw [hl'] at hs; cases hs
        have hcond_l : (isUnivVar P u && decide (levelOf P u < levelOf P l.var)) = true :=
          hv ▸ hcond
        have hlkp_l : irmLookup (irmInstAnnot P l.var l.annot ξ) u = some p := by
          rw [irmLookup_irmInstAnnot_eq hnd]
          simp only [hcond_l, ↓reduceIte, hnone_l]
          exact hlkp
        have hm := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hm_inst; exact hm_inst)
          (u, p) (mem_of_irmLookup_eq_some hlkp_l)
        simpa [hlt] using hm
  · simp [hlt]

/-- `irmLitMatchesAssign` on `irmInstLitLD` transfers along refinement across existential steps. -/
theorem irmInstLitLD_match_of_refines_exist {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t v₀ : Nat} (hv₀_mem : v₀ ∈ prefixVars P) (hlev : levelOf P v₀ = t)
    (hnuv : isUnivVar P v₀ = false)
    {a : QAssign} {b : Bool} {σ : List (Nat × LDPol)} {l' l : IRMLit}
    (hcan' : l'.annot = irmCanonAnnot P l'.var l'.annot)
    (hcan : l.annot = irmCanonAnnot P l.var l.annot)
    (hm' : irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b) l' = true)
    (href : irmAnnotRefines l'.annot l.annot = true) (hv : l'.var = l.var)
    (hm_inst : irmLitMatchesAssign P t a (irmInstLitLD P (irmRestrictExt P t a σ) l) = true) :
    irmLitMatchesAssign P (t + 1) (updateAssign a v₀ b)
      (irmInstLitLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) σ) l') = true := by
  have hva_i' : (irmInstLitLD P (irmRestrictExt P (t + 1) (updateAssign a v₀ b) σ) l').annot =
      irmCanonAnnot P l'.var _ := (irmCanonAnnot_idem' hnd l'.var _).symm
  rw [irmLitMatchesAssign_exist hnd hv₀_mem hlev hnuv hva_i']
  rw [irmLitMatchesAssign_exist hnd hv₀_mem hlev hnuv hcan'] at hm'
  rw [irmLitMatchesAssign, List.all_eq_true]
  intro ⟨u, p⟩ hp
  by_cases hlt : levelOf P u < t
  · simp only [decide_eq_true hlt, ↓reduceIte]
    have hlt_u := irmCanonAnnot_of_canon hnd hva_i' u p hp
    have hlkp := (irmLookup_eq_some_of_canon hnd hva_i' hp).1
    dsimp only [irmInstLitLD] at hlkp
    rw [irmLookup_irmInstAnnotLD_eq hnd] at hlkp
    have hcond : (isUnivVar P u && decide (levelOf P u < levelOf P l'.var)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hlt_u.1, decide_eq_true hlt_u.2⟩
    simp only [hcond, ↓reduceIte] at hlkp
    cases hl' : irmLookup l'.annot u with
    | some p' =>
        rw [hl'] at hlkp; dsimp only at hlkp; injection hlkp with heq
        have hml := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hm'; exact hm')
          (u, p') (mem_of_irmLookup_eq_some hl')
        rw [← heq]; simpa [hlt] using hml
    | none =>
        rw [hl'] at hlkp; dsimp only at hlkp
        have hnone_l : irmLookup l.annot u = none := by
          cases h : irmLookup l.annot u with
          | none => rfl
          | some _ =>
              have hs := (irmAnnotRefines_dom_iff hnd href hcan' hcan u).mpr (by rw [h]; rfl)
              rw [hl'] at hs; cases hs
        have hne_v : u ≠ v₀ := fun h => by
          have hueq := h.trans rfl
          rw [hueq, hnuv] at hlt_u
          cases hlt_u.1
        have heq_ext : irmLookup (irmRestrictExt P (t + 1) (updateAssign a v₀ b) σ) u =
            irmLookup (irmRestrictExt P t a σ) u := by
          rw [irmLookup_irmRestrictExt, irmLookup_irmRestrictExt]
          have hlt1 : levelOf P u < t + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hlt1, ↓reduceIte, updateAssign, hne_v]
        rw [heq_ext] at hlkp
        have hcond_l : (isUnivVar P u && decide (levelOf P u < levelOf P l.var)) = true :=
          hv ▸ hcond
        have hlkp_l : irmLookup (irmInstAnnotLD P l.var l.annot (irmRestrictExt P t a σ)) u = some p := by
          rw [irmLookup_irmInstAnnotLD_eq hnd]
          simp only [hcond_l, ↓reduceIte, hnone_l]
          exact hlkp
        have hm := List.all_eq_true.mp (by dsimp only [irmLitMatchesAssign] at hm_inst; exact hm_inst)
          (u, p) (mem_of_irmLookup_eq_some hlkp_l)
        simpa [hlt] using hm
  · simp [hlt]

/-- One-step specialization via `updateAssign` refines the previous `irmRestrictExt`. -/
theorem irmAnnotRefines_irmRestrictExt_step {P : Prefix}
    {t v₀ piv : Nat} (hlev : levelOf P v₀ = t)
    (hnd : (prefixVars P).Nodup) (a : QAssign) (b : Bool) {ext : List (Nat × LDPol)}
    (hcan : ext = irmCanonAnnot P piv ext) :
    irmAnnotRefines (irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext)
      (irmRestrictExt P t a ext) = true := by
  have hfst : ∀ xs, (irmRestrictExt P (t + 1) (updateAssign a v₀ b) xs).map Prod.fst =
      (irmRestrictExt P t a xs).map Prod.fst := by
    intro xs; induction xs with
    | nil => rfl
    | cons q tl ih =>
        rcases q with ⟨u, p⟩
        simp only [irmRestrictExt, List.map_cons]
        have hhd : (if levelOf P u < t + 1 then
            match p with | .star => (u, if updateAssign a v₀ b u then .pos else .neg) | _ => (u, p)
            else (u, p)).1 =
            (if levelOf P u < t then
            match p with | .star => (u, if a u then .pos else .neg) | _ => (u, p)
            else (u, p)).1 := by
          split_ifs <;> cases p <;> rfl
        have htl : List.map Prod.fst (List.map (fun p =>
            if levelOf P p.1 < t + 1 then
              match p.2 with | .star => (p.1, if updateAssign a v₀ b p.1 then .pos else .neg) | _ => p
            else p) tl) =
            List.map Prod.fst (List.map (fun p =>
            if levelOf P p.1 < t then
              match p.2 with | .star => (p.1, if a p.1 then .pos else .neg) | _ => p
            else p) tl) := ih
        exact congrArg₂ List.cons hhd htl
  dsimp only [irmAnnotRefines]
  rw [decide_eq_true (hfst ext), Bool.true_and, List.all_eq_true]
  intro ⟨w, pw⟩ hp
  have hp_mem : (w, pw) ∈ irmRestrictExt P (t + 1) (updateAssign a v₀ b) ext := hp
  dsimp only [irmRestrictExt] at hp_mem
  obtain ⟨⟨u, pu⟩, hu_mem, hpeq⟩ := List.mem_map.mp hp_mem
  have hu_w : u = w := by
    by_cases hlt1 : levelOf P u < t + 1
    · simp only [hlt1, ↓reduceIte] at hpeq
      cases pu <;> dsimp only at hpeq <;> exact (Prod.mk.inj hpeq).1
    · simp only [hlt1, ↓reduceIte] at hpeq; exact (Prod.mk.inj hpeq).1
  subst hu_w
  have hl_ext := (irmLookup_eq_some_of_canon hnd hcan hu_mem).1
  rw [irmLookup_irmRestrictExt, hl_ext]
  dsimp only [Option.map_some]
  by_cases hlt1 : levelOf P u < t + 1
  · simp only [hlt1, ↓reduceIte] at hpeq
    by_cases hlt : levelOf P u < t
    · have hne : u ≠ v₀ := fun h => by rw [h, hlev] at hlt; exact Nat.lt_irrefl _ hlt
      simp only [hlt, ↓reduceIte]
      cases pu with
      | pos => dsimp only at hpeq; injection hpeq with _ h2; subst h2; simp
      | neg => dsimp only at hpeq; injection hpeq with _ h2; subst h2; simp
      | star =>
          simp only [updateAssign, hne, ↓reduceIte] at hpeq
          injection hpeq with _ h2; subst h2; simp
    · simp only [hlt, ↓reduceIte]
      cases pu with
      | pos => dsimp only at hpeq; injection hpeq with _ h2; subst h2; simp
      | neg => dsimp only at hpeq; injection hpeq with _ h2; subst h2; simp
      | star => dsimp only at hpeq; injection hpeq with _ h2; subst h2; simp
  · have hnlt : ¬(levelOf P u < t) := by omega
    simp only [hlt1, ↓reduceIte] at hpeq
    injection hpeq with _ h2; subst h2
    simp [hnlt]

/-- Appending one verified step-state pair preserves `irmRoundInv`. -/
theorem irmRoundInv_step_append {Φ : PCNF} {t : Nat} {a : QAssign}
    {xs : List IRMStep} {ps : List IRMStepState} {x : IRMStep} {p : IRMStepState}
    (hinv_xs : irmRoundInv Φ t a xs ps)
    (hparent_live : p.core.isSome = true →
      (∃ raw c, x = .axiomClause raw c) ∨
      ∃ (i : Nat) (hi : i < xs.length), (ps[i]'(hinv_xs.1 ▸ hi)).core.isSome = true)
    (hwf : irmClauseWF Φ.qprefix x.clause = true)
    (hcore : ∀ dK, p.core = some dK →
      irmVarsAbove Φ.qprefix t dK ∧
      (∀ l ∈ dK, irmLitMatchesAssign Φ.qprefix t a l = true) ∧
      irmUnivHomog Φ.qprefix t dK ∧
      irmClauseRefines dK x.clause)
    (hax : ∀ raw c, x = .axiomClause raw c →
      raw ∈ Φ.matrix ∧ p.lock = none ∧
      (∃ ξ, univLitsFalsifying Φ.qprefix raw = some ξ ∧
        irmClauseEq c (irmAxiomClause Φ.qprefix raw ξ) = true) ∧
      (p.core.isSome = true →
        (∀ ql ∈ raw, levelOf Φ.qprefix ql.var < t → ql.eval a = false) ∧
        ∃ dK, p.core = some dK ∧ irmSameLitSetAbove Φ.qprefix t dK c))
    (hinst : ∀ idx ξ c, x = .inst idx ξ c →
      ∃ hidx : idx < xs.length, p.lock = none ∧
      irmClauseEq c (irmInstClause Φ.qprefix ξ (xs[idx]'hidx).clause) = true ∧
      (p.core.isSome = true →
        ∃ d₀, (ps[idx]'(hinv_xs.1 ▸ hidx)).core = some d₀ ∧
          p.core =
            (if d₀.isEmpty then some []
             else
               let d' := (irmInstClause Φ.qprefix ξ d₀).filter
                 (irmLitMatchesAssign Φ.qprefix t a)
               if d'.isEmpty then none else some d')))
    (hmerge : ∀ idx v sgn τ₁ τ₂ c, x = .merge idx v sgn τ₁ τ₂ c →
      ∃ hidx : idx < xs.length, p.lock = none ∧
      irmClauseRefines (xs[idx]'hidx).clause c ∧
      p.core = (ps[idx]'(hinv_xs.1 ▸ hidx)).core)
    (hres : ∀ piv τ ξ σ iL iR c, x = .resolve piv τ ξ σ iL iR c →
      ∃ hiL : iL < xs.length, ∃ hiR : iR < xs.length,
      isExistVar Φ.qprefix piv = true ∧
      irmResolveDomainsOK Φ.qprefix piv τ ξ σ = true ∧
      let τL := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ ξ)
      let τR := irmCanonAnnot Φ.qprefix piv (irmBoolAnnot τ ++ σ)
      ⟨piv, true, τL⟩ ∈ (xs[iL]'hiL).clause ∧
      ⟨piv, false, τR⟩ ∈ (xs[iR]'hiR).clause ∧
      irmClauseEq c
        (irmInstClauseLD Φ.qprefix σ ((xs[iL]'hiL).clause.filter (· != ⟨piv, true, τL⟩)) ++
         irmInstClauseLD Φ.qprefix ξ ((xs[iR]'hiR).clause.filter (· != ⟨piv, false, τR⟩))) = true ∧
      (p.lock = none → p.core.isSome = true →
        t ≤ levelOf Φ.qprefix piv ∧
        ∃ dL dR,
          (ps[iL]'(hinv_xs.1 ▸ hiL)).core = some dL ∧
          (ps[iR]'(hinv_xs.1 ▸ hiR)).core = some dR ∧
          dL.any (irmIsPivotMatch piv true τL) = true ∧
          dR.any (irmIsPivotMatch piv false τR) = true ∧
          let dL' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a σ)
            (dL.filter (fun l => !irmIsPivotMatch piv true τL l))
          let dR' := irmInstClauseLD Φ.qprefix (irmRestrictExt Φ.qprefix t a ξ)
            (dR.filter (fun l => !irmIsPivotMatch piv false τR l))
          p.core = some (if dL'.isEmpty && dR'.isEmpty then [] else dL' ++ dR')) ∧
      (p.lock = some false →
        p.core.isSome = true →
        ∃ dL, (ps[iL]'(hinv_xs.1 ▸ hiL)).core = some dL ∧
          irmClauseRefines dL ((xs[iL]'hiL).clause.filter (· != ⟨piv, true, τL⟩)) ∧
          p.core = irmApplyLockClause Φ.qprefix t a σ dL) ∧
      (p.lock = some true →
        p.core.isSome = true →
        ∃ dR, (ps[iR]'(hinv_xs.1 ▸ hiR)).core = some dR ∧
          irmClauseRefines dR ((xs[iR]'hiR).clause.filter (· != ⟨piv, false, τR⟩)) ∧
          p.core = irmApplyLockClause Φ.qprefix t a ξ dR)) :
    irmRoundInv Φ t a (xs ++ [x]) (ps ++ [p]) := by
  let xsa := xs ++ [x]
  let psa := ps ++ [p]
  obtain ⟨hlen, hax_xs, hstep_xs⟩ := hinv_xs
  have hlen' : psa.length = xsa.length := by
    dsimp only [xsa, psa]; simp only [List.length_append, List.length_singleton, hlen]
  have hget_lt : ∀ (j : Nat) (hj : j < xs.length),
      xsa[j]'(Nat.lt_trans hj (by dsimp only [xsa]; simp)) = xs[j]'hj ∧
      psa[j]'(hlen' ▸ Nat.lt_trans hj (by dsimp only [xsa]; simp)) = ps[j]'(hlen ▸ hj) := by
    intro j hj
    exact ⟨by dsimp only [xsa]; exact List.getElem_append_left hj,
      by dsimp only [psa]; exact List.getElem_append_left (hlen ▸ hj)⟩
  have hax' : irmStateHasLiveAxiom xsa psa := by
    intro k hk hk' hlive
    by_cases hlt : k < xs.length
    · obtain ⟨hs_eq, hst_eq⟩ := hget_lt k hlt
      rw [hst_eq] at hlive
      obtain ⟨j, hj_le, hj1, hj2, raw, c, hax_j, hlive_j⟩ := hax_xs k hlt (hlen ▸ hlt) hlive
      have hsj := hget_lt j hj1
      exact ⟨j, hj_le, Nat.lt_trans hj1 (by dsimp only [xsa]; simp),
        hlen' ▸ Nat.lt_trans hj1 (by dsimp only [xsa]; simp), raw, c,
        hsj.1.trans hax_j, (congrArg (fun x : IRMStepState => x.core.isSome) hsj.2).trans hlive_j⟩
    · have hk_eq : k = xs.length := by
        dsimp only [xsa] at hk; simp only [List.length_append, List.length_singleton] at hk; omega
      subst hk_eq
      have hp_eq : psa[xs.length]'hk' = p := by
        dsimp only [psa]; rw [List.getElem_append_right (by omega)]; simp [hlen]
      have hp_live : p.core.isSome = true := by rwa [hp_eq] at hlive
      rcases hparent_live hp_live with ⟨raw, c, hx_eq⟩ | ⟨i, hi, hi_live⟩
      · refine ⟨xs.length, Nat.le_refl _, hk, hk', raw, c, ?_, hlive⟩
        dsimp only [xsa]; rw [List.getElem_append_right (by omega)]; simpa using hx_eq
      · obtain ⟨j, hj_le, hj1, _, raw, c, hax_j, hlive_j⟩ := hax_xs i hi (hlen ▸ hi) hi_live
        have hsj := hget_lt j hj1
        exact ⟨j, Nat.le_trans hj_le (Nat.le_of_lt hi),
          Nat.lt_trans hj1 (by dsimp only [xsa]; simp),
          hlen' ▸ Nat.lt_trans hj1 (by dsimp only [xsa]; simp), raw, c,
          hsj.1.trans hax_j, (congrArg (fun x : IRMStepState => x.core.isSome) hsj.2).trans hlive_j⟩
  refine ⟨hlen', hax', fun k hk => ?_⟩
  by_cases hlt : k < xs.length
  · obtain ⟨hs_eq, hst_eq⟩ := hget_lt k hlt
    have hp_k := hstep_xs k hlt
    dsimp only at hp_k ⊢
    rw [hs_eq, hst_eq]
    refine ⟨hp_k.1, hp_k.2.1, hp_k.2.2.1, ?_, ?_, ?_⟩
    · intro idx ξ c heq
      obtain ⟨hidx, hloc, hceq, himp⟩ := hstep_xs k hlt |>.2.2.2.1 idx ξ c heq
      have hsI := (hget_lt idx (Nat.lt_trans hidx hlt)).1
      refine ⟨hidx, hloc, hsI.symm ▸ hceq, fun hlive => ?_⟩
      obtain ⟨d₀, hd₀, hcore⟩ := himp hlive
      have hd₀' := congrArg IRMStepState.core (hget_lt idx (Nat.lt_trans hidx hlt)).2
      exact ⟨d₀, hd₀'.trans hd₀, hcore⟩
    · intro idx v sgn τ₁ τ₂ c heq
      obtain ⟨hidx, hloc, hrefc, hcore⟩ := hp_k.2.2.2.2.1 idx v sgn τ₁ τ₂ c heq
      have hsI := (hget_lt idx (Nat.lt_trans hidx hlt)).1
      have hd₀' := (hget_lt idx (Nat.lt_trans hidx hlt)).2
      exact ⟨hidx, hloc, hsI.symm ▸ hrefc, hcore.trans (congrArg IRMStepState.core hd₀'.symm)⟩
    · intro piv τ ξ σ iL iR c heq
      obtain ⟨hiL, hiR, hex, hdom, hpL, hpR, hceq, hun, hlf, hlt'⟩ := hp_k.2.2.2.2.2 piv τ ξ σ iL iR c heq
      have hsL := (hget_lt iL (Nat.lt_trans hiL hlt)).1
      have hsR := (hget_lt iR (Nat.lt_trans hiR hlt)).1
      have hpL' := congrArg IRMStepState.core (hget_lt iL (Nat.lt_trans hiL hlt)).2
      have hpR' := congrArg IRMStepState.core (hget_lt iR (Nat.lt_trans hiR hlt)).2
      refine ⟨hiL, hiR, hex, hdom, hsL.symm ▸ hpL, hsR.symm ▸ hpR,
        hsL.symm ▸ hsR.symm ▸ hceq, ?_, ?_, ?_⟩
      · intro hl hlv; obtain ⟨ht, dL, dR, h1, h2, h3, h4, h5⟩ := hun hl hlv
        exact ⟨ht, dL, dR, hpL'.trans h1, hpR'.trans h2, h3, h4, h5⟩
      · intro hl hlv; obtain ⟨dL, h1, h2, h3⟩ := hlf hl hlv
        exact ⟨dL, hpL'.trans h1, hsL.symm ▸ h2, h3⟩
      · intro hl hlv; obtain ⟨dR, h1, h2, h3⟩ := hlt' hl hlv
        exact ⟨dR, hpR'.trans h1, hsR.symm ▸ h2, h3⟩
  · have hk_eq : k = xs.length := by
      simp only [List.length_append, List.length_singleton] at hk; omega
    subst hk_eq
    have hs_eq : xsa[xs.length]'hk = x := by dsimp only [xsa]; simp
    have hst_eq : psa[xs.length]'(hlen' ▸ hk) = p := by
      dsimp only [psa]; rw [List.getElem_append_right (by omega)]; simp [hlen]
    dsimp only
    rw [hs_eq, hst_eq]
    refine ⟨hwf, hcore, hax, ?_, ?_, ?_⟩
    · intro idx ξ c heq
      obtain ⟨hidx, hloc, hceq, himp⟩ := hinst idx ξ c heq
      have hsI := (hget_lt idx hidx).1
      refine ⟨hidx, hloc, hsI.symm ▸ hceq, fun hlive => ?_⟩
      obtain ⟨d₀, hd₀, hc⟩ := himp hlive
      exact ⟨d₀, (congrArg IRMStepState.core (hget_lt idx hidx).2).trans hd₀, hc⟩
    · intro idx v sgn τ₁ τ₂ c heq
      obtain ⟨hidx, hloc, hrefc, hc⟩ := hmerge idx v sgn τ₁ τ₂ c heq
      have hsI := (hget_lt idx hidx).1
      exact ⟨hidx, hloc, hsI.symm ▸ hrefc, hc.trans (congrArg IRMStepState.core (hget_lt idx hidx).2.symm)⟩
    · intro piv τ ξ σ iL iR c heq
      obtain ⟨hiL, hiR, hex, hdom, hpL, hpR, hceq, hun, hlf, hlt'⟩ := hres piv τ ξ σ iL iR c heq
      have hsL := (hget_lt iL hiL).1
      have hsR := (hget_lt iR hiR).1
      have hpL' := congrArg IRMStepState.core (hget_lt iL hiL).2
      have hpR' := congrArg IRMStepState.core (hget_lt iR hiR).2
      refine ⟨hiL, hiR, hex, hdom, hsL.symm ▸ hpL, hsR.symm ▸ hpR,
        hsL.symm ▸ hsR.symm ▸ hceq, ?_, ?_, ?_⟩
      · intro hl hlv; obtain ⟨ht, dL, dR, h1, h2, h3, h4, h5⟩ := hun hl hlv
        exact ⟨ht, dL, dR, hpL'.trans h1, hpR'.trans h2, h3, h4, h5⟩
      · intro hl hlv; obtain ⟨dL, h1, h2, h3⟩ := hlf hl hlv
        exact ⟨dL, hpL'.trans h1, hsL.symm ▸ h2, h3⟩
      · intro hl hlv; obtain ⟨dR, h1, h2, h3⟩ := hlt' hl hlv
        exact ⟨dR, hpR'.trans h1, hsR.symm ▸ h2, h3⟩

/-- `irmApplyLockClause` preserves `irmVarsAbove`, `irmLitMatchesAssign`, and `irmUnivHomog`. -/
theorem irmFilter_litMatches_of_instLD {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {ext : List (Nat × LDPol)} {d : IRMClause}
    (hva : irmVarsAbove P t d)
    (hmatch : ∀ l ∈ d, irmLitMatchesAssign P t a l = true)
    (hhom : irmUnivHomog P t d)
    {dRes : IRMClause} (happ : irmApplyLockClause P t a ext d = some dRes) :
    irmVarsAbove P t dRes ∧
    (∀ l ∈ dRes, irmLitMatchesAssign P t a l = true) ∧
    irmUnivHomog P t dRes := by
  dsimp only [irmApplyLockClause] at happ
  by_cases he : d.isEmpty
  · simp only [he, ↓reduceIte, Option.some.injEq] at happ; subst happ
    exact ⟨fun _ h => (by cases h), fun _ h => (by cases h),
      fun _ _ _ => Or.inr (fun _ h => by cases h)⟩
  · have hef : d.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at happ
    by_cases hdf : ((irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
        (irmLitMatchesAssign P t a)).isEmpty
    · simp only [hdf, ↓reduceIte] at happ; cases happ
    · have hdff : ((irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
          (irmLitMatchesAssign P t a)).isEmpty = false := Bool.eq_false_iff.mpr hdf
      simp only [hdff, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at happ
      subst happ
      have hall := irmInstClauseLD_all_match hnd hva hmatch hhom hdff
      have hfilt : (irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
          (irmLitMatchesAssign P t a) = irmInstClauseLD P (irmRestrictExt P t a ext) d := by
        rw [List.filter_eq_self]
        intro l hl; rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩; exact hall l₀ hl₀
      rw [hfilt]
      exact ⟨irmVarsAbove_instClauseLD hnd hva,
        fun l hl => by rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩; exact hall l₀ hl₀,
        irmUnivHomog_instClauseLD hnd hva hhom⟩

/-- Full invariant package for a successful `irmApplyLockClause` application. -/
theorem irmApplyLockClause_props {P : Prefix} (hnd : (prefixVars P).Nodup)
    {t : Nat} {a : QAssign} {ext extRef : List (Nat × LDPol)} {d c_tgt c : IRMClause}
    {piv : Nat} {sgn : Bool} {τP : List (Nat × LDPol)}
    (hva : irmVarsAbove P t d)
    (hmatch : ∀ l ∈ d, irmLitMatchesAssign P t a l = true)
    (hhom : irmUnivHomog P t d)
    (href_filt : irmClauseRefines d (c_tgt.filter (· != ⟨piv, sgn, τP⟩)))
    (hwf_tgt : irmClauseWF P c_tgt = true)
    (hext_ref : irmAnnotRefines (irmRestrictExt P t a ext) extRef = true)
    (hc_map : ∀ lc ∈ c_tgt.filter (· != ⟨piv, sgn, τP⟩),
      irmInstLitLD P extRef lc ∈ c)
    {dRes : IRMClause} (happ : irmApplyLockClause P t a ext d = some dRes) :
    irmVarsAbove P t dRes ∧
    (∀ l ∈ dRes, irmLitMatchesAssign P t a l = true) ∧
    irmUnivHomog P t dRes ∧
    irmClauseRefines dRes c := by
  have h1 := irmFilter_litMatches_of_instLD hnd hva hmatch hhom happ
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
  dsimp only [irmApplyLockClause] at happ
  by_cases he : d.isEmpty
  · simp only [he, ↓reduceIte, Option.some.injEq] at happ; subst happ
    intro l hl; cases hl
  · have hef : d.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at happ
    by_cases hdf : ((irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
        (irmLitMatchesAssign P t a)).isEmpty
    · simp only [hdf, ↓reduceIte] at happ; cases happ
    · have hdff : ((irmInstClauseLD P (irmRestrictExt P t a ext) d).filter
          (irmLitMatchesAssign P t a)).isEmpty = false := Bool.eq_false_iff.mpr hdf
      simp only [hdff, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at happ
      subst happ
      intro l hl
      obtain ⟨hl_m, _⟩ := List.mem_filter.mp hl
      rcases List.mem_map.mp hl_m with ⟨l₀, hl₀, rfl⟩
      obtain ⟨lc, hlc_f, hv, hs, ha⟩ := href_filt l₀ hl₀
      have hlc : lc ∈ c_tgt := (List.mem_filter.mp hlc_f).1
      refine ⟨irmInstLitLD P extRef lc, hc_map lc hlc_f, hv, hs, ?_⟩
      dsimp only [irmInstLitLD]; rw [hv]
      exact irmAnnotRefines_irmInstAnnotLD_both hnd ha hext_ref (hva l₀ hl₀).2.2.1
        (hv ▸ (irmClauseWF_props hwf_tgt lc hlc).2)

/-- Any live restricted step has either an axiom step or a live restricted parent. -/
theorem stepRestrictIRMState_parent_live {Φ : PCNF} {tNext v₀ : Nat}
    {a' : QAssign} {b : Bool} {xs : List IRMStep} {rs_xs : List IRMStepState}
    {x : IRMStep} {p : IRMStepState}
    (hrlen : rs_xs.length = xs.length)
    (hinst_p : ∀ idx ξ c, x = .inst idx ξ c → ∃ _ : idx < xs.length, p.lock = none ∧ True)
    (hmerge_p : ∀ idx v sgn τ₁ τ₂ c, x = .merge idx v sgn τ₁ τ₂ c → ∃ _ : idx < xs.length, True)
    (hres_p : ∀ piv τ ξ σ iL iR c, x = .resolve piv τ ξ σ iL iR c →
      ∃ _ : iL < xs.length, ∃ _ : iR < xs.length, True)
    (hlive : (stepRestrictIRMState Φ.qprefix tNext a' v₀ b rs_xs x p).core.isSome = true) :
    (∃ raw c, x = .axiomClause raw c) ∨
      ∃ (i : Nat) (hi : i < xs.length), (rs_xs[i]'(hrlen ▸ hi)).core.isSome = true := by
  cases hx : x with
  | axiomClause raw c => exact Or.inl ⟨raw, c, rfl⟩
  | inst idx ξ c =>
      obtain ⟨hidx, _⟩ := hinst_p idx ξ c hx
      rw [hx] at hlive; dsimp only [stepRestrictIRMState] at hlive
      cases hp0 : p.core with
      | none => rw [hp0] at hlive; cases hlive
      | some _ =>
          rw [hp0] at hlive
          have hidx_r : idx < rs_xs.length := hrlen ▸ hidx
          have hg : rs_xs[idx]? = some (rs_xs[idx]'hidx_r) := List.getElem?_eq_getElem hidx_r
          rw [hg] at hlive; dsimp only [Option.bind] at hlive
          cases hc : (rs_xs[idx]'hidx_r).core with
          | none => rw [hc] at hlive; cases hlive
          | some _ => exact Or.inr ⟨idx, hidx, by rw [hc]; rfl⟩
  | merge idx v sgn τ₁ τ₂ c =>
      obtain ⟨hidx, _⟩ := hmerge_p idx v sgn τ₁ τ₂ c hx
      rw [hx] at hlive; dsimp only [stepRestrictIRMState] at hlive
      cases hp0 : p.core with
      | none => rw [hp0] at hlive; cases hlive
      | some _ =>
          rw [hp0] at hlive
          have hidx_r : idx < rs_xs.length := hrlen ▸ hidx
          have hg : rs_xs[idx]? = some (rs_xs[idx]'hidx_r) := List.getElem?_eq_getElem hidx_r
          rw [hg] at hlive; exact Or.inr ⟨idx, hidx, hlive⟩
  | resolve piv τ ξ σ iL iR c =>
      obtain ⟨hiL, hiR, _⟩ := hres_p piv τ ξ σ iL iR c hx
      rw [hx] at hlive; dsimp only [stepRestrictIRMState] at hlive
      cases hp0 : p.core with
      | none => rw [hp0] at hlive; cases hlive
      | some _ =>
          rw [hp0] at hlive
          have hiL_r : iL < rs_xs.length := hrlen ▸ hiL
          have hiR_r : iR < rs_xs.length := hrlen ▸ hiR
          have hgL : rs_xs[iL]? = some (rs_xs[iL]'hiL_r) := List.getElem?_eq_getElem hiL_r
          have hgR : rs_xs[iR]? = some (rs_xs[iR]'hiR_r) := List.getElem?_eq_getElem hiR_r
          cases hlk : p.lock with
          | some dir =>
              rw [hlk] at hlive
              cases dir
              · simp only [Bool.false_eq_true, ↓reduceIte] at hlive
                rw [hgL] at hlive; dsimp only [Option.bind] at hlive
                cases hcL : (rs_xs[iL]'hiL_r).core with
                | none => rw [hcL] at hlive; cases hlive
                | some _ => exact Or.inr ⟨iL, hiL, by rw [hcL]; rfl⟩
              · simp only [↓reduceIte] at hlive
                rw [hgR] at hlive; dsimp only [Option.bind] at hlive
                cases hcR : (rs_xs[iR]'hiR_r).core with
                | none => rw [hcR] at hlive; cases hlive
                | some _ => exact Or.inr ⟨iR, hiR, by rw [hcR]; rfl⟩
          | none =>
              rw [hlk] at hlive
              by_cases hpv : piv = v₀
              · simp only [hpv, ↓reduceIte] at hlive
                cases hb : b
                · simp only [hb, Bool.false_eq_true, ↓reduceIte, hgL, Option.bind] at hlive
                  cases hcL : (rs_xs[iL]'hiL_r).core with
                  | none => rw [hcL] at hlive; cases hlive
                  | some _ => exact Or.inr ⟨iL, hiL, by rw [hcL]; rfl⟩
                · simp only [hb, ↓reduceIte, hgR, Option.bind] at hlive
                  cases hcR : (rs_xs[iR]'hiR_r).core with
                  | none => rw [hcR] at hlive; cases hlive
                  | some _ => exact Or.inr ⟨iR, hiR, by rw [hcR]; rfl⟩
              · simp only [hpv, ↓reduceIte, hgL, hgR, Option.bind] at hlive
                cases hcL : (rs_xs[iL]'hiL_r).core with
                | some _ => exact Or.inr ⟨iL, hiL, by rw [hcL]; rfl⟩
                | none =>
                    rw [hcL] at hlive
                    cases hcR : (rs_xs[iR]'hiR_r).core with
                    | none => rw [hcR] at hlive; cases hlive
                    | some _ => exact Or.inr ⟨iR, hiR, by rw [hcR]; rfl⟩


